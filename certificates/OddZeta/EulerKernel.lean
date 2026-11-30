import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The finite Euler transform of the geometric kernel. For every finite
measure and positive moment variable in (0,1], the integrated error is
little-o of 2^{-N}, without any rate assumption at zero. -/
namespace OddZetaEuler
open MeasureTheory Filter Finset
open scoped Topology

noncomputable def approx (n : ℕ) (u : ℝ) := ∑ r ∈ range n, ((1-u)/2)^r / 2

theorem exact_remainder (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    1/(1+u) - approx n u = ((1-u)/2)^n / (1+u) := by
  have nz : 1+u ≠ 0 := by positivity
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    have h : approx (n+1) u = approx n u + ((1-u)/2)^n / 2 := sum_range_succ _ _
    rw [h,sub_add_eq_sub_sub,ih,pow_succ]
    generalize ((1-u)/2)^n = v
    field_simp
    ring

theorem scaled_remainder (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    2^n * (1/(1+u) - approx n u) = (1-u)^n / (1+u) := by
  rw [exact_remainder n u hu, div_pow]
  field_simp

theorem integrated_scaled_remainder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (u : α → ℝ) (meas : Measurable u)
    (hu : ∀ᵐ a ∂μ, 0 < u a ∧ u a ≤ 1) :
    Tendsto (fun n : ℕ => ∫ a, 2^n * (1/(1+u a) - approx n (u a)) ∂μ) atTop (𝓝 0) := by
  have eq (n : ℕ) : (∫ a, 2^n * (1/(1+u a) - approx n (u a)) ∂μ) =
      ∫ a, (1-u a)^n / (1+u a) ∂μ :=
    integral_congr_ae (hu.mono fun a ha => scaled_remainder n _ ha.1.le)
  simp_rw [eq]
  have lim : Tendsto (fun n : ℕ => ∫ a, (1-u a)^n / (1+u a) ∂μ) atTop
      (𝓝 (∫ _ : α, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro n
      apply Measurable.aestronglyMeasurable
      fun_prop
    · exact integrable_const _
    · intro n
      filter_upwards [hu] with a h
      have lb : 0 ≤ 1-u a := sub_nonneg.mpr h.2
      have ub : 1-u a ≤ 1 := by linarith [h.1]
      have den : 0 < 1+u a := by linarith [h.1]
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg lb n) den.le),div_le_iff₀ den]
      linarith [pow_le_one₀ lb ub (n:=n), h.1]
    · filter_upwards [hu] with a h
      have z := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h.2) (by linarith [h.1] : 1-u a < 1)
      simpa using z.div_const (1+u a)
  simpa using lim

#print axioms exact_remainder
#print axioms integrated_scaled_remainder
end OddZetaEuler
