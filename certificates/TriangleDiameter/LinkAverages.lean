import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Signed means over unbounded vertex degrees

Use the space spanned by the vectors x i = ν i • s i, with the norm inherited
from the ambient space of corner counts. The linear map g n evaluates negative
angle change divided by the current aspect ratio. It can take negative values
on some indices at every stage. The eventual condition is pointwise only.

The result controls the **sum** of the adverse contributions without assuming
a uniform stage for the signs, or a common upper bound for vertex degrees.
-/

namespace LinkAverages

open Filter Topology
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positivity at every supported index is detected by the total. -/
theorem strict_total {x : ι → E} {a : E} (hs : HasSum x a)
    (hx : Submodule.span ℝ (Set.range x) = ⊤)
    (f : E →L[ℝ] ℝ) (hf : f ≠ 0) (hn : ∀ i, 0 ≤ f (x i)) :
    0 < f a := by
  have hex : ∃ i, f (x i) ≠ 0 := by
    by_contra! h
    have eq : f.toLinearMap = (0 : E →ₗ[ℝ] ℝ) := by
      apply LinearMap.ext_on hx
      rintro _ ⟨i,rfl⟩
      exact h i
    exact hf (ContinuousLinearMap.ext fun v => DFunLike.congr_fun eq v)
  obtain ⟨i,hi⟩ := hex
  have hs' := f.hasSum hs
  rw [← hs'.tsum_eq]
  exact hs'.summable.tsum_pos hn i (lt_of_le_of_ne (hn i) (Ne.symm hi))

variable [FiniteDimensional ℝ E]

theorem tail_bound {x : ι → E} {a : E} (hs : HasSum x a)
    (hx : Submodule.span ℝ (Set.range x) = ⊤)
    (g : ℕ → (E →L[ℝ] ℝ))
    (hp : ∀ i, ∀ᶠ n in atTop, 0 ≤ g n (x i))
    (B : ℝ) (hb : ∀ n, g n a ≤ B) :
    ∃ (C : ℝ) (N : ℕ), ∀ n ≥ N, ‖g n‖ ≤ C := by
  by_contra! bad
  choose m hm hm' using fun j : ℕ => bad (j+1) j
  have hmTop : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  let u (j : ℕ) := ‖g (m j)‖⁻¹ • g (m j)
  have hnorm (j : ℕ) : 0 < ‖g (m j)‖ :=
    lt_trans (by positivity : (0 : ℝ) < j+1) (hm' j)
  have hsph (j : ℕ) : u j ∈ Metric.sphere (0 : E →L[ℝ] ℝ) 1 := by
    unfold u
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hnorm j)), inv_mul_cancel₀ (hnorm j).ne']
  obtain ⟨f,hf,φ,hφ,hl⟩ := (isCompact_sphere _ _).tendsto_subseq hsph
  have ne : f ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp hf
  have lim (v : E) : Tendsto (fun n => u (φ n) v) atTop (𝓝 (f v)) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto f).comp hl
  have nn : ∀ i, 0 ≤ f (x i) := by
    intro i
    apply ge_of_tendsto (lim (x i))
    filter_upwards [(hmTop.comp hφ.tendsto_atTop).eventually (hp i)] with n hn
    exact mul_nonneg (inv_pos.mpr (hnorm (φ n))).le hn
  have pos := strict_total hs hx f ne nn
  let c := f a / 2
  have hc : 0 < c := half_pos pos
  have huge : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨n,h1,h2⟩ :=
    ((huge.eventually (eventually_gt_atTop (B/c))).and
    ((lim a).eventually (lt_mem_nhds (half_lt_self pos)))).exists
  have ha : B < (φ n : ℝ) * c := (div_lt_iff₀ hc).mp h1
  have hu : c < ‖g (m (φ n))‖⁻¹ * g (m (φ n)) a := h2
  have hc' : ‖g (m (φ n))‖ * c < g (m (φ n)) a :=
    (lt_inv_mul_iff₀ (hnorm (φ n))).mp hu
  have ll : (φ n : ℝ) < ‖g (m (φ n))‖ :=
    lt_trans (lt_add_one _) (hm' (φ n))
  exact (hb _).not_gt ((ha.trans (mul_lt_mul_of_pos_right ll hc)).trans hc')

theorem adverse_sum {x : ι → E} {a : E} (hs : HasSum x a)
    (hx : Submodule.span ℝ (Set.range x) = ⊤)
    (hn : Summable (fun i => ‖x i‖))
    (g : ℕ → (E →L[ℝ] ℝ))
    (hp : ∀ i, ∀ᶠ n in atTop, 0 ≤ g n (x i))
    (B : ℝ) (hb : ∀ n, g n a ≤ B) :
    Tendsto (fun n => ∑' i, max (-g n (x i)) 0) atTop (𝓝 0) := by
  obtain ⟨C,N,hC⟩ := tail_bound hs hx g hp B hb
  have l : ∀ i, Tendsto (fun n => max (-g n (x i)) 0) atTop (𝓝 ((fun _ : ι => (0:ℝ)) i)) := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [hp i] with n h
    exact (max_eq_right (neg_nonpos.mpr h)).symm
  have bound : ∀ᶠ n in atTop, ∀ i, ‖max (-g n (x i)) 0‖ ≤ C * ‖x i‖ := by
    filter_upwards [eventually_ge_atTop N] with n h i
    have t := ((g n).le_opNorm (x i)).trans
      (mul_le_mul_of_nonneg_right (hC n h) (norm_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    rw [Real.norm_eq_abs] at t
    exact max_le ((neg_le_abs _).trans t) ((abs_nonneg _).trans t)
  simpa using tendsto_tsum_of_dominated_convergence (hn.mul_left C) l bound

end LinkAverages

#print axioms LinkAverages.strict_total
#print axioms LinkAverages.tail_bound
#print axioms LinkAverages.adverse_sum
