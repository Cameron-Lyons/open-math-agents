import EulerRows
import EtaZeta

/-! Explicit rational Euler approximants, including the limiting constant. -/
namespace OddZetaEuler
open Finset MeasureTheory Filter
open scoped Topology

theorem row_integrable (s r : ℕ) :
    Integrable (fun x => ((1-coordinateProduct s x)/2)^r / 2) (cube s) := by
  simp_rw [row_polynomial]
  exact integrable_finsetSum _ fun j _ => (moment_integrable s j).const_mul _

theorem integral_row (s r : ℕ) : (∫ x, ((1-coordinateProduct s x)/2)^r / 2 ∂cube s) =
    ((∑ j ∈ range (r+1), entry s r j : ℚ) : ℝ) := by
  simp_rw [row_polynomial]
  rw [integral_finsetSum _ (fun j _ => (moment_integrable s j).const_mul _)]
  push_cast
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul,reciprocal_moment]
  simp [entry,div_eq_mul_inv]

theorem integral_approx (s n : ℕ) :
    (∫ x, approx n (coordinateProduct s x) ∂cube s) = (eulerQ s n : ℝ) := by
  unfold approx eulerQ
  rw [integral_finsetSum _ (fun r _ => row_integrable s r)]
  simp only [integral_row,Rat.cast_sum]

theorem target_integrable (s : ℕ) :
    Integrable (fun x => 1/(1+coordinateProduct s x)) (cube s) := by
  apply Integrable.of_bound ((measurable_const.div (measurable_const.add (measurable_product s))).aestronglyMeasurable) 1
  filter_upwards [cube_bounds s] with x h
  change ‖1/(1+coordinateProduct s x)‖ ≤ (1:ℝ)
  have pos : 0<1+coordinateProduct s x := by linarith [h.1]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ pos]
  linarith [h.1]

theorem rational_scaled_error {s : ℕ} (hs : 1<s) :
    Tendsto (fun n : ℕ => 2^n * ((1-2/(2:ℝ)^s) * OddZetaTail.series s - (eulerQ s n : ℝ))) atTop (𝓝 0) := by
  have eq (n : ℕ) : (∫ x, 2^n * (1/(1+coordinateProduct s x) - approx n (coordinateProduct s x)) ∂cube s) =
      2^n * ((1-2/(2:ℝ)^s)*OddZetaTail.series s - (eulerQ s n : ℝ)) := by
    have hint : Integrable (fun x => approx n (coordinateProduct s x)) (cube s) :=
      integrable_finsetSum (range n) (fun r _ => row_integrable s r)
    rw [integral_const_mul,integral_sub (target_integrable s) hint]
    rw [←targetIntegral,integral_eq_eta hs,eta_eq_zeta_factor hs,integral_approx]
  simpa only [eq] using cube_euler_error s

#print axioms integral_approx
#print axioms rational_scaled_error
end OddZetaEuler
