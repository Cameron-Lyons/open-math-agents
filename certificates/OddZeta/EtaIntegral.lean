import CubeMoments
import RawTail

/-! Integrating the alternating geometric series on the cube gives the
alternating Dirichlet series at every integer exponent greater than one. -/
namespace OddZetaEuler
open MeasureTheory Filter Finset Set
open scoped Topology

noncomputable def term (s j : ℕ) : ℝ := 1/(j+1:ℝ)^s
noncomputable def eta (s : ℕ) : ℝ := ∑' j : ℕ, (-1:ℝ)^j * term s j
noncomputable def targetIntegral (s : ℕ) : ℝ := ∫ x, 1/(1+coordinateProduct s x) ∂cube s

theorem term_summable {s : ℕ} (hs : 1 < s) : Summable (term s) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hs)
  exact h.congr (fun j => by simp [term])

theorem measurable_product (s : ℕ) : Measurable (coordinateProduct s) := by
  unfold coordinateProduct
  fun_prop

theorem moment_integrable (s j : ℕ) : Integrable (fun x => (coordinateProduct s x)^j) (cube s) := by
  apply Integrable.of_bound ((measurable_product s).pow_const j).aestronglyMeasurable 1
  filter_upwards [cube_bounds s] with x h
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h.1.le _)]
  exact pow_le_one₀ h.1.le h.2

theorem product_lt_one {s : ℕ} (hs : 0 < s) :
    ∀ᵐ x ∂cube s, coordinateProduct s x < 1 := by
  let i : Fin s := ⟨0,hs⟩
  have h (k : Fin s) : ∀ᵐ x ∂cube s, x k ∈ Ioc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin s => side) k).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ae_all_iff.mpr h,Measure.ae_eval_ne (fun _ : Fin s => side) i 1] with x hx hne
  have lt := Finset.prod_lt_prod (s := (univ : Finset (Fin s))) (g := fun _ => (1:ℝ))
    (fun k _ => (hx k).1) (fun k _ => (hx k).2) ⟨i,mem_univ _,lt_of_le_of_ne (hx i).2 hne⟩
  simpa [coordinateProduct] using lt

theorem integral_eq_eta {s : ℕ} (hs : 1 < s) : targetIntegral s = eta s := by
  let F (j : ℕ) (x : Fin s → ℝ) := (-1:ℝ)^j * (coordinateProduct s x)^j
  have hnorm (j : ℕ) : (∫ x, ‖F j x‖ ∂cube s) = term s j := by
    rw [term,←reciprocal_moment]
    apply integral_congr_ae
    filter_upwards [cube_bounds s] with x h
    simp [F,norm_mul,Real.norm_eq_abs,abs_pow,abs_of_pos h.1]
  have hsum : Summable (fun j => ∫ x, ‖F j x‖ ∂cube s) := by
    simpa only [hnorm] using term_summable hs
  calc
    targetIntegral s = ∫ x, ∑' j, F j x ∂cube s := by
      apply integral_congr_ae
      filter_upwards [cube_bounds s, product_lt_one (by omega : 0<s)] with x h hlt
      have norm : ‖-(coordinateProduct s x)‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos h.1] using hlt
      simp only [F,←mul_pow,neg_one_mul,tsum_geometric_of_norm_lt_one norm,sub_neg_eq_add,one_div]
    _ = ∑' j, ∫ x, F j x ∂cube s :=
      (integral_tsum_of_summable_integral_norm (fun j => (moment_integrable s j).const_mul _) hsum).symm
    _ = eta s := by simp only [F,eta,integral_const_mul,reciprocal_moment,term]

#print axioms product_lt_one
#print axioms integral_eq_eta
end OddZetaEuler
