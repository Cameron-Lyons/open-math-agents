import BaseExample
import SquarefreeModularity
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! Checks on the precise meromorphic-order formulation of the number-field
rank bound. The central value of a meromorphic representative can be changed. -/
namespace NumberFieldChecks
open UpperHalfPlane CongruenceSubgroup MatrixGroups BSDTwistPointTrace

theorem squarefree_orders_nonnegative (q : ℕ) (hq : Squarefree q) {L : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation (curve (q:ℚ)) L) (z : ℂ) :
    0 ≤ meromorphicOrderAt L z := by
  obtain ⟨G,hG⟩ := CongruentDyadic.squarefree_continuation q hq
  rw [meromorphicOrderAt_congr (hL.unique hG.hasMeromorphicContinuation z)]
  exact (hG.1 z).meromorphicOrderAt_nonneg

private theorem same_curve : curve (1:ℚ) = CongruentOne.E := by
  ext <;> norm_num [curve,CongruentOne.E]

theorem base_rank : Module.finrank ℤ (WeierstrassCurve.Affine.Point (curve (1:ℚ))) = 0 := by
  rw [same_curve]
  apply Module.IsTorsion.finrank_eq_zero
  intro P
  refine ⟨⟨2,mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num)⟩,?_⟩
  change (2:ℤ) • P = 0
  simpa only [two_zsmul,two_nsmul] using CongruentOne.double_zero P

theorem base_order {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (curve (1:ℚ)) L) :
    meromorphicOrderAt L 1 = 0 := by
  obtain ⟨G,_,hG⟩ := BSDEtaLevel32.base_eta_level32
  have ha := BSDTwistContinuation.continuation_of_coefficients _ (strictWidthInfty_Gamma0 32) G hG
  rw [meromorphicOrderAt_congr (hL.unique ha.hasMeromorphicContinuation 1), (ha.1 1).meromorphicOrderAt_eq,
    (ha.1 1).analyticOrderAt_eq_zero.mpr (EtaCentral.all_matching_forms G (fun n _ => hG n))]
  rfl

theorem base_H2 {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (curve (1:ℚ)) L) :
    (Module.finrank ℤ (WeierstrassCurve.Affine.Point (curve (1:ℚ))) : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  rw [base_rank,base_order hL]; norm_num

/-- Every chosen central value occurs on the same order-zero meromorphic germ. -/
theorem prescribed_value (b : ℂ) :
    ∃ L, HasseWeil.HasMeromorphicContinuation (curve (1:ℚ)) L ∧ L 1 = b ∧ meromorphicOrderAt L 1=0 := by
  obtain ⟨G,hG⟩ := CongruentDyadic.squarefree_continuation 1 squarefree_one
  let L := Function.update G (1:ℂ) b
  have hL : HasseWeil.HasMeromorphicContinuation (curve (1:ℚ)) L := by
    constructor
    · intro z
      exact (MeromorphicAt.meromorphicAt_congr (Function.update_eventuallyEq_nhdsNE G 1 z b)).mpr (hG.1 z).meromorphicAt
    · intro z hz
      have hne : z≠1 := by rintro rfl; norm_num at hz
      simpa [L,Function.update_of_ne hne] using hG.2 z hz
  exact ⟨L,hL,Function.update_self _ _ _,base_order hL⟩

#print axioms squarefree_orders_nonnegative
#print axioms base_H2
#print axioms prescribed_value
end NumberFieldChecks
