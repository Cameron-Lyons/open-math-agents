import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Correcting side lengths and restricting the large labels

A is the fixed system of face closure equations, possibly augmented with
zeros on the shortest labels. P records the coordinates on the scales
to retain. Only the intermediate solution z must stay close to the input.
-/

namespace LinearScales

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

theorem lift (A : E →ₗ[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∃ t : E, A t = A x ∧ ‖t‖ ≤ C * ‖A x‖ := by
  obtain ⟨B,hB⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    A.range_rangeRestrict
  have h : Function.LeftInverse A.rangeRestrict B := LinearMap.congr_fun hB
  refine ⟨‖B.toContinuousLinearMap‖, B.toContinuousLinearMap.opNorm_nonneg, fun x => ?_⟩
  refine ⟨B (A.rangeRestrict x), ?_, B.toContinuousLinearMap.le_opNorm (A.rangeRestrict x)⟩
  exact congrArg Subtype.val (h (A.rangeRestrict x))

theorem correct (A : E →ₗ[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∃ z : E, A z = 0 ∧ ‖x - z‖ ≤ C * ‖A x‖ := by
  obtain ⟨C,hC,l⟩ := lift A
  refine ⟨C,hC,fun x => ?_⟩
  obtain ⟨t,ht,h⟩ := l x
  refine ⟨x-t, by rw [map_sub, ht, sub_self], ?_⟩
  simpa only [sub_sub_cancel] using h

omit [FiniteDimensional ℝ F] in
theorem retain (A : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : E, A z = 0 →
      ∃ Z : E, A Z = 0 ∧ P Z = P z ∧ ‖Z‖ ≤ K * ‖P z‖ := by
  obtain ⟨K,hK,l⟩ := lift (P.comp (LinearMap.ker A).subtype)
  refine ⟨K,hK,fun z hz => ?_⟩
  obtain ⟨Z,hZ,h⟩ := l ⟨z,LinearMap.mem_ker.mpr hz⟩
  exact ⟨Z.1,LinearMap.mem_ker.mp Z.2,hZ,h⟩

/-- Both constants are independent of the original length list. -/
theorem two_steps (A : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] G) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ x : E, ∃ z Z : E,
      A z = 0 ∧ ‖x-z‖ ≤ C * ‖A x‖ ∧
      A Z = 0 ∧ P Z = P z ∧ ‖Z‖ ≤ K * ‖P z‖ := by
  obtain ⟨C,hC,c⟩ := correct A
  obtain ⟨K,hK,r⟩ := retain A P
  refine ⟨C,K,hC,hK,fun x => ?_⟩
  obtain ⟨z,hz,e⟩ := c x
  obtain ⟨Z,hZ,p,q⟩ := r z hz
  exact ⟨z,Z,hz,e,hZ,p,q⟩

end LinearScales

#print axioms LinearScales.lift
#print axioms LinearScales.correct
#print axioms LinearScales.retain
#print axioms LinearScales.two_steps
