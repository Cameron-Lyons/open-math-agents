import CuspPresentation
import AffineResolution

/-! The parametrization by the smooth affine line resolves the cusp
Spec k[t²,t³] over every field, including in characteristics two and three. -/
namespace CuspModel
open Polynomial AlgebraicGeometry CategoryTheory
universe u
variable (k : Type u) [Field k]

theorem line_resolves_cusp :
    Scheme.HasResolution (Spec.map (CommRingCat.ofHom (algebraMap k (cusp k)))) := by
  apply ResolutionOpen.affine_resolution _ (inclusion k) _ _ (conductor k) _ (localized_bijective k)
  · change (algebraMap (cusp k) k[X]).Finite
    exact RingHom.finite_algebraMap.mpr (finite_model k)
  · rw [←Spec.map_comp]
    change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    change (algebraMap k k[X]).Smooth
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance,inferInstance⟩
  · exact pow_ne_zero 2 (X_ne_zero : (X:k[X]) ≠ 0)

theorem adjoin_cusp_resolved : Scheme.HasResolution (Spec.map (CommRingCat.ofHom
    (algebraMap k (Algebra.adjoin k ({X^2,X^3} : Set k[X]))))) := by
  rw [←cusp_eq_adjoin]
  exact line_resolves_cusp k

#print axioms line_resolves_cusp
#print axioms adjoin_cusp_resolved
end CuspModel
