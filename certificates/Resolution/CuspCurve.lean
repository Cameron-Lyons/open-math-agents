import CuspResolution
import CuspDimension

/-! Simultaneous verification of the geometric hypotheses and conclusion of
resolution of singularities for this one-dimensional nonnormal example. -/
namespace CuspModel
open Polynomial AlgebraicGeometry CategoryTheory
universe u
variable (k : Type u) [Field k]

theorem cusp_finite_type : Algebra.FiniteType k (cusp k) := by
  rw [cusp_eq_adjoin]
  exact Algebra.FiniteType.adjoin_of_finite (by simp)

theorem dimensional_cusp_resolution :
    let X := Spec (.of (cusp k))
    let s := Spec.map (CommRingCat.ofHom (algebraMap k (cusp k)))
    IsIntegral X ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧ IsSeparated s ∧
      topologicalKrullDim X = 1 ∧ Scheme.HasResolution s := by
  dsimp only
  refine ⟨inferInstance,?_,inferInstance,inferInstance,?_,line_resolves_cusp k⟩
  · apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr (cusp_finite_type k)
  · change topologicalKrullDim (PrimeSpectrum (cusp k)) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,cusp_dimension]

#print axioms dimensional_cusp_resolution
end CuspModel
