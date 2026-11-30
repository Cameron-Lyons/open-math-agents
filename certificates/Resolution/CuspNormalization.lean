import CuspAlgebra

/-! The cusp and its polynomial parametrization have the same fraction field.
The latter is exactly the integral closure in this common field. -/
namespace CuspModel
open Polynomial
variable (k : Type*) [Field k] (K : Type*) [Field K]
  [Algebra k[X] K] [frac : IsFractionRing k[X] K]
include frac

theorem cusp_fraction_field : IsFractionRing (cusp k) K := by
  have inj := IsFractionRing.injective k[X] K
  let : FaithfulSMul (cusp k) K := (faithfulSMul_iff_algebraMap_injective (cusp k) K).mpr (by
    rw [IsScalarTower.algebraMap_eq (cusp k) k[X] K]
    exact inj.comp Subtype.val_injective)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective k[X] z
  let a : cusp k := ⟨X^2*p,conductor_multiple k p⟩
  let b : cusp k := ⟨X^2*q,conductor_multiple k q⟩
  refine ⟨a,b,?_⟩
  rw [IsScalarTower.algebraMap_apply (cusp k) k[X] K a,
    IsScalarTower.algebraMap_apply (cusp k) k[X] K b]
  change _ = algebraMap k[X] K (X^2*p) / algebraMap k[X] K (X^2*q)
  rw [map_mul,map_mul]
  have nz : algebraMap k[X] K (X^2) ≠ 0 := fun h =>
    pow_ne_zero 2 (X_ne_zero : (X:k[X]) ≠ 0) (inj (h.trans (map_zero _).symm))
  exact (mul_div_mul_left _ _ nz).symm

theorem cusp_integral_closure : IsIntegralClosure k[X] (cusp k) K where
  algebraMap_injective := IsFractionRing.injective k[X] K
  isIntegral_iff := by
    let : Module.Finite (cusp k) k[X] := finite_model k
    intro x
    constructor
    · intro h
      exact IsIntegrallyClosed.isIntegral_iff.mp (h.tower_top (A := k[X]))
    · rintro ⟨p,rfl⟩
      have hp : IsIntegral (cusp k) p := Algebra.IsIntegral.isIntegral p
      exact hp.map (IsScalarTower.toAlgHom (cusp k) k[X] K)

#print axioms cusp_fraction_field
#print axioms cusp_integral_closure
end CuspModel
