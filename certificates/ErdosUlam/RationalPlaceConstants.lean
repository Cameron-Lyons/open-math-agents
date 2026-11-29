import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-! Constants of function fields with a rational place.
For a normal domain R in its fraction field K, every constant algebraic
over k specializes through R to its residue field. In particular one
k-rational place suffices to prove that k is the full constant field of K.
This applies to the rational-point local rings of a smooth hyperelliptic
curve, independently of any computation of the genus. -/

namespace RationalPlaceConstants

variable {k R K : Type*} [Field k] [CommRing R] [Field K]
  [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
  [IsFractionRing R K] [IsIntegrallyClosed R]

/-- Every algebraic constant has a representative in the normal model. -/
noncomputable def liftConstants : algebraicClosure k K →ₐ[k] R := by
  let f := IsScalarTower.toAlgHom k R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  have h : (algebraicClosure k K).toSubalgebra ≤ f.range := by
    intro x hx
    have hi : IsIntegral k x := (mem_algebraicClosure_iff').mp hx
    exact IsIntegrallyClosed.isIntegral_iff.mp hi.tower_top
  exact (AlgEquiv.ofInjective f hf).symm.toAlgHom.comp (Subalgebra.inclusion h)

/-- The degree of the algebraic constants divides the degree of any residue
field that receives a k-specialization of R. -/
theorem constant_degree_dvd {L : Type*} [Field L] [Algebra k L] (ev : R →ₐ[k] L) :
    Module.finrank k (algebraicClosure k K) ∣ Module.finrank k L := by
  let f := ev.comp (liftConstants (k := k) (R := R) (K := K))
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k (algebraicClosure k K) L := IsScalarTower.of_algebraMap_eq'
    f.comp_algebraMap.symm
  exact Module.finrank_dvd_finrank_right k (algebraicClosure k K) L

/-- One k-rational place implies that k is algebraically closed in K. -/
theorem full_constants (ev : R →ₐ[k] k) : algebraicClosure k K = ⊥ := by
  let f := ev.comp (liftConstants (k := k) (R := R) (K := K))
  apply bot_unique
  intro x hx
  let a : algebraicClosure k K := ⟨x,hx⟩
  refine IntermediateField.mem_bot.mpr ⟨f a, ?_⟩
  have h : algebraMap k (algebraicClosure k K) (f a) = a := f.injective (by simp)
  exact congrArg Subtype.val h

/-- Formulated with the precise hypotheses used by the Erdős–Ulam
principal-parts reduction, including an unbundled residue field isomorphism. -/
theorem full_constants_of_rational_valuation {F : Type*} [Field F] [Algebra ℚ F]
    (v : ValuationSubring F) (hQ : ∀ q : ℚ, algebraMap ℚ F q ∈ v)
    (hr : Nonempty (IsLocalRing.ResidueField v ≃+* ℚ)) :
    algebraicClosure ℚ F = ⊥ := by
  let := ((algebraMap ℚ F).codRestrict v.toSubring hQ).toAlgebra
  have : IsScalarTower ℚ v F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegrallyClosed v := by
    have hv : v.valuation.Integers v :=
      ⟨Subtype.coe_injective, v.valuation_le_one,
        fun {x} hx => ⟨⟨x, v.mem_of_valuation_le_one x hx⟩, rfl⟩⟩
    exact hv.isIntegrallyClosed
  obtain ⟨e⟩ := hr
  exact full_constants ((e.toRingHom.comp (IsLocalRing.residue v)).toRatAlgHom)

/-- Finiteness for fields with full constants suffices for the precise set
of rational places in the reduction. If the set is nonempty, any member
supplies the needed constant-field hypothesis. -/
theorem finite_places_of_full_constants_case {F : Type*} [Field F] [Algebra ℚ F]
    (h : algebraicClosure ℚ F = ⊥ →
      {v : ValuationSubring F | v ≠ ⊤ ∧ (∀ q : ℚ, algebraMap ℚ F q ∈ v) ∧
        Nonempty (IsLocalRing.ResidueField v ≃+* ℚ)}.Finite) :
    {v : ValuationSubring F | v ≠ ⊤ ∧ (∀ q : ℚ, algebraMap ℚ F q ∈ v) ∧
        Nonempty (IsLocalRing.ResidueField v ≃+* ℚ)}.Finite := by
  by_contra hinf
  obtain ⟨v, _, hv, he⟩ := Set.Infinite.nonempty hinf
  exact hinf (h (full_constants_of_rational_valuation v hv he))

end RationalPlaceConstants
#print axioms RationalPlaceConstants.full_constants_of_rational_valuation
#print axioms RationalPlaceConstants.finite_places_of_full_constants_case
#print axioms RationalPlaceConstants.constant_degree_dvd
#print axioms RationalPlaceConstants.full_constants
