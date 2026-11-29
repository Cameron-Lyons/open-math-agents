import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic

namespace GaussInversePhase
open Complex
open scoped ComplexConjugate

/-- Inverse pairing of weight-two additive twists forces every
character-weighted component to be purely imaginary on the critical line. -/
theorem re_weighted_eq_zero {A : Type*} [Fintype A] [CommGroup A]
    (w H : A → ℂ) (hw : ∀ a, conj (w a) = w a⁻¹)
    (hH : ∀ a, H a = -conj (H a⁻¹)) : (∑ a, w a * H a).re = 0 := by
  have hbar : conj (∑ a, w a * H a) = -(∑ a, w a * H a) := by
    calc
      _ = ∑ a, w a⁻¹ * (- H a⁻¹) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [map_mul,hw]
        have ha := hH a⁻¹
        rw [inv_inv] at ha
        rw [ha,neg_neg]
      _ = -(∑ a, w a * H a) := by
        simp only [mul_neg,Finset.sum_neg_distrib]
        exact congrArg Neg.neg (Equiv.sum_comp (Equiv.inv A) (fun a => w a * H a))
  have h := congrArg Complex.re hbar
  simp only [Complex.conj_re,Complex.neg_re] at h
  linarith

/-- Specialization to all Dirichlet characters at any positive modulus,
including characters induced from a smaller conductor. -/
theorem dirichlet_re_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (H : (ZMod q)ˣ → ℂ) (hH : ∀ a, H a = -conj (H a⁻¹)) :
    (∑ a : (ZMod q)ˣ, χ (a : ZMod q) * H a).re = 0 := by
  apply re_weighted_eq_zero (fun a : (ZMod q)ˣ => χ (a : ZMod q)) H _ hH
  intro a
  have hi : χ (a:ZMod q) * χ ((a⁻¹ : (ZMod q)ˣ):ZMod q) = 1 := by
    rw [← map_mul,Units.mul_inv,map_one]
  calc
    _ = χ⁻¹ (a:ZMod q) := MulChar.star_apply' χ (a:ZMod q)
    _ = _ := (MulChar.inv_apply_eq_inv' χ (a:ZMod q)).trans (inv_eq_of_mul_eq_one_right hi)

end GaussInversePhase
#print axioms GaussInversePhase.dirichlet_re_eq_zero
