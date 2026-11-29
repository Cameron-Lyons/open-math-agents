import BaseArithmetic
import EtaMellin

/-! The exact Taylor and cardinality conclusion of the rational weak-BSD H3
desk for the base congruent-number curve, at every level admitting a
coefficient-matching input form. -/

namespace CongruentOne
open UpperHalfPlane CongruenceSubgroup MatrixGroups

theorem matched_H3 (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (hf : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    let U := (nsmulAddMonoidHom (α:=E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α:=E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α:=E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α:=E.tateShafarevich) (2^n)).range
    ∃ a : ℕ, (∀ j<a, iteratedDeriv j (ModularForm.L (by decide : (0:ℤ)<2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (by decide : (0:ℤ)<2) f) 1 ≠ 0 ∧
      2^a = Nat.card (E.Point ⧸ U) * Nat.card V := by
  refine ⟨0,fun j hj => (Nat.not_lt_zero j hj).elim,?_,?_⟩
  · rw [iteratedDeriv_zero]
    apply EtaCentral.all_matching_forms f
    have e : BSDTwistPointTrace.curve (1:ℚ) = E := by
      ext <;> norm_num [BSDTwistPointTrace.curve,E]
    simpa only [e] using hf
  · rw [point_factor_one,sha_factor_one]
    decide

#print axioms matched_H3
end CongruentOne
