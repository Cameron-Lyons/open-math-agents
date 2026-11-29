import Scaling
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Fintype.BigOperators

namespace BSDQuadratic

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- Finite field cancellation at every Gaussian-inert residue cardinality. -/
theorem inert_cubic_sum (n : k) (hq : Fintype.card k % 4 = 3) :
    ∑ x : k, quadraticChar k (x ^ 3 - n ^ 2 * x) = 0 := by
  have minus : quadraticChar k (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by simp [FiniteField.isSquare_neg_one_iff, hq])
  let u : k → ℤ := fun x ↦ quadraticChar k (x ^ 3 - n ^ 2 * x)
  have odd (x : k) : u (-x) = -u x := by
    dsimp [u]
    rw [show (-x) ^ 3 - n ^ 2 * (-x) = (-1) * (x ^ 3 - n ^ 2 * x) by ring,
      map_mul, minus, neg_one_mul]
  have changeIndex := Equiv.sum_comp (Equiv.neg k) u
  change ∑ x : k, u (-x) = ∑ x : k, u x at changeIndex
  simp_rw [odd, Finset.sum_neg_distrib] at changeIndex
  change ∑ x : k, u x = 0
  omega

/-- The smooth congruent-number model has exactly q+1 points including infinity. -/
theorem inert_card_points (n : k) [(congruentCurve n).IsElliptic]
    (hq : Fintype.card k % 4 = 3) (hc : ringChar k ≠ 2) :
    Nat.card (congruentCurve n).Point = Fintype.card k + 1 := by
  classical
  let W := congruentCurve n
  let f := fun x : k ↦ x ^ 3 - n ^ 2 * x
  have eqn (x y : k) : W.Equation x y ↔ y ^ 2 = f x := by
    simp [WeierstrassCurve.Affine.equation_iff, W, congruentCurve, f, sub_eq_add_neg]
  let e := (Equiv.subtypeEquivProp (p := fun xy : k × k ↦ W.Equation xy.1 xy.2)
    (q := fun xy ↦ xy.2 ^ 2 = f xy.1) (funext fun xy ↦ propext (eqn xy.1 xy.2))).trans
    (Equiv.subtypeProdEquivSigmaSubtype fun x y : k ↦ y ^ 2 = f x)
  have fiber (x : k) : (Fintype.card {y : k // y ^ 2 = f x} : ℤ) = quadraticChar k (f x) + 1 := by
    have count := quadraticChar_card_sqrts hc (f x)
    simp only [Set.toFinset_card, ← Nat.card_eq_fintype_card] at count ⊢
    exact count
  have sum : (∑ x : k, (Fintype.card {y : k // y ^ 2 = f x} : ℤ)) = Fintype.card k := by
    simp only [fiber, Finset.sum_add_distrib]
    rw [show ∑ x : k, quadraticChar k (f x) = 0 from inert_cubic_sum n hq, zero_add]
    simp
  have affine : Nat.card {xy : k × k // W.Equation xy.1 xy.2} = Fintype.card k := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact_mod_cast sum
  rw [Nat.card_congr W.pointEquiv]
  change Nat.card (Option {xy : k × k // W.Equation xy.1 xy.2}) = _
  rw [Finite.card_option, affine]

#print axioms inert_cubic_sum
#print axioms inert_card_points
end BSDQuadratic
