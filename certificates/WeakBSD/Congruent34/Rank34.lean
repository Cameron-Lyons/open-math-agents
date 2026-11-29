import JoinedMW
import RankCardinality
import FormalConjectures.Wikipedia.HasseWeil
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order

/-! Rational 2-torsion and the rank of the congruent-number curve of area 34. -/
namespace Congruent34
open WeierstrassCurve WeierstrassCurve.Affine

private instance : E.IsElliptic := by
  constructor
  norm_num [isUnit_iff_ne_zero,E,Δ,b₂,b₄,b₆,b₈]

private def ratPoint (x y : ℚ) (he : y^2=x^3-1156*x) : E.Point :=
  .some x y (Affine.equation_iff_nonsingular.mp ((Affine.equation_iff _ _).mpr
      (by simpa [E,sub_eq_add_neg] using he)))

private def four : Fin 4 → E.Point :=
  ![0,ratPoint 0 0 (by norm_num),ratPoint 34 0 (by norm_num),ratPoint (-34) 0 (by norm_num)]

private theorem four_killed : ∀ i : Fin 4, (2:ℕ) • four i = 0 := by decide +kernel
private theorem four_injective : Function.Injective four := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem in_four {P : E.Point} (hp : (2:ℕ) • P=0) : ∃ i : Fin 4, four i=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    have hy : y=0 := by
      by_contra hn
      have hneg : y ≠ E.negY x y := by
        simp only [negY,zero_mul,sub_zero]
        exact fun he => hn (by linarith)
      rw [two_nsmul,Point.add_self_of_Y_ne hneg] at hp
      exact Point.some_ne_zero _ hp
    subst y
    have eqn : (0:ℚ)^2=x^3-1156*x := by simpa [equation_iff,E,sub_eq_add_neg] using h.1
    have prod : x*(x-34)*(x+34)=0 := by linear_combination -eqn
    rcases mul_eq_zero.mp prod with h0|h0
    · rcases mul_eq_zero.mp h0 with hx|hx
      · subst x; exact ⟨1,rfl⟩
      · have hx' : x=34 := by linarith
        subst x; exact ⟨2,rfl⟩
    · have hx' : x= -34 := by linarith
      subst x; exact ⟨3,rfl⟩

theorem rational_two_torsion_card :
    Nat.card (nsmulAddMonoidHom (α:=E.Point) 2).ker=4 := by
  let f (i:Fin 4) : (nsmulAddMonoidHom (α:=E.Point) 2).ker := ⟨four i,four_killed i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h; exact four_injective (congrArg Subtype.val h)
    · intro P; obtain ⟨i,hi⟩ := in_four P.property
      exact ⟨i,Subtype.ext hi⟩
  simpa using (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- A doubled rational point of order dividing two is the identity. -/
private theorem double_has_no_two {P : E.Point} (h : (2:ℕ) • (2 • P)=0) :
    (2:ℕ) • P=0 := by
  obtain ⟨i,hi⟩ := in_four h
  have passing := double_passes P
  rw [← hi] at passing ⊢
  have onlyZero : ∀ j : Fin 4, squareTest (four j) → four j=0 := by decide +kernel
  exact onlyZero i passing

theorem dyadic_points_exponent (n : ℕ) (P : E.Point) (h : (2^n:ℕ) • P=0) : (2:ℕ) • P=0 := by
  induction n generalizing P with
  | zero => have hP : P=0 := by simpa using h
            simp [hP]
  | succ n ih =>
    rw [pow_succ',mul_nsmul] at h
    exact double_has_no_two (ih (2 • P) h)

private theorem dyadic_kernel (n : ℕ) :
    (nsmulAddMonoidHom (α:=E.Point) (2^(n+1))).ker=(nsmulAddMonoidHom (α:=E.Point) 2).ker := by
  ext P
  change (2^(n+1):ℕ) • P=0 ↔ (2:ℕ) • P=0
  exact ⟨dyadic_points_exponent _ _,fun h => by rw [pow_succ',mul_nsmul,h,nsmul_zero]⟩

theorem rank_of_card (h : Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range)=16) :
    Module.finrank ℤ E.Point=2 := by
  let : IsAddFG E.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  have eq := AddSubgroup.index_range_nsmul_of_fg E.Point (n:=2) (by decide)
  change Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range)=_ at eq
  rw [h,rational_two_torsion_card] at eq
  have hp : 2 ^ Module.finrank ℤ E.Point = (2:ℕ)^2 := by omega
  exact (Nat.pow_right_injective (by decide : 2≤2)) hp

/-- The Mordell–Weil rank in the desk statement, over the integers. -/
theorem rational_rank : Module.finrank ℤ E.Point=2 := rank_of_card rational_quotient_card

/-- Exact quotient size at each positive dyadic level. -/
theorem dyadic_quotient_card (n : ℕ) :
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) (2^(n+1))).range) = 4^(n+2) := by
  let : IsAddFG E.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  have eq := AddSubgroup.index_range_nsmul_of_fg E.Point (n:=2^(n+1)) (by positivity)
  change Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) (2^(n+1))).range)=_ at eq
  rw [rational_rank,dyadic_kernel,rational_two_torsion_card,pow_right_comm] at eq
  exact eq

private theorem height_card : Nat.card {x : E.tateShafarevich // (2:ℕ) • x=0 ∧
    ∀ j:ℕ, ∃ y:E.tateShafarevich, (2^j:ℕ) • y=x} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨0,by simp,fun _ => ⟨0,by simp⟩⟩,fun x => Subtype.ext ?_⟩
  exact dyadic_zero 1 x.val (by simpa using x.property.1)

/-- The full arithmetic right side of weakBSD.R1.H3.R2.H3 is 2 for E_34. -/
theorem rank_plus_height : Module.finrank ℤ E.Point + Nat.log 2 (Nat.card
    {x : E.tateShafarevich // (2:ℕ) • x=0 ∧ ∀ j:ℕ, ∃ y:E.tateShafarevich, (2^j:ℕ) • y=x}) = 2 := by
  rw [height_card,rational_rank]
  decide

/-- Transfer a central second-order zero of a completed analytic germ to the
exact arithmetic expression of the desk assignment. -/
theorem equality_of_completed_order_two {F A : ℂ → ℂ}
    (hF : HasseWeil.HasMeromorphicContinuation E F)
    (hA : AnalyticAt ℂ A 1) (ha : A 1 ≠ 0) (hAF : AnalyticAt ℂ (A*F) 1)
    (lower : ∀ k < 2, iteratedDeriv k (A*F) 1 = 0)
    (leading : iteratedDeriv 2 (A*F) 1 ≠ 0) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 =
      ((Module.finrank ℤ E.Point + Nat.log 2 (Nat.card {x : E.tateShafarevich //
        (2:ℕ) • x=0 ∧ ∀ j:ℕ, ∃ y:E.tateShafarevich, (2^j:ℕ) • y=x}) : ℕ) : WithTop ℤ) := by
  refine ⟨F,hF,?_⟩
  rw [rank_plus_height,← meromorphicOrderAt_mul_of_ne_zero (f:=F) hA ha,
    hAF.meromorphicOrderAt_eq,(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAF).2 ⟨lower,leading⟩]
  rfl

#print axioms rational_two_torsion_card
#print axioms rational_rank
#print axioms dyadic_quotient_card
#print axioms rank_plus_height
#print axioms equality_of_completed_order_two
end Congruent34
