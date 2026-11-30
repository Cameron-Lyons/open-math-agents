import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-! Quadratic twists and good local factors for short models in odd residue
characteristic. See Andrew Sutherland, 18.783, Lecture 7 (2021), section 7.6.
https://math.mit.edu/classes/18.783/2021/LectureNotes7.pdf -/
namespace FiniteTwist
open WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def short (A B : F) : WeierstrassCurve.Affine F := ⟨0,0,0,A,B⟩
def rhs (A B x : F) := x^3 + A*x + B

omit [Fintype F] [DecidableEq F] in
private theorem equation (A B x y : F) :
    (short A B).Equation x y ↔ y^2 = rhs A B x := by
  simp [WeierstrassCurve.Affine.equation_iff, short, rhs]

noncomputable def fibers (A B : F) [(short A B).IsElliptic] :
    (short A B).Point ≃ Option (Σ x : F, {y : F // y^2 = rhs A B x}) :=
  (short A B).pointEquiv.trans <| Equiv.optionCongr <|
    (Equiv.subtypeProdEquivSigmaSubtype _).trans
      (Equiv.sigmaCongrRight fun x => Equiv.subtypeEquivRight fun y => equation A B x y)

theorem points (A B : F) [(short A B).IsElliptic] (odd : ringChar F ≠ 2) :
    (Nat.card (short A B).Point : ℤ) =
      1 + ∑ x : F, (quadraticChar F (rhs A B x) + 1) := by
  classical
  rw [Nat.card_congr (fibers A B), Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  push_cast
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have h := quadraticChar_card_sqrts odd (rhs A B x)
  rw [Set.toFinset_card] at h
  exact h

theorem twist_character_sum (A B : F) (d : Fˣ) :
    (∑ x : F, quadraticChar F (rhs ((d:F)^2*A) ((d:F)^3*B) x)) =
    quadraticChar F (d:F)^3 * ∑ x : F, quadraticChar F (rhs A B x) := by
  classical
  let e : F ≃ F := Equiv.mulLeft₀ (d:F) d.ne_zero
  rw [← Equiv.sum_comp e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change quadraticChar F (rhs ((d:F)^2*A) ((d:F)^3*B) (d*x)) = _
  rw [show rhs ((d:F)^2*A) ((d:F)^3*B) (d*x) = (d:F)^3 * rhs A B x by unfold rhs; ring, map_mul, map_pow]

theorem twist_points (A B : F) (d : Fˣ)
    [(short A B).IsElliptic] [(short ((d:F)^2*A) ((d:F)^3*B)).IsElliptic]
    (odd : ringChar F ≠ 2) (hd : quadraticChar F (d:F) = -1) :
    Nat.card (short A B).Point + Nat.card (short ((d:F)^2*A) ((d:F)^3*B)).Point =
      2*(Fintype.card F+1) := by
  zify
  rw [points _ _ odd, points _ _ odd, Finset.sum_add_distrib, Finset.sum_add_distrib,
    twist_character_sum, hd]
  simp
  ring

noncomputable def trace (A B : F) : ℤ := Fintype.card F + 1 - (Nat.card (short A B).Point : ℤ)

theorem twist_trace (A B : F) (d : Fˣ)
    [(short A B).IsElliptic] [(short ((d:F)^2*A) ((d:F)^3*B)).IsElliptic]
    (odd : ringChar F ≠ 2) :
    trace ((d:F)^2*A) ((d:F)^3*B) = quadraticChar F (d:F)^3 * trace A B := by
  unfold trace
  rw [points _ _ odd, points _ _ odd, Finset.sum_add_distrib, Finset.sum_add_distrib,
    twist_character_sum]
  simp
  ring

def good {R : Type*} [CommRing R] (q a t : R) : R := 1-a*t+q*t^2

theorem inert {R : Type*} [CommRing R] (q a t : R) :
    good q a t * good q (-a) t = good (q^2) (a^2-2*q) (t^2) := by unfold good; ring

theorem local_product (A B : F) (d : Fˣ)
    [(short A B).IsElliptic] [(short ((d:F)^2*A) ((d:F)^3*B)).IsElliptic]
    (odd : ringChar F ≠ 2) (t : ℤ) :
    let q : ℤ := Fintype.card F
    let a := trace A B
    let prod := good q a t * good q (trace ((d:F)^2*A) ((d:F)^3*B)) t
    (quadraticChar F (d:F) = 1 → prod = (good q a t)^2) ∧
    (quadraticChar F (d:F) = -1 → prod = good (q^2) (a^2-2*q) (t^2)) := by
  dsimp only
  rw [twist_trace A B d odd]
  constructor
  · intro h; simp [h, pow_two]
  · intro h; simpa [h] using inert (Fintype.card F : ℤ) (trace A B) t

#print axioms local_product
#print axioms points
#print axioms twist_points
#print axioms inert
end FiniteTwist
