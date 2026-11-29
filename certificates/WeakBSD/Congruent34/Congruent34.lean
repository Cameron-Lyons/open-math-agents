import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic

namespace Congruent34
open WeierstrassCurve WeierstrassCurve.Affine
abbrev E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -1156, 0⟩

def squareTest : E.Point → Prop
  | .zero => True
  | .some x _ _ => IsSquare (x-34) ∧ IsSquare (x+34)

instance (P : E.Point) : Decidable (squareTest P) := by
  cases P <;> unfold squareTest <;> infer_instance

/-- Necessary rational square conditions for a point to be a double. -/
theorem double_passes (P : E.Point) : squareTest (2 • P) := by
  rw [two_nsmul]
  cases P with
  | zero => exact True.intro
  | some x y hp =>
    have eqn : y^2 = x^3 - 1156*x := by
      simpa [equation_iff, E, sub_eq_add_neg] using hp.1
    by_cases h : y = E.negY x y
    · rw [Point.add_self_of_Y_eq h]; trivial
    have hy : y ≠ 0 := by
      intro hz
      apply h
      simp [negY,hz]
    rw [Point.add_self_of_Y_ne h]
    change IsSquare (E.addX x x (E.slope x x y y) - 34) ∧
      IsSquare (E.addX x x (E.slope x x y y) + 34)
    rw [slope_of_Y_ne rfl h]
    simp only [addX, negY, zero_mul, add_zero, sub_zero, sub_neg_eq_add]
    rw [← two_mul y]
    constructor
    · use (x^2-68*x-1156)/(2*y)
      field_simp
      linear_combination -(8*x+136)*eqn
    · use (x^2+68*x-1156)/(2*y)
      field_simp
      linear_combination -(8*x-136)*eqn

private theorem ns {x y : ℚ} (h : y^2 = x^3 - 1156*x) : E.Nonsingular x y := by
  apply (E.equation_iff_nonsingular_of_Δ_ne_zero (by norm_num [E, Δ, b₂, b₄, b₆, b₈])).mp
  simpa [equation_iff, E, sub_eq_add_neg] using h

/-- Representatives obtained by adding subsets of (0,0), (34,0), (-16,120), and (-2,48). -/
def rep (i : Fin 16) : E.Point :=
  ![
    0,
    .some (0) (0) (ns (by norm_num)),
    .some (34) (0) (ns (by norm_num)),
    .some (-34) (0) (ns (by norm_num)),
    .some (-16) (120) (ns (by norm_num)),
    .some (289/4) (4335/8) (ns (by norm_num)),
    .some (-306/25) (-13872/125) (ns (by norm_num)),
    .some (850/9) (-23120/27) (ns (by norm_num)),
    .some (-2) (48) (ns (by norm_num)),
    .some (578) (13872) (ns (by norm_num)),
    .some (-272/9) (-2312/27) (ns (by norm_num)),
    .some (153/4) (-867/8) (ns (by norm_num)),
    .some (2178/49) (65472/343) (ns (by norm_num)),
    .some (-28322/1089) (4013632/35937) (ns (by norm_num)),
    .some (16337/64) (-2069529/512) (ns (by norm_num)),
    .some (-4352/961) (-2136288/29791) (ns (by norm_num))
  ] i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem distinguished : ∀ i j : Fin 16, i ≠ j → ¬ squareTest (rep i - rep j) := by
  decide +kernel

/-- Sixteen distinct cosets in the actual Mordell–Weil quotient. -/
def quotientEmbedding : Fin 16 ↪ E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range where
  toFun i := QuotientAddGroup.mk (rep i)
  inj' := by
    intro i j hij
    by_contra hn
    obtain ⟨P, hP⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hij
    exact distinguished i j hn (hP ▸ double_passes P)

#print axioms double_passes
#print axioms quotientEmbedding
end Congruent34
