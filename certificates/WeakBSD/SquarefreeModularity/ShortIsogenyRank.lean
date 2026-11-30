import Rank34
import ShaShortPair
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! Rank invariance under the explicit rational two-isogeny
y²=x³+bx → y²=x³−4bx. The chord-law map and its additivity over the
base field come from ShaShortNative.lean. -/
namespace ShortIsogenyRank
open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord BSDIsogenyBaseChange

noncomputable def ratHom (b : ℚ) (hb : b≠0) : (C b).Point →+ (C (-4*b)).Point where
  toFun := forward b hb
  map_zero' := rfl
  map_add' := forward_add b hb

private theorem kernel_killed (b : ℚ) (hb : b≠0) (P : (C b).Point)
    (h : ratHom b hb P=0) : (2:ℕ) • P=0 := by
  cases P with
  | zero => exact nsmul_zero _
  | some x y hP =>
    change forward b hb (.some x y hP)=0 at h
    by_cases hx : x=0
    · subst x
      have hy : y=0 := by
        have eqn := (eqn b 0 y).mp hP.1
        simpa [sq_eq_zero_iff] using eqn
      subst y
      rw [two_nsmul]
      exact Point.add_self_of_Y_eq (by simp [negY])
    · simp [forward,hx] at h

private theorem rank_le (b : ℚ) (hb : b≠0) :
    Module.rank ℤ (C b).Point ≤ Module.rank ℤ (C (-4*b)).Point := by
  let f := (ratHom b hb).toIntLinearMap
  have tor : Module.IsTorsion ℤ (LinearMap.ker f) := by
    intro x
    refine ⟨⟨2,by norm_num⟩, Subtype.ext ?_⟩
    change (2:ℤ) • x.val = 0
    exact_mod_cast kernel_killed b hb x.val x.property
  have h := f.rank_range_add_rank_ker
  rw [tor.rank_eq_zero,add_zero] at h
  exact h ▸ (LinearMap.range f).rank_le

theorem rank_eq (b : ℚ) (hb : b≠0) :
    Module.rank ℤ (C b).Point = Module.rank ℤ (C (-4*b)).Point := by
  apply le_antisymm (rank_le b hb)
  have h := rank_le (-4*b) (mul_ne_zero (by norm_num) hb)
  let v : VariableChange ℚ := ⟨⟨1/2,2,by norm_num,by norm_num⟩,0,0,0⟩
  have e : v • C b = C (-4*(-4*b)) := by
    ext <;> simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,v,C]
    ring
  let : (C b).IsElliptic := by
    constructor
    simpa [C,Δ,b₂,b₄,b₆,b₈,isUnit_iff_ne_zero] using hb
  have equiv := (Point.equivVariableChange (C b) v).toIntLinearEquiv.rank_eq
  rw [e] at equiv
  exact h.trans_eq equiv

theorem finrank_eq (b : ℚ) (hb : b≠0) :
    Module.finrank ℤ (C b).Point = Module.finrank ℤ (C (-4*b)).Point :=
  congrArg Cardinal.toNat (rank_eq b hb)

theorem dual34_rank : Module.finrank ℤ (C (4624:ℚ)).Point=2 := by
  have e := finrank_eq (-1156) (by norm_num)
  rw [show (-4 * -1156 : ℚ)=4624 by norm_num] at e
  exact e.symm.trans Congruent34.rational_rank

#print axioms rank_eq
#print axioms finrank_eq
#print axioms dual34_rank
end ShortIsogenyRank
