import Mathlib.Data.Int.Interval
import Mathlib.Tactic

namespace Tunnell34
open Finset

noncomputable def solutions (b : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  ((Icc (-2) 2) ×ˢ ((Icc (-4) 4) ×ˢ (Icc (-1) 1))).filter
    (fun p => 4*p.1^2 + p.2.1^2 + b*p.2.2^2 = 17)

/-- The finite box contains every integral representation at both coefficients. -/
theorem exact_membership (b x y z : ℤ) (hb : b=8 ∨ b=32) :
    (x,y,z) ∈ solutions b ↔ 4*x^2 + y^2 + b*z^2=17 := by
  simp only [solutions,mem_filter,mem_product,mem_Icc]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hb' : 8 ≤ b := by omega
  have hz' := mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg z)
  have hx : 4*x^2 ≤ 17 := by nlinarith [sq_nonneg y,sq_nonneg z]
  have hy : y^2 ≤ 17 := by nlinarith [sq_nonneg x,sq_nonneg z]
  have hz : 8*z^2 ≤ 17 := by nlinarith [sq_nonneg x,sq_nonneg y]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals by_contra! he
  all_goals nlinarith [sq_nonneg (x+3),sq_nonneg (x-3)]

theorem counts : (solutions 8).card=8 ∧ (solutions 32).card=4 := by decide +kernel

theorem tunnell_coefficient : 2*(solutions 32).card=(solutions 8).card := by
  rw [counts.1,counts.2]

#print axioms exact_membership
#print axioms counts
#print axioms tunnell_coefficient
end Tunnell34
