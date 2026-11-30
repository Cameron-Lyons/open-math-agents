import research.KotzigExactParameters

/-! # Explicit rounding margins for exact finishing -/
namespace KotzigExactBudgetsFinite
open KotzigExactParameters

/-- The hierarchy continues to hold after integer rounding, simultaneously
for every observed middle/absorber palette size in the concentration window. -/
theorem budgets (n : ℕ) (hn : 0 < n) (a : Rates) (μ u ξ e : ℝ) (v : Valid a μ u ξ)
    (e1 : e ≤ 1)
    (gs : 1000 < (e/2-(a.surplus+2*(a.absorber+a.middle)))*n)
    (gr : 1000 < (ξ/3-(9600*a.middle+16*a.absorber))*n)
    (gx : 1000 < (a.remainder-(a.sample+a.error))*n)
    (gk : 1000 < (a.sample*ξ/6-a.error-8*a.surplus)*n) : ∀ A B D X : ℕ,
      a.middle*n/4 ≤ (B:ℝ) → (B:ℝ) ≤ 2*a.middle*n → (D:ℝ) ≤ 2*a.absorber*n →
      X = A+B+D → e*n/2 ≤ (X:ℝ) → (X:ℝ) ≤ e*n →
      let Q := ⌊2*a.middle*n⌋₊
      let l := ⌊a.remainder*n⌋₊
      let s := ⌈a.surplus*n⌉₊
      s ≤ A ∧ l ≤ B ∧ 0 < B ∧ B ≤ Q ∧ 120000*(Q:ℝ) ≤ (min a.absorber u)^3*n ∧
      (1200*(Q:ℝ)+2*(99+2*a.absorber*n))*4 < ξ*n/3 ∧
      4*((B:ℝ)+D) ≤ ξ*n/6 ∧ a.sample*X+a.error*n ≤ (l:ℝ)+s ∧
      8*(s:ℝ) < a.sample*(ξ*n/6)-a.error*n ∧ 3*(l:ℝ) ≤ a.middle*u*n := by
  intro A B D X blo bhi dhi total xlo xhi Q l s
  have nn := Nat.cast_nonneg (α:=ℝ) n
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have b0 := v.bpos
  have l0 := v.lpos
  have s0 := v.surplus0
  have qU : (Q:ℝ) ≤ 2*a.middle*n := Nat.floor_le (by positivity)
  have lU : (l:ℝ) ≤ a.remainder*n := Nat.floor_le (by positivity)
  have lL : a.remainder*n < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have sU : (s:ℝ) ≤ a.surplus*n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have tot : (X:ℝ) = A+B+D := by exact_mod_cast total
  refine ⟨?_,?_,?_,Nat.le_floor bhi,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (s:ℝ) ≤ A by linarith)
  · exact_mod_cast (show (l:ℝ) ≤ B by linarith [mul_le_mul_of_nonneg_right v.lsmall nn])
  · exact_mod_cast (show (0:ℝ) < B by linarith [mul_pos b0 np])
  · linarith [mul_le_mul_of_nonneg_right v.switches nn]
  · linarith
  · linarith [mul_le_mul_of_nonneg_right v.loss nn]
  · have xn : (X:ℝ) ≤ n := xhi.trans ((mul_le_mul_of_nonneg_right e1 nn).trans_eq (one_mul _))
    linarith [mul_le_mul_of_nonneg_left xn v.sample0.le,Nat.cast_nonneg (α:=ℝ) s]
  · linarith
  · linarith [mul_le_mul_of_nonneg_right v.degree nn]


end KotzigExactBudgetsFinite
