import research.KotzigRandomAbsorber

/-! # An explicit finite cyclic absorption estimate -/
namespace KotzigRandomAbsorberFinite
open Finset KotzigReservoir KotzigRandomSwitcher KotzigRandomAbsorber KotzigCoupling

/-- The palette budget and a single host-size gate suffice for the
exponential absorber failure bound, even with varying sampling rates. -/
theorem failure {n : ℕ} (hn : 0 < n) (η μ : ℝ)
    (η0 : 0 ≤ η) (μ0 : 0 ≤ μ) (η1 : η ≤ 1) (μ1 : μ ≤ 1) (Q : ℕ)
    (budget : 120000*(Q:ℝ) ≤ (min η μ)^3*n)
    (large : 24000 ≤ (min η μ)^3*n) :
    mass (rates η μ) (fun w => ¬Good (nd n hn) η Q w) ≤
      (2*(n:ℝ)+1)^2*Real.exp (1-(min η μ)^3*n/12)+2*Real.exp (-η*n/4) := by
  let p := min η μ
  have p0 : 0 ≤ p := le_min η0 μ0
  have p1 : p ≤ 1 := (min_le_left _ _).trans η1
  have pe : p^3 ≤ η :=
    (by simpa using (pow_le_pow_of_le_one p0 p1 (by decide : 1 ≤ 3)) : p^3 ≤ p).trans (min_le_left _ _)
  have room : 12*(Q:ℝ) ≤ η*n := by
    have h := mul_le_mul_of_nonneg_right pe (Nat.cast_nonneg (α:=ℝ) n)
    change 120000*(Q:ℝ) ≤ p^3*n at budget
    linarith only [budget,h,Nat.cast_nonneg (α:=ℝ) Q]
  have f := failure_estimate (nd n hn) (nd_symm hn) (nd_two hn) η μ η0 μ0 η1 μ1 Q
    (by simpa only [Fintype.card_fin] using room)
  have sw := failure_bound (nd n hn) (nd_symm hn) (nd_two hn) p0 p1 99 (1200*Q) (301*Q)
  have gate : ((301*Q+2*(1200*Q)+10*99+5:ℕ):ℝ) ≤ p^3*n/12 := by
    push_cast
    change 24000 ≤ p^3*n at large
    change 120000*(Q:ℝ) ≤ p^3*n at budget
    linarith only [large,budget,Nat.cast_nonneg (α:=ℝ) Q]
  have bound := exp_rate p0 p1 _ _ gate
  simp only [Fintype.card_fin] at f sw
  have sw' := sw.trans (mul_le_mul_of_nonneg_left bound (sq_nonneg ((2*n+1:ℕ):ℝ)))
  push_cast at sw'
  exact f.trans (by linarith only [sw'])

end KotzigRandomAbsorberFinite
