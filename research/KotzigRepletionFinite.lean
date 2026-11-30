import research.KotzigConditionalRepletion

/-! # A quantitative repletion estimate for one fresh mask -/
namespace KotzigRepletionFinite
open Finset KotzigReservoir KotzigCyclicPrescribed KotzigFinishingLaw KotzigConditionalRepletion

theorem fraction (p ξ : ℝ) (p0 : 0 < p) (p1 : p ≤ 1) (ξ0 : 0 < ξ) (ξ1 : ξ ≤ 1)
    {n : ℕ} (hn : 0 < n) (X Z : Finset (Host n)) (rich : Replete hn X Z (ξ*n)) :
    prob (bitMass p) (fun w => ¬Replete hn X (Z ∩ bitSet w) ((p*ξ/2)*n)) ≤
      2*n*Real.exp (-(p*ξ)^2*n/768) := by
  let t := p*ξ/192
  have t0 : 0 ≤ t := by dsimp [t]; positivity
  have product : p*ξ ≤ 1 := (mul_le_mul p1 ξ1 ξ0.le (by norm_num)).trans (by norm_num)
  have t4 : t*4 ≤ 1 := by dsimp [t]; linarith
  have h := loss hn X Z (ξ*n) p t ((p*ξ)*n/2) p0.le p1 t0 t4 rich
  rw [show p*(ξ*n)-(p*ξ)*n/2 = (p*ξ/2)*n by ring] at h
  apply h.trans
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have bound : Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*((p*ξ)*n/2)) ≤
      Real.exp (-(p*ξ)^2*n/768) := by
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (sq_nonneg (p*ξ))
    dsimp [t]
    nlinarith only [h]
  nlinarith only [mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ 2*n by positivity)]

end KotzigRepletionFinite
