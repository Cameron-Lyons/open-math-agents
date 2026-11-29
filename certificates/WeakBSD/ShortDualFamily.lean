import ShaShortPair
import BSDCongruentPrimeFamily

/-! For the congruent prime family of desk note #506804, the full dyadic
subgroup of the two-isogenous curve has exponent dividing two.

The imported modules are pinned to the checked sources:
* ShaShortPair and ShaShortNative: Cameron-Lyons/open-math-agents commit
  53284450a8f6f4e4add1ca0dc8999cd1b3dddd15, certificates/WeakBSD/.
* BSDCongruentPrimeFamily: kaleidoKurt/open-math-agents commit
  de0b83ccad5f2ae223ac490cd12dbac091baa84c, support/.
-/
namespace BSDShortDualFamily
open WeierstrassCurve BSDIsogenyChord ShaCoefficientMap BSDShortDescent

theorem dual_dyadic_exponent (q : ℕ) (hq : q.Prime) (h8 : q%8=3)
    (n : ℕ) (c : (C (4*(q:ℚ)^2)).tateShafarevich) (hc : (2^n : ℕ) • c = 0) :
    (2:ℕ) • c = 0 := by
  let b : ℚ := -(q:ℚ)^2
  have hqQ : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hb : b ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hqQ)
  have he : -4*b=4*(q:ℚ)^2 := by dsimp [b]; ring
  have h := dual_primary_killed_by_two b hb (BSDQuarticFamily.congruentCurve_sha_dyadic_vanish q hq h8)
  rw [he] at h
  exact h n c hc

theorem dual_no_tower (q : ℕ) (hq : q.Prime) (h8 : q%8=3) :
    ¬∃ x : ℕ → (C (4*(q:ℚ)^2)).tateShafarevich,
      x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n+1)=x n := by
  rintro ⟨x,hn,h0,hs⟩
  have h4 : (2^2 : ℕ) • x 1=0 := by
    calc
      (2^2 : ℕ) • x 1 = (2:ℕ) • ((2:ℕ) • x 1) := mul_smul (2:ℕ) 2 (x 1)
      _ = (2:ℕ) • x 0 := congrArg (fun a => (2:ℕ) • a) (hs 0)
      _ = 0 := h0
  exact hn ((hs 0).symm.trans (dual_dyadic_exponent q hq h8 2 (x 1) h4))
end BSDShortDualFamily
#print axioms BSDShortDualFamily.dual_dyadic_exponent
#print axioms BSDShortDualFamily.dual_no_tower
