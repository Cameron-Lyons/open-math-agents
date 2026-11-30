import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A necessary support size for a large symmetric-group character value

Apply the finite theorem with q the modulus of a character value. The
dimension bound q ≤ d_n and the maximal-degree estimate of Aggarwal and
Elboim (arXiv:2605.25995) supply its upper-envelope hypothesis for every
constant below their limiting coefficient, for all sufficiently large n.
The conclusion concerns the number of moved letters.
-/
namespace CharacterSupport
open Equiv Real

theorem factorial_bound {n : ℕ} (g : Perm (Fin n)) :
    Nat.factorial n ≤ Nat.card (Subgroup.centralizer {g}) * n ^ g.support.card := by
  classical
  have hd : Nat.factorial (n-g.support.card) ∣ Nat.card (Subgroup.centralizer {g}) := by
    rw [g.nat_card_centralizer,Fintype.card_fin,g.sum_cycleType,Nat.mul_assoc]
    exact dvd_mul_right _ _
  have hs : g.support.card ≤ n := by simpa using g.support.card_le_univ
  rw [← Nat.factorial_mul_descFactorial hs]
  exact Nat.mul_le_mul (Nat.le_of_dvd Nat.card_pos hd) (Nat.descFactorial_le_pow _ _)

theorem support_obstruction {n : ℕ} (hn : 0 < n) (g : Perm (Fin n)) {q a δ : ℝ}
    (hlarge : Real.sqrt (Nat.card (Subgroup.centralizer {g})) * exp (-δ*Real.sqrt n) < q)
    (hdegree : q ≤ Real.sqrt (Nat.factorial n) * exp (-a*Real.sqrt n)) :
    2 * (a-δ) * Real.sqrt n < (g.support.card : ℝ) * log n := by
  have hz : (0 : ℝ) < Nat.card (Subgroup.centralizer {g}) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card (Subgroup.centralizer {g}))
  have hf : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ := log_lt_log (mul_pos (sqrt_pos.2 hz) (exp_pos _)) (hlarge.trans_le hdegree)
  rw [log_mul (sqrt_pos.2 hz).ne' (exp_pos _).ne',
      log_mul (sqrt_pos.2 hf).ne' (exp_pos _).ne',
      log_exp,log_exp,log_sqrt hz.le,log_sqrt hf.le] at h₁
  have hzbound : (Nat.factorial n : ℝ) ≤ (Nat.card (Subgroup.centralizer {g}) : ℝ) * (n : ℝ)^g.support.card := by
    exact_mod_cast factorial_bound g
  have h₂ := Real.log_le_log hf hzbound
  rw [log_mul hz.ne' (pow_pos hn' _).ne',log_pow] at h₂
  nlinarith

#print axioms factorial_bound
#print axioms support_obstruction
end CharacterSupport
