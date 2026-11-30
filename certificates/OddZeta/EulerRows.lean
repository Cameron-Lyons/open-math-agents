import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace OddZetaEuler
open Finset

def coefficient (r j : ℕ) : ℚ := ((-1:ℚ)^j * r.choose j) / 2^(r+1)
def entry (s r j : ℕ) : ℚ := coefficient r j / (j+1:ℚ)^s
def eulerQ (s n : ℕ) : ℚ := ∑ r ∈ range n, ∑ j ∈ range (r+1), entry s r j

theorem row_polynomial (u : ℝ) (r : ℕ) : ((1-u)/2)^r / 2 =
    ∑ j ∈ range (r+1), (coefficient r j : ℝ) * u^j := by
  have exp : (1-u)^r = ∑ j ∈ range (r+1), ((-1:ℝ)^j * u^j * r.choose j) := by
    simpa [neg_one_mul,←mul_pow,sub_eq_add_neg,add_comm] using (add_pow (-u) 1 r)
  rw [div_pow,div_div,exp,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  unfold coefficient
  push_cast
  rw [pow_succ]
  ring

#print axioms row_polynomial
end OddZetaEuler
