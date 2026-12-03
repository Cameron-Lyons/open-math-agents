import Mathlib

/-!
# Dropping times for reduced Collatz iteration

Source: https://oeis.org/A324249, Wolfdieter Lang. Credit: @Cameron-Lyons.

The reduced step sends an odd integer to the odd part of three times that integer plus one.
A324249 records first dropping times exceeding five. Their existence is conditional on
Collatz. In fact, it suffices to assume finite dropping times only for those starts whose
first five steps stay at or above the starting value. The examples at 27 and 283 show
that these dropping times do vary within a residue class modulo 256.
-/

namespace OMA.S_oeis_a324249

def collatz (n : ℕ) := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Each halving strictly decreases a positive input, so n steps suffice. -/
def strip : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => if 0 < n ∧ n % 2 = 0 then strip k (n / 2) else n

def oddPart (n : ℕ) := strip n n

def step (n : ℕ) := oddPart (3 * n + 1)

def DropsAt (n k : ℕ) : Prop :=
  step^[k] n < n ∧ ∀ j : Fin k, n ≤ step^[(j : ℕ)] n

theorem main :
    ((∀ n : ℕ, 0 < n → ∃ k : ℕ, collatz^[k] n = 1) ↔
      ∀ n : ℕ, 1 < n → Odd n → (∀ i : Fin 6, n ≤ step^[(i : ℕ)] n) →
        ∃! k : ℕ, 5 < k ∧ DropsAt n k) ∧
    (27 ≡ 283 [MOD 256]) ∧ DropsAt 27 37 ∧ DropsAt 283 15 := by
  sorry

end OMA.S_oeis_a324249
