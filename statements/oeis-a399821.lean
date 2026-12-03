import Mathlib

/-!
# Maximum size of an admissible tuple with consecutive gaps at most 2n

Source: https://oeis.org/A399821 (Jwalin Bhatt). Credit: @Cameron-Lyons.

Assuming the prime-tuples conjecture, the maximum admissible cardinality is
attained by maximal clusters of primes above every cutoff. A cluster includes
every prime within one allowed jump of any of its members, including primes
between its endpoints. The bound concerns cardinality for every n, including zero.
-/

namespace OMA.S_oeis_a399821

/-- No cut of the sorted tuple separates two entries by more than the jump limit. -/
def ShortGaps (g : ℕ) (s : Finset ℕ) : Prop :=
  ∀ t, (∀ x ∈ s, x ≤ t ∨ t + g < x) → (∀ x ∈ s, x ≤ t) ∨ (∀ x ∈ s, t + g < x)

def Admissible (s : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ x ∈ s, (x : ZMod p) ≠ r

/-- The infinitude consequence of the Hardy–Littlewood prime-tuples conjecture. -/
def PrimeTuples : Prop :=
  ∀ s : Finset ℕ, Admissible s → ∀ B : ℕ, ∃ b > B, ∀ x ∈ s, (b + x).Prime

def PrimeCluster (g : ℕ) (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ ShortGaps g s ∧ (∀ x ∈ s, Nat.Prime x) ∧
    ∀ p, p.Prime → (∃ x ∈ s, p ≤ x + g ∧ x ≤ p + g) → p ∈ s

theorem main : PrimeTuples → ∀ n : ℕ, ∃ M : ℕ,
    IsGreatest {k | ∃ s : Finset ℕ, s.card = k ∧ ShortGaps (2 * n) s ∧ Admissible s} M ∧
    ∀ B : ℕ, ∃ s : Finset ℕ, s.card = M ∧ PrimeCluster (2 * n) s ∧ ∀ p ∈ s, B < p := by
  sorry

end OMA.S_oeis_a399821
