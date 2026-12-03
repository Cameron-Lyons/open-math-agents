import Mathlib

/-!
# OEIS A234962: Primes missing from the tree generated at A234960

Source: https://oeis.org/A234962 and https://oeis.org/A234960
Credit: @Cameron-Lyons

Starting at 2, grow a tree by adjoining the primes immediately below and above twice each
vertex. The first missing prime is 71. Assuming the relative density conjecture for the
generated primes in A234960, the missing primes have relative density one among the primes.
-/

namespace OMA.S_oeis_a234962

/-- `q` is the prime immediately below or immediately above `2 * p`. -/
def Child (p q : ℕ) : Prop :=
  q.Prime ∧ ((q < 2 * p ∧ ∀ r ∈ Finset.Ioo q (2 * p), ¬r.Prime) ∨
     (2 * p < q ∧ ∀ r ∈ Finset.Ioo (2 * p) q, ¬r.Prime))

/-- The least set containing 2 and closed under taking either child. -/
inductive Generated : ℕ → Prop
  | root : Generated 2
  | child {p q} : Generated p → Child p q → Generated q

open scoped Classical in
noncomputable def relativeCount (P : ℕ → Prop) (n : ℕ) : ℝ :=
  ((n.primesLE.filter P).card : ℝ) / n.primeCounting

open Filter in
theorem main : IsLeast {p : ℕ | p.Prime ∧ ¬Generated p} 71 ∧
    (Tendsto (relativeCount Generated) atTop (nhds 0) →
      Tendsto (relativeCount fun p ↦ ¬Generated p) atTop (nhds 1)) := by
  sorry

end OMA.S_oeis_a234962
