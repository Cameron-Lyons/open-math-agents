import Mathlib

/-!
# Expected overlap with adaptive bottom samples

Source: https://mathoverflow.net/questions/376746
Credit: @Cameron-Lyons

For every fixed threshold parameter `r ≥ 1`, the worst-case sample size is
of order `n`, already for three lists. If the expected sample overlap fraction
is to be at most `1/c` times the expected true overlap fraction on every
instance, one must have `c*n ≤ 2*X`. Taking `X=n` returns the exact overlap.

`0 < t ≤ X` is the integer threshold `ceil(X/r)`: for an integer count,
`count < X/r` is exactly `count < t`. Lists are sets of distinct labels as in
the intersection/union rule. Finite hash outputs can be ordered by (hash,label)
to resolve ties consistently; `Smallest` specifies the resulting bottom sample.
The bound works under any finite probability law on priorities, including
fully independent uniform finite hashes. Only the ordering between selected
and unselected items matters. Only `3*n` fixed labels are needed, so iid finite hashes on them have a finite
sample space. The weights in `Guarantee` sum to one.

The initial update leaves the first list alone. `next` therefore computes the
covered set at the third query directly from the initial set and the second
list. The project desk records an earlier worst-case example for `r` approaching
one by @davidNbreslauer. The result below also applies when `r` is fixed.
For the fixed-subset sampling setting, see M. Thorup, arXiv:1303.5479.
-/

namespace OMA.S_mo_376746

abbrev Labels := Finset ℕ

def Smallest (rank : ℕ → ℕ) (X : ℕ) (A S : Labels) : Prop :=
  S ⊆ A ∧ S.card = X ∧ ∀ a ∈ S, ∀ b ∈ A, b ∉ S → rank a < rank b

def next (C A S : Labels) (t : ℕ) : Labels := if (C ∩ S).card < t then C ∪ A else C

def Guarantee {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (sample : Ω → Labels → Labels)
    (n X t : ℕ) (c : ℝ) : Prop :=
  ∀ C A T : Labels, C ⊆ Finset.range (3*n) → A ⊆ Finset.range (3*n) →
    T ⊆ Finset.range (3*n) → C.card = n → A.card = n → T.card = n →
    c * n * (∑ ω, w ω * ((next C A (sample ω A) t ∩ sample ω T).card : ℝ)) ≤
      X * (∑ ω, w ω * ((next C A (sample ω A) t ∩ T).card : ℝ))

theorem main :
    (∀ (Ω : Type*) [Fintype Ω] (w : Ω → ℝ) (rank : Ω → ℕ → ℕ)
      (sample : Ω → Labels → Labels) (n X t : ℕ) (c : ℝ),
      0 < t → t ≤ X → X ≤ n → 0 < c → (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 →
      (∀ ω A, A.card = n → Smallest (rank ω) X A (sample ω A)) →
      Guarantee w sample n X t c → c * n ≤ 2 * X) ∧
    (∀ (n : ℕ) (rank : ℕ → ℕ) (C A S : Labels), A.card = n →
      Smallest rank n A S → (C ∩ S).card = (C ∩ A).card) := by
  sorry

end OMA.S_mo_376746
