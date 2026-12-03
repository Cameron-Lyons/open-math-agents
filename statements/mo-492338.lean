import Mathlib

/-!
# Strong failure of regularity can have probability tending to one

Source: https://mathoverflow.net/questions/492338

The question allows any sparse edge probability p(n) = o(1). Take n = t⁴,
m = t³ and p = 1/t⁶. With probability at least 1 - 1/t, all balanced pairs
of size at least m whose density meets the question's threshold fail the
stated regularity test. This disproves a uniform exponentially small upper
bound. The dense-case argument cited in the discussion assumes the density
is bounded below independently of n.

For equal-sized A and B, the test sizes α|A| and (1-α)|B| for 0 < α < 1
are equivalently two cardinalities summing to |A|, with the first strictly
between zero and |A|. We keep the strict density inequalities from the question.
-/

namespace OMA.S_mo_492338

abbrev Cell (n : ℕ) := Fin n × Fin n

noncomputable def density {n : ℕ} (G : Finset (Cell n)) (A B : Finset (Fin n)) : ℝ :=
  ((G ∩ (A ×ˢ B)).card : ℝ) / (A.card * B.card)

def Regular {n : ℕ} (eps : ℝ) (G : Finset (Cell n)) (A B : Finset (Fin n)) : Prop :=
  ∀ A₀ ⊆ A, ∀ B₀ ⊆ B, 0 < A₀.card → A₀.card < A.card → A₀.card + B₀.card = A.card →
    (1 - eps) * density G A B < density G A₀ B₀ ∧ density G A₀ B₀ < (1 + eps) * density G A B

def StrongFailure {n : ℕ} (eps : ℝ) (m : ℕ) (G : Finset (Cell n)) : Prop :=
  ∀ A B : Finset (Fin n), m ≤ A.card → A.card = B.card →
    density G Finset.univ Finset.univ * m / n ≤ density G A B → ¬ Regular eps G A B

/-- Independent uniform digits, one per potential edge. Zero marks a present edge. -/
abbrev World (t : ℕ) := Cell (t^4) → Fin (t^6)

def edges {t : ℕ} (w : World t) : Finset (Cell (t^4)) :=
  Finset.univ.filter fun e => (w e).val = 0

noncomputable def failureProbability (t : ℕ) (eps : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun w : World t => StrongFailure eps (t^3) (edges w)).card : ℝ) /
    Fintype.card (World t)

theorem main : ∀ (eps : ℝ), 0 < eps → eps < 1 → ∀ (t : ℕ), 2 ≤ t →
    1 - 1 / (t : ℝ) ≤ failureProbability t eps := by
  sorry

end OMA.S_mo_492338
