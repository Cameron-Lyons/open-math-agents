import Mathlib

/-!
# Isomorphism of induced subgraphs of binary cubes

Source: https://mathoverflow.net/questions/207638/

An input graph on n vertices is its family of unordered two-element edges.
Encode its vertices by singleton supports and its edges by two-coordinate supports.
Add three private leaves to each singleton using three shared auxiliary coordinates.
The leaves distinguish original vertices even when the input has isolated vertices,
degree-two vertices or components consisting of cycles. Two supports at Hamming
distance one are adjacent in the hypercube. The encoded graph is induced and has
4n + |E| vertices in dimension n + 3. Thus the question in the number of supplied
vertices is GI-complete. Its converse reduction just forms the adjacency matrix.

For explicitly supplied colorings of the whole cube, the answer is polynomial in
the truth-table length N = 2^n. The second equivalence reduces this test to N
variable-permutation tests of colored subset families. Graph distance on the cube
is Hamming distance: each edge changes one bit and one can flip just the differing
bits. For two colors the permutation test is hypergraph isomorphism on n points.
For any fixed color labels, encode the at most 2N labels across the two tables by
n+1 bits. Add an oriented-by-its-singleton marked path with n+4 vertices; its
first three vertices mark every table hyperedge, its other vertices encode the
color bits, and the n original coordinates encode the subset. The singleton
and two-element path edges force all path vertices to be fixed, while all table
hyperedges have size at least three. Ordinary hypergraph isomorphism on 2n+4
points therefore suffices for each translation. Its singly exponential bound is
due to E. M. Luks, STOC 1999, https://doi.org/10.1145/301250.301427.
-/

namespace OMA.S_mo_207638

open scoped symmDiff

abbrev Graph (n : ℕ) := Finset (Finset (Fin n))
def Simple {n : ℕ} (E : Graph n) : Prop := ∀ e ∈ E, e.card = 2
abbrev Node {n : ℕ} (E : Graph n) := Fin n ⊕ (↥E ⊕ (Fin n × Fin 3))
abbrev Bit (n : ℕ) := Fin n ⊕ Fin 3

def bits {n : ℕ} {E : Graph n} : Node E → Finset (Bit n)
  | .inl i => {Sum.inl i}
  | .inr (.inl e) => e.val.map Function.Embedding.inl
  | .inr (.inr (i,t)) => {Sum.inl i, Sum.inr t}

def cubeAdj {α : Type*} [DecidableEq α] (s t : Finset α) : Prop :=
  (s ⊆ t ∧ t.card = s.card+1) ∨ (t ⊆ s ∧ s.card = t.card+1)

def GraphIso {n : ℕ} (E F : Graph n) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ s : Finset (Fin n), s ∈ E ↔ s.map p.toEmbedding ∈ F

def InducedIso {n : ℕ} (E F : Graph n) : Prop :=
  ∃ f : Node E ≃ Node F, ∀ u v, cubeAdj (bits u) (bits v) ↔ cubeAdj (bits (f u)) (bits (f v))

def ColorIso {n : ℕ} {α : Type*} (c d : Finset (Fin n) → α) : Prop :=
  ∃ f : Equiv.Perm (Finset (Fin n)),
    (∀ u v, ((f u) ∆ (f v)).card = (u ∆ v).card) ∧ ∀ u, c u = d (f u)

theorem main :
    (∀ n : ℕ, ∀ E F : Graph n, Simple E → Simple F →
      Function.Injective (@bits n E) ∧ Fintype.card (Node E) = 4*n + E.card ∧
      (GraphIso E F ↔ InducedIso E F)) ∧
    (∀ n : ℕ, ∀ {α : Type} (c d : Finset (Fin n) → α),
      ColorIso c d ↔ ∃ t : Finset (Fin n), ∃ p : Equiv.Perm (Fin n),
        ∀ s, c s = d ((s.map p.toEmbedding) ∆ t)) := by
  sorry

end OMA.S_mo_207638
