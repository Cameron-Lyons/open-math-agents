import Mathlib

/-!
# Bipartite graphs from two partitions of a connected n-chromatic graph

Source: https://mathoverflow.net/questions/152578
Credit: @Cameron-Lyons

A relation H on two labelled copies of Fin k specifies the bipartite graph.
Permuting either copy only relabels the same graph. Each edge of the original
graph contributes both orientations when its endpoints are read in the two
partitions. Surjective class maps ensure that each part is nonempty.

The first question uses proper optimal colourings. For the second, the author
clarifies that there are no restrictions on the partitions (comment 552851).
A separate coordinate then records an optimal proper colouring of the graph.

The classification is a finite recognition criterion in terms of H. Build a
graph of possible vertex labels, allowing adjacency only if both crossed
entries of H are present. Test its connected components for chromatic number,
nonempty parts, and realization of every prescribed entry. The graph has n²
vertices in the first case and n*k² in the second. The density question is
stated in terms of the edge count out of k² possible edges. The maximum is
attained for optimal partitions for every n≥3.
-/

namespace OMA.S_mo_152578
open SimpleGraph

def Projects {V : Type*} {k : ℕ} (G : SimpleGraph V) (r c : V → Fin k) (H : Fin k → Fin k → Prop) :=
  Function.Surjective r ∧ Function.Surjective c ∧
  ∀ i j, H i j ↔ ∃ x y, G.Adj x y ∧ r x = i ∧ c y = j

def compatibility {A : Type*} {k : ℕ} (B : SimpleGraph A) (r c : A → Fin k)
    (H : Fin k → Fin k → Prop) : SimpleGraph A where
  Adj x y := B.Adj x y ∧ H (r x) (c y) ∧ H (r y) (c x)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩

def componentTest {A : Type} {k : ℕ} (n : ℕ) (B : SimpleGraph A)
    (r c : A → Fin k) (H : Fin k → Fin k → Prop) : Prop :=
  ∃ C : (compatibility B r c H).ConnectedComponent,
    C.toSimpleGraph.chromaticNumber = n ∧
    Projects C.toSimpleGraph (fun x => r x.val) (fun x => c x.val) H


def pairGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def tripleGraph (n k : ℕ) : SimpleGraph (Fin n × Fin k × Fin k) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

def optimal (n : ℕ) (H : Fin n → Fin n → Prop) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), G.Connected ∧ G.chromaticNumber = n ∧
    ∃ r c : G.Coloring (Fin n), Projects G r c H

def arbitrary (n k : ℕ) (H : Fin k → Fin k → Prop) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), G.Connected ∧ G.chromaticNumber = n ∧
    ∃ r c : V → Fin k, Projects G r c H

noncomputable def edgeCount {k : ℕ} (H : Fin k → Fin k → Prop) : ℕ :=
  Nat.card {p : Fin k × Fin k // H p.1 p.2}

theorem main :
    (∀ n (H : Fin n → Fin n → Prop),
      optimal n H ↔ componentTest n (pairGraph n) Prod.fst Prod.snd H) ∧
    (∀ n k, k ≤ n → ∀ H : Fin k → Fin k → Prop,
      arbitrary n k H ↔ componentTest n (tripleGraph n k)
        (fun x => x.2.1) (fun x => x.2.2) H) ∧
    (∀ n k, 2 ≤ n → k ≤ n → ∀ H : Fin k → Fin k → Prop,
      arbitrary n k H → k ≤ edgeCount H ∧ edgeCount H ≤ k*k) ∧
    (∀ n, 3 ≤ n → optimal n (fun _ _ => True)) := by
  sorry

end OMA.S_mo_152578
