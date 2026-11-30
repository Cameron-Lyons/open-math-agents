import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! # Counting components outside a protected subtree
The first three forest-counting lemmas are adapted from
walidelkersh/Ringel, TreeStructure.lean, revision
7fc71bb1d1cfb2bccef85ccc17f2d5fbf1bc61a1 (Apache 2.0).
The induced-edge identity and protected-subtree bounds below connect them
to the protected bare-path construction. -/
namespace KotzigProtectedBoundary
open SimpleGraph Finset

open Classical in
theorem card_eq_sum_component_edgeFinset_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    Fintype.card V
      = (∑ C : G.ConnectedComponent, (C.toSimpleGraph).edgeFinset.card)
        + Fintype.card G.ConnectedComponent := by
  classical
  rw [← Finset.card_univ (α := V),
      Finset.card_eq_sum_card_fiberwise
        (fun (v : V) _ => Finset.mem_univ (G.connectedComponentMk v)),
      show (Fintype.card G.ConnectedComponent) = ∑ _C : G.ConnectedComponent, 1 by
        simp [Finset.card_univ],
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  have h1 : (univ.filter (fun v => G.connectedComponentMk v = C)).card = Fintype.card C := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => ⟨id, id⟩))
  rw [h1, ← (hG.isTree_connectedComponent C).card_edgeFinset]

open Classical in
theorem card_edgeFinset_eq_sum_component {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card = ∑ C : G.ConnectedComponent, (C.toSimpleGraph).edgeFinset.card := by
  classical
  let emb : ∀ C : G.ConnectedComponent, Sym2 (C : Type _) ↪ Sym2 V :=
    fun _ => ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have key : G.edgeFinset
      = Finset.univ.biUnion (fun C : G.ConnectedComponent =>
          (C.toSimpleGraph.edgeFinset).map (emb C)) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      SimpleGraph.mem_edgeFinset]
    constructor
    · induction e using Sym2.ind with
      | _ a b =>
        intro hab
        rw [SimpleGraph.mem_edgeSet] at hab
        have ha : a ∈ G.connectedComponentMk a := rfl
        have hb : b ∈ G.connectedComponentMk a :=
          (G.connectedComponentMk a).mem_supp_of_adj_mem_supp ha hab
        refine ⟨G.connectedComponentMk a, s(⟨a, ha⟩, ⟨b, hb⟩), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeSet, SimpleGraph.ConnectedComponent.toSimpleGraph_adj]; exact hab
        · simp [emb]
    · rintro ⟨C, e', he', heq⟩
      rw [← heq]
      induction e' using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.ConnectedComponent.toSimpleGraph_adj] at he'
        simp only [emb, Function.Embedding.coeFn_mk, Sym2.map_mk]
        rw [SimpleGraph.mem_edgeSet]; exact he'
  rw [key, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun C _ => ?_)
    rw [Finset.card_map]
  · intro C _ C' _ hCC'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro e he he'
    rw [Finset.mem_map] at he he'
    obtain ⟨e1, _, rfl⟩ := he
    obtain ⟨e2, _, he2⟩ := he'
    apply hCC'
    induction e1 using Sym2.ind with
    | _ a b =>
      induction e2 using Sym2.ind with
      | _ x y =>
        simp only [emb, Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at he2
        have hCa : G.connectedComponentMk (a : V) = C := a.2
        have hCb : G.connectedComponentMk (b : V) = C := b.2
        have hCx : G.connectedComponentMk (x : V) = C' := x.2
        rcases he2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [← hCa, ← hCx, h1]
        · rw [← hCb, ← hCx, h1]

open Classical in
theorem card_connectedComponent_add_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    Fintype.card G.ConnectedComponent + G.edgeFinset.card = Fintype.card V := by
  rw [card_eq_sum_component_edgeFinset_add G hG, card_edgeFinset_eq_sum_component G,
    Nat.add_comm]

variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) [DecidableRel G.Adj]

/- Counting incidences on B records an internal edge twice and a crossing
edge once. Together with the complementary induced edges this is the
exact partition needed to count the components outside B. -/
open Classical in
theorem induced_edge_partition (B : Finset A) :
    (∑ v ∈ B, G.degree v) + (G.induce (↑(univ \ B) : Set A)).edgeFinset.card =
      G.edgeFinset.card + (G.induce (B : Set A)).edgeFinset.card := by
  classical
  have incidences : (∑ v ∈ B, G.degree v) =
      ∑ e ∈ G.edgeFinset, (e.toFinset ∩ B).card := by
    simp_rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← card_filter]
    congr 1
    ext v
    simp [and_comm]
  rw [incidences, ← G.card_filter_edgeFinset_toFinset_subset,
    ← G.card_filter_edgeFinset_toFinset_subset]
  rw [card_filter, card_filter, ← sum_add_distrib]
  have total : G.edgeFinset.card = ∑ _ ∈ G.edgeFinset, 1 := by simp
  rw [total, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have edge : G.Adj a b := by simpa using he
    have ne : a ≠ b := edge.ne
    by_cases aB : a ∈ B <;> by_cases bB : b ∈ B <;>
      simp [Sym2.toFinset_mk_eq,insert_subset_iff,aB,bB,ne]

/- The exact number of components left after deleting B from a tree.
The induced edges in B are retained in the identity: a large connected
protected set should not be charged separately for each of its vertices. -/
open Classical in
theorem components_outside (tree : G.IsTree) (B : Finset A) :
    Fintype.card (G.induce (↑(univ \ B) : Set A)).ConnectedComponent +
      B.card + (G.induce (B : Set A)).edgeFinset.card =
        1 + ∑ v ∈ B, G.degree v := by
  have forest := card_connectedComponent_add_card_edgeFinset
    (G.induce (↑(univ \ B) : Set A)) (tree.isAcyclic.induce _)
  have partition := induced_edge_partition G B
  have total := card_sdiff_add_card_eq_card (subset_univ B)
  have edges := tree.card_edgeFinset
  have count : Fintype.card (↑(univ \ B) : Set A) = (univ \ B).card :=
    Fintype.card_of_subtype _ (fun _ => Iff.rfl)
  rw [count] at forest
  rw [card_univ] at total
  omega

open Classical in
theorem components_outside_degree_two (tree : G.IsTree) (B : Finset A)
    (two : ∀ v ∉ B, G.degree v = 2) :
    Fintype.card (G.induce (↑(univ \ B) : Set A)).ConnectedComponent +
      (G.induce (B : Set A)).edgeFinset.card + 1 = B.card := by
  have count := components_outside G tree B
  have total := card_sdiff_add_card_eq_card (subset_univ B)
  have sum := sum_sdiff (f := fun v => G.degree v) (subset_univ B)
  have complement : ∑ v ∈ univ \ B, G.degree v = 2 * (univ \ B).card := by
    calc
      _ = ∑ _v ∈ univ \ B, 2 := sum_congr rfl (fun v hv => two v (mem_sdiff.mp hv).2)
      _ = _ := by simp [Nat.mul_comm]
  rw [complement, G.sum_degrees_eq_twice_card_edges] at sum
  have edges := tree.card_edgeFinset
  rw [card_univ] at total
  omega

/- Connectedness of the protected set cancels its vertices from the
component cost. Only the other forbidden vertices are charged. -/
open Classical in
theorem protected_component_bound (tree : G.IsTree) (K B : Finset A)
    (kb : K ⊆ B) (connected : (G.induce (K : Set A)).Connected)
    (two : ∀ v ∉ B, G.degree v = 2) :
    Fintype.card (G.induce (↑(univ \ B) : Set A)).ConnectedComponent ≤ (B \ K).card := by
  have count := components_outside_degree_two G tree B two
  have ktree : (G.induce (K : Set A)).IsTree := ⟨connected,tree.isAcyclic.induce _⟩
  have kedges := ktree.card_edgeFinset
  have kcard : Fintype.card (K : Set A) = K.card :=
    Fintype.card_of_subtype _ (fun _ => Iff.rfl)
  rw [kcard] at kedges
  have monotone : (G.induce (K : Set A)).edgeFinset.card ≤
      (G.induce (B : Set A)).edgeFinset.card := by
    rw [← G.card_filter_edgeFinset_toFinset_subset,
      ← G.card_filter_edgeFinset_toFinset_subset]
    apply card_le_card
    intro e he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans kb⟩
  have total := card_sdiff_add_card_eq_card kb
  omega

/- The degree excess outside a connected protected set is nonpositive.
In particular, exceptional degrees there are controlled by leaves there,
without counting leaves of the protected subtree. -/
open Classical in
theorem degrees_outside_protected (tree : G.IsTree) (K : Finset A)
    (connected : (G.induce (K : Set A)).Connected) :
    ∑ v ∈ univ \ K, G.degree v ≤ 2 * (univ \ K).card := by
  have count := components_outside G tree K
  have ktree : (G.induce (K : Set A)).IsTree := ⟨connected,tree.isAcyclic.induce _⟩
  have kedges := ktree.card_edgeFinset
  have kcard : Fintype.card (K : Set A) = K.card :=
    Fintype.card_of_subtype _ (fun _ => Iff.rfl)
  rw [kcard] at kedges
  have total := card_sdiff_add_card_eq_card (subset_univ K)
  have sum := sum_sdiff (f := fun v => G.degree v) (subset_univ K)
  rw [G.sum_degrees_eq_twice_card_edges] at sum
  have edges := tree.card_edgeFinset
  rw [card_univ] at total
  omega

open Classical in
theorem non_two_outside_protected [Nontrivial A] (tree : G.IsTree) (K : Finset A)
    (connected : (G.induce (K : Set A)).Connected) :
    ((univ \ K).filter (fun v => G.degree v ≠ 2)).card ≤
      2 * ((univ \ K).filter (fun v => G.degree v = 1)).card := by
  have point (v : A) :
      (if G.degree v ≠ 2 then 1 else 0) + 2 ≤
        G.degree v + 2 * (if G.degree v = 1 then 1 else 0) := by
    have positive := tree.connected.preconnected.degree_pos_of_nontrivial v
    split_ifs <;> omega
  have total := sum_le_sum (s := univ \ K) (fun v _ => point v)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum] at total
  have bound := degrees_outside_protected G tree K connected
  rw [card_filter,card_filter]
  omega

end KotzigProtectedBoundary
