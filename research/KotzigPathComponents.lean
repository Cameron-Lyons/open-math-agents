/-
Adapted from Ringel/TreeStructure.lean, walidelkersh/Ringel, revision
7fc71bb1d1cfb2bccef85ccc17f2d5fbf1bc61a1. Licensed under the Apache
License, Version 2.0 (see LICENSE). The imports and namespace here target
the Left to Solve toolchain. These auxiliary proofs are prior work.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KotzigPathComponents
open SimpleGraph Finset

open Classical in
theorem exists_boundary_edge {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y : V} (q : G.Walk x y) (hy : y ∈ S) (hx : x ∉ S) :
    ∃ u v, G.Adj u v ∧ u ∉ S ∧ v ∈ S := by
  induction q with
  | nil => exact absurd hy hx
  | @cons x z y h q' ih =>
    by_cases hz : z ∈ S
    · exact ⟨x, z, h, hx, hz⟩
    · exact ih hy hz

open Classical in
theorem exists_spanning_path_of_maxdeg_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) :
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ ∀ w, w ∈ p.support := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨a, b, p, hp, fun w => ?_⟩
  by_contra hw
  obtain ⟨q⟩ := hconn.preconnected w a
  obtain ⟨x, y, hxy, hxns, hyns⟩ :=
    exists_boundary_edge q (S := {v | v ∈ p.support}) p.start_mem_support hw
  simp only [Set.mem_ofPred_eq] at hxns hyns
  rw [Walk.mem_support_iff_exists_getVert] at hyns
  obtain ⟨i, hyi, hil⟩ := hyns
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · -- `y = a` (start): prepend `x` to get a longer path, contradicting maximality.
    subst hi0
    rw [p.getVert_zero] at hyi
    subst hyi
    have hlong : (Walk.cons hxy p).IsPath := (Walk.cons_isPath_iff hxy p).2 ⟨hp, hxns⟩
    have := hmax x b (Walk.cons hxy p) hlong
    simp only [Walk.length_cons] at this
    omega
  · rcases Nat.lt_or_ge i p.length with hilt | hige
    · -- interior `0 < i < length`: `y` has two path-neighbours plus `x`, so `deg y ≥ 3`.
      have h2 : (p.toSubgraph.neighborSet y).ncard = 2 := by
        have h := hp.ncard_neighborSet_toSubgraph_internal_eq_two (by omega : i ≠ 0) hilt
        rwa [hyi] at h
      have hsub : p.toSubgraph.neighborSet y ⊆ G.neighborSet y := fun z hz =>
        p.toSubgraph.adj_sub hz
      have hxN : x ∈ G.neighborSet y := hxy.symm
      have hxnS : x ∉ p.toSubgraph.neighborSet y := fun hxS =>
        hxns (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert (p.toSubgraph.symm.symm _ _ hxS)))
      have h3 : (insert x (p.toSubgraph.neighborSet y)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem hxnS (Set.toFinite _), h2]
      have hge : 3 ≤ (G.neighborSet y).ncard := by
        rw [← h3]
        exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨hxN, hsub⟩) (Set.toFinite _)
      have hd : (G.neighborSet y).ncard = G.degree y := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree]
      have := hdeg y
      omega
    · -- `i = length`, so `y = b` (end): append `x`, contradicting maximality.
      have hlen : i = p.length := le_antisymm hil hige
      subst hlen
      rw [p.getVert_length] at hyi
      subst hyi
      have hxr : x ∉ p.reverse.support := by rw [Walk.support_reverse, List.mem_reverse]; exact hxns
      have hlong : (Walk.cons hxy p.reverse).IsPath :=
        (Walk.cons_isPath_iff hxy p.reverse).2 ⟨hp.reverse, hxr⟩
      have := hmax x a (Walk.cons hxy p.reverse) hlong
      simp only [Walk.length_cons, Walk.length_reverse] at this
      omega

open Classical in
theorem card_component_eq_card_fiber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    Fintype.card C = (univ.filter (fun v => G.connectedComponentMk v = C)).card := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => ⟨id, id⟩))

open Classical in
theorem exists_component_path {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (hdeg : ∀ v, G.degree v ≤ 2)
    (C : G.ConnectedComponent) :
    ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ (∀ v ∈ L, G.connectedComponentMk v = C) ∧
      L.length = (Finset.univ.filter (fun v => G.connectedComponentMk v = C)).card := by
  classical
  have hCconn : C.toSimpleGraph.Connected := (hacyc.isTree_connectedComponent C).connected
  have hCdeg : ∀ w, C.toSimpleGraph.degree w ≤ 2 := by
    intro w
    refine le_trans ?_ (hdeg (w : V))
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro x hx
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx ⊢
      exact (C.toSimpleGraph_adj w.2 x.2).mp hx
    · intro a _ b _ h; exact Subtype.ext h
  obtain ⟨a, b, p, hp, hcov⟩ :=
    exists_spanning_path_of_maxdeg_two C.toSimpleGraph hCconn hCdeg
  refine ⟨p.support.map Subtype.val,
    (List.nodup_map_iff Subtype.val_injective).mpr hp.support_nodup, ?_, ?_, ?_⟩
  · refine List.isChain_map_of_isChain Subtype.val ?_ p.isChain_adj_support
    intro u v huv
    exact (C.toSimpleGraph_adj u.2 v.2).mp huv
  · intro v hv
    rw [List.mem_map] at hv
    obtain ⟨w, _, rfl⟩ := hv
    exact (ConnectedComponent.mem_supp_iff C ↑w).mp w.2
  · rw [List.length_map]
    have htf : p.support.toFinset = Finset.univ := by ext w; simp [hcov w]
    rw [← List.toFinset_card_of_nodup hp.support_nodup, htf, Finset.card_univ,
      card_component_eq_card_fiber G C]

end KotzigPathComponents
