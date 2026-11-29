import research.KotzigNibblePadding

/-! # A finite nibble round in a three-uniform hypergraph

Input degrees may vary up to D. Private deletions equalize the vertex
survival probabilities. The theorem gives a matching, a disjoint induced
residual graph, a bound on uncovered deleted vertices, and a per-vertex
degree concentration estimate in that *same* random round.
-/
namespace KotzigHypergraphRound
open Finset KotzigReservoir KotzigFinishingLaw KotzigNibblePadding KotzigNibbleRound
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def incident (E : Finset I) (ends : I → Finset V) (v : V) := E.filter (fun i => v ∈ ends i)

abbrev Coins (E : Finset I) (ends : I → Finset V) (D : ℕ) := Coin (incident E ends) D

def live (E : Finset I) (ends : I → Finset V) (D : ℕ) (w : Coins E ends D → Bool) : Finset V :=
  univ.filter (fun v => pad (incident E ends) D v ⊆ bitSet w)

noncomputable def matchingEdges (E : Finset I) (ends : I → Finset V) (D : ℕ)
    (w : Coins E ends D → Bool) : Finset I := by
  classical exact E.filter (fun i => selected bitSet Function.Embedding.inl
    (fun j => (ends j).biUnion (pad (incident E ends) D)) i w)

def residual (E : Finset I) (ends : I → Finset V) (D : ℕ) (w : Coins E ends D → Bool) : Finset I :=
  E.filter (fun i => ends i ⊆ live E ends D w)

theorem one_round (E : Finset I) (ends : I → Finset V) (D k : ℕ)
    (three : ∀ i ∈ E, (ends i).card = 3) (cap : ∀ v, (incident E ends v).card ≤ D)
    (thin : ∀ x v, x ≠ v → (incident E ends x ∩ incident E ends v).card ≤ k)
    (s z : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (z0 : 0 ≤ z) :
    (∀ w, (matchingEdges E ends D w : Set I).PairwiseDisjoint ends ∧
      Disjoint ((matchingEdges E ends D w).biUnion ends) (live E ends D w)) ∧
    ∀ x, let d : ℝ := (incident E ends x).card
      prob (bitMass s) (fun w => x ∉ live E ends D w ∧ x ∉ (matchingEdges E ends D w).biUnion ends)
        ≤ (D-d)*(1-s)+3*(D:ℝ)^2*(1-s)^2 ∧
      prob (bitMass s) (fun w => x ∈ live E ends D w ∧
        z+(1-s)*(3*k)*d ≤ |((incident (residual E ends D w) ends x).card:ℝ)-d*s^(2*D)|) * z^2
        ≤ (1-s)*(3*k)*(d*(2*D)) := by
  classical
  let st := pad (incident E ends) D
  let sup (i : I) := (ends i).biUnion st
  let c : I ↪ Coins E ends D := Function.Embedding.inl
  have inc (i : I) (hi : i ∈ E) (v : V) (hv : v ∈ ends i) : c i ∈ st v :=
    (real_mem ..).mpr (mem_filter.mpr ⟨hi,hv⟩)
  have reg (v : V) := regular (incident E ends) D v (cap v)
  have arit (a : Coins E ends D) : (univ.filter (fun v => a ∈ st v)).card ≤ 3 := by
    apply arity
    intro i
    by_cases hi : i ∈ E
    · simpa [incident,hi] using (three i hi).le
    · simp [incident,hi]
  have cod (u v : V) (ne : u ≠ v) : (st u ∩ st v).card ≤ k :=
    (codegree (incident E ends) D u v ne).trans_le (thin u v ne)
  have match_iff (i : I) (w : Coins E ends D → Bool) :
      i ∈ matchingEdges E ends D w ↔ i ∈ E ∧ selected bitSet c sup i w := by
    simp [matchingEdges,c,sup,st]
  have alive_iff (v : V) (w : Coins E ends D → Bool) : v ∈ live E ends D w ↔ st v ⊆ bitSet w := by
    simp [live,st]
  constructor
  · intro w
    constructor
    · intro i hi j hj ne
      exact matching E ends st c inc bitSet w ((match_iff i w).mp hi) ((match_iff j w).mp hj) ne
    · apply disjoint_left.mpr
      intro v hv vl
      obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
      obtain ⟨ei,m⟩ := (match_iff i w).mp hi
      exact m.1 ((alive_iff v w).mp vl (inc i ei v vi))
  intro x
  let T := incident E ends x
  have ti (i) (h : i ∈ T) : i ∈ E ∧ x ∈ ends i := mem_filter.mp h
  constructor
  · have waste := wasted_vertex (bitMass s) bitSet s s0 s1 (bit_cylinders s) (st x) D (reg x) T c sup (by
      intro i hi
      have h := ti i hi
      refine ⟨inc i h.1 x h.2,fun a ha => mem_biUnion.mpr ⟨x,h.2,ha⟩,?_⟩
      have bound := card_biUnion_le_card_mul (ends i) st D (fun v _ => (reg v).le)
      simpa [sup,three i h.1] using bound)
    apply le_trans (prob_mono _ (fun _ => bitMass_nonneg s0 s1 _) ?_) waste
    intro w h
    obtain ⟨dead,miss⟩ := h
    refine ⟨fun a => dead ((alive_iff x w).mpr a),?_⟩
    intro i hi m
    exact miss (mem_biUnion.mpr ⟨i,(match_iff i w).mpr ⟨(ti i hi).1,m⟩,(ti i hi).2⟩)
  · have pair (i : I) : ∃ l r : V, i ∈ T →
        l ≠ r ∧ l ≠ x ∧ r ≠ x ∧ (ends i).erase x = {l,r} := by
      by_cases hi : i ∈ T
      · have h := ti i hi
        have size : ((ends i).erase x).card = 2 := by rw [card_erase_of_mem h.2,three i h.1]
        obtain ⟨l,r,ne,eq⟩ := card_eq_two.mp size
        have out : x ∉ ({l,r} : Finset V) := eq ▸ notMem_erase x (ends i)
        exact ⟨l,r,fun _ => ⟨ne,fun e => out (e ▸ mem_insert_self _ _),
          fun e => out (e ▸ mem_insert_of_mem (mem_singleton_self _)),eq⟩⟩
      · exact ⟨x,x,fun h => (hi h).elim⟩
    choose l r split using pair
    have ends_eq (i : I) (hi : i ∈ T) : ends i = insert x {l i,r i} := by
      rw [← (split i hi).2.2.2,insert_erase (ti i hi).2]
    have bound := KotzigNibbleVariance.residual_degree (bitMass s) (fun _ => bitMass_nonneg s0 s1 _)
      bitSet s s0 s1 (bit_cylinders s) st D k reg cod arit x T c l r (by
        intro i hi
        have h := ti i hi
        exact ⟨inc i h.1 x h.2,inc i h.1 _ (by simp [ends_eq i hi]),
          inc i h.1 _ (by simp [ends_eq i hi])⟩)
      (fun i hi => ⟨(split i hi).1,(split i hi).2.1,(split i hi).2.2.1⟩) z z0
    apply le_trans (mul_le_mul_of_nonneg_right (prob_mono _ (fun _ => bitMass_nonneg s0 s1 _) ?_) (sq_nonneg z)) bound
    intro w h
    obtain ⟨alive,far⟩ := h
    refine ⟨(alive_iff x w).mp alive,?_⟩
    have eq : incident (residual E ends D w) ends x =
        T.filter (fun i => st (l i) ∪ st (r i) ⊆ bitSet w) := by
      ext i
      by_cases hi : i ∈ T
      · have h := ti i hi
        simp [incident,residual,hi,h.1,ends_eq i hi,insert_subset_iff,singleton_subset_iff,alive,alive_iff,union_subset_iff]
      · have ex : ¬(i ∈ E ∧ x ∈ ends i) := fun h => hi (mem_filter.mpr h)
        simp [hi,incident,residual]; tauto
    simpa only [eq] using far

end KotzigHypergraphRound
