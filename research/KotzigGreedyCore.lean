import research.KotzigRainbowCore

/-! Q1 and Q4 of MPS Lemma 5.9 supply the central matching. -/
namespace KotzigGreedyCore
open Finset KotzigRandomSwitcher KotzigFinishingLaw KotzigRainbowCore

theorem select {n : ℕ} {I : Type*} [Fintype I] (hn : 0<n)
    (W : Finset (Fin (2*n+1))) (C : Finset (Fin n)) (room : Fintype.card I ≤ C.card)
    (rich : ∀ d ∈ C, 8*Fintype.card I ≤ (edges (nd n hn) W W d).card) :
    ∃ (c : I ↪ Fin n) (E : (I × Bool) ↪ Fin (2*n+1)), (∀ i, c i ∈ C) ∧
      (∀ a, E a ∈ W) ∧ ∀ i, nd n hn (E (i,false)) (E (i,true)) = c i := by
  classical
  obtain ⟨sel⟩ : Nonempty (I ↪ ↥C) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  let c := sel.trans (Function.Embedding.subtype (· ∈ C))
  let re := Fintype.equivFin I
  obtain ⟨f,ok,sep⟩ := KotzigSwitcher.choose_bases (fun j => edges (nd n hn) W W (c (re.symm j))) ∅
    (fun j w => edge_load _ (nd_symm hn) (nd_two hn) W W (c (re.symm j)) w) (by
      intro i
      have h := rich _ (sel (re.symm i)).property
      simp only [card_empty,zero_add]
      exact lt_of_lt_of_le (by have := i.isLt; omega) h)
  let endpoint (a : I × Bool) := if a.2 then (f (re a.1)).2 else (f (re a.1)).1
  have valid i := mem_filter.mp (ok (re i)).1
  have foot a : endpoint a ∈ ({(f (re a.1)).1,(f (re a.1)).2} : Finset _) := by
    rcases a with ⟨i,b⟩; cases b <;> simp [endpoint]
  have ei : Function.Injective endpoint := by
    rintro ⟨i,b⟩ ⟨j,d⟩ eq
    by_cases same : i=j
    · subst j
      have ne := (valid i).2.1
      cases b <;> cases d
      · rfl
      · exact (ne eq).elim
      · exact (ne eq.symm).elim
      · rfl
    · exact (disjoint_left.mp (sep (fun h => same (re.injective h))) (foot (i,b)) (eq.symm ▸ foot (j,d))).elim
  refine ⟨c,⟨endpoint,ei⟩,fun i => (sel i).property,?_,?_⟩
  · rintro ⟨i,b⟩; cases b
    · exact (mem_product.mp (valid i).1).1
    · exact (mem_product.mp (valid i).1).2
  · intro i; simpa [endpoint] using (valid i).2.2

theorem core {n M t m : ℕ} (hn : 0<n)
    (W V : Finset (Fin (2*n+1))) (pools : Fin t → Finset (Fin (2*n+1)))
    (C : Finset (Fin n)) (D : Fin t × Bool → Finset (Fin n))
    (insW : W ⊆ V) (insV : ∀ i, pools i ⊆ V) (insD : ∀ i, D i ⊆ C)
    (outV : ∀ i, Disjoint W (pools i))
    (sepV : Pairwise (fun i j => Disjoint (pools i) (pools j)))
    (sepD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (q1 : ∀ d ∈ C, 8*((t+1)*M) ≤ (edges (nd n hn) W W d).card)
    (q4 : (t+1)*M ≤ (C \ univ.biUnion D).card)
    (l r e : Fin t → ℕ)
    (left : ∀ i, middle hn (pools i) (D (i,false)) M (l i))
    (right : ∀ i, middle hn (pools i) (D (i,true)) M (r i))
    (size : ∀ i, (pools i).card ≤ M+e i) (room : m+∑ i,(l i+r i+e i) ≤ M) :
    Nonempty (Core hn m (3*t+1) V C) := by
  classical
  obtain ⟨c,E,mem,inside,edge⟩ := select (I:=Fin (t+1) × Fin M) hn W (C \ univ.biUnion D)
    (by simpa using q4) (fun d hd => by simpa using q1 d (mem_sdiff.mp hd).1)
  apply assemble hn W V pools C D E c edge inside (fun a => (mem_sdiff.mp (mem a)).1)
    insW insV insD outV _ sepV sepD l r e left right size room
  intro a j h
  exact (mem_sdiff.mp (mem a)).2 (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)

#print axioms select
#print axioms core
end KotzigGreedyCore
