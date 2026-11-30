import research.KotzigPathAbsorber

/-! Disjoint families of the 695-edge path absorbers in Corollary 5.4 of
Montgomery, Pokrovskiy and Sudakov, *A proof of Ringel's conjecture*.
The finite single-absorber construction and the two-budget packing lemma
are due to nickLayman (research commit 8768d107). -/
namespace KotzigPathAbsorberFamily
open Finset KotzigRandomSwitcher

/-- All hundred selectable colours use the same endpoints, internal vertex
pool, and set of 694 common colours. -/
structure Supports {n : ℕ} (hn : 0 < n) (c : Fin 100 ↪ Fin n)
    (u v : Fin (2*n+1)) (U : Finset (Fin (2*n+1))) (C : Finset (Fin n)) : Prop where
  colours : C.card = 694
  vertices : U.card ≤ 1500
  fresh : Disjoint C (univ.image c)
  endpoints : Disjoint U {u,v}
  path : ∀ j : Fin 100, ∃ P : Fin 696 → Fin (2*n+1), Function.Injective P ∧
    P 0 = u ∧ P 695 = v ∧ (∀ i : Fin 694, P i.castSucc.succ ∈ U) ∧
    Function.Injective (fun i : Fin 695 => nd n hn (P i.castSucc) (P i.succ)) ∧
    univ.image (fun i : Fin 695 => nd n hn (P i.castSucc) (P i.succ)) = insert (c j) C

/-- Endpoints and requested colour lists may vary between the disjoint gadgets. -/
theorem pack {n t : ℕ} (hn : 0 < n) (c : Fin t → (Fin 100 ↪ Fin n))
    (u v : Fin t → Fin (2*n+1)) (huv : ∀ i, u i ≠ v i)
    (room : ∀ i : Fin t, 290300*i.val + 40000 < 2*n+1) :
    ∃ (U : Fin t → Finset (Fin (2*n+1))) (C : Fin t → Finset (Fin n)),
      (∀ i, Supports hn (c i) (u i) (v i) (U i) (C i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j) ∧ Disjoint (C i) (C j)) := by
  classical
  let good (i : Fin t) (a : Finset (Fin (2*n+1)) × Finset (Fin n)) :=
    Supports hn (c i) (u i) (v i) a.1 a.2
  obtain ⟨g, works, separate⟩ := KotzigSwitcher.pack Prod.fst Prod.snd 1500 694 t good (by
    intro i X D hx hd
    obtain ⟨C,U,hC,hD,hU,hX,hP⟩ :=
      KotzigPathAbsorber.absorber hn (c i) (u i) (v i) (huv i) X D (by
        have hi := room i
        omega)
    have hx' : Disjoint U (insert (u i) {v i}) :=
      hX.mono_right (by intro z hz; simp only [mem_insert,mem_singleton] at *; tauto)
    have hxDone : Disjoint U X :=
      hX.mono_right (fun z hz => mem_insert_of_mem (mem_insert_of_mem hz))
    exact ⟨(U,C), ⟨hC,hU,hD.mono_right subset_union_left,hx',hP⟩,
      hU,hC.le,hxDone,hD.mono_right subset_union_right⟩)
  exact ⟨fun i => (g i).1,fun i => (g i).2, fun i => (works i).1, separate⟩

/-- Corollary 5.4 at the paper's floor(n/10⁷) family size. -/
theorem corollary_5_4 {n : ℕ} (hn : 0 < n) (c : Fin 100 ↪ Fin n)
    (u v : Fin (2*n+1)) (huv : u ≠ v) :
    ∃ (U : Fin (n/10000000) → Finset (Fin (2*n+1)))
      (C : Fin (n/10000000) → Finset (Fin n)),
      (∀ i, Supports hn c u v (U i) (C i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j) ∧ Disjoint (C i) (C j)) := by
  apply pack hn (fun _ => c) (fun _ => u) (fun _ => v) (fun _ => huv)
  intro i
  have hi := i.isLt
  omega

#print axioms pack
#print axioms corollary_5_4
end KotzigPathAbsorberFamily
