import research.KotzigReservoirCounts

/-! # Trimming exceptional degrees to obtain a regularized cyclic pair -/
namespace KotzigRegularization
open Finset KotzigHypergraphRound KotzigNibbleStep KotzigCyclicPrescribed KotzigDistributive
open KotzigRegularizedMatching KotzigRainbowNibble KotzigRandomSwitcher

/-- Removing exceptional tagged vertices costs at most two edges per
removed tag at each good source, by bounded codegree. -/
theorem trim {n : ℕ} (hn : 0 < n) (U Z : Finset (Host n)) (D : Finset (Fin n))
    (E : Finset (Host n × Host n)) (rect : E ⊆ U ×ˢ Z) (sep : Disjoint U Z)
    (pal : ∀ e ∈ E, nd n hn e.1 e.2 ∈ D)
    (A B : Finset (Host n)) (C : Finset (Fin n)) (lo hi : ℕ)
    (left : ∀ x ∉ A, (E.filter (fun e => x = e.1)).card ≤ hi)
    (right : ∀ y ∉ B, (E.filter (fun e => y = e.2)).card ≤ hi)
    (col : ∀ d ∉ C, (E.filter (fun e => d = nd n hn e.1 e.2)).card ≤ hi)
    (low : ∀ x ∈ U \ A, lo+2*(A.card+B.card+C.card) ≤ (E.filter (fun e => x = e.1)).card) :
    ∃ (F : Finset (Host n × Host n)), F ⊆ U ×ˢ Z ∧ (∀ e ∈ F, nd n hn e.1 e.2 ∈ D) ∧
      (∀ x, (F.filter (fun e => x = e.1)).card ≤ hi) ∧
      (∀ y, (F.filter (fun e => y = e.2)).card ≤ hi) ∧
      (∀ d, (F.filter (fun e => d = nd n hn e.1 e.2)).card ≤ hi) ∧
      (∀ x ∈ U \ A, lo ≤ (F.filter (fun e => x = e.1)).card) := by
  classical
  let c := nd n hn
  let en := ends c
  let L : Host n ↪ Node (Host n) (Fin n) := Function.Embedding.inl
  let R : Host n ↪ Node (Host n) (Fin n) := Function.Embedding.inl.trans Function.Embedding.inr
  let P : Fin n ↪ Node (Host n) (Fin n) := Function.Embedding.inr.trans Function.Embedding.inr
  let bad := A.map L ∪ B.map R ∪ C.map P
  let F := prune E en bad
  have bs : bad.card ≤ A.card+B.card+C.card := by
    have a := card_union_le (A.map L) (B.map R)
    have b := card_union_le (A.map L ∪ B.map R) (C.map P)
    simp only [card_map] at a b; dsimp only [bad]; omega
  have fs : F ⊆ E := filter_subset _ _
  have rawCap (v : Node (Host n) (Fin n)) (good : v ∉ bad) : (incident E en v).card ≤ hi := by
    rcases v with x|y|d
    · have h : x ∉ A := fun hx => good (mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩)))
      simpa [incident,en,ends] using left x h
    · have h : y ∉ B := fun hy => good (mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨y,hy,rfl⟩)))
      simpa [incident,en,ends] using right y h
    · have h : d ∉ C := fun hd => good (mem_union_right _ (mem_map.mpr ⟨d,hd,rfl⟩))
      simpa [incident,en,ends,c] using col d h
  have cap (v : Node (Host n) (Fin n)) : (incident F en v).card ≤ hi := by
    by_cases hv : v ∉ bad
    · exact (card_le_card (filter_subset_filter _ fs)).trans (rawCap v hv)
    · have eq : incident F en v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨ef,vi⟩ := mem_filter.mp he
        exact (disjoint_left.mp (mem_filter.mp ef).2 vi) (not_not.mp hv)
      simp [eq]
  refine ⟨F,fs.trans rect,fun e he => pal e (fs he),
    fun x => by simpa [incident,en,ends] using cap (.inl x),
    fun y => by simpa [incident,en,ends] using cap (.inr (.inl y)),
    fun d => by simpa [incident,en,ends,c] using cap (.inr (.inr d)),?_⟩
  intro x hx
  have good : L x ∉ bad := by
    simpa [bad,L,R,P,mem_map] using (mem_sdiff.mp hx).2
  have loc := KotzigRegularizedMatching.local_bounds hn U Z sep E rect
  have lower := prune_loss E en bad (L x) 2 (fun v vb =>
    thin E c 2 (by decide) loc.1 loc.2 _ _ (fun eq => good (eq ▸ vb)))
  have src := low x hx
  simp only [incident,en,ends,L,Function.Embedding.inl_apply,mem_insert,Sum.inl.injEq,Sum.inl_ne_inr,
    mem_singleton,or_false] at lower
  change _ ≤ (#(F.filter (fun e => x = e.1))) + bad.card*2 at lower
  omega

end KotzigRegularization
