import research.KotzigPathAbsorberData
import research.KotzigPathEntranceCompletion

/-! # A finite one-in-one-hundred path absorber

This is the deterministic 695-edge absorber of MPS Lemma 5.3, with an
explicit finite avoidance gate and at most 1500 possible internal vertices.
-/
namespace KotzigPathAbsorber
open Finset KotzigRandomSwitcher KotzigPathSwitchPacking

set_option maxRecDepth 8192 in
theorem absorber {n : ℕ} (hn : 0 < n) (c : Fin 100 ↪ Fin n)
    (u v : Fin (2*n+1)) (uv : u ≠ v)
    (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (room : 101*X.card+200*D.card+40000 < 2*n+1) :
    ∃ (C : Finset (Fin n)) (U : Finset (Fin (2*n+1))),
      C.card=694 ∧ Disjoint C (univ.image c ∪ D) ∧ U.card ≤ 1500 ∧
      Disjoint U (insert u (insert v X)) ∧
      ∀ j : Fin 100, ∃ P : Fin 696 → Fin (2*n+1), Function.Injective P ∧
        P 0=u ∧ P 695=v ∧ (∀ i : Fin 694, P i.castSucc.succ ∈ U) ∧
        Function.Injective (fun i : Fin 695 => nd n hn (P i.castSucc) (P i.succ)) ∧
        univ.image (fun i : Fin 695 => nd n hn (P i.castSucc) (P i.succ))=insert (c j) C := by
  classical
  obtain ⟨a,y,d,b,G,au,av,ax,ys,ds,edge,b₀,b₁,bs,works,apart⟩ :=
    KotzigPathAbsorberData.prepare hn c u v X D room
  let A := univ.image d
  let B := univ.biUnion (fun i => (G i).palette)
  let W := univ.biUnion (fun i => (G i).vertices)
  let C := A ∪ B
  let raw := insert u (univ.image y ∪ univ.image b ∪ W)
  let U := raw \ {u,v}
  have bf : Disjoint B (univ.image c ∪ D ∪ A) := by
    apply disjoint_left.mpr
    intro z hz hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact disjoint_left.mp (works i).2.2 hi hd
  have af : Disjoint A (univ.image c ∪ D) := by
    apply disjoint_left.mpr
    intro z hz hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact ds i hd
  have cf : Disjoint C (univ.image c ∪ D) :=
    disjoint_union_left.mpr ⟨af,bf.mono_right subset_union_left⟩
  have cc : C.card=694 := by
    have bc := KotzigPathSwitchSelection.common_palette_card G
      (fun i => (works i).1.card) (fun _ _ ne => (apart ne).2)
    dsimp only [C]
    rw [card_union_of_disjoint (bf.mono_right subset_union_right).symm,
      card_image_of_injective _ d.injective,card_univ,Fintype.card_fin]
    dsimp only [B] at *
    omega
  have wc : W.card ≤ 99*12 := by
    simpa only [W,card_univ,Fintype.card_fin] using card_biUnion_le_card_mul
      (univ : Finset (Fin 99)) (fun i => (G i).vertices) 12 (fun i _ => vertices_card (G i))
  have uc : U.card ≤ 1500 := by
    have h₁ := card_image_le (s:=univ) (f:=y)
    have h₂ := card_image_le (s:=univ) (f:=b)
    have h₃ := card_union_le (univ.image y) (univ.image b)
    have h₄ := card_union_le (univ.image y ∪ univ.image b) W
    have h₅ := card_insert_le u (univ.image y ∪ univ.image b ∪ W)
    have h₆ : U.card ≤ raw.card := card_le_card sdiff_subset
    simp only [card_univ,Fintype.card_fin] at h₁ h₂
    dsimp only [raw] at h₆
    omega
  have uf : Disjoint U (insert u (insert v X)) := by
    apply disjoint_left.mpr
    intro z hz hx
    have notpair : z ≠ u ∧ z ≠ v := by
      simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp hz).2
    have zx : z ∈ X := by
      rcases mem_insert.mp hx with h|h
      · exact (notpair.1 h).elim
      rcases mem_insert.mp h with h|h
      · exact (notpair.2 h).elim
      · exact h
    rcases mem_insert.mp (mem_sdiff.mp hz).1 with h|h
    · exact notpair.1 h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact (ys i).2.2.2 zx
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h
        rcases bs i with h|h|h
        · exact ax (h ▸ zx)
        · exact notpair.2 h
        · exact h (mem_union_left _ (mem_union_left _ zx))
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (works i).2.1 hi
        (mem_union_left _ (mem_union_left _ (mem_union_left _ zx)))
  have bclean (i : Fin 100) : b i ≠ u ∧ ∀ j, b i ≠ y j := by
    rcases bs i with h|h|h
    · rw [h]
      exact ⟨au,fun j => (ys j).2.1.symm⟩
    · rw [h]
      exact ⟨uv.symm,fun j => (ys j).2.2.1.symm⟩
    · constructor
      · intro eq
        exact h (mem_union_right _ (mem_singleton.mpr eq))
      · intro j eq
        exact h (mem_union_left _ (mem_union_right _ (eq.symm ▸ mem_image_of_mem y (mem_univ j))))
  have tail_clean (z : Fin (2*n+1)) (hz : z ∈ univ.image b ∪ W) :
      z ≠ u ∧ ∀ j, z ≠ y j := by
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact bclean i
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      constructor
      · intro eq
        exact disjoint_left.mp (works i).2.1 hi
          (mem_union_left _ (mem_union_right _ (mem_singleton.mpr eq)))
      · intro j eq
        exact disjoint_left.mp (works i).2.1 hi
          (mem_union_left _ (mem_union_left _ (mem_union_right _
            (eq.symm ▸ mem_image_of_mem y (mem_univ j)))))
  refine ⟨C,U,cc,cf,uc,uf,?_⟩
  intro j
  obtain ⟨R,ri,r₀,r₁,rs,rr,rc⟩ := KotzigPathSwitchSelection.chain hn b d G
    (fun i => (works i).1)
    (fun i => (works i).2.1.mono_right subset_union_right)
    (fun i => (works i).2.2.mono_right subset_union_right) apart j
  have da : d j ∈ A := mem_image_of_mem d (mem_univ j)
  have db : d j ∉ B := fun h => disjoint_left.mp bf h (mem_union_right _ da)
  have cj : c j ∉ B ∪ A := by
    intro h
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp bf h
        (mem_union_left _ (mem_union_left _ (mem_image_of_mem c (mem_univ j))))
    · exact disjoint_left.mp af h (mem_union_left _ (mem_image_of_mem c (mem_univ j)))
  obtain ⟨P,pi,p₀,p₁,ps,pr,pc⟩ := KotzigPathEntranceCompletion.complete (nd n hn) u (y j) a v R
    ri (r₀.trans b₀) (r₁.trans b₁) (ys j).1.symm (ys j).2.1 au.symm
    (fun i => ⟨(tail_clean _ (rs i)).1,(tail_clean _ (rs i)).2 j⟩)
    (c j) (d j) B A da db cj (edge j).1 (edge j).2 rr rc
  refine ⟨P,pi,p₀,p₁,?_,pr,?_⟩
  · intro i
    have pu : P i.castSucc.succ ≠ u := by
      intro eq
      have h := congrArg Fin.val (pi (eq.trans p₀.symm))
      simp at h
    have pv : P i.castSucc.succ ≠ v := by
      intro eq
      have h := congrArg Fin.val (pi (eq.trans p₁.symm))
      simp only [Fin.val_succ,Fin.val_castSucc,Fin.val_last] at h
      omega
    apply mem_sdiff.mpr
    constructor
    · rcases ps i.castSucc.succ with h|h|⟨s,h⟩
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _
          (h.symm ▸ mem_image_of_mem y (mem_univ j))))
      · have mem := rs s
        rw [← h] at mem
        rcases mem_union.mp mem with mem|mem
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ mem))
        · exact mem_insert_of_mem (mem_union_right _ mem)
    · simpa only [mem_insert,mem_singleton,not_or] using And.intro pu pv
  · simpa only [C,union_comm] using pc

end KotzigPathAbsorber
