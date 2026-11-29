import research.KotzigRobustGraph

/-! # Relabel the robust matching template by actual reservoir colours
Montgomery–Pokrovskiy–Sudakov Lemma 4.3, Property J3. Unused flexible slots
may be dummy vertices, so no further colours are required in the host. -/
namespace KotzigPalette
open Finset KotzigRobustGraph KotzigTemplate

theorem assign {K : Type*} [DecidableEq K] {h k : ℕ} (hh : 0 < h) (D C : Finset K)
    (dis : Disjoint D C) (ds : D.card + k = 3*h) (ks : k ≤ C.card) (cs : C.card ≤ h) :
    ∃ req : Fin (3*h) → Finset K,
      (∀ i, (req i).Nonempty ∧ req i ⊆ D ∪ C ∧ (req i).card ≤ 100) ∧
      ∀ F ⊆ C, F.card = k → ∃ sel : Fin (3*h) ↪ K, (∀ i, sel i ∈ req i) ∧ univ.image sel = D ∪ F := by
  classical
  obtain ⟨Y,yD,ys⟩ := exists_subset_card_eq (show 2*h ≤ D.card by omega)
  let reserved := D ∪ C
  let W := reserved \ Y
  have yr : Y ⊆ reserved := yD.trans subset_union_left
  have wsize : W.card ≤ 2*h := by
    have h1 := card_sdiff_add_card_eq_card yr
    have h2 : reserved.card = D.card+C.card := card_union_of_disjoint dis
    change W.card + Y.card = reserved.card at h1
    omega
  let base : Y ≃ Base h := Fintype.equivOfCardEq (by simp [Base,ys])
  obtain ⟨flex⟩ : Nonempty (W ↪ Base h) := Function.Embedding.nonempty_of_card_le (by simpa [Base] using wsize)
  let ix : Fin (3*h) ≃ Left h := (Fintype.equivFinOfCardEq (by simp [Left])).symm
  let label (d : K) : Right h := if hy : d ∈ Y then (false,base ⟨d,hy⟩) else
    if hw : d ∈ W then (true,flex ⟨d,hw⟩) else (false,(0,⟨0,hh⟩))
  have wlab {d} (hd : d ∈ W) : label d = (true,flex ⟨d,hd⟩) := by simp [label,(mem_sdiff.mp hd).2,hd]
  have ylab {d} (hd : d ∈ Y) : label d = (false,base ⟨d,hd⟩) := by simp [label,hd]
  have linj : Set.InjOn label reserved := by
    intro a ha b hb eq
    by_cases ay : a ∈ Y <;> by_cases by' : b ∈ Y
    · rw [ylab ay,ylab by'] at eq; exact congrArg Subtype.val (base.injective (congrArg Prod.snd eq))
    · rw [ylab ay,wlab (mem_sdiff.mpr ⟨hb,by'⟩)] at eq; cases eq
    · rw [wlab (mem_sdiff.mpr ⟨ha,ay⟩),ylab by'] at eq; cases eq
    · rw [wlab (mem_sdiff.mpr ⟨ha,ay⟩),wlab (mem_sdiff.mpr ⟨hb,by'⟩)] at eq
      exact congrArg Subtype.val (flex.injective (congrArg Prod.snd eq))
  obtain ⟨E,degs,_,robust⟩ := exists_robust_graph h hh
  let req (i : Fin (3*h)) := reserved.filter (fun d => E (ix i) (label d))
  have size (i) : (req i).card ≤ 100 := by
    have cover : (req i).image label ⊆ nbr E {ix i} univ := by
      intro v hv; obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
      exact mem_nbr.mpr ⟨mem_univ _,ix i,mem_singleton_self _,(mem_filter.mp hd).2⟩
    rw [← card_image_of_injOn (linj.mono (show ↑(req i) ⊆ (reserved:Set K) from filter_subset _ _))]
    exact (card_le_card cover).trans (degs _)
  have route (F : Finset K) (fc : F ⊆ C) (fs : F.card = k) :
      ∃ sel : Fin (3*h) ↪ K, (∀ i, sel i ∈ req i) ∧ univ.image sel = D ∪ F := by
    let pal := D ∪ F
    have pr : pal ⊆ reserved := union_subset_union_right fc
    have yp : Y ⊆ pal := yD.trans subset_union_left
    let W' := pal \ Y
    have wsub : W' ⊆ W := fun _ hm => mem_sdiff.mpr ⟨pr (mem_sdiff.mp hm).1,(mem_sdiff.mp hm).2⟩
    have ws : W'.card = h := by
      have u := card_sdiff_add_card_eq_card yp
      have pc : pal.card = D.card + F.card := card_union_of_disjoint (dis.mono_right fc)
      change W'.card + Y.card = pal.card at u
      omega
    let select := W'.image label
    have right : select ⊆ univ.map (KotzigRobustGraph.target true) := by
      intro v hv; obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
      rw [wlab (wsub hd)]
      exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
    have sc : select.card = h := (card_image_of_injOn (linj.mono (show (W' : Set K) ⊆ reserved from
      wsub.trans sdiff_subset))).trans ws
    have yall : Y.image label = univ.map (KotzigRobustGraph.target false) := by
      ext v
      constructor
      · intro hv; obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
        rw [ylab hd]; exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
      · intro hv; obtain ⟨i,_,rfl⟩ := mem_map.mp hv
        let d := base.symm i
        exact mem_image.mpr ⟨d.val,d.property,by rw [ylab d.property]; change (false,base (base.symm i)) = (false,i); simp⟩
    have fill : pal.image label = univ.map (KotzigRobustGraph.target false) ∪ select := by
      have e : Y ∪ W' = pal := union_sdiff_of_subset yp
      rw [← yall,← image_union,e]
    obtain ⟨f,ef,full⟩ := robust select right sc
    have pick (i : Fin (3*h)) : ∃ d ∈ pal, label d = f (ix i) := by
      apply mem_image.mp
      rw [fill,← full]
      exact mem_image_of_mem _ (mem_univ _)
    choose c cp cv using pick
    have ci : Function.Injective c := by
      intro i j eq
      exact ix.injective (f.injective ((cv i).symm.trans ((congrArg label eq).trans (cv j))))
    refine ⟨⟨c,ci⟩,fun i => mem_filter.mpr ⟨pr (cp i),cv i ▸ ef (ix i)⟩,?_⟩
    apply eq_of_subset_of_card_le
    · intro d hd; obtain ⟨i,_,rfl⟩ := mem_image.mp hd; exact cp i
    · change (D ∪ F).card ≤ (univ.image c).card
      rw [card_union_of_disjoint (dis.mono_right fc),fs,card_image_of_injective _ ci]
      simp [ds]
  obtain ⟨F,hf,fs⟩ := exists_subset_card_eq ks
  obtain ⟨sel,mm,_⟩ := route F hf fs
  exact ⟨req,fun i => ⟨⟨_,mm i⟩,filter_subset _ _,size i⟩,route⟩

end KotzigPalette
