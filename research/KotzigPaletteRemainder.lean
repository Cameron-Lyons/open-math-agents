import research.KotzigPalette

/-! Extend the robust matching template to any finite number of slots.
At most two extra slots receive distinct, fixed colours. -/
namespace KotzigPaletteRemainder
open Finset

theorem assign {I K : Type*} [Fintype I] [DecidableEq K] {k : ℕ}
    (D F : Finset K) (df : Disjoint D F) (size : D.card+k = Fintype.card I)
    (ks : k ≤ F.card) (fs : 3*F.card ≤ Fintype.card I) :
    ∃ req : I → Finset K, (∀ i, (req i).card ≤ 100) ∧
      ∀ S ⊆ F, S.card = k → ∃ pick : I ↪ K,
        (∀ i, pick i ∈ req i) ∧ univ.image pick = D ∪ S := by
  classical
  by_cases hk : k = 0
  · subst k
    let e : I ≃ D := Fintype.equivOfCardEq (by simpa using size.symm)
    let pick := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ D))
    refine ⟨fun i => {pick i},fun i => by simp,?_⟩
    intro S _ cardS
    rw [card_eq_zero.mp cardS,union_empty]
    refine ⟨pick,fun i => mem_singleton_self _,?_⟩
    ext d
    constructor
    · rintro hd
      obtain ⟨i,_,rfl⟩ := mem_image.mp hd
      exact (e i).property
    · intro hd
      exact mem_image.mpr ⟨e.symm ⟨d,hd⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let t := Fintype.card I / 3
  have ht : 0 < t := by dsimp [t]; omega
  have nD : 3*t-k ≤ D.card := by dsimp [t]; omega
  obtain ⟨B,bD,bc⟩ := exists_subset_card_eq nD
  let T := D \ B
  have tc : T.card+B.card = D.card := card_sdiff_add_card_eq_card bD
  let e : I ≃ Fin (3*t) ⊕ ↥T := Fintype.equivOfCardEq (by simp; dsimp [t] at *; omega)
  obtain ⟨req,works,route⟩ := KotzigPalette.assign ht B F (df.mono_left bD)
    (by dsimp [t] at *; omega) ks (by dsimp [t]; omega)
  let slots : Fin (3*t) ⊕ ↥T → Finset K := Sum.elim req (fun c => {c.val})
  refine ⟨fun i => slots (e i),?_,?_⟩
  · intro i
    change (slots (e i)).card ≤ 100
    cases eq : e i with
    | inl j => exact (works j).2.2
    | inr c => change card {c.val} ≤ 100; simp
  · intro S sf sc
    obtain ⟨f,fr,fi⟩ := route S sf sc
    have dis : Disjoint (B ∪ S) T := by
      apply disjoint_left.mpr
      intro a ha ht
      rcases mem_union.mp ha with b|s
      · exact (mem_sdiff.mp ht).2 b
      · exact disjoint_left.mp df (mem_sdiff.mp ht).1 (sf s)
    have rangeF j : f j ∈ B ∪ S := fi ▸ mem_image_of_mem f (mem_univ j)
    let fn : Fin (3*t) ⊕ ↥T → K := Sum.elim f Subtype.val
    have inj : Function.Injective fn := by
      rintro (i|a) (j|b) eq
      · exact congrArg Sum.inl (f.injective eq)
      · exact (disjoint_left.mp dis (rangeF i) (show f i ∈ T from (show f i = b.val from eq) ▸ b.property)).elim
      · exact (disjoint_left.mp dis (rangeF j) (show f j ∈ T from (show a.val = f j from eq) ▸ a.property)).elim
      · exact congrArg Sum.inr (Subtype.ext eq)
    let pick := e.toEmbedding.trans (⟨fn,inj⟩ : (Fin (3*t) ⊕ ↥T) ↪ K)
    refine ⟨pick,?_,?_⟩
    · intro i
      change fn (e i) ∈ slots (e i)
      cases e i with
      | inl j => exact fr j
      | inr a => exact mem_singleton_self _
    · ext a
      constructor
      · intro ha
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        change fn (e i) ∈ D ∪ S
        cases e i with
        | inl j => exact (union_subset_union bD subset_rfl) (rangeF j)
        | inr a => exact mem_union_left _ (mem_sdiff.mp a.property).1
      · intro ha
        have cover : a ∈ B ∪ S ∨ a ∈ T := by
          rcases mem_union.mp ha with d|s
          · by_cases b : a ∈ B
            · exact Or.inl (mem_union_left _ b)
            · exact Or.inr (mem_sdiff.mpr ⟨d,b⟩)
          · exact Or.inl (mem_union_right _ s)
        have add (j) (hit : fn j = a) : a ∈ univ.image pick :=
          mem_image.mpr ⟨e.symm j,mem_univ _,(congrArg fn (e.apply_symm_apply j)).trans hit⟩
        rcases cover with h|h
        · rw [← fi] at h
          obtain ⟨j,_,hj⟩ := mem_image.mp h
          exact add (.inl j) hj
        · exact add (.inr ⟨a,h⟩) rfl

#print axioms assign
end KotzigPaletteRemainder
