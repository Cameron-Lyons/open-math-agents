import OMAStatements.S_mo_492637

/-! MathOverflow 492637, Tri. Lean proof contributed by @Cameron-Lyons. -/


open Finset OMA.S_mo_492637
open scoped Classical

private def OneDeletion {V : Type} [DecidableEq V] (s t : Finset V) : Prop :=
  ∃ x ∈ s, s.erase x = t

private lemma deleting {V C : Type} [DecidableEq V] {f : V → C} {s : Finset V}
    (hs : Meets f s) (x : V) :
    ¬Meets f (s.erase x) ↔ ∀ y ∈ s, f y = f x → y = x := by
  constructor
  · intro h y hy he
    by_contra hne
    apply h
    intro c
    obtain ⟨z, hz, rfl⟩ := hs c
    by_cases hz' : z = x
    · subst z
      exact ⟨y, mem_erase.mpr ⟨hne, hy⟩, he⟩
    · exact ⟨z, mem_erase.mpr ⟨hz', hz⟩, rfl⟩
  · intro h hh
    obtain ⟨y,hy,he⟩ := hh (f x)
    exact (mem_erase.mp hy).1 (h y (mem_erase.mp hy).2 he)

private lemma degrees {V C : Type} [Fintype C] [DecidableEq V]
    {f : V → C} {F : Finset (Finset V)} {s : Finset V} (hs : s ∈ F) (hits : Meets f s)
    (hk : Fintype.card C < s.card) :
    s.card - Fintype.card C + 1 ≤ ((restrictedShadow f F).bipartiteAbove OneDeletion s).card ∧
    ((∃ c₀, ∀ x y, f x = f y → f x ≠ c₀ → x = y) →
      ((restrictedShadow f F).bipartiteAbove OneDeletion s).card = s.card - Fintype.card C + 1) := by
  classical
  let good := s.filter fun x => Meets f (s.erase x)
  let bad := s.filter fun x => ¬Meets f (s.erase x)
  have count : good.card + bad.card = s.card := s.card_filter_add_card_filter_not _
  have uniq {x} (hx : x ∈ bad) := (deleting hits x).mp (mem_filter.mp hx).2
  have inj : Set.InjOn f bad := fun x hx y hy he => uniq hy x (mem_filter.mp hx).1 he
  have cardImg := card_image_of_injOn inj
  have omitted : bad.image f ≠ univ := by
    intro h
    have sub : s ⊆ bad := by
      intro x hx
      obtain ⟨y,hy,he⟩ := mem_image.mp (show f x ∈ bad.image f by simp [h])
      exact (uniq hy x hx he.symm) ▸ hy
    have := card_le_card sub
    rw [h, card_univ] at cardImg
    omega
  have small : bad.card < Fintype.card C := by
    rw [← cardImg, ← card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr omitted)
  have above : ((restrictedShadow f F).bipartiteAbove OneDeletion s).card = good.card := by
    rw [← card_image_of_injOn (f := s.erase) (s := good) (s.erase_injOn.mono (filter_subset _ _))]
    congr 1
    ext t
    constructor
    · rintro ht
      obtain ⟨ht,x,hx,rfl⟩ := mem_filter.mp ht
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,(mem_filter.mp ht).2⟩,rfl⟩
    · intro ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨erase_mem_shadow hs hx, hm⟩, x,hx,rfl⟩
  rw [above]
  refine ⟨by omega, ?_⟩
  rintro ⟨c₀,hc⟩
  have incl : univ.erase c₀ ⊆ bad.image f := by
    intro c hc'
    obtain ⟨x,hx,hf⟩ := hits c
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(deleting hits x).mpr ?_⟩,hf⟩
    exact fun y _ he => hc y x he (he.trans hf ▸ (mem_erase.mp hc').1)
  have h := card_le_card incl
  rw [cardImg, card_erase_of_mem (mem_univ c₀), card_univ] at h
  omega

private lemma sparseBound {V C : Type} [Fintype C] [DecidableEq V] {f : V → C}
    (k : ℕ) (hk : Fintype.card C < k) (F : Finset (Finset V))
    (hF : ∀ s ∈ F, s.card = k ∧ Meets f s) :
    F.card * (k - Fintype.card C + 1) ≤ (restrictedShadow f F).card + F.card.choose 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert s F hs ih =>
    have old (u) (hu : u ∈ F) := hF u (mem_insert_of_mem hu)
    obtain ⟨hsk,hsm⟩ := hF s (mem_insert_self s F)
    have prev := ih old
    let A := restrictedShadow f {s}
    let B := restrictedShadow f F
    have one := (degrees (F := {s}) (mem_singleton_self s) hsm (hsk ▸ hk)).1
    have one' : k - Fintype.card C + 1 ≤ A.card := by
      rw [← hsk]
      exact one.trans (card_le_card (filter_subset _ _))
    have overlap : (A ∩ B).card ≤ F.card := by
      apply le_trans _ (card_image_le (s := F) (f := fun u => s ∩ u))
      apply card_le_card
      intro t ht
      obtain ⟨u, hu, htu, huCard⟩ := mem_shadow_iff_exists_mem_card_add_one.mp
        (mem_filter.mp (mem_inter.mp ht).2).1
      obtain ⟨s', hs', hts, hsCard⟩ := mem_shadow_iff_exists_mem_card_add_one.mp
        (mem_filter.mp (mem_inter.mp ht).1).1
      obtain rfl := mem_singleton.mp hs'
      refine mem_image.mpr ⟨u,hu,(eq_of_subset_of_card_le (subset_inter hts htu) ?_).symm⟩
      have hn : ¬ s' ⊆ u := by
        intro h
        exact hs (eq_of_subset_of_card_le h ((old u hu).1.trans hsk.symm).le ▸ hu)
      have hlt := card_lt_card (show s' ∩ u ⊂ s' from
        Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun he => hn (he ▸ inter_subset_right)⟩)
      omega
    have join : A ∪ B = restrictedShadow f (insert s F) := by
      ext t
      simp only [A, B, restrictedShadow, mem_union, mem_filter,
        mem_shadow_iff_exists_mem_card_add_one, mem_singleton, mem_insert]
      aesop
    have count := card_union_add_card_inter A B
    rw [join] at count
    change _ ≤ B.card + _ at prev
    rw [card_insert_of_notMem hs, Nat.add_mul, Nat.one_mul, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    norm_num only [Nat.reduceAdd]
    omega

private lemma cofaces {V C : Type} [Fintype V] [DecidableEq V] {f : V → C}
    {F : Finset (Finset V)} {k : ℕ} {t : Finset V} (ht : Meets f t) (hsize : t.card + 1 = k) :
    (F.bipartiteBelow OneDeletion t).card ≤ Fintype.card V - t.card ∧
    ((∀ s : Finset V, s.card = k → Meets f s → s ∈ F) →
      (F.bipartiteBelow OneDeletion t).card = Fintype.card V - t.card) := by
  classical
  let all := tᶜ.image (fun x => insert x t)
  have size : all.card = Fintype.card V - t.card := by
    rw [show all.card = tᶜ.card from card_image_of_injOn t.insert_inj_on', card_compl]
  have sub : F.bipartiteBelow OneDeletion t ⊆ all := by
    intro s hs
    obtain ⟨_,x,hx,rfl⟩ := mem_filter.mp hs
    exact mem_image.mpr ⟨x, by simp, insert_erase hx⟩
  rw [← size]
  refine ⟨card_le_card sub, fun full => congrArg Finset.card (Subset.antisymm sub ?_)⟩
  intro s hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  have hn : x ∉ t := mem_compl.mp hx
  refine mem_filter.mpr ⟨full _ (by rwa [card_insert_of_notMem hn]) ?_, x, by simp, by simp [hn]⟩
  exact fun c => by obtain ⟨y,hy,he⟩ := ht c; exact ⟨y,mem_insert_of_mem hy,he⟩

theorem OMA.solution : type_of% @OMA.S_mo_492637.main := by
  classical
  intro V C _ _ f _ k F hn hF
  let T := restrictedShadow f F
  have face {t} (ht : t ∈ T) : t.card + 1 = k ∧ Meets f t := by
    obtain ⟨hs,hm⟩ := mem_filter.mp ht
    obtain ⟨s,hs,_,he⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hs
    exact ⟨he.symm.trans (hF s hs).1,hm⟩
  constructor
  · intro eqn
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro t ht
    obtain ⟨htk,hit⟩ := face ht
    have h : t.image f = univ := eq_univ_of_forall fun c => mem_image.mpr (hit c)
    have := card_image_le (s := t) (f := f)
    rw [h,card_univ] at this
    omega
  · intro hk
    have up (s) (hs : s ∈ F) := degrees hs (hF s hs).2 (by simpa [(hF s hs).1] using hk)
    have dn (t) (ht : t ∈ T) := cofaces (F := F) (face ht).2 (face ht).1
    refine ⟨card_mul_le_card_mul OneDeletion (fun s hs => ?_) (fun t ht => ?_), sparseBound k hk F hF, ?_⟩
    · simpa [(hF s hs).1] using (up s hs).1
    · have := (dn t ht).1
      have := (face ht).1
      change (F.bipartiteBelow OneDeletion t).card ≤ _
      omega
    · intro full mono
      apply card_mul_eq_card_mul OneDeletion
      · intro s hs
        simpa [(hF s hs).1] using (up s hs).2 mono
      · intro t ht
        have := (dn t ht).2 full
        have := (face ht).1
        omega
