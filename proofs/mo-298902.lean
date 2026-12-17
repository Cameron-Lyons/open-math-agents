import OMAStatements.S_mo_298902

namespace OMA.S_mo_298902

variable {O T : Type} [LinearOrder O] [PartialOrder T]
  {h : T → O} {c : O → ℕ} {m n : ℕ} {δ : O} {p q : Cond O T}


open Filter

/-- For a given slot in a long sequence of tuples, the cones selected
by an ultrafilter form a chain. If the chain contains a short node, it
has bounded height. -/
theorem cone_bound (tree : Tree h) (u : Ultrafilter O) (x : O → T) (a : O) :
    ∃ γ, ∀ t, Short h t → γ < h t → ∀ᶠ α in (u : Filter O), ¬ t ≤ x α := by
  let A := {t | {α | t ≤ x α} ∈ u}
  have line (r) (hr : r ∈ A) (s) (hs : s ∈ A) : r ≤ s ∨ s ≤ r := by
    have r' : ∀ᶠ α in (u : Filter O), r ≤ x α := hr
    have s' : ∀ᶠ α in (u : Filter O), s ≤ x α := hs
    obtain ⟨α,ha,hb⟩ := (r'.and s').exists
    exact tree.line _ _ _ ha hb
  obtain ⟨γ,hγ⟩ : ∃ γ, ∀ t ∈ A, Short h t → h t ≤ γ := by
    by_cases e : ∃ t ∈ A, Short h t
    · obtain ⟨t,ht,hshort⟩ := e
      obtain ⟨γ,hg⟩ := hshort A ht line
      exact ⟨γ,fun r hr _ => hg (Set.mem_image_of_mem h hr)⟩
    · exact ⟨a,fun r hr e' => (e ⟨r,hr,e'⟩).elim⟩
  refine ⟨γ,?_⟩
  intro t hs ht
  have he : {α | t ≤ x α} ∉ u := fun e => (not_lt_of_ge (hγ t e hs)) ht
  exact Ultrafilter.compl_mem_iff_notMem.mpr he

theorem escape (tree : Tree h) {D : Set (Cond O T)} {a : Cond O T} (δ : O)
    (hD : ∀ α, High h D a n α) : ∃ γ, Bound h D a n γ := by
  let : Nonempty O := ⟨δ⟩
  choose f hf hα using hD
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter O)
  choose g hg using fun i => cone_bound tree u (fun α => (f α i).x) δ
  obtain ⟨γ,hγ⟩ := (Set.finite_range g).bddAbove
  refine ⟨γ,?_⟩
  intro R hR ht
  have ev : ∀ᶠ α in (u : Filter O), Avoids h (f α) R := by
    unfold Avoids
    apply (eventually_all_finite hR).mpr
    intro t htr
    apply eventually_all.mpr
    intro i
    have high := (eventually_ge_atTop (h t)).filter_mono hu
    have e := hg i t (ht t htr).1
      (lt_of_le_of_lt (hγ (Set.mem_range_self i)) (ht t htr).2)
    exact (high.mono (fun α he => he.trans (hα α i))).and e
  obtain ⟨α,e⟩ := ev.exists
  exact ⟨f α,hf α,e⟩

end OMA.S_mo_298902

namespace OMA.S_mo_298902

variable {O T : Type} [LinearOrder O] [PartialOrder T]
  {h : T → O} {c : O → ℕ} {m n : ℕ} {δ : O} {p q : Cond O T}


def Exits (h : T → O) (δ : O) (x : T) : Prop :=
  ∀ γ < δ, ∃ t ≤ x, Short h t ∧ γ < h t ∧ h t < δ

def Safe (h : T → O) (δ : O) (p : Cond O T) : Prop :=
  ∀ a ∈ p, δ ≤ h a.x → (∃ v < δ, a.v = some v) → Exits h δ a.x

theorem between {α : O} (hδ : LimitPt δ) (hα : α < δ) :
    ∃ β, α < β ∧ β < δ := by
  obtain ⟨β,hβ,h⟩ := hδ {α} (Set.finite_singleton _) (by simpa)
  exact ⟨β,h α rfl,hβ⟩

theorem exits_none (tree : Tree h) (hs : ∀ t, Short h t) (hδ : LimitPt δ)
    (p : Cond O T) : Safe h δ p := by
  intro a _ ha _ γ hγ
  obtain ⟨β,hb,hb'⟩ := between hδ hγ
  obtain ⟨t,ht,e⟩ := tree.pred a.x β (lt_of_lt_of_le hb' ha)
  exact ⟨t,ht,hs t,e.symm ▸ hb,e.symm ▸ hb'⟩

theorem exits_off (tree : Tree h) {b : O → T} (hb : Branch h b)
    (one : ∀ t, ¬ Short h t → t = b (h t)) (hδ : LimitPt δ)
    {x : T} (hx : δ ≤ h x) (hoff : ¬ b δ ≤ x) : Exits h δ x := by
  intro γ hγ
  obtain ⟨y,hy,hn⟩ : ∃ y < b δ, ¬ y ≤ x := by
    by_contra! h
    apply hoff
    exact tree.normal (b δ) x (by rwa [hb.2]) (by rwa [hb.2]) h
  have he : h y < δ := by simpa [hb.2] using tree.mono hy
  obtain ⟨β,hβ,hlt⟩ := between hδ (max_lt hγ he)
  obtain ⟨t,ht,et⟩ := tree.pred x β (lt_of_lt_of_le hlt hx)
  refine ⟨t,ht,?_,by rw [et];exact (max_lt_iff.mp hβ).1,by rwa [et]⟩
  by_contra e
  have ht' := (one t e).trans (congrArg b et)
  have htb : t ≤ b δ := ht'.le.trans (hb.1 hlt.le)
  rcases tree.line y t (b δ) hy.le htb with e' | e'
  · exact hn (e'.trans ht)
  · have f := tree.mono.monotone e'
    rw [et] at f
    exact (not_lt_of_ge f) (max_lt_iff.mp hβ).2

def Barriers (m : ℕ) (x : T) : Cond O T := Set.range (fun j : Fin m => Mark.mk j.val x none)

theorem add_barriers {b : O → T} (hb : Branch h b) (tree : Tree h) (hδ : LimitPt δ)
    (hc : m ≤ c δ) (hp : Valid h c m p) (hl : Low h δ p) :
    Valid h c m (p ∪ Barriers m (b δ)) := by
  refine ⟨hp.1.union (Set.finite_range _),?_,?_⟩
  · rintro a (ha | ⟨j,rfl⟩)
    · exact hp.2.1 a ha
    · change Allowed _ _ _ (Mark.mk j.val (b δ) none)
      simp only [Allowed,hb.2]
      exact ⟨j.isLt,hδ,fun _ => (lt_of_lt_of_le j.isLt hc).ne',fun _ e => by cases e⟩
  · rintro a ha d (hd | ⟨j,rfl⟩)
    · rcases ha with ha | ⟨i,rfl⟩
      · exact hp.2.2 a ha d hd
      · intro _ e
        have he : h (b δ) ≤ h d.x := tree.mono.monotone e
        rw [hb.2] at he
        exact ((not_lt_of_ge he) (hl d hd)).elim
    · intro _ _ _ e
      cases e

theorem guards {b : O → T} (hb : Branch h b) (tree : Tree h)
    (one : ∀ t, ¬ Short h t → t = b (h t)) (hδ : LimitPt δ)
    (hq : Valid h c m q) (hsub : Barriers m (b δ) ⊆ q) : Safe h δ q := by
  rintro a ha hhi ⟨v,hv,he⟩
  apply exits_off tree hb one hδ hhi
  intro e
  have hh : Mark.mk a.i (b δ) none ∈ q :=
    hsub ⟨⟨a.i,(hq.2.1 _ ha).1⟩,rfl⟩
  have hf : h (b δ) ≤ v := (hq.2.2 _ hh _ ha rfl e v he).1 rfl
  rw [hb.2] at hf
  exact (not_lt_of_ge hf) hv

end OMA.S_mo_298902

namespace OMA.S_mo_298902

variable {O T : Type} [LinearOrder O] [PartialOrder T]
  {h : T → O} {c : O → ℕ} {m n : ℕ} {δ : O} {p q : Cond O T}


theorem enumerate {X : Type} {s : Set X} (h : s.Finite) :
    ∃ n, ∃ f : Fin n → X, s = Set.range f := by
  let : Finite s := h.to_subtype
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨n,fun i => (e.symm i).val,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨e ⟨x,hx⟩,by simp⟩
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property

def Bottom (h : T → O) (δ : O) (p : Cond O T) : Cond O T :=
  {a ∈ p | h a.x < δ}

def Risk (h : T → O) (δ : O) (p : Cond O T) : Cond O T :=
  {a ∈ p | δ ≤ h a.x ∧ ∃ v < δ, a.v = some v}

theorem roots (hp : p.Finite) (hs : Safe h δ p) {γ : O} (hg : γ < δ) :
    ∃ R : Set T, R.Finite ∧ (∀ t ∈ R, Short h t ∧ γ < h t) ∧
      (∀ t ∈ R, h t < δ) ∧ ∀ a ∈ Risk h δ p, ∃ t ∈ R, t ≤ a.x := by
  let Y := Risk h δ p
  have sm : Y.Finite := hp.subset fun _ ha => ha.1
  have req (a : Y) : ∃ t ≤ a.val.x, Short h t ∧ γ < h t ∧ h t < δ :=
    hs a.val a.property.1 a.property.2.1 a.property.2.2 γ hg
  choose f hf he hb hc using req
  let : Finite Y := sm.to_subtype
  refine ⟨Set.range f,Set.finite_range _,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨he a,hb a⟩
  · rintro _ ⟨a,rfl⟩
    exact hc a
  · intro a ha
    exact ⟨f ⟨a,ha⟩,Set.mem_range_self _,hf _⟩

omit [PartialOrder T] in
theorem split_high (hp : p.Finite) (h : T → O) (δ : O) :
    ∃ n, ∃ f : Fin n → Mark O T,
      Bottom h δ p ∪ Set.range f = p ∧ ∀ i, δ ≤ h (f i).x := by
  let Y := {a ∈ p | δ ≤ h a.x}
  have hs : Y.Finite := hp.subset fun _ ha => ha.1
  obtain ⟨n,f,e⟩ := enumerate hs
  refine ⟨n,f,?_,?_⟩
  · rw [← e]
    ext x
    exact ⟨fun hx => hx.elim And.left And.left,fun hx =>
      (lt_or_ge (h x.x) δ).elim (fun l => Or.inl ⟨hx,l⟩) (fun l => Or.inr ⟨hx,l⟩)⟩
  · intro i
    have he : f i ∈ Y := e.symm ▸ Set.mem_range_self i
    exact he.2

/-- Reflect the tuple of high marks back down, avoiding one exit
cone for each potentially conflicting mark. -/
theorem reflect_down (tree : Tree h) {D : Set (Cond O T)} (hr : Reflects h δ D)
    (hp : Valid h c m p) (hd : p ∈ D) (hs : Safe h δ p) :
    ∃ q ∈ D, Bottom h δ p ⊆ q ∧ Low h δ q ∧
      ∀ b ∈ q, b ∉ p → ∀ a ∈ Risk h δ p, ¬ b.x ≤ a.x := by
  let z := Bottom h δ p
  have hz : z.Finite := hp.1.subset fun _ h => h.1
  have hl : Low h δ z := fun _ h => h.2
  have hv : ∀ x ∈ z, ∀ v, x.v = some v → v < δ :=
    fun x hx v e => ((hp.2.1 x hx.1).2.2.2 v e).2.trans hx.2
  obtain ⟨n,f,he,hf⟩ := split_high hp.1 h δ
  have ref := hr z hz hl hv n
  have big : ∀ α, High h D z n α :=
    ref.1 fun _ ha => ⟨f,he.symm ▸ hd,fun i => ha.le.trans (hf i)⟩
  obtain ⟨γ,hg,hbound⟩ := ref.2.1 (escape tree δ big)
  obtain ⟨R,hR,hsh,hlow,hcover⟩ := roots hp.1 hs hg
  obtain ⟨g,hgD,ha,hsmall⟩ := ref.2.2 R hR hlow (hbound R hR hsh)
  refine ⟨_,hgD,fun _ hx => Or.inl hx,?_,?_⟩
  · rintro _ (hb | ⟨i,rfl⟩)
    · exact hb.2
    · exact hsmall i
  · rintro b (hb | ⟨i,rfl⟩) hn a he' hle
    · exact hn hb.1
    obtain ⟨t,ht,hta⟩ := hcover a he'
    obtain ⟨hhi,hno⟩ := ha t ht i
    rcases tree.line _ _ _ hta hle with e | e
    · exact hno e
    · exact hno ((eq_of_le_of_not_lt e (fun k => (not_lt_of_ge hhi) (tree.mono k))).ge)

end OMA.S_mo_298902

namespace OMA.S_mo_298902

variable {O T : Type} [LinearOrder O] [PartialOrder T]
  {h : T → O} {c : O → ℕ} {m n : ℕ} {δ : O} {p q : Cond O T}


theorem Valid.shrink (hp : Valid h c m p) (he : q ⊆ p) : Valid h c m q :=
  ⟨hp.1.subset he,fun a ha => hp.2.1 a (he ha),
    fun a ha b hb => hp.2.2 a (he ha) b (he hb)⟩

theorem compatible (tree : Tree h) (hp : Valid h c m p) (hq : Valid h c m q)
    (hsub : Bottom h δ p ⊆ q) (hl : Low h δ q)
    (exit : ∀ b ∈ q, b ∉ p → ∀ a ∈ Risk h δ p, ¬ b.x ≤ a.x) :
    Valid h c m (p ∪ q) := by
  refine ⟨hp.1.union hq.1,fun a ha => ha.elim (hp.2.1 a) (hq.2.1 a),?_⟩
  rintro a (ha|ha) b (hb|hb)
  · exact hp.2.2 _ ha _ hb
  · intro i e
    have hlt := lt_of_le_of_lt (tree.mono.monotone e) (hl b hb)
    exact hq.2.2 _ (hsub ⟨ha,hlt⟩) _ hb i e
  · by_cases lo : h b.x < δ
    · exact hq.2.2 _ ha _ (hsub ⟨hb,lo⟩)
    by_cases hin : a ∈ p
    · exact hp.2.2 _ hin _ hb
    intro _ e w hw
    have hδ : δ ≤ w := le_of_not_gt (fun hlt =>
      exit a ha hin b ⟨hb,le_of_not_gt lo,w,hlt,hw⟩ e)
    refine ⟨fun _ => ((hl a ha).trans_le hδ).le,?_⟩
    intro v hv
    have hv' := (hq.2.1 a ha).2.2.2 v hv
    have ne : a.x ≠ b.x := fun he => lo (he ▸ hl a ha)
    exact iff_of_false ne ((hv'.2.trans (hl a ha)).trans_le hδ).ne
  · exact hq.2.2 _ ha _ hb

theorem protected_master (tree : Tree h)
    (safe : ∀ r, Valid h c m r → p ⊆ r → Safe h δ r) : Master h c m δ p := by
  intro D hrefl hv hdense q hq hpq
  obtain ⟨r,hr,hqr⟩ := hdense q hq
  have hvr := hv r hr
  obtain ⟨s,hs,hsub,hlow,hexit⟩ :=
    reflect_down tree hrefl hvr hr (safe r hvr (hpq.trans hqr))
  have h := compatible tree hvr (hv s hs) hsub hlow hexit
  exact ⟨s,hs,hlow,h.shrink (Set.union_subset_union hqr Set.Subset.rfl)⟩

theorem outer_master (tree : Tree h) {b : O → T} (hb : Branch h b)
    (one : ∀ t, ¬ Short h t → t = b (h t)) (hδ : LimitPt δ) (hc : m ≤ c δ)
    (hp : Valid h c m p) (hl : Low h δ p) :
    ∃ q, Valid h c m q ∧ p ⊆ q ∧ Master h c m δ q := by
  refine ⟨_,add_barriers hb tree hδ hc hp hl,fun _ he => Or.inl he,?_⟩
  exact protected_master tree fun _ hq hs =>
    guards hb tree one hδ hq (fun _ hh => hs (Or.inr hh))

end OMA.S_mo_298902

namespace OMA.S_mo_298902

variable {O T : Type} [LinearOrder O] [PartialOrder T]
  {h : T → O} {c : O → ℕ} {m n : ℕ} {δ : O} {p q : Cond O T}


theorem assign (tree : Tree h) (hp : Valid h c m p) (x : T) (hl : LimitPt (h x)) (hc : c (h x) < m) :
    ∃ q, Valid h c m q ∧ p ⊆ q ∧ ∃ v, Mark.mk (c (h x)) x (some v) ∈ q := by
  by_cases hx : ∃ v, Mark.mk (c (h x)) x (some v) ∈ p
  · exact ⟨p,hp,Set.Subset.rfl,hx⟩
  let f := fun a : Mark O T => a.v.getD (h a.x)
  let S := {v ∈ f '' p | v < h x}
  have hs : S.Finite := (hp.1.image f).subset fun _ h => h.1
  obtain ⟨v,hv,hbig⟩ := hl S hs fun _ h => h.2
  have fresh (a) (ha : a ∈ p) (w) (hw : a.v = some w) : x ≠ a.x ∧ v ≠ w := by
    constructor
    · intro e
      apply hx
      have e' : Mark.mk (c (h x)) x (some w) = a := by
        rw [e, ((hp.2.1 _ ha).2.2.2 w hw).1,← hw]
      exact ⟨w,e'.symm ▸ ha⟩
    · intro e
      have hfa : f a = v := by simp [f,hw,e]
      exact (lt_irrefl v) (hbig v ⟨⟨a,ha,hfa⟩,hv⟩)
  let z : Mark O T := ⟨c (h x),x,some v⟩
  refine ⟨insert z p,⟨hp.1.insert z,?_,?_⟩,Set.subset_insert _ _,v,Set.mem_insert _ _⟩
  · rintro a (rfl | ha)
    · refine ⟨hc,hl,(fun e => by cases e),?_⟩
      intro w hw
      exact ⟨rfl,(Option.some.inj hw) ▸ hv⟩
    · exact hp.2.1 a ha
  · rintro a (rfl | ha) b (rfl | hb)
    · intro _ _ w hw
      refine ⟨(fun e => by cases e),?_⟩
      intro u hu
      exact iff_of_true rfl (Option.some.inj (hu.symm.trans hw))
    · intro _ _ w hw
      refine ⟨(fun e => by cases e),?_⟩
      intro u hu
      have e : v = u := Option.some.inj hu
      exact iff_of_false (fresh b hb w hw).1 (e ▸ (fresh b hb w hw).2)
    · intro ei le w hw
      have e : v = w := Option.some.inj hw
      constructor
      · intro he
        have heq : a.i = c (h x) := ei
        have ha' : h a.x ≠ h x := fun he' =>
          (hp.2.1 a ha).2.2.1 he (by rw [he',heq])
        have hlt : h a.x < h x := by
          exact lt_of_le_of_ne (tree.mono.monotone le) ha'
        rw [← e]
        exact (hbig _ ⟨⟨a,ha,by simp [f,he]⟩,hlt⟩).le
      · intro u hu
        exact iff_of_false (fresh a ha u hu).1.symm (e ▸ (fresh a ha u hu).2.symm)
    · exact hp.2.2 _ ha _ hb

/-- The inverse of the assignment indexed by (color,value) cannot have
a closure point on the new branch. -/
theorem collapse {b : O → T} (hb : Branch h b) (f : T → O)
    (reg : ∀ x, LimitPt (h x) → f x < h x)
    (inj : ∀ x y, LimitPt (h x) → LimitPt (h y) → x < y →
      c (h x) = c (h y) → f x ≠ f y) : ¬ Regular O := by
  let atPoint := fun (i : ℕ) (α β : O) => LimitPt β ∧ c β = i ∧ f (b β) = α
  have unique (i : ℕ) (α β γ : O) (hβ : atPoint i α β) (hγ : atPoint i α γ)
      (e : β < γ) : False := by
    have he : b β < b γ := lt_of_le_of_ne (hb.1 e.le) fun h' =>
      e.ne (by simpa [hb.2] using congrArg h h')
    have key : c (h (b β)) = c (h (b γ)) := by
      rw [hb.2,hb.2,hβ.2.1,hγ.2.1]
    exact inj _ _ (by rw [hb.2];exact hβ.1) (by rw [hb.2];exact hγ.1)
      he key (hβ.2.2.trans hγ.2.2.symm)
  have inverse (i : ℕ) (α : O) : ∃ v, ∀ β, atPoint i α β → β = v := by
    by_cases he : ∃ β, atPoint i α β
    · obtain ⟨β,hβ⟩ := he
      refine ⟨β,?_⟩
      intro γ hγ
      exact le_antisymm (le_of_not_gt (unique i α β γ hβ hγ))
        (le_of_not_gt (unique i α γ β hγ hβ))
    · exact ⟨α,fun β e => (he ⟨β,e⟩).elim⟩
  choose g hg using inverse
  intro hreg
  obtain ⟨d,hd,e⟩ := hreg g
  have small : f (b d) < d := by
    have h' := reg (b d) (by rw [hb.2];exact hd)
    rwa [hb.2] at h'
  exact (e (c d) _ small).ne' (hg (c d) _ d ⟨hd,rfl,rfl⟩)

end OMA.S_mo_298902

open OMA.S_mo_298902

theorem OMA.solution : type_of% @OMA.S_mo_298902.main := by
  intro O T _ _ h tree c
  refine ⟨fun _ _ hp => assign tree hp,?_,?_,fun _ hb => collapse hb⟩
  · intro hs m δ hδ p _
    exact protected_master tree (fun q _ _ => exits_none tree hs hδ q)
  · intro b hb one m δ hδ hc p hp hl
    exact outer_master tree hb one hδ hc hp hl
