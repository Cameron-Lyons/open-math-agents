import OMAStatements.S_mo_501642

namespace OMA.S_mo_501642

variable {K I : Type} [LinearOrder K] {M : Ground K I} {H : ℕ → K}


omit [LinearOrder K] in
theorem Ext.trans {c d e : Col K I} (h : Ext e d) (k : Ext d c) : Ext e c :=
  fun a v hv => h a v (k a v hv)

theorem ext_pad (c : Col K I) (a : K) (i : I) : Ext (pad c a i) c := by
  intro x v h
  simp [pad,h]

theorem pad_filled (c : Col K I) (a : K) (i : I) (x : K) (h : x < a) :
    ∃ v, pad c a i x = some v := by
  cases he : c x with
  | none => exact ⟨.inr i,by simp [pad,he,h]⟩
  | some v => exact ⟨v,ext_pad _ _ _ _ _ he⟩

theorem pad_small {c : Col K I} {a x y : K} {i : I} (h : pad c a i x = some (.inl y)) :
    c x = some (.inl y) := by
  unfold pad at h
  split at h
  · cases Option.some.inj h
  · assumption

theorem ext_put {c : Col K I} {a : K} (v : K ⊕ I) (h : c a = none) :
    Ext (put c a v) c := by
  intro x y e
  have hn : x ≠ a := by
    intro he
    subst x
    rw [h] at e
    contradiction
  simp [put,hn,e]

theorem empty_of_bound {c : Col K I} {b x : K} (h : Bounded c b) (hx : b ≤ x) :
    c x = none := by
  cases e : c x with
  | none => rfl
  | some v => exact (not_lt_of_ge hx (h.1 _ _ e)).elim

/-- One bounded extension of d certifies all the finitely many tests. -/
theorem belongs {p : Cut K I} (hH : StrictMono H) (hd : p.d ∈ M.old) (i : I)
    (hs : ∀ x y, p.d x = some (.inl y) → ∀ j, p.n ≤ j → y < H j) :
    Member M H p := by
  refine ⟨hd,?_⟩
  intro l
  refine ⟨pad p.d (H l) i,M.pad _ hd _ _,ext_pad _ _ _,?_⟩
  intro j hn hj x hx
  refine ⟨pad_filled _ _ _ _ (hx.trans (hH hj)),?_⟩
  intro y hy
  exact hs x y (pad_small hy) j hn

theorem Apart.symm {p q : Cut K I} (h : Apart H p q) : Apart H q p := by
  obtain ⟨l,h⟩ := h
  refine ⟨l,?_⟩
  rintro ⟨d,hq,hp⟩
  exact h ⟨d,hp,hq⟩

theorem collision {p q : Cut K I} {x : K} {a b : K ⊕ I} (hp : p.d x = some a)
    (hq : q.d x = some b) (h : a ≠ b) : Apart H p q := by
  refine ⟨0,?_⟩
  rintro ⟨d,hd,he⟩
  exact h (Option.some.inj ((hd.1 _ _ hp).symm.trans (he.1 _ _ hq)))

theorem later_marker {p q : Cut K I} {n : ℕ} {x : K}
    (hp : p.n ≤ n) (hx : x < H n) (hq : q.d x = some (.inl (H n))) :
    Apart H p q := by
  refine ⟨n+1,?_⟩
  rintro ⟨d,hd,he⟩
  exact (lt_irrefl (H n)) ((hd.2 n hp (Nat.lt_succ_self _) x hx).2 _ (he.1 _ _ hq))

end OMA.S_mo_501642

namespace OMA.S_mo_501642

variable {K I : Type} [LinearOrder K] {M : Ground K I} {H : ℕ → K}


structure Marked (H : ℕ → K) (next : K → K) (i : I) (p : Cut K I) (b : K) (n : ℕ) :
    Prop where
  len : p.n = n + 1
  low : b < H n
  mark : p.d b = some (.inl (H n))
  tag : p.d (next b) = some (.inr i)
  before : ∀ x < b, ∃ v, p.d x = some v ∧ v ≠ .inl (H n)

theorem make_cut (hH : StrictMono H) (cof : ∀ a, ∃ n, a < H n)
    {next : K → K} (hnx : ∀ b, b < next b)
    {c : Col K I} (hc : c ∈ M.old) (i : I) :
    ∃ (p : Cut K I) (b : K) (n : ℕ), Member M H p ∧ Ext p.d c ∧ Marked H next i p b n := by
  obtain ⟨b,hb⟩ := M.bounded c hc
  obtain ⟨n,hn⟩ := cof (next b)
  have lt := hnx b
  have low := lt.trans hn
  let f := pad c b i
  let g := put f b (.inl (H n))
  let d := put g (next b) (.inr i)
  have hf : f ∈ M.old := M.pad _ hc _ _
  have hg : g ∈ M.old := M.put _ hf _ _
  have hd : d ∈ M.old := M.put _ hg _ _
  have hem (x) (hx : b ≤ x) : f x = none := by
    simp [f,pad,not_lt_of_ge hx,empty_of_bound hb hx]
  have eg : Ext g f := ext_put _ (hem b le_rfl)
  have ed : Ext d g := ext_put _ (by simp [g,put,lt.ne',hem _ lt.le])
  have hmark : d b = some (.inl (H n)) := ed _ _ (by simp [g,put])
  have htag : d (next b) = some (.inr i) := by simp [d,put]
  let p : Cut K I := ⟨d,n+1⟩
  refine ⟨p,b,n,belongs hH hd i ?_,ed.trans (eg.trans (ext_pad _ _ _)),
    ⟨rfl,low,hmark,htag,?_⟩⟩
  · intro x y hy j hj
    change d x = _ at hy
    have hl : H n < H j := hH hj
    by_cases h : x = next b
    · subst x
      cases Option.some.inj (htag.symm.trans hy)
    by_cases e : x = b
    · subst x
      have he : H n = y := Sum.inl.inj (Option.some.inj (hmark.symm.trans hy))
      exact he ▸ hl
    have h' : f x = some (.inl y) := by simpa [d,g,put,h,e] using hy
    exact ((hb.2 _ _ (pad_small h')).trans low).trans hl
  · intro x hx
    obtain ⟨v,hv⟩ := pad_filled c b i x hx
    refine ⟨v,ed _ _ (eg _ _ hv),?_⟩
    rintro rfl
    exact (not_lt_of_ge low.le) (hb.2 _ _ (pad_small hv))

theorem shorter_base {next : K → K} {i j : I} {p q : Cut K I} {a b : K} {n : ℕ}
    (hp : Marked H next i p a n) (hq : Marked H next j q b n) (h : a < b) :
    Apart H p q := by
  obtain ⟨v,he,hv⟩ := hq.before a h
  exact collision hp.mark he hv.symm

theorem different {next : K → K} {i j : I} {p q : Cut K I} {a b : K} {n m : ℕ}
    (hp : Marked H next i p a n) (hq : Marked H next j q b m) (hij : i ≠ j) :
    Apart H p q := by
  rcases lt_trichotomy n m with h | rfl | h
  · exact later_marker (hp.len.le.trans h) hq.low hq.mark
  · rcases lt_trichotomy a b with h | rfl | h
    · exact shorter_base hp hq h
    · exact collision hp.tag hq.tag (fun e => hij (Sum.inr.inj e))
    · exact (shorter_base hq hp h).symm
  · exact (later_marker (hq.len.le.trans h) hp.low hp.mark).symm

end OMA.S_mo_501642

open OMA.S_mo_501642

theorem OMA.solution : type_of% @OMA.S_mo_501642.main := by
  intro K I _ _ M H hH cof c hc
  choose next hnx using fun a : K => exists_gt a
  choose p b n hm he hmark using fun i => make_cut hH cof hnx (hc i) i
  exact ⟨p,fun i => ⟨hm i,he i⟩,fun i j h => different (hmark i) (hmark j) h⟩
