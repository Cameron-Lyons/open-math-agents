import OMAStatements.S_mo_509789

namespace OMA.S_mo_509789

variable {R : Type} [LinearOrder R] {P : Type}


def mark (d : R) (n : ℕ) : Label R := ↑(toLex (d, n))

theorem mark_lt_mark {d : R} {n m : ℕ} (h : n < m) : mark d n < mark d m :=
  WithTop.coe_lt_coe.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩))

theorem mark_le_mark {d : R} {n m : ℕ} (h : n ≤ m) : mark d n ≤ mark d m :=
  WithTop.coe_le_coe.mpr (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, h⟩))

theorem mark_lt_cut {d e : R} (h : d < e) (n : ℕ) : mark d n < cut e :=
  WithTop.coe_lt_coe.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

theorem cut_mono {d e : R} (h : d ≤ e) : cut d ≤ cut e := by
  rcases h.eq_or_lt with h|h
  · rw [h]
  · exact (mark_lt_cut h 0).le

def Match (d : R) (t u : Tree R) :=
  t.dom = u.dom ∧ ∀ a ∈ t.dom, t.h a = u.h a ∨ cut d ≤ t.h a ∧ cut d ≤ u.h a

theorem Match.symm {d : R} {t u : Tree R} (h : Match d t u) : Match d u t := by
  refine ⟨h.1.symm, fun a ha => ?_⟩
  rw [← h.1] at ha
  exact (h.2 a ha).imp Eq.symm And.symm

theorem Match.weaken {d e : R} {t u : Tree R} (h : Match e t u) (l : d ≤ e) :
    Match d t u := by
  refine ⟨h.1, fun a ha => ?_⟩
  exact (h.2 a ha).imp_right fun m => ⟨(cut_mono l).trans m.1, (cut_mono l).trans m.2⟩

/-- The new offsets must be above all old offsets in this block,
including those on branches where a parent retains its old tag. -/
theorem room (d : R) (u : Tree R) :
    ∃ n, ∀ a ∈ u.dom, u.h a < mark d n ∨ ∀ k, mark d k < u.h a := by
  suffices ∀ s : Finset Node, ∃ n, ∀ a ∈ s, u.h a < mark d n ∨ ∀ k, mark d k < u.h a from
    this u.dom
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases h : ∃ k, u.h a < mark d k
    · obtain ⟨k, hk⟩ := h
      refine ⟨max n k, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact Or.inl (hk.trans_le (mark_le_mark (le_max_right _ _)))
      · exact (hn b hb).imp_left fun h' => h'.trans_le (mark_le_mark (le_max_left _ _))
    · refine ⟨n, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with hba|hb
      · subst b
        exact Or.inr fun k => (mark_lt_mark (d := d) (Nat.lt_succ_self k)).trans_le
          (le_of_not_gt (fun h' => h ⟨_, h'⟩))
      · exact hn b hb

noncomputable def pad (d : R) (n m : ℕ) (a : Node) (x : Label R) : Label R :=
  if x < mark d n then x else mark d (n + (m - a.length))

theorem pad_lt {d e : R} (h : d < e) (n m : ℕ) (a : Node) (x : Label R) :
    pad d n m a x < cut e := by
  unfold pad
  split
  · exact lt_trans (by assumption) (mark_lt_cut h n)
  · exact mark_lt_cut h _

theorem pad_agree (d : R) (n m : ℕ) (a : Node) (x : Label R) :
    x = pad d n m a x ∨ cut d ≤ x ∧ cut d ≤ pad d n m a x := by
  unfold pad
  split
  · exact Or.inl rfl
  · rename_i hn
    exact Or.inr ⟨(mark_le_mark (Nat.zero_le n)).trans (le_of_not_gt hn),
      mark_le_mark (Nat.zero_le _)⟩

theorem pad_fall (d : R) (n m : ℕ) {a b : Node} (hl : a.length < b.length)
    (hb : b.length ≤ m) {x y : Label R} (h : x ≠ ⊤ → y < x) :
    pad d n m b y < pad d n m a x := by
  by_cases hx : x < mark d n
  · have hy := h (hx.trans (WithTop.coe_lt_top _)).ne
    rw [pad, if_pos (hy.trans hx), pad, if_pos hx]
    exact hy
  · unfold pad
    rw [if_neg hx]
    split
    · exact lt_of_lt_of_le (by assumption) (mark_le_mark (Nat.le_add_right _ _))
    · exact mark_lt_mark (by omega)

end OMA.S_mo_509789

namespace OMA.S_mo_509789

variable {R : Type} [LinearOrder R] {P : Type}


/-- Extension on either side costs one block. Even if w has tags
much higher than c we can carry out the response below c. -/
theorem respond {d e c : R} {t u w : Tree R}
    (h : Match e t u) (de : d < e) (ec : e ≤ c)
    (uc : Small c u) (ext : Extends w t) :
    ∃ v, Small c v ∧ Extends v u ∧ Match d w v := by
  obtain ⟨n, hn⟩ := room d u
  obtain ⟨z, _, hz⟩ := w.dom.exists_max_image List.length ⟨[], w.root⟩
  let g := fun a => if a ∈ u.dom then u.h a else pad d n z.length a (w.h a)
  have keep : ∀ a ∈ u.dom, g a = u.h a := fun a ha => if_pos ha
  have copy : ∀ a ∈ u.dom, w.h a = u.h a ∨ cut e ≤ w.h a ∧ cut e ≤ u.h a := by
    intro a ha
    rw [← h.1] at ha
    rw [ext.2 a ha]
    exact h.2 a ha
  have fall : ∀ {a b : Node}, a <+: b → a ≠ b → b ∈ w.dom → g a ≠ ⊤ → g b < g a := by
    intro a b hab ne hb ha
    by_cases old : b ∈ u.dom
    · rw [keep _ old, keep _ (u.sub hab old)]
      rw [keep _ (u.sub hab old)] at ha
      exact u.fall hab ne old ha
    have atb : g b = pad d n z.length b (w.h b) := if_neg old
    rw [atb]
    by_cases par : a ∈ u.dom
    · rw [keep _ par] at ha ⊢
      rcases hn a par with lt|gt
      · have same : w.h a = u.h a := (copy a par).resolve_right fun bad =>
          (not_lt_of_ge bad.2) (lt.trans (mark_lt_cut de _))
        have low := w.fall hab ne hb (same ▸ ha)
        rw [same] at low
        rw [pad, if_pos (low.trans lt)]
        exact low
      · unfold pad
        split
        · exact lt_trans (by assumption) (gt n)
        · exact gt _
    · have ata : g a = pad d n z.length a (w.h a) := if_neg par
      rw [ata]
      exact pad_fall d n z.length (lt_of_le_of_ne hab.length_le (fun eq =>
        ne (hab.eq_of_length eq))) (hz b hb) (w.fall hab ne hb)
  let v : Tree R := ⟨w.dom, g, w.root, (keep _ u.root).trans u.top, w.sub, fall⟩
  refine ⟨v, ?_, ⟨?_, keep⟩, rfl, ?_⟩
  · intro a ha
    change g a = ⊤ ∨ g a < cut c
    by_cases par : a ∈ u.dom
    · rw [keep _ par]
      exact uc a par
    · refine Or.inr ?_
      dsimp [g]
      rw [if_neg par]
      exact pad_lt (de.trans_le ec) _ _ _ _
  · change u.dom ⊆ w.dom
    rw [← h.1]
    exact ext.1
  · intro a _
    change w.h a = g a ∨ cut d ≤ w.h a ∧ cut d ≤ g a
    by_cases par : a ∈ u.dom
    · rw [keep _ par]
      exact (copy a par).imp_right fun m =>
        ⟨(cut_mono de.le).trans m.1, (cut_mono de.le).trans m.2⟩
    · dsimp [g]
      rw [if_neg par]
      exact pad_agree _ _ _ _ _

/-- Forget all the high labels of a single condition at once. -/
theorem truncate (a : R) (t : Tree R) : ∃ u, Small a u ∧ Match a t u := by
  let g : Node → Label R := fun i => if t.h i < cut a then t.h i else ⊤
  have fall : ∀ {i j : Node}, i <+: j → i ≠ j → j ∈ t.dom → g i ≠ ⊤ → g j < g i := by
    intro i j h ne hj hi
    have lt : t.h i < cut a := by
      by_contra hn
      exact hi (if_neg hn)
    have l := t.fall h ne hj (lt.trans (WithTop.coe_lt_top _)).ne
    dsimp [g]
    rw [if_pos lt, if_pos (l.trans lt)]
    exact l
  let u : Tree R := ⟨t.dom, g, t.root, by simp [g, t.top], t.sub, fall⟩
  refine ⟨u, ?_, rfl, ?_⟩
  · intro i _
    change g i = ⊤ ∨ g i < cut a
    dsimp [g]
    split
    · exact Or.inr (by assumption)
    · exact Or.inl rfl
  · intro i _
    change t.h i = g i ∨ cut a ≤ t.h i ∧ cut a ≤ g i
    dsimp [g]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨le_of_not_gt (by assumption), le_top⟩

end OMA.S_mo_509789

namespace OMA.S_mo_509789

variable {R : Type} [LinearOrder R] {P : Type}


def Invariant (D : Name P) (f : Formula (Atom P)) (b : R) :=
  ∀ {c c' : R} {t u : Tree R} {p : P}, b ≤ c → b ≤ c' →
    Small c t → Small c' u → Match b t u → (Force D c f p t ↔ Force D c' f p u)

theorem possible_transfer {D : Name P} {f : Formula (Atom P)} {d b c c' : R}
    {t u : Tree R} {p : P} (inv : Invariant D f d) (db : d < b)
    (bc : b ≤ c) (bc' : b ≤ c') (uc : Small c' u) (h : Match b t u)
    (poss : Possible D c p t f) : Possible D c' p u f := by
  obtain ⟨q, w, ⟨le, cw, wt⟩, force⟩ := poss
  obtain ⟨v, cv, vu, hv⟩ := respond h db bc' uc wt
  exact ⟨q, v, ⟨le, cv, vu⟩,
    (inv (db.le.trans bc) (db.le.trans bc') cw cv hv).mp force⟩

theorem forced_neg {D : Name P} {f : Formula (Atom P)} {c : R} {t : Tree R} {p : P} :
    Force D c (.neg f) p t ↔ ¬ Possible D c p t f := by
  rw [Force]
  exact ⟨fun h ⟨q, u, le, hf⟩ => h q u le hf,
    fun h q u le hf => h ⟨q, u, le, hf⟩⟩

theorem absence {b c d : R} {t u : Tree R} {a : Node} (db : d < b) (bc : b ≤ c)
    (tc : Small c t) (h : Match b t u)
    (miss : ∀ w, Small c w → Extends w t → a ∉ w.dom) :
    ∀ v, Extends v u → a ∉ v.dom := by
  intro v vu av
  obtain ⟨w, cw, wt, hv⟩ := respond h.symm db bc tc vu
  exact miss w cw wt (hv.1 ▸ av)

theorem invariance (D : Name P) (f : Formula (Atom P)) :
    ∀ {b : R}, Ranked f b → Invariant D f b := by
  induction f with
  | atom a =>
    intro b rank c c' t u p bc bc' tc uc h
    obtain ⟨d, db⟩ := (show ∃ d, d < b by simpa only [Ranked] using rank)
    cases a with
    | inl x => simp only [Force]
    | inr a =>
      rw [Force, Force]
      exact ⟨fun m v _ => absence db bc tc h m v,
        fun m v _ => absence db bc' uc h.symm m v⟩
  | neg f ih =>
    intro b rank c c' t u p bc bc' tc uc h
    rw [Ranked] at rank
    obtain ⟨d, db, rd⟩ := rank
    rw [forced_neg, forced_neg]
    exact not_congr ⟨possible_transfer (ih rd) db bc bc' uc h,
      possible_transfer (ih rd) db bc' bc tc h.symm⟩
  | meet f ih =>
    intro b rank c c' t u p bc bc' tc uc h
    rw [Force, Force]
    apply forall_congr'
    intro i
    rw [Ranked] at rank
    obtain ⟨d, db, rd⟩ := rank i
    exact ih i rd (db.le.trans bc) (db.le.trans bc') tc uc (h.weaken db.le)

end OMA.S_mo_509789

namespace OMA.S_mo_509789

variable {R : Type} [LinearOrder R] {P : Type}


theorem Small.enlarge {d e : R} {t : Tree R} (h : Small d t) (l : d ≤ e) : Small e t :=
  fun a ha => (h a ha).imp_right fun lt => lt.trans_le (cut_mono l)

theorem bound_finite {a : R} (lim : ∀ d, d < a → ∃ r, d < r ∧ r < a)
    (t : Tree R) (st : Small a t) {d : R} (da : d < a) :
    ∃ r, d < r ∧ r < a ∧ Small r t := by
  have one : ∀ i ∈ t.dom, ∃ e, e < a ∧ (t.h i = ⊤ ∨ t.h i < cut e) := by
    intro i hi
    rcases st i hi with top|lt
    · exact ⟨d, da, Or.inl top⟩
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp (lt.trans (WithTop.coe_lt_top _)).ne
    rw [← hx] at lt ⊢
    obtain ⟨b, n⟩ := x
    have ba : b < a := by
      rcases Prod.Lex.toLex_lt_toLex.mp (WithTop.coe_lt_coe.mp lt) with low|bad
      · exact low
      · exact False.elim (Nat.not_lt_zero n bad.2)
    obtain ⟨e, be, ea⟩ := lim b ba
    exact ⟨e, ea, Or.inr (mark_lt_cut be n)⟩
  suffices ∀ s : Finset Node, s ⊆ t.dom →
      ∃ r, d < r ∧ r < a ∧ ∀ i ∈ s, t.h i = ⊤ ∨ t.h i < cut r from
    this t.dom (fun _ h => h)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨r, dr, ra⟩ := lim d da
    exact ⟨r, dr, ra, by simp⟩
  | @insert i s _ ih =>
    intro sub
    obtain ⟨r, dr, ra, h⟩ := ih (fun j hj => sub (Finset.mem_insert_of_mem hj))
    obtain ⟨e, ea, x⟩ := one i (sub (Finset.mem_insert_self i s))
    refine ⟨max r e, dr.trans_le (le_max_left _ _), max_lt ra ea, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact x.imp_right fun l => l.trans_le (cut_mono (le_max_right _ _))
    · exact (h j hj).imp_right fun l => l.trans_le (cut_mono (le_max_left _ _))

/-- A single truncated condition works for every input and both bits.
The small forcing used in the search can depend on the witness. -/
theorem recover (B : Level R) {D : Name B.P} {F : Recipe B.I}
    (gd : B.ground D) (pr : B.program F) {c : R} (high : B.height < c)
    {p : B.P} {t : Tree R} (tc : Small c t) :
    B.semi (fun i b => ∃ k, Possible D c p t (translate D (F i b k))) := by
  obtain ⟨u, small, h⟩ := truncate B.height t
  have eq : (fun i b => ∃ k, Possible D c p t (translate D (F i b k))) =
      Search B.height D p u F := by
    funext i b
    apply propext
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨d, da, rank⟩ := B.rank D gd F pr i b k
      obtain ⟨r, dr, ra, ur⟩ := bound_finite B.lim u small da
      exact ⟨k, d, r, dr, ra, ur, rank, possible_transfer (invariance D _ rank)
        dr (ra.trans high).le le_rfl ur (h.weaken ra.le) hk⟩
    · rintro ⟨k, d, r, dr, ra, _, rank, hk⟩
      exact ⟨k, possible_transfer (invariance D _ rank) dr le_rfl (ra.trans high).le
        tc (h.weaken ra.le).symm hk⟩
  rw [eq]
  exact B.search D gd F pr p u small

end OMA.S_mo_509789

namespace OMA.S_mo_509789

variable {R : Type} [LinearOrder R] {P : Type}


variable {D : Name P} {c : R}

theorem Extends.trans {t u w : Tree R} (wu : Extends w u) (ut : Extends u t) :
    Extends w t :=
  ⟨fun _ ha => wu.1 (ut.1 ha), fun a ha => (wu.2 a (ut.1 ha)).trans (ut.2 a ha)⟩

theorem Below.trans {p q r : P} {t u w : Tree R}
    (rq : Below D c r w q u) (qp : Below D c q u p t) :
    Below D c r w p t :=
  ⟨D.trans rq.1 qp.1, rq.2.1, rq.2.2.trans qp.2.2⟩

theorem below_self (D : Name P) (p : P) {t : Tree R} (ht : Small c t) :
    Below D c p t p t := ⟨D.refl p, ht, fun _ h => h, fun _ _ => rfl⟩

theorem persist (f : Formula (Atom P)) :
    ∀ {q p : P} {u t : Tree R}, Below D c q u p t → Force D c f p t → Force D c f q u := by
  induction f with
  | atom a =>
    intro q p u t le hf
    cases a with
    | inl v =>
      rw [Force] at hf ⊢
      exact fun r l => hf r (D.trans l le.1)
    | inr a =>
      rw [Force] at hf ⊢
      exact fun w hw l => hf w hw (l.trans le.2.2)
  | neg f _ =>
    intro q p u t le hf
    rw [Force] at hf ⊢
    exact fun r w l => hf r w (l.trans le)
  | meet f ih =>
    intro q p u t le hf
    rw [Force] at hf ⊢
    exact fun i => ih i le (hf i)

theorem incompatible {G : Point D c} {f : Formula (Atom P)}
    (a : Seen G f) (b : Seen G (.neg f)) : False := by
  obtain ⟨p, t, m, h⟩ := a
  obtain ⟨q, u, n, k⟩ := b
  obtain ⟨r, v, _, l, l'⟩ := G.directed m n
  rw [Force] at k
  exact k r v l' (persist f l h)

theorem truth_lemma (G : Point D c) (f : Formula (Atom P)) :
    Meets G f → (Eval (truth G) f ↔ Seen G f) := by
  induction f with
  | atom a =>
    intro _
    rw [Eval]
    exact Iff.rfl
  | neg f ih =>
    intro h
    rw [Meets] at h
    rw [Eval, ih h.1]
    exact ⟨fun hf => h.2.resolve_left hf, fun hn hf => incompatible hf hn⟩
  | meet f ih =>
    intro h
    rw [Meets] at h
    rw [Eval]
    constructor
    · intro all
      apply h.2.resolve_right
      rintro ⟨i, neg⟩
      exact incompatible ((ih i (h.1 i)).mp (all i)) neg
    · rintro ⟨p, t, m, hf⟩ i
      rw [Force] at hf
      exact (ih i (h.1 i)).mpr ⟨p, t, m, hf i⟩

theorem evaluate_input {G : Point D c} {x : Bits}
    (bits : ∀ n, Eval (truth G) (D.input n) ↔ x n = true) (f : Formula ℕ) :
    Eval (truth G) (translate D f) ↔ Eval (fun n => x n = true) f := by
  induction f with
  | atom a =>
    rw [translate, Eval]
    exact bits a
  | neg f ih => rw [translate, Eval, Eval, ih]
  | meet f ih =>
    rw [translate, Eval, Eval]
    exact forall_congr' ih

theorem evaluation {G : Point D c} {x : Bits} {I : Type} {F : Recipe I} {s : I → Bool}
    (bits : ∀ n, Eval (truth G) (D.input n) ↔ x n = true) (read : Reads F x s) :
    Eval (truth G) (report D F s) := by
  rw [report, Eval]
  rintro ⟨i,b⟩
  dsimp only
  split
  · rename_i eq
    obtain ⟨k, h⟩ := (read i b).mp eq
    rw [Eval, Eval]
    intro hn
    have miss := hn k
    rw [Eval] at miss
    exact miss ((evaluate_input bits _).mpr h)
  · rename_i ne
    rw [Eval]
    intro k
    rw [Eval, evaluate_input bits]
    exact fun h => ne ((read i b).mpr ⟨k,h⟩)

end OMA.S_mo_509789

namespace OMA.S_mo_509789

variable {R : Type} [LinearOrder R] {P : Type}


/-- Force a complete report and each individual digit can be
extracted by searching for a condition which forces one witness. -/
theorem extract {I : Type} {s : I → Bool} {F : Recipe I} {D : Name P}
    {c : R} {t : Tree R} {p : P} (ht : Small c t) (h : Force D c (report D F s) p t) :
    graph s = fun i b => ∃ k, Possible D c p t (translate D (F i b k)) := by
  rw [report, Force] at h
  funext i b
  have hf := h (i,b)
  dsimp only at hf
  apply propext
  change s i = b ↔ _
  constructor
  · intro eq
    rw [if_pos eq, Force] at hf
    by_contra bad
    apply hf p t (below_self D p ht)
    rw [Force]
    exact fun k => forced_neg.mpr fun poss => bad ⟨k, poss⟩
  · rintro ⟨k, hk⟩
    by_contra ne
    rw [if_neg ne, Force] at hf
    exact forced_neg.mp (hf k) hk

theorem no_report (B : Level R) {D : Name B.P} {s : B.I → Bool}
    {F : Recipe B.I} {c : R} {G : Point D c}
    (gd : B.ground D) (pr : B.program F) (high : B.height < c)
    (bad : ¬ B.semi (graph s)) : ¬ Seen G (report D F s) := by
  rintro ⟨p, t, m, hf⟩
  apply bad
  rw [extract (G.ok m) hf]
  exact recover B gd pr (p := p) high (G.ok m)

theorem counterplay {J : Type} {T : Tests R J} {σ : Strategy} (w : Reading T σ) :
    ¬ game T (play σ w.y) w.y := by
  intro win
  obtain ⟨e, he⟩ := w.asked
  obtain ⟨s, store, escapes, F, pr, reads⟩ := win e w.j he
  have actual := evaluation w.computes reads
  have fixed := (truth_lemma w.G _ (w.generic s store F pr)).mp actual
  exact no_report (T.level w.j) w.small pr w.high escapes fixed

theorem effective_game {J : Type} {T : Tests R J} (tab : Tables T) :
    Lightface (game T) := by
  refine ⟨tab.check, tab.effective, ?_⟩
  intro x y
  constructor
  · intro wins
    have row : ∀ e, ∃ z, Marked z ∧ Branch tab.check x y e z := by
      intro e
      cases ask : T.ask y e with
      | none => exact tab.skip x y e ask
      | some j =>
        obtain ⟨s, st, bad, F, pr, read⟩ := wins e j ask
        obtain ⟨z, br, a, b, eq⟩ := tab.total x y e j ask s st F pr
        exact ⟨z, ⟨a.mpr bad, b, eq.mpr read⟩, br⟩
    exact Classical.axiomOfChoice row
  · rintro ⟨z,hz⟩ e j he
    obtain ⟨⟨a,b,r⟩, branch⟩ := hz e
    obtain ⟨s, F, st, out, pr, read⟩ := tab.sound x y e j he _ branch
    exact ⟨s, st, out.mp a, F, pr.mp b, read.mp r⟩

end OMA.S_mo_509789

namespace OMA.S_mo_509789

variable {R : Type} [LinearOrder R] {J : Type}


theorem from_slice {B : Level R} {x : Bits} (w : Slice B x) : Pass B x := by
  refine ⟨w.bits w.str, w.store, ?_, w.decode⟩
  intro semi
  rcases w.clause w.str w.member with old|killed
  · exact (w.shorter w.str old).ne w.full
  · exact killed (w.substitution w.str semi)

theorem constant_play (x y : Bits) : play (fun w => x w.length) y = x := by
  funext n
  simp [play, initial]

variable {T : Tests R J} {M : World} {sharp : Bits} {maps : (Strategy → Bits) → Prop}

theorem all_plays (C : Coding T M sharp maps) (y : Bits) : game T C.x y :=
  fun _ j _ => from_slice (C.slice j)

theorem omits (C : Coding T M sharp maps) : ¬ M.real sharp := by
  intro h
  obtain ⟨a, ha⟩ := C.inclusion _ h
  obtain ⟨b, ba, adm, small⟩ := C.gaps a
  exact small (C.silver b (ha b ba adm))

theorem neither (C : Coding T M sharp maps) (light : Lightface (game T))
    {W : World} (E : SetExtension T W) : ¬ Determined W (game T) := by
  rintro (⟨σ,h⟩|⟨τ,h⟩)
  · exact counterplay (E.read σ h.1) (E.transfer _ light σ h.1 h)
  · exact E.upward _ light τ h C.x (all_plays C _)

end OMA.S_mo_509789

open OMA.S_mo_509789

theorem OMA.solution : type_of% @OMA.S_mo_509789.main := by
  intro R J _ T M sharp maps tab C
  let σ : Strategy := fun w => C.x w.length
  have always : ∀ y, game T (play σ y) y := by
    intro y
    dsimp [σ]
    rw [constant_play]
    exact all_plays C y
  have first : First M (game T) σ :=
    ⟨M.constant _ C.inside, fun y _ => always y⟩
  have light := effective_game tab
  refine ⟨game T, light, fun _ E => neither C light E, Or.inl ⟨σ, first⟩,
    omits C, σ, first, always, ?_⟩
  intro f code eq
  exact omits C (eq ▸ C.closed f code σ first.1)
