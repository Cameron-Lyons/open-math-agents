import OMAStatements.S_mo_400575

namespace OMA.S_mo_400575

variable {A I : Type} {W : Net A} {M : Obj A}

theorem update {U : Set A} {v w : A → M.D}
    (hv : Sparse M v) (hc : U.Countable) (h : Agree (M := M) U v w) :
    Sparse M w := by
  apply (hc.union hv).mono
  intro i hi
  by_cases k : i ∈ U
  · exact Or.inl k
  exact Or.inr (fun he => hi ((h i k).symm.trans he))

theorem unfoldAt (W : Net A) (M : Obj A) (s : A) (v : A → M.D) :
    holds W M s v ↔ evalOp M v (W.op s) (fun t _ => holds W M t) := by
  unfold holds
  rw [WellFounded.fix_eq]

/-- The rule indexed by a syntax node never needs the table outside its
children. At a block the countable support restriction loses no move. -/
theorem localRule (W : Net A) (M : Obj A) (H : A → (A → M.D) → Prop)
    (s : A) (v : A → M.D) (hv : Sparse M v)
    (ih : ∀ t ∈ (W.op s).children, ∀ u, Sparse M u → (H t u ↔ holds W M t u)) :
    Rule M H v (W.op s) ↔ holds W M s v := by
  rw [unfoldAt]
  generalize ho : W.op s = o at ih ⊢
  cases o with
  | eq x y => exact Iff.rfl
  | rel k xs => exact Iff.rfl
  | neg t => exact not_congr (ih t rfl v hv)
  | conj ts =>
    exact ⟨fun h t ht => (ih t ht v hv).mp (h t ht),
      fun h t ht => (ih t ht v hv).mpr (h t ht)⟩
  | block U t =>
    constructor
    · rintro ⟨w,hw,ag,k⟩
      exact ⟨w,ag,(ih t rfl w hw).mp k⟩
    rintro ⟨w,ag,k⟩
    have hw := update hv (W.short s U t ho) ag
    exact ⟨w,hw,ag,(ih t rfl w hw).mpr k⟩

theorem tableUnique {H : A → (A → M.D) → Prop}
    (h : ∀ s v, Sparse M v → (H s v ↔ Rule M H v (W.op s))) :
    ∀ s v, Sparse M v → (H s v ↔ holds W M s v) := by
  intro s
  induction s using W.wf.induction with
  | h s ih =>
    intro v hv
    exact (h s v hv).trans (localRule W M H s v hv ih)

theorem tableIff (W : Net A) (S : Set A) : Table W S ↔ Models W S := by
  constructor
  · rintro ⟨M,H,h,k⟩
    have hv : Sparse M (fun _ => M.d) := by simp [Sparse]
    exact ⟨M,fun s hs => (tableUnique h s _ hv).mp (k s hs)⟩
  rintro ⟨M,h⟩
  exact ⟨M,holds W M,fun s v hv =>
    (localRule W M (holds W M) s v hv (fun _ _ _ _ => Iff.rfl)).symm,h⟩

theorem Models.restrict {S T : Set A} (h : Models W T) (he : S ⊆ T) : Models W S := by
  obtain ⟨M,k⟩ := h
  exact ⟨M,fun s hs => k s (he hs)⟩

variable [LinearOrder I] {e : I → Set A} {a : I} {F : Set (Set A)}

theorem covers (ex : Exhausts e a) (small : SmallLists e a F) : ⋃₀ F = e a := by
  ext x
  rw [Set.mem_sUnion]
  constructor
  · rintro ⟨S,hS,hx⟩
    obtain ⟨i,hi,le⟩ := small.2 _ hS
    exact ex.1 hi.le (le hx)
  intro hx
  obtain ⟨i,hi,h⟩ := ex.2 x hx
  exact ⟨e i,small.1 i hi,h⟩

theorem forward (W : Net A) (ex : Exhausts e a) (small : SmallLists e a F) :
    Counter W e a F ↔ Initial {i | Table W (e i)} a := by
  constructor
  · rintro ⟨h,no⟩ i
    change Table W (e i) ↔ _
    rw [tableIff]
    exact ⟨fun k => lt_of_not_ge (fun le => no (k.restrict (ex.1 le))),
      fun hi => h _ (small.1 i hi)⟩
  intro h
  constructor
  · intro S hS
    obtain ⟨i,hi,sub⟩ := small.2 S hS
    exact ((tableIff W (e i)).mp ((h i).mpr hi)).restrict sub
  exact fun k => (lt_irrefl a) ((h a).mp ((tableIff W _).mpr k))

end OMA.S_mo_400575

namespace OMA.S_mo_400575

variable {B I : Type}

namespace Inf

def all (K : Type) (hc : Countable K) (f : K → Inf B I) : Inf B I :=
  .neg (.any K hc (fun k => .neg (f k)))

def every (p : Inf B I) : Inf B I := .neg (.some (.neg p))

def imp (p q : Inf B I) : Inf B I := .neg (.both p (.neg q))

def disj (p q : Inf B I) : Inf B I := .neg (.both (.neg p) (.neg q))

def bi (p q : Inf B I) : Inf B I := .both (imp p q) (imp q p)

variable (P : Space B) (e : Env P I)

theorem all_iff (K : Type) (hc : Countable K) (f : K → Inf B I) :
    trueAt P (.all K hc f) e ↔ ∀ k, trueAt P (f k) e := by
  simp [all,trueAt]

theorem every_iff (p : Inf B I) :
    trueAt P (.every p) e ↔ ∀ x, trueAt P p {e with v := push x e.v} := by
  simp [every,trueAt]

theorem imp_iff (p q : Inf B I) :
    trueAt P (.imp p q) e ↔ (trueAt P p e → trueAt P q e) := by
  simp [imp,trueAt]

theorem disj_iff (p q : Inf B I) :
    trueAt P (.disj p q) e ↔ trueAt P p e ∨ trueAt P q e := by
  simp [disj,trueAt,or_iff_not_imp_left]

theorem bi_iff (p q : Inf B I) :
    trueAt P (.bi p q) e ↔ (trueAt P p e ↔ trueAt P q e) := by
  simp only [bi,trueAt,imp_iff,iff_iff_implies_and_implies]

end Inf

def liftTest : Test B → Inf B I
  | .eq x y => .eq (.basic x) (.basic y)
  | .mem x y => .mem (.basic x) (.basic y)
  | .neg p => .neg (liftTest p)
  | .both p q => .both (liftTest p) (liftTest q)
  | .some p => .some (liftTest p)

theorem lift_iff (P : Space B) (p : Test B) (e : Env P I) :
    trueAt P (liftTest p) e ↔ sat P p e.v := by
  induction p generalizing e with
  | eq => exact Iff.rfl
  | mem => exact Iff.rfl
  | neg p ih => exact not_congr (ih _)
  | both p q ih ik => exact and_congr (ih _) (ik _)
  | some p ih => exact exists_congr (fun x => ih {e with v := push x e.v})

def vx (n : ℕ) : Expr B I := .basic (.var n)
def obj (b : B) : Expr B I := .basic (.obj b)
def star : Expr B I := .basic .mark

def noFall : Inf B I := .neg (.seq (.all ℕ inferInstance (fun n => .mem (.col (n+1)) (.col n))))

theorem noFall_iff (P : Space B) (e : Env P I) :
    trueAt P noFall e ↔ WellFounded P.E := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  simp only [noFall,trueAt,Inf.all_iff,read]
  exact ⟨fun h => ⟨fun f => h ⟨f.val,f.property⟩⟩,fun h ⟨f,hf⟩ => h.false ⟨f,hf⟩⟩

def extFormula : Inf B I :=
  .every (.every (.imp
    (.every (.bi (.mem (vx 0) (vx 2)) (.mem (vx 0) (vx 1))))
    (.eq (vx 1) (vx 0))))

theorem ext_iff (P : Space B) (e : Env P I) :
    trueAt P extFormula e ↔ ∀ x y, (∀ z, P.E z x ↔ P.E z y) → x = y := by
  simp only [extFormula,Inf.every_iff,Inf.imp_iff,Inf.bi_iff,trueAt,vx,read,val,push]

def ordinalFormula : Inf B I :=
  .both
    (.every (.every (.imp (.mem (vx 1) (vx 0))
      (.imp (.mem (vx 0) star) (.mem (vx 1) star)))))
    (.both
      (.every (.every (.every (.imp (.mem (vx 2) (vx 1)) (.imp (.mem (vx 1) (vx 0))
        (.imp (.mem (vx 0) star) (.mem (vx 2) (vx 0))))))))
      (.every (.every (.imp (.mem (vx 1) star) (.imp (.mem (vx 0) star)
        (.disj (.eq (vx 1) (vx 0)) (.disj (.mem (vx 1) (vx 0)) (.mem (vx 0) (vx 1)))))))))

theorem ordinal_iff (P : Space B) (e : Env P I) :
    trueAt P ordinalFormula e ↔ Marked P := by
  simp only [ordinalFormula,Marked,Inf.every_iff,Inf.imp_iff,Inf.disj_iff,trueAt,
    vx,star,read,val,push]

end OMA.S_mo_400575

namespace OMA.S_mo_400575

variable {B I : Type}

def lit (p : Prop) : Inf B I :=
  .any (PLift p) inferInstance (fun _ => .eq star star)

theorem lit_iff (P : Space B) (e : Env P I) (p : Prop) : trueAt P (lit p) e ↔ p := by
  constructor
  · rintro ⟨h,_⟩
    exact h.down
  exact fun h => ⟨⟨h⟩,rfl⟩

def constants (D : Data) : Inf D.B I :=
  .both
    (.all D.B D.count (fun b => .all D.B D.count (fun c =>
      .imp (.eq (obj b) (obj c)) (lit (b = c)))))
    (.all D.B D.count (fun b => .every
      (.bi (.mem (vx 0) (obj b))
        (.any D.B D.count (fun c => .both (lit (D.mem c b)) (.eq (vx 0) (obj c)))))))

theorem constants_iff (D : Data) (P : Space D.B) (e : Env P I) :
    trueAt P (constants D) e ↔ Exact D P := by
  simp only [constants,Exact,trueAt,Inf.all_iff,Inf.imp_iff,Inf.every_iff,Inf.bi_iff,lit_iff,
    obj,vx,read,val,push]
  exact and_congr ⟨fun h _ _ => h _ _,fun h _ _ e => h e⟩ Iff.rfl

/-- With z the last bound variable, the second component is either the
previous variable (none) or column n (some n). Three nested binders put
the previous variable at index four. -/
def valueAt (n : Option ℕ) (e : ℕ → B) (f : ℕ → B) : B :=
  match n with
  | none => e 1
  | some k => f k

def termAt : Option ℕ → Expr B I
  | none => vx 4
  | some k => .col k

def two (s x y : Expr B I) : Inf B I :=
  .every (.bi (.mem (vx 0) s) (.disj (.eq (vx 0) x) (.eq (vx 0) y)))

def pairFormula (b : B) (n : Option ℕ) : Inf B I :=
  .some (.some (.both (two (vx 2) (obj b) (obj b))
    (.both (two (vx 1) (obj b) (termAt n)) (two (vx 3) (vx 2) (vx 1)))))

theorem pair_iff (P : Space B) (e : Env P I) (b : B) (n : Option ℕ) :
    trueAt P (pairFormula b n) e ↔ GraphPair P (e.v 0) (P.ref b) (valueAt n e.v e.col) := by
  cases n <;> simp only [pairFormula,two,Inf.every_iff,Inf.bi_iff,Inf.disj_iff,
    termAt,trueAt,vx,obj,read,val,push,GraphPair,Upair,valueAt]

def pairsFormula (D : Data) : Inf D.B I :=
  .all ℕ inferInstance (fun n => .every (.some (pairFormula (D.num n) none)))

theorem pairs_iff (D : Data) (P : Space D.B) (e : Env P I) :
    trueAt P (pairsFormula D) e ↔ Pairs D P := by
  simp only [pairsFormula,Inf.all_iff,Inf.every_iff,trueAt,pair_iff,valueAt,push,Pairs]

def closedFormula (D : Data) : Inf D.B I :=
  .neg (.seq (.neg (.some (.every
    (.bi (.mem (vx 0) (vx 1))
      (.any ℕ inferInstance (fun n => pairFormula (D.num n) (some n))))))))

theorem closed_iff (D : Data) (P : Space D.B) (e : Env P I) :
    trueAt P (closedFormula D) e ↔ Closed D P := by
  simp only [closedFormula,Inf.every_iff,Inf.bi_iff,trueAt,pair_iff,read,vx,val,
    valueAt,push,Closed,not_exists,not_forall_not]

def core (D : Data) (t : Test D.B) : Inf D.B I :=
  .both
    (.both noFall (.both extFormula (.both (constants D)
      (.both (pairsFormula D) (.both (closedFormula D) ordinalFormula)))))
    (liftTest t)

theorem core_iff (D : Data) (t : Test D.B) (P : Space D.B) (f : I → P.X) :
    Valid (core D t) P f ↔ Sound D P ∧ sat P t (fun _ => P.g) := by
  simp only [core,Valid,trueAt,noFall_iff,ext_iff,constants_iff,pairs_iff,closed_iff,
    ordinal_iff,lift_iff,Sound]

end OMA.S_mo_400575

namespace OMA.S_mo_400575

variable {I : Type} [LinearOrder I] {B : Type}

def step (small : ∀ i : I, (Set.Iio i).Countable) (i : I) : Inf B I :=
  .both (.mem (.name i) star)
    (.all (Set.Iio i) (small i).to_subtype (fun j => .mem (.name j.val) (.name i)))

theorem step_iff (small : ∀ i : I, (Set.Iio i).Countable)
    (P : Space B) (f : I → P.X) (i : I) :
    Valid (step small i) P f ↔ P.E (f i) P.g ∧ ∀ j < i, P.E (f j) (f i) := by
  simp only [step,Valid,trueAt,Inf.all_iff,star,read,val]
  exact and_congr Iff.rfl ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j.val j.property⟩

theorem atLevel (small : ∀ i : I, (Set.Iio i).Countable)
    (D : Data) (p : Test D.B) (a : I) :
    Fits (core D p) (step small) (Set.Iio a) ↔ a ∈ spectrum D p := by
  constructor
  · rintro ⟨P,f,h,k⟩
    obtain ⟨hs,ht⟩ := (core_iff D p P f).mp h
    exact ⟨P,hs,ht,f,fun i hi => ((step_iff small P f i).mp (k i hi)).1,
      fun i hi => ((step_iff small P f i).mp (k i hi)).2⟩
  rintro ⟨P,hs,ht,f,h,k⟩
  exact ⟨P,f,(core_iff D p P f).mpr ⟨hs,ht⟩,
    fun i hi => (step_iff small P f i).mpr ⟨h i hi,k i hi⟩⟩

omit [LinearOrder I] in
theorem Fits.mono {p : Inf B I} {F : I → Inf B I} {S T : Set I}
    (h : Fits p F T) (le : S ⊆ T) : Fits p F S := by
  obtain ⟨P,f,h,k⟩ := h
  exact ⟨P,f,h,fun i hi => k i (le hi)⟩

theorem reverse (small : ∀ i : I, (Set.Iio i).Countable)
    (D : Data) (p : Test D.B) : Translation D p I := by
  refine ⟨core D p,step small,core_iff D p,step_iff small,?_⟩
  intro a
  constructor
  · intro h
    exact ⟨fun i hi => (atLevel small D p i).mpr ((h i).mpr hi),
      fun k => lt_irrefl a ((h a).mp ((atLevel small D p a).mp k))⟩
  rintro ⟨h,no⟩ i
  rw [← atLevel small]
  exact ⟨fun k => lt_of_not_ge (fun le =>
    no (k.mono (fun _ hj => lt_of_lt_of_le hj le))),h i⟩

end OMA.S_mo_400575

namespace OMA.S_mo_400575

variable {I : Type} [LinearOrder I] [WellFoundedLT I] {B : Type}

noncomputable def height (P : Space B) : I → P.X → Prop :=
  wellFounded_lt.fix (C := fun _ => P.X → Prop)
    (fun i r x => ∀ j (hj : j < i), ∃ y, P.E y x ∧ r j hj y)

theorem height_iff (P : Space B) (i : I) (x : P.X) :
    height P i x ↔ ∀ j < i, ∃ y, P.E y x ∧ height P j y := by
  unfold height
  rw [WellFounded.fix_eq]

noncomputable def grow (small : ∀ i : I, (Set.Iio i).Countable) : I → Inf B Empty :=
  wellFounded_lt.fix (C := fun _ => Inf B Empty) (fun i r =>
    .all (Set.Iio i) (small i).to_subtype (fun j =>
      .some (.both (.mem (vx 0) (vx 1)) (r j.val j.property))))

theorem grow_iff (small : ∀ i : I, (Set.Iio i).Countable) (P : Space B) (i : I)
    (e : Env P Empty) : trueAt P (grow small i) e ↔ height P i (e.v 0) := by
  induction i using (wellFounded_lt (α := I)).induction generalizing e with
  | h i ih =>
    rw [height_iff]
    have eq : grow (B := B) small i =
        Inf.all (Set.Iio i) (small i).to_subtype (fun j =>
          .some (.both (.mem (vx 0) (vx 1)) (grow small j.val))) := by
      unfold grow
      rw [WellFounded.fix_eq]
    rw [eq,Inf.all_iff]
    constructor
    · intro h j hj
      obtain ⟨y,hy,k⟩ := h ⟨j,hj⟩
      exact ⟨y,hy,(ih j hj {e with v := push y e.v}).mp k⟩
    intro h j
    obtain ⟨y,hy,k⟩ := h j.val j.property
    exact ⟨y,hy,(ih j.val j.property {e with v := push y e.v}).mpr k⟩

noncomputable def ask (small : ∀ i : I, (Set.Iio i).Countable) (i : I) : Inf B Empty :=
  .some (.both (.mem (vx 0) star) (grow small i))

theorem ask_iff (small : ∀ i : I, (Set.Iio i).Countable) (P : Space B) (i : I) :
    Valid (ask small i) P Empty.elim ↔ ∃ x, P.E x P.g ∧ height P i x := by
  simp only [Valid,ask,trueAt,grow_iff,vx,star,read,val,push]

theorem along {P : Space B} {a : I} {f : I → P.X}
    (h : ∀ j < a, ∀ k < j, P.E (f k) (f j)) : ∀ i < a, height P i (f i) := by
  intro i
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    intro hi
    exact (height_iff P i _).mpr (fun j hj =>
      ⟨f j,h i hi j hj,ih j hj (hj.trans hi)⟩)

/-- Independent lower-bound witnesses can be chosen coherently. Take the
least predecessor of the marked ordinal witnessing each height. -/
theorem simultaneous {D : Data} {P : Space D.B} (sound : Sound D P) (a : I) :
    (∀ i < a, ∃ x, P.E x P.g ∧ height P i x) ↔ Reach P a := by
  constructor
  · intro h
    let S := fun i : I => {x | P.E x P.g ∧ height P i x}
    have ex : ∀ i, ∃ x, i < a → x ∈ S i ∧ ∀ y ∈ S i, ¬P.E y x := by
      intro i
      by_cases hi : i < a
      · obtain ⟨x,hx,hm⟩ := sound.1.has_min (S i) (h i hi)
        exact ⟨x,fun _ => ⟨hx,hm⟩⟩
      exact ⟨P.g,fun ha => (hi ha).elim⟩
    choose f hf using ex
    obtain ⟨trans,trans',lin⟩ := sound.2.2.2.2.2
    refine ⟨f,fun i hi => (hf i hi).1.1,?_⟩
    intro i hi j hj
    have hgi := (hf i hi).1.1
    have hj' := hf j (hj.trans hi)
    obtain ⟨y,hy,hgt⟩ := (height_iff P i _).mp (hf i hi).1.2 j hj
    have yg := trans y (f i) hy hgi
    rcases lin (f j) y hj'.1.1 yg with he | fj | yf
    · rw [he]
      exact hy
    · exact trans' _ _ _ fj hy hgi
    exact (hj'.2 y ⟨yg,hgt⟩ yf).elim
  rintro ⟨f,hg,h⟩ i hi
  exact ⟨f i,hg i hi,along h i hi⟩

theorem fixedTranslation (small : ∀ i : I, (Set.Iio i).Countable)
    (D : Data) (t : Test D.B) : Fixed D t I := by
  have levels : ∀ P : Space D.B, Sound D P → ∀ a : I,
      (∀ i < a, Valid (ask small i) P Empty.elim) ↔ Reach P a := by
    intro P h a
    rw [← simultaneous h]
    exact forall_congr' (fun i => forall_congr' (fun _ => ask_iff small P i))
  refine ⟨core D t,ask small,fun P => core_iff D t P Empty.elim,levels,?_⟩
  intro a
  constructor
  · rintro ⟨P,h,q,k⟩
    exact ⟨P,(core_iff D t P _).mpr ⟨h,q⟩,(levels P h a).mpr k⟩
  rintro ⟨P,h,k⟩
  obtain ⟨hs,ht⟩ := (core_iff D t P _).mp h
  exact ⟨P,hs,ht,(levels P hs a).mp k⟩

end OMA.S_mo_400575

namespace OMA.S_mo_400575

variable {I : Type} [LinearOrder I]

theorem cutUnique {S : Set I} {a b : I} (h : Initial S a) (k : Initial S b) : a = b := by
  apply le_antisymm
  · exact le_of_not_gt fun ba => lt_irrefl b ((k b).mp ((h b).mpr ba))
  exact le_of_not_gt fun ab => lt_irrefl a ((h a).mp ((k a).mpr ab))

theorem endpoint {k : Type} (s : k → Set I) (defaultPoint : I) :
    ∃ u : k → I, ∀ j a, Initial (s j) a → u j = a := by
  classical
  let u := fun j => if h : ∃ a, Initial (s j) a then h.choose else defaultPoint
  refine ⟨u,?_⟩
  intro j a h
  have ex : ∃ b, Initial (s j) b := ⟨a,h⟩
  rw [show u j = ex.choose by simp [u,ex]]
  exact cutUnique ex.choose_spec h

variable [Uncountable I]

theorem boundCountable (small : ∀ i : I, (Set.Iio i).Countable)
    {S : Set I} (hs : S.Countable) : ∃ b, ∀ i ∈ S, i ≤ b := by
  have h := hs.biUnion (t := fun i _ => Set.Iio i) (fun i _ => small i)
  by_contra! bad
  apply Set.not_countable_univ (α := I)
  apply h.mono
  intro b _
  obtain ⟨i,hi,hb⟩ := bad b
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hb⟩⟩

variable [WellFoundedLT I]

theorem lubCountable (small : ∀ i : I, (Set.Iio i).Countable)
    (f : ℕ → I) : ∃ a, IsLUB (Set.range f) a := by
  obtain ⟨b,hb⟩ := boundCountable small (Set.countable_range f)
  have he : (upperBounds (Set.range f)).Nonempty :=
    ⟨b,fun _ hi => hb _ hi⟩
  obtain ⟨a,ha,hm⟩ := wellFounded_lt.has_min (upperBounds (Set.range f)) he
  exact ⟨a,ha,fun c hc => le_of_not_gt (hm c hc)⟩

theorem omission (small : ∀ i : I, (Set.Iio i).Countable)
    {k : Type} {rank : k → I} (s : k → Set I) {limit club : I → Prop}
    (hc : ∀ i, {j | rank j < i}.Countable)
    (incl : ∀ i, club i → limit i) (unbd : ∀ i, ∃ j, i < j ∧ club j)
    (closed : ∀ f : ℕ → I, StrictMono f → ∀ a, IsLUB (Set.range f) a →
      (∀ n, club (f n)) → club a) (b : I) :
    ∃ a, b < a ∧ limit a ∧ ∀ j, rank j < a → ¬Initial (s j) a := by
  obtain ⟨u,hu⟩ := endpoint s b
  have next : ∀ i, ∃ x, i < x ∧ club x ∧ ∀ j, rank j < i → u j < x := by
    intro i
    obtain ⟨z,hz⟩ := boundCountable small ((hc i).image u)
    obtain ⟨x,hx,cx⟩ := unbd (max i z)
    refine ⟨x,lt_of_le_of_lt (le_max_left _ _) hx,cx,?_⟩
    intro j hj
    exact lt_of_le_of_lt (le_trans (hz _ ⟨j,hj,rfl⟩) (le_max_right _ _)) hx
  choose g hg cg above using next
  let f : ℕ → I := Nat.rec (g b) (fun _ => g)
  have inc : StrictMono f := strictMono_nat_of_lt_succ (fun n => hg (f n))
  obtain ⟨a,ha⟩ := lubCountable small f
  have mem : ∀ n, club (f n)
    | 0 => cg b
    | n+1 => cg (f n)
  have le : ∀ n, f n ≤ a := fun n => ha.1 (Set.mem_range_self n)
  refine ⟨a,lt_of_lt_of_le (hg b) (le 0),incl a (closed f inc a ha mem),?_⟩
  intro j hj eq
  obtain ⟨n,hn⟩ : ∃ n, rank j < f n := by
    by_contra! bad
    apply (not_le.mpr hj)
    apply ha.2
    rintro _ ⟨n,rfl⟩
    exact bad n
  have hlt : u j < f (n+1) := above _ j hn
  rw [hu j a eq] at hlt
  exact (not_lt.mpr (le (n+1))) hlt

omit [Uncountable I] in
theorem leastOmission {k : Type} {rank : k → I} {s : k → Set I} {limit : I → Prop}
    (ex : ∃ a, limit a ∧ ∀ j, rank j < a → ¬Initial (s j) a) :
    ∃! a, LeastAbove k rank s limit a := by
  let S := {a | limit a ∧ ∀ j, rank j < a → ¬Initial (s j) a}
  obtain ⟨a,h,mi⟩ := wellFounded_lt.has_min S ex
  refine ⟨a,⟨h.1,h.2,?_⟩,?_⟩
  · intro b ba hb
    by_contra! bad
    exact mi b ⟨hb,bad⟩ ba
  intro c hc
  apply le_antisymm
  · apply le_of_not_gt
    intro ac
    obtain ⟨j,hj,e⟩ := hc.2.2 a ac h.1
    exact h.2 j hj e
  exact le_of_not_gt (mi c ⟨hc.1,hc.2.1⟩)

end OMA.S_mo_400575

open OMA.S_mo_400575

theorem OMA.solution : type_of% @OMA.S_mo_400575.main := by
  intro I _ _ _ small
  refine ⟨fun _ W _ _ _ ex h => forward W ex h,fun D p => ⟨reverse small D p,fixedTranslation small D p⟩,?_⟩
  intro k rank s limit club hc incl unbd closed
  have many := omission small s hc incl unbd closed
  obtain ⟨b⟩ := (inferInstance : Nonempty I)
  obtain ⟨a,_,ha,h⟩ := many b
  exact ⟨many,leastOmission ⟨a,ha,h⟩⟩
