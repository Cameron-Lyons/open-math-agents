import OMAStatements.S_mo_401912

namespace OMA.S_mo_401912

structure Well {I : Type} (r : I → I → Prop) : Prop where
  irrefl : ∀ i, ¬ r i i
  trans : ∀ {a b c}, r a b → r b c → r a c
  tri : ∀ i j, r i j ∨ i = j ∨ r j i
  least : ∀ S : I → Prop, (∃ i, S i) → ∃ i, S i ∧ ∀ j, S j → ¬ r j i

def WO (I : Type) := ∃ r : I → I → Prop, Well r

variable {I J : Type} {r : I → I → Prop}

theorem minima (uc : UniqueValues) (w : Well r) (p : J → I → Prop) (h : ∀ j, ∃ i, p j i) :
    ∃ f : J → I, ∀ j, p j (f j) ∧ ∀ i, p j i → ¬ r i (f j) := by
  apply uc J I (fun j i => p j i ∧ ∀ k, p j k → ¬ r k i)
  intro j
  obtain ⟨i,hi,mi⟩ := w.least (p j) (h j)
  refine ⟨i,⟨hi,mi⟩,?_⟩
  rintro k ⟨hk,mk⟩
  rcases w.tri k i with lt|eq|gt
  · exact (mi k hk lt).elim
  · exact eq
  · exact (mk i hi gt).elim

theorem Well.back (w : Well r) {f : J → I} (hf : Function.Injective f) :
    Well (fun a b => r (f a) (f b)) where
  irrefl i := w.irrefl (f i)
  trans := w.trans
  tri i j := (w.tri (f i) (f j)).imp_right (fun h => h.imp_left (fun e => hf e))
  least := by
    rintro S ⟨i,hi⟩
    obtain ⟨_,⟨j,hj,rfl⟩,mj⟩ :=
      w.least (fun a => ∃ j, S j ∧ f j = a) ⟨f i,i,hi,rfl⟩
    exact ⟨j,hj,fun k hk => mj (f k) ⟨k,hk,rfl⟩⟩

/-- Extend a single-valued partial graph by a specified default value. -/
theorem extendGraph (em : EM) (uc : UniqueValues) (b : J)
    (p : I → J → Prop) (sv : ∀ i y z, p i y → p i z → y = z) :
    ∃ f : I → J, ∀ i y, p i y → f i = y := by
  let q (i : I) (z : J) := p i z ∨ ((¬ ∃ y, p i y) ∧ z = b)
  have hit (i) : ∃! z, q i z := by
    rcases em (∃ y, p i y) with ⟨y,hy⟩|none
    · refine ⟨y,Or.inl hy,?_⟩
      rintro z (hz|hn)
      · exact sv i z y hz hy
      · exact (hn.1 ⟨y,hy⟩).elim
    · refine ⟨b,Or.inr ⟨none,rfl⟩,?_⟩
      rintro z (hz|hn)
      · exact (none ⟨z,hz⟩).elim
      · exact hn.2
  obtain ⟨f,hf⟩ := uc I J q hit
  refine ⟨f,?_⟩
  intro i y hy
  rcases hf i with hz|hn
  · exact sv i _ _ hz hy
  · exact (hn.1 ⟨y,hy⟩).elim

theorem Well.wf (w : Well r) (em : EM) : WellFounded r := by
  constructor
  intro i
  rcases em (Acc r i) with h|no
  · exact h
  obtain ⟨j,hj,mj⟩ := w.least (fun k => ¬ Acc r k) ⟨i,no⟩
  apply False.elim
  apply hj
  exact Acc.intro j (fun k hk => (em (Acc r k)).resolve_right (fun nk => mj k nk hk))


lemma notNot (em : EM) {p : Prop} : ¬¬p → p := (em p).resolve_right

lemma failsAll (em : EM) {P : I → Prop} (h : ¬∀ i, P i) : ∃ i, ¬ P i := by
  apply notNot em
  intro hall
  exact h (fun i => notNot em (fun hn => hall ⟨i,hn⟩))

lemma wellFounded_of_min (em : EM)
    (w : ∀ S : I → Prop, (∃ i, S i) → ∃ i, S i ∧ ∀ j, S j → ¬ r j i) :
    WellFounded r := by
  constructor
  intro i
  apply notNot em
  intro no
  obtain ⟨j,hj,mj⟩ := w (fun k => ¬ Acc r k) ⟨i,no⟩
  exact hj (Acc.intro j (fun k hk => notNot em (fun nk => mj k nk hk)))

lemma min_of_wellFounded (em : EM) (wf : WellFounded r)
    (P : I → Prop) (ne : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → ¬ r j i := by
  obtain ⟨i,hi⟩ := ne
  induction i using wf.induction with
  | h i ih =>
    rcases em (∃ j, P j ∧ r j i) with ⟨j,hj,hji⟩|hn
    · exact ih j hji hj
    · exact ⟨i,hi,fun j h' hji => hn ⟨j,h',hji⟩⟩

lemma WO.pull (h : WO I) {f : J → I} (hf : Function.Injective f) : WO J := by
  obtain ⟨_,w⟩ := h
  exact ⟨_, w.back hf⟩

lemma WO.push (uc : UniqueValues) (h : WO I) {f : I → J} (hf : Function.Surjective f) :
    WO J := by
  obtain ⟨_,w⟩ := h
  obtain ⟨g,hg⟩ := minima uc w (fun y x => f x = y) hf
  exact ⟨_, w.back (f := g) fun i j he =>
    ((hg i).1.symm.trans (congrArg f he)).trans (hg j).1⟩

lemma upPower (e : Embeds I J) : Embeds (Set I) (Set J) := by
  obtain ⟨f,hf⟩ := e
  refine ⟨fun s => {y | ∃ x ∈ s, f x = y}, ?_⟩
  have refl (s : Set I) (x : I) : (∃ a ∈ s, f a = f x) ↔ x ∈ s := by
    constructor
    · rintro ⟨a,ha,h⟩
      exact hf h ▸ ha
    · exact fun h => ⟨x,h,rfl⟩
  intro s t he
  apply Set.ext
  intro x
  exact (refl s x).symm.trans ((Iff.of_eq (congrFun he (f x))).trans (refl t x))

lemma composeEmb {K : Type} (h : Embeds I J) (k : Embeds J K) : Embeds I K := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨g ∘ f, hg.comp hf⟩

lemma choice_of_wo (uc : UniqueValues) (all : ∀ A, WO A) : Choice := by
  intro I A p h
  obtain ⟨r,w⟩ := all A
  obtain ⟨f,hf⟩ := minima uc w p h
  exact ⟨f,fun i => (hf i).1⟩

end OMA.S_mo_401912

namespace OMA.S_mo_401912

/-! Comparing the ranks of well-founded trees without choosing
representatives of order types. -/

variable {I : Type} {r : I → I → Prop}

/-- The rank of x is at most the rank of y. -/
def Sim (r : I → I → Prop) (x y : I) :=
  ∀ p : I → I → Prop, (∀ a b, (∀ u, r u a → ∃ v, r v b ∧ p u v) → p a b) → p x y

lemma Sim.mk {x y : I} (f : ∀ u, r u x → ∃ v, r v y ∧ Sim r u v) : Sim r x y := by
  intro p step
  apply step
  intro u hu
  obtain ⟨v,hv,hs⟩ := f u hu
  exact ⟨v,hv,hs p step⟩

def Below (r : I → I → Prop) (x y : I) := ∃ v, r v y ∧ Sim r x v

variable {x y z : I}

lemma Sim.step (h : Sim r x y) (u : I) (hu : r u x) : Below r u y := by
  have aux : Sim r x y ∧ ∀ w, r w x → Below r w y := by
    apply h (fun a b => Sim r a b ∧ ∀ w, r w a → Below r w b)
    intro a b hab
    have he (w) (hw : r w a) : Below r w b := by
      obtain ⟨v,hv,hv'⟩ := hab w hw
      exact ⟨v,hv,hv'.1⟩
    exact ⟨Sim.mk he,he⟩
  exact aux.2 u hu

lemma sim_self (wf : WellFounded r) (x : I) : Sim r x x := by
  induction x using wf.induction with
  | h x ih =>
    exact .mk (fun u hu => ⟨u,hu,ih u hu⟩)

lemma Sim.trans (h : Sim r x y) (k : Sim r y z) : Sim r x z := by
  refine h (fun a b => ∀ t, Sim r b t → Sim r a t) ?_ z k
  intro a b ih t ht
  apply Sim.mk
  intro u hu
  obtain ⟨v,hv,hs⟩ := ih u hu
  obtain ⟨w,hw,hvw⟩ := ht.step v hv
  exact ⟨w,hw,hs w hvw⟩

lemma Below.sim (h : Below r x y) (k : Sim r y z) : Below r x z := by
  obtain ⟨v,hv,hs⟩ := h
  obtain ⟨w,hw,ht⟩ := k.step v hv
  exact ⟨w,hw,hs.trans ht⟩

lemma Sim.below (h : Sim r x y) (k : Below r y z) : Below r x z := by
  obtain ⟨v,hv,hs⟩ := k
  exact ⟨v,hv,h.trans hs⟩

lemma no_self (wf : WellFounded r) (x : I) : ¬ Below r x x := by
  induction x using wf.induction with
  | h x ih =>
    rintro ⟨v,hv,hs⟩
    exact ih v hv (hs.step v hv)

lemma Below.not_ge (wf : WellFounded r) (h : Below r x y) : ¬ Sim r y x :=
  fun k => no_self wf x (h.sim k)

lemma sim_or (em : EM) (wf : WellFounded r) (x y : I) : Sim r x y ∨ Below r y x := by
  induction x using wf.induction generalizing y with
  | h x ih =>
    rcases em (∀ u, r u x → Below r u y) with yes|no
    · exact .inl (.mk yes)
    obtain ⟨u,hu⟩ := failsAll em no
    have hux : r u x := notNot em (fun hn => hu (fun h => (hn h).elim))
    refine .inr ⟨u,hux,.mk ?_⟩
    intro v hv
    exact (ih u hux v).resolve_left (fun h => hu (fun _ => ⟨v,hv,h⟩))

lemma child_le (wf : WellFounded r) (h : r x y) : Sim r x y := by
  induction x using wf.induction generalizing y with
  | h x ih =>
    exact .mk (fun u hu => ⟨x,h,ih u hu hu⟩)

lemma Below.le (wf : WellFounded r) (h : Below r x y) : Sim r x y := by
  obtain ⟨u,hu,hs⟩ := h
  exact hs.trans (child_le wf hu)

lemma Below.trans (wf : WellFounded r) (h : Below r x y) (k : Below r y z) :
    Below r x z := h.sim (k.le wf)

end OMA.S_mo_401912

namespace OMA.S_mo_401912

/-! The set of distinct ranks in any given well-founded relation is
well ordered. We use predecessor sets as canonical representatives. -/

variable {I : Type} {r : I → I → Prop}

def cut (r : I → I → Prop) (x : I) : Set I := {y | Below r y x}
def Levels (r : I → I → Prop) := {s : Set I // ∃ x, s = cut r x}

def level (r : I → I → Prop) (x : I) : Levels r := ⟨cut r x,x,rfl⟩

def lower (r : I → I → Prop) (a b : Levels r) : Prop :=
  a.val ⊆ b.val ∧ ¬b.val ⊆ a.val

lemma level_onto (r : I → I → Prop) (s : Levels r) : ∃ x, level r x = s := by
  obtain ⟨x,hx⟩ := s.property
  exact ⟨x,Subtype.ext hx.symm⟩

lemma level_le {x y : I} (wf : WellFounded r) :
    (level r x).val ⊆ (level r y).val ↔ Sim r x y := by
  constructor
  · intro h
    apply Sim.mk
    intro u hu
    exact @h u ⟨u,hu,sim_self wf _⟩
  · intro h u hu
    exact (show Below r u x from hu).sim h

lemma level_lt {x y : I} (em : EM) (wf : WellFounded r) :
    lower r (level r x) (level r y) ↔ Below r x y := by
  unfold lower
  rw [level_le wf,level_le wf]
  exact ⟨fun h => (sim_or em wf y x).resolve_left h.2, fun h => ⟨h.le wf,h.not_ge wf⟩⟩

lemma level_min (em : EM) (wf : WellFounded r) (P : Levels r → Prop) (x : I)
    (he : ∃ z, Sim r z x ∧ P (level r z)) :
    ∃ a, P a ∧ ∀ b, P b → ¬lower r b a := by
  induction x using wf.induction with
  | h x ih =>
    obtain ⟨z,hz,hp⟩ := he
    rcases em (∃ b, P b ∧ lower r b (level r z)) with ⟨b,hb,lt⟩|hn
    · obtain ⟨u,rfl⟩ := level_onto r b
      obtain ⟨v,hv,huv⟩ := ((level_lt em wf).mp lt).sim hz
      exact ih v hv ⟨u,huv,hb⟩
    · exact ⟨_,hp,fun b h h' => hn ⟨b,h,h'⟩⟩

theorem levels_well (em : EM) (wf : WellFounded r) : Well (lower r) where
  irrefl a := fun h => h.2 h.1
  trans := by
    intro a b c h k
    exact ⟨fun _ hs => k.1 (h.1 hs), fun hca => h.2 fun _ hs => hca (k.1 hs)⟩
  tri := by
    intro a b
    obtain ⟨x,rfl⟩ := level_onto r a
    obtain ⟨y,rfl⟩ := level_onto r b
    rcases sim_or em wf x y with h|h
    · rcases sim_or em wf y x with k|k
      · exact .inr (.inl (Subtype.ext (Set.Subset.antisymm
          ((level_le wf).mpr h) ((level_le wf).mpr k))))
      · exact .inl ((level_lt em wf).mpr k)
    · exact .inr (.inr ((level_lt em wf).mpr h))
  least := by
    rintro P ⟨s,h⟩
    obtain ⟨x,rfl⟩ := level_onto r s
    exact level_min em wf P x ⟨x,sim_self wf _,h⟩

end OMA.S_mo_401912

namespace OMA.S_mo_401912

/-! Hartogs' construction in one universe. At a pointed relation on
Option T, the extra point can represent a new top above the chosen
subset of T. Taking the set of levels in the disjoint union gives
a wellorder large enough for the diagonal argument. -/

structure Node (T : Type) where
  rel : Option T → Option T → Prop
  wf : WellFounded rel
  atPt : Option T

variable {T : Type}

inductive Child : Node T → Node T → Prop where
  | mk {r : Option T → Option T → Prop} (h : WellFounded r) {a b : Option T}
    (hr : r a b) : Child ⟨r,h,a⟩ ⟨r,h,b⟩

theorem forest (T : Type) : WellFounded (@Child T) := by
  constructor
  rintro ⟨r,h,a⟩
  induction a using h.induction with
  | h a ih =>
    constructor
    intro y hy
    cases hy with
    | mk _ hr => exact ih _ hr

abbrev Hart (T : Type) := Levels (@Child T)

def bottomRank (T : Type) : Hart T :=
  level Child ⟨fun _ _ => False, ⟨fun x => Acc.intro x (fun _ h => h.elim)⟩, none⟩

theorem hartOrder (em : EM) (T : Type) : Well (lower (@Child T)) :=
  levels_well em (forest T)

theorem hartWO (em : EM) (T : Type) : WO (Hart T) := ⟨_,hartOrder em T⟩

def rankOf (r : Option T → Option T → Prop) (wf : WellFounded r) (x : Option T) :
    Hart T := level Child ⟨r,wf,x⟩

lemma rank_strict {r : Option T → Option T → Prop} (wf : WellFounded r)
    {x y : Option T} (h : r x y) : rankOf r wf x ≠ rankOf r wf y := by
  have lt : Below Child (Node.mk r wf x) (Node.mk r wf y) :=
    ⟨_,Child.mk wf h, sim_self (forest T) _⟩
  intro e
  have hx : Node.mk r wf x ∈ (rankOf r wf y).val := lt
  rw [← e] at hx
  exact no_self (forest T) _ hx

def imageTop (f : Hart T → T) (x y : Option T) :=
  ∃ i, x = some (f i) ∧ (y = none ∨ ∃ j, y = some (f j) ∧ lower Child i j)

lemma image_wf (em : EM) {f : Hart T → T} (hf : Function.Injective f) :
    WellFounded (imageTop f) := by
  apply wellFounded_of_min em
  rintro S ⟨a,ha⟩
  rcases em (∃ i, S (some (f i))) with hit|hn
  · obtain ⟨i,hi,hmin⟩ := (hartOrder em T).least _ hit
    refine ⟨_,hi,?_⟩
    rintro _ h ⟨j,rfl,hj⟩
    rcases hj with he|⟨k,he,hjk⟩
    · cases he
    · have eq := hf (Option.some.inj he)
      subst k
      exact hmin j h hjk
  · refine ⟨_,ha,?_⟩
    rintro _ h ⟨i,rfl,_⟩
    exact hn ⟨i,h⟩

/-- Inside the copy of all levels, the point indexing a node has rank
at least that node's rank. This includes the added top itself. -/
lemma dominate (em : EM) (f : Hart T → T) (wf : WellFounded (imageTop f)) (x : Node T) :
    Sim Child x ⟨imageTop f,wf,some (f (level Child x))⟩ := by
  induction x using (forest T).induction with
  | h x ih =>
    apply Sim.mk
    intro y hy
    refine ⟨_,Child.mk wf ?_,ih y hy⟩
    exact ⟨level Child y,rfl,.inr ⟨level Child x,rfl,
      (level_lt em (forest T)).mpr ⟨_,hy,sim_self (forest T) _⟩⟩⟩

theorem hartBound (em : EM) (T : Type) : ¬Embeds (Hart T) T := by
  rintro ⟨f,hf⟩
  have wf := image_wf em hf
  let x : Node T := ⟨imageTop f,wf,none⟩
  have hx : imageTop f (some (f (level Child x))) none :=
    ⟨_,rfl,.inl rfl⟩
  exact no_self (forest T) x ⟨_,Child.mk wf hx,dominate em f wf x⟩

end OMA.S_mo_401912

namespace OMA.S_mo_401912

/-! A canonical code for a wellordered family of subsets. The table of
distinct rows is indexed by a bound depending on A alone. -/

variable {A K T : Type} {r : K → K → Prop}

def initialHit (r : K → K → Prop) (d : K → T) (x : T) (i : K) :=
  d i = x ∧ ∀ j, d j = x → ¬ r j i

lemma hit_unique (w : Well r) {d : K → T} {x : T} {i j : K}
    (hi : initialHit r d x i) (hj : initialHit r d x j) : i = j := by
  rcases w.tri i j with h|h|h
  · exact (hj.2 i hi.1 h).elim
  · exact h
  · exact (hi.2 j hj.1 h).elim

def earlier (r : K → K → Prop) (d : K → T) : Option T → Option T → Prop
  | some x, some y => ∃ i j, initialHit r d x i ∧ initialHit r d y j ∧ r i j
  | _, _ => False

lemma earlier_wf (em : EM) (w : Well r) (d : K → T) :
    WellFounded (earlier r d) := by
  apply wellFounded_of_min em
  rintro S ⟨a,ha⟩
  rcases em (∃ i, S (some (d i))) with ne|noneHit
  · obtain ⟨i,hi,hmin⟩ := w.least _ ne
    have hfirst : initialHit r d (d i) i :=
      ⟨rfl,fun j hj => hmin j (hj.symm ▸ hi)⟩
    refine ⟨some (d i),hi,?_⟩
    intro b hb h
    cases b with
    | none => exact h
    | some x =>
      obtain ⟨j,k,hj,hk,hlt⟩ := h
      have he := hit_unique w hfirst hk
      subst k
      exact hmin j (hj.1.symm ▸ hb) hlt
  · refine ⟨_,ha,?_⟩
    intro b hb h
    cases b <;> cases a
    · exact h
    · exact h
    · exact h
    · obtain ⟨j,_,hj,_⟩ := h
      exact noneHit ⟨j,hj.1.symm ▸ hb⟩

def number (em : EM) (w : Well r) (d : K → T) (i : K) :=
  rankOf (earlier r d) (earlier_wf em w d) (some (d i))

theorem sameRow (em : EM) (w : Well r) (d : K → T) {i j : K}
    (h : number em w d i = number em w d j) : d i = d j := by
  obtain ⟨u,hu⟩ : ∃ u, initialHit r d (d i) u := w.least _ ⟨i,rfl⟩
  obtain ⟨v,hv⟩ : ∃ v, initialHit r d (d j) v := w.least _ ⟨j,rfl⟩
  rcases w.tri u v with lt|eq|gt
  · have hr : earlier r d (some (d i)) (some (d j)) := ⟨u,v,hu,hv,lt⟩
    exact (rank_strict (earlier_wf em w d) hr h).elim
  · exact hu.1.symm.trans ((congrArg d eq).trans hv.1)
  · have hr : earlier r d (some (d j)) (some (d i)) := ⟨v,u,hv,hu,gt⟩
    exact (rank_strict (earlier_wf em w d) hr h.symm).elim

def row (s : Set (K × A)) (i : K) : Set A := {a | (i,a) ∈ s}

/-- Left side stores the table. Right side stores pointers. -/
def save (em : EM) (w : Well r) (s : Set (K × A)) :
    Set ((Hart (Set A) × A) ⊕ (K × Hart (Set A))) :=
  fun t => match t with
  | .inl (n,a) => ∃ i, number em w (row s) i = n ∧ (i,a) ∈ s
  | .inr (i,n) => number em w (row s) i = n

theorem readBit (em : EM) (w : Well r) (s : Set (K × A)) (i : K) (a : A) :
    (i,a) ∈ s ↔ ∃ n, Sum.inr (i,n) ∈ save em w s ∧ Sum.inl (n,a) ∈ save em w s := by
  constructor
  · exact fun h => ⟨number em w (row s) i, rfl, i, rfl, h⟩
  · rintro ⟨n, hn, j,hj,h⟩
    change number em w (row s) i = n at hn
    have he := sameRow em w (row s) (hj.trans hn.symm)
    change a ∈ row s i
    rw [← he]
    exact h

theorem compress (em : EM) (w : Well r) :
    Embeds (Set (K × A)) (Set ((Hart (Set A) × A) ⊕ (K × Hart (Set A)))) := by
  refine ⟨save em w,?_⟩
  intro s t he
  apply Set.ext
  rintro ⟨i,a⟩
  rw [readBit em w s,readBit em w t,he]

end OMA.S_mo_401912

namespace OMA.S_mo_401912

/-! Products, tagged sums, and finite lists with the length-first
lexicographic order. These constructions only use the specified
wellorders, without a simultaneous choice of orders. -/

variable {D L : Type} {r : D → D → Prop} {s : L → L → Prop}

def lexPair (r : D → D → Prop) (s : L → L → Prop) (x y : D × L) :=
  r x.1 y.1 ∨ (x.1 = y.1 ∧ s x.2 y.2)

theorem lexWell (u : Well r) (v : Well s) : Well (lexPair r s) where
  irrefl x h := h.elim (u.irrefl _) (fun e => v.irrefl _ e.2)
  trans := by
    rintro ⟨a,i⟩ ⟨b,j⟩ ⟨c,k⟩ h h'
    change r a c ∨ (a = c ∧ s i k)
    change r a b ∨ (a = b ∧ s i j) at h
    change r b c ∨ (b = c ∧ s j k) at h'
    rcases h with h|⟨rfl,h⟩ <;> rcases h' with h'|⟨rfl,h'⟩
    · exact .inl (u.trans h h')
    · exact .inl h
    · exact .inl h'
    · exact .inr ⟨rfl,v.trans h h'⟩
  tri := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    rcases u.tri a b with h|h|h
    · exact .inl (.inl h)
    · subst b
      rcases v.tri i j with t|t|t
      · exact .inl (.inr ⟨rfl,t⟩)
      · subst j; exact .inr (.inl rfl)
      · exact .inr (.inr (.inr ⟨rfl,t⟩))
    · exact .inr (.inr (.inl h))
  least := by
    rintro P ⟨⟨a,b⟩,hab⟩
    obtain ⟨x,hx,hmin⟩ := u.least (fun x => ∃ y, P (x,y)) ⟨a,b,hab⟩
    obtain ⟨y,hy,hmin'⟩ := v.least (fun y => P (x,y)) hx
    refine ⟨(x,y),hy,?_⟩
    rintro ⟨i,j⟩ hij he
    change r i x ∨ (i = x ∧ s j y) at he
    rcases he with h|⟨h,e⟩
    · exact hmin i ⟨_,hij⟩ h
    · subst i; exact hmin' j hij e

theorem woProd (u : WO D) (v : WO L) : WO (D × L) := by
  obtain ⟨_,r'⟩ := u
  obtain ⟨_,s'⟩ := v
  exact ⟨_,lexWell r' s'⟩

def lexSum (r : D → D → Prop) (s : L → L → Prop) : D ⊕ L → D ⊕ L → Prop
  | .inl i, .inl j => r i j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr i, .inr j => s i j

theorem sumWell (em : EM) (u : Well r) (v : Well s) : Well (lexSum r s) where
  irrefl := by rintro (x|x); exact u.irrefl x; exact v.irrefl x
  trans := by
    rintro (x|x) (y|y) (z|z) h k <;> simp only [lexSum] at h k ⊢
    · exact u.trans h k
    · exact v.trans h k
  tri := by
    rintro (x|x) (y|y)
    · exact (u.tri x y).imp_right (fun e => e.imp_left (congrArg Sum.inl))
    · exact .inl trivial
    · exact .inr (.inr trivial)
    · exact (v.tri x y).imp_right (fun e => e.imp_left (congrArg Sum.inr))
  least := by
    intro P h
    rcases em (∃ i, P (.inl i)) with hl|hl
    · obtain ⟨x,hx,hmin⟩ := u.least _ hl
      refine ⟨_,hx,?_⟩
      rintro (i|i) h'
      · exact hmin i h'
      · exact fun he => he
    · have hr : ∃ i, P (.inr i) := by
        obtain ⟨i|i,hi⟩ := h
        · exact (hl ⟨i,hi⟩).elim
        · exact ⟨i,hi⟩
      obtain ⟨x,hx,hmin⟩ := v.least _ hr
      refine ⟨_,hx,?_⟩
      rintro (i|i) h'
      · exact (hl ⟨i,h'⟩).elim
      · exact hmin i h'

theorem woSum (em : EM) (u : WO D) (v : WO L) : WO (D ⊕ L) := by
  obtain ⟨_,r'⟩ := u
  obtain ⟨_,s'⟩ := v
  exact ⟨_,sumWell em r' s'⟩

def dict (r : D → D → Prop) : List D → List D → Prop
  | [], _ => False
  | _::_, [] => False
  | a::x, b::y => r a b ∨ (a=b ∧ dict r x y)

lemma dict_trans (u : Well r) (x y z : List D)
    (h : dict r x y) (k : dict r y z) : dict r x z := by
  induction x generalizing y z with
  | nil => exact (show False from h).elim
  | cons a x ih =>
    cases y with
    | nil => exact (show False from h).elim
    | cons b y =>
      cases z with
      | nil => exact (show False from k).elim
      | cons c z =>
        rw [dict] at h k ⊢
        rcases h with h|⟨rfl,h⟩ <;> rcases k with k|⟨rfl,k⟩
        · exact .inl (u.trans h k)
        · exact .inl h
        · exact .inl k
        · exact .inr ⟨rfl,ih _ _ h k⟩

lemma dict_tri (u : Well r) (x y : List D) (he : x.length = y.length) :
    dict r x y ∨ x = y ∨ dict r y x := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .inr (.inl rfl)
    | cons => cases he
  | cons a x ih =>
    cases y with
    | nil => cases he
    | cons b y =>
      rw [dict,dict]
      rcases u.tri a b with h|h|h
      · exact .inl (.inl h)
      · subst b
        rcases ih y (Nat.succ.inj he) with k|k|k
        · exact .inl (.inr ⟨rfl,k⟩)
        · exact .inr (.inl (congrArg _ k))
        · exact .inr (.inr (.inr ⟨rfl,k⟩))
      · exact .inr (.inr (.inl h))

lemma dict_least (u : Well r) (n : ℕ) (P : List D → Prop)
    (h : ∃ l, P l ∧ l.length = n) :
    ∃ l, (P l ∧ l.length = n) ∧ ∀ m, P m → m.length = n → ¬dict r m l := by
  induction n generalizing P with
  | zero =>
    obtain ⟨_|⟨a,x⟩,hh,h⟩ := h
    · refine ⟨[],⟨hh,rfl⟩,?_⟩
      rintro (_|⟨b,y⟩) _ _ he <;> exact he
    · cases h
  | succ n ih =>
    obtain ⟨_|⟨a,x⟩,hh,h⟩ := h
    · cases h
    obtain ⟨b,hb,hmin⟩ := u.least (fun b => ∃ y, P (b::y) ∧ y.length = n)
      ⟨a,x,hh,Nat.succ.inj h⟩
    obtain ⟨y,⟨hy,hy'⟩,hmin'⟩ := ih (fun y => P (b::y)) hb
    refine ⟨b::y, ⟨hy,congrArg Nat.succ hy'⟩,?_⟩
    rintro (_|⟨c,z⟩) hz hz' hlt
    · exact hlt
    · rw [dict] at hlt
      rcases hlt with he|⟨he,hlt⟩
      · exact hmin c ⟨z,hz,Nat.succ.inj hz'⟩ he
      · subst c; exact hmin' z hz (Nat.succ.inj hz') hlt

def shortLex (r : D → D → Prop) (x y : List D) :=
  x.length < y.length ∨ (x.length = y.length ∧ dict r x y)

theorem shortWell (em : EM) (u : Well r) : Well (shortLex r) where
  irrefl x h := by
    rcases h with lt|⟨_,h⟩
    · exact Nat.lt_irrefl _ lt
    · induction x with
      | nil => exact h
      | cons a t ih =>
        rw [dict] at h
        exact h.elim (u.irrefl a) (fun k => ih rfl k.2)
  trans := by
    intro x y z h k
    rcases h with lt|⟨he,h⟩ <;> rcases k with gt|⟨ke,k⟩
    · exact .inl (Nat.lt_trans lt gt)
    · exact .inl (ke ▸ lt)
    · exact .inl (he.symm ▸ gt)
    · exact .inr ⟨he.trans ke,dict_trans u _ _ _ h k⟩
  tri := by
    intro x y
    rcases Nat.lt_trichotomy x.length y.length with h|h|h
    · exact .inl (.inl h)
    · rcases dict_tri u x y h with k|k|k
      · exact .inl (.inr ⟨h,k⟩)
      · exact .inr (.inl k)
      · exact .inr (.inr (.inr ⟨h.symm,k⟩))
    · exact .inr (.inr (.inl h))
  least := by
    rintro P ⟨x,hx⟩
    obtain ⟨n,h,hmin⟩ := min_of_wellFounded em Nat.lt_wfRel.wf
      (fun n => ∃ y, P y ∧ y.length = n) ⟨_,x,hx,rfl⟩
    obtain ⟨y,⟨hy,rfl⟩,hm⟩ := dict_least u n P h
    refine ⟨y,hy,?_⟩
    rintro z hz (lt|⟨he,hl⟩)
    · exact hmin _ ⟨z,hz,rfl⟩ lt
    · exact hm z hz he hl

theorem woList (em : EM) (u : WO D) : WO (List D) := by
  obtain ⟨_,h⟩ := u
  exact ⟨_,shortWell em h⟩

end OMA.S_mo_401912

namespace OMA.S_mo_401912

/-! K is a sufficiently large wellordered set of row indices. Store
the pointer for one row in a pair (row index, level). Using a list
coordinate on K avoids any infinite cardinal multiplication theorem. -/

abbrev Tag (A : Type) := Hart (Set A)
abbrev Store (A : Type) := Tag A × A
abbrev Large (A : Type) := Hart (Set (Store A))
abbrev Index (A : Type) := List (Tag A) × Large A
abbrev Pointers (A : Type) := Index A × Tag A
abbrev Grid (A : Type) := Index A × A
abbrev Archive (A : Type) := Store A ⊕ Pointers A

theorem indexWO (em : EM) (A : Type) : WO (Index A) :=
  woProd (woList em (hartWO em _)) (hartWO em _)

theorem ptrWO (em : EM) (A : Type) : WO (Pointers A) :=
  woProd (indexWO em A) (hartWO em _)

theorem storage (em : EM) (A : Type) : Embeds (Set (Grid A)) (Set (Archive A)) := by
  obtain ⟨_,w⟩ := indexWO em A
  exact compress em w

theorem noIndex (em : EM) (A : Type) : ¬ Embeds (Index A) (Set (Store A)) := by
  intro h
  apply hartBound em (Set (Store A))
  exact composeEmb (J := Index A) ⟨fun i => ([],i),fun _ _ he => congrArg Prod.snd he⟩ h

variable {A K D W : Type}

def traceSet (f : K × A → D ⊕ W) (k : K) : Set D :=
  {d | ∃ a, f (k,a) = Sum.inl d}

/-- Look at all points of each slice sent to the first summand.
Their images are pairwise disjoint sets. Except for the empty set
such traces distinguish all the slices. -/
theorem emptyTrace (em : EM) (big : ¬ Embeds K (Set D))
    {f : K × A → D ⊕ W} (hf : Function.Injective f) :
    ∃ k, ∀ a, ∃ w, f (k,a) = Sum.inr w := by
  apply notNot em
  intro no
  apply big
  refine ⟨traceSet f, ?_⟩
  intro i j he
  have has : ∃ d, ∃ a, f (i,a) = Sum.inl d := by
    apply notNot em
    intro hn
    apply no
    refine ⟨i,?_⟩
    intro a
    cases h : f (i,a) with
    | inr w => exact ⟨w,rfl⟩
    | inl d => exact (hn ⟨d,a,h⟩).elim
  obtain ⟨d, a, ha⟩ := has
  have hj : d ∈ traceSet f j := he ▸ (show d ∈ traceSet f i from ⟨a,ha⟩)
  obtain ⟨b,hb⟩ := hj
  exact congrArg Prod.fst (hf (ha.trans hb.symm))

theorem escape (em : EM) (uc : UniqueValues) (ord : WO W)
    (e : Embeds (Grid A) (Store A ⊕ W)) : WO A := by
  obtain ⟨f,hf⟩ := e
  obtain ⟨k,hk⟩ := emptyTrace em (noIndex em A) hf
  have single (a : A) : ∃! w, f (k,a) = Sum.inr w := by
    obtain ⟨w,hw⟩ := hk a
    exact ⟨w,hw,fun _ ht => Sum.inr.inj (ht.symm.trans hw)⟩
  obtain ⟨g,hg⟩ := uc A W (fun a w => f (k,a) = Sum.inr w) single
  apply ord.pull (f := g)
  intro a b h
  apply congrArg Prod.snd (a₁ := (k,a)) (a₂ := (k,b))
  exact hf ((hg a).trans ((congrArg Sum.inr h).trans (hg b).symm))

end OMA.S_mo_401912

namespace OMA.S_mo_401912

variable {A B : Type}

/-- Greedily pick a previously unused target value when possible. -/
theorem compare_with_wellorder (em : EM) (ac : Choice) (ord : WO A) (B : Type) :
    Embeds A B ∨ Embeds B A := by
  rcases em (Nonempty B) with yes|hn
  · obtain ⟨b₀⟩ := yes
    obtain ⟨r,w⟩ := ord
    have chooseOne : ∀ s : Set B, ∃ b, s.Nonempty → b ∈ s := by
      intro s
      rcases em s.Nonempty with h|h
      · obtain ⟨b,hb⟩ := h
        exact ⟨b,fun _ => hb⟩
      · exact ⟨b₀,fun he => (h he).elim⟩
    obtain ⟨pick,hpick⟩ := ac (Set B) B (fun s b => s.Nonempty → b ∈ s) chooseOne
    let F (x : A) (g : ∀ y, r y x → B) : B :=
      pick {b | ∀ y, ∀ h : r y x, g y h ≠ b}
    let f : A → B := (w.wf em).fix (C := fun _ => B) F
    rcases em (Function.Surjective f) with onto|notOnto
    · obtain ⟨k,hk⟩ := ac B A (fun b a => f a = b) onto
      exact .inr ⟨k,fun x y h => (hk x).symm.trans ((congrArg f h).trans (hk y))⟩
    · obtain ⟨z,hz⟩ := failsAll em notOnto
      have fresh (x y : A) (h : r y x) : f y ≠ f x := by
        let S : Set B := {b | ∀ i, r i x → f i ≠ b}
        have ne : S.Nonempty := ⟨z,fun i _ he => hz ⟨i,he⟩⟩
        have fx : f x = pick S := (w.wf em).fix_eq (C := fun _ => B) F x
        rw [fx]
        exact hpick S ne y h
      left
      refine ⟨f,?_⟩
      intro x y e
      rcases w.tri x y with h|h|h
      · exact (fresh y x h e).elim
      · exact h
      · exact (fresh x y h e.symm).elim
  · exact .inr ⟨fun b => (hn ⟨b⟩).elim, fun b _ _ => (hn ⟨b⟩).elim⟩

theorem wo_of_choice (em : EM) (ac : Choice) (A : Type) : WO A := by
  obtain ⟨f,hf⟩ := (compare_with_wellorder em ac (hartWO em A) A).resolve_left
    (hartBound em A)
  exact (hartWO em A).pull hf

theorem compare_sets (em : EM) (ac : Choice) (A B : Type) :
    Embeds A B ∨ Embeds B A :=
  compare_with_wellorder em ac (wo_of_choice em ac A) B

end OMA.S_mo_401912

namespace OMA.S_mo_401912

/-! A wellordered extra summand makes the comparison strict without
changing which summand can contain an entire nonwellorderable row. -/

abbrev Extra (A : Type) := Hart (Set (Grid A))
abbrev Extended (A : Type) := Store A ⊕ (Pointers A ⊕ Extra A)

def addSpace (A : Type) : Archive A → Extended A
  | .inl d => .inl d
  | .inr p => .inr (.inl p)

theorem strictStorage (em : EM) (A : Type) :
    Smaller (Set (Grid A)) (Set (Extended A)) := by
  constructor
  · apply composeEmb (storage em A)
    apply upPower
    refine ⟨addSpace A,?_⟩
    rintro (d|p) (e|q) he
    · exact congrArg Sum.inl (Sum.inl.inj he)
    · cases he
    · cases he
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj he))
  · intro rev
    apply hartBound em (Set (Grid A))
    refine composeEmb ?_ rev
    let mark : Extra A → Extended A := fun i => .inr (.inr i)
    refine ⟨fun i => {mark i},?_⟩
    intro i j he
    have hj : mark i ∈ ({mark j} : Set (Extended A)) :=
      (Iff.of_eq (congrFun he (mark i))).mp rfl
    exact Sum.inr.inj (Sum.inr.inj (show mark i = mark j from hj))

theorem reflectionChoice (em : EM) (uc : UniqueValues) (h : StrictReflection) : Choice := by
  apply choice_of_wo uc
  intro A
  have refl := h _ _ (strictStorage em A)
  exact escape em uc (woSum em (ptrWO em A) (hartWO em _)) refl.1

end OMA.S_mo_401912

namespace OMA.S_mo_401912

theorem strict_of_choice (em : EM) (ac : Choice) : StrictReflection := by
  intro X Y h
  have hn : ¬ Embeds Y X := fun e => h.2 (upPower e)
  exact ⟨(compare_sets em ac X Y).resolve_right hn, hn⟩

end OMA.S_mo_401912

open OMA.S_mo_401912

theorem OMA.solution : type_of% @OMA.S_mo_401912.main := by
  intro em uc
  exact ⟨reflectionChoice em uc, strict_of_choice em⟩
