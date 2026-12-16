import OMAStatements.S_mo_474587

/-!
# Transferring compactness along a definable family

First derive closure under finite conjunctions, blocks of quantifiers and
changes of context. The negative quantifier with false body gives the
necessary condition. For sufficiency, we check the ordinary graph test,
recover each actual action by matching profiles, and substitute the
recovered graph for a fresh symbol in an arbitrary body. The last step
transfers full compactness for every ambient signature.
-/

namespace OMA.S_mo_474587

variable {c d : Ctx} {I : Type} [Finite I] {C : Calc} {P Q : Formula c}

lemma change_ok (h : C.ok P) (same : ∀ p, P p ↔ Q p) : C.ok Q := by
  have eq : P = Q := funext fun p => propext (same p)
  exact eq ▸ h

lemma impl_ok (hp : C.ok P) (hq : C.ok Q) : C.ok (fun p => P p → Q p) := by
  apply change_ok (C.neg (C.conj hp (C.neg hq)))
  intro p
  exact not_and_not_right

lemma iff_ok (hp : C.ok P) (hq : C.ok Q) : C.ok (fun p => P p ↔ Q p) := by
  apply change_ok (C.conj (impl_ok hp hq) (impl_ok hq hp))
  intro p
  exact iff_iff_implies_and_implies.symm

lemma all_ok {R : Formula (more c I)} (h : C.ok R) :
    C.ok (c := c) (fun p => ∀ v : I → p.X, R (push p v)) := by
  apply change_ok (C.neg (C.ex (C.neg h)))
  intro p
  simp

lemma index_ok {ι : Type} [Finite ι] {R : ι → Formula c} (h : ∀ i, C.ok (R i)) :
    C.ok (c := c) (fun p => ∀ i, R i p) := by
  suffices ∀ (s : Set ι), s.Finite →
      C.ok (c := c) (fun p => ∀ i ∈ s, R i p) by
    apply change_ok (this _ Set.finite_univ)
    simp
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact change_ok C.top (by simp)
  | @insert i t _ _ ih =>
    apply change_ok (C.conj (h i) ih)
    simp

/-- Reindex a formula along variables and a renaming of symbols that
does not alter their argument types. -/
def weakening (c : Ctx) (I : Type) [Finite I] : Subst (more c I) c where
  vars := Sum.inl
  sym := fun i p => p.rel i

lemma project_ok (h : C.ok P) (I : Type) [Finite I] :
    C.ok (c := more c I) (fun p => P (base p)) := by
  apply C.subst (weakening c I) _ h
  intro i
  exact C.atom (c := more (more c I) (c.L.ar i)) i Sum.inr

lemma use_family {R : Family c I} (h : C.ok (asFormula R)) (v : I → c.V) :
    C.ok (c := c) (fun p => R p (p.val ∘ v)) := by
  let s : Subst c (more c I) := ⟨Sum.elim id v,fun i p => p.rel i⟩
  apply C.subst s _ h
  intro i
  change c.L.Sym at i
  exact C.atom (c := more c (c.L.ar i)) i Sum.inr

variable {L : Lang} {A : Scheme c L}

lemma dom_ok (h : Presented C A) (i : c.V) :
    C.ok (c := c) (fun p => (A p).dom (p.val i)) :=
  use_family (R := fun p (u : Unit → p.X) => (A p).dom (u ())) h.1 (fun _ => i)

lemma rel_ok (h : Presented C A) (i : L.Sym) (v : L.ar i → c.V) :
    C.ok (c := c) (fun p => (A p).rel i (p.val ∘ v)) :=
  use_family (R := fun p => (A p).rel i) (h.2 i) v

lemma subst_family {R : Family d I} (s : Subst c d)
    (rs : ∀ i, C.ok (asFormula (s.sym i))) (h : C.ok (asFormula R)) :
    C.ok (asFormula (c := c) (I := I) fun p => R (applySub s p)) := by
  let t : Subst (more c I) (more d I) :=
    ⟨Sum.map s.vars id,fun j p => s.sym j (base p)⟩
  apply C.subst t _ h
  intro i
  change d.L.Sym at i
  let u : Subst (more (more c I) (d.L.ar i)) (more c (d.L.ar i)) :=
    ⟨Sum.map Sum.inl id,fun j p => p.rel j⟩
  apply C.subst u _ (rs i)
  intro j
  change c.L.Sym at j
  exact C.atom (c := more (more (more c I) (d.L.ar i)) (c.L.ar j)) j Sum.inr

lemma subst_pres (s : Subst c d) (rs : ∀ i, C.ok (asFormula (s.sym i)))
    {B : Scheme d L} (h : Presented C B) :
    Presented C (c := c) (fun p => B (applySub s p)) := by
  exact ⟨subst_family (R := fun p (u : Unit → p.X) => (B p).dom (u ())) s rs h.1,
    fun i => subst_family (R := fun p => (B p).rel i) s rs (h.2 i)⟩

lemma pres_more (h : Presented C A) (I : Type) [Finite I] :
    Presented C (c := more c I) (fun p => A (base p)) := by
  apply subst_pres (weakening c I) _ h
  intro i
  exact C.atom (c := more (more c I) (c.L.ar i)) i Sum.inr

end OMA.S_mo_474587

namespace OMA.S_mo_474587
variable {L : Lang} {T : ClassOf L}

def named (L : Lang) := closedCtx (plus L Unit)

def readObj (p : Pt (named L)) : Obj L p.X where
  dom := fun x => p.rel none (fun _ => x)
  rel := fun i => p.rel (some i)

def packObj {X : Type} (hx : Nonempty X) (A : Obj L X) : Pt (named L) where
  X := X
  inh := hx
  val := Empty.elim
  rel := fun i => match i with
    | none => fun v => A.dom (v ())
    | some j => A.rel j

def interpreted (T : ClassOf L) : Formula (named L) := fun p => T p.X (readObj p)

lemma read_ok (C : Calc) (L : Lang) : Presented C (c := named L) (@readObj L) := by
  constructor
  · exact C.atom (c := more (named L) Unit) none (fun _ => Sum.inr ())
  · intro i
    exact C.atom (c := more (named L) (L.ar i)) (some i) Sum.inr

lemma first_top : First (L := L) (fun _ _ => True) := fun C _ _ _ => C.top

lemma first_conj {U : ClassOf L} (h : First T) (k : First U) :
    First (L := L) (fun X A => T X A ∧ U X A) :=
  fun C c A a => C.conj (h C c A a) (k C c A a)

def outside (T : ClassOf L) : Formula (named L) := fun p => ¬interpreted T p

lemma outside_ok : Sentence T (plus L Unit) (outside T) := by
  intro C h
  have used := h _ (@readObj L) (fun _ => ¬True) (read_ok C _) (C.neg C.top)
  apply change_ok used
  intro p
  simp [quant,outside,interpreted]

/-- The conditional quantifier with a false body defines failure of
membership. Compactness against an elementary presentation therefore
forces a finite conjunction of its tests to suffice. -/
lemma necessary (e : Elementary T) (n : Nice T) : First T := by
  classical
  obtain ⟨B,firstB,consists⟩ := e
  let s := insert (outside T) (interpreted '' B)
  have sent : ∀ P ∈ s, Sentence T (plus L Unit) P := by
    rintro P (rfl|⟨b,hb,rfl⟩)
    · exact outside_ok
    · exact fun C _ => firstB b hb C _ _ (read_ok C _)
  have fail : ¬Sat s := by
    rintro ⟨p,hp⟩
    apply hp (outside T) (Set.mem_insert _ _)
    apply (consists p.X p.inh (readObj p)).mpr
    intro b hb
    exact hp _ (Set.mem_insert_of_mem _ ⟨b,hb,rfl⟩)
  obtain ⟨t,sub,fin,bad⟩ : ∃ t ⊆ s, t.Finite ∧ ¬Sat t := by
    by_contra nope
    apply fail
    apply n _ s sent
    exact fun t ht hf => by_contra fun q => nope ⟨t,ht,hf,q⟩
  have combine : ∃ U : ClassOf L, First U ∧
      (∀ p : Pt (named L), interpreted T p → interpreted U p) ∧
      ∀ p, outside T p → interpreted U p → ∀ P ∈ t, P p := by
    clear bad
    induction t, fin using Set.Finite.induction_on with
    | empty => exact ⟨_,first_top,fun _ _ => trivial,by simp⟩
    | @insert P t _ _ ih =>
      obtain ⟨U,hu,fwd,holds⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) sub)
      rcases sub (Set.mem_insert P t) with eq|⟨b,hb,eq⟩
      · subst P
        refine ⟨U,hu,fwd,?_⟩
        rintro p ho h Q (rfl|mem)
        · exact ho
        · exact holds p ho h Q mem
      · subst P
        refine ⟨_,first_conj hu (firstB b hb),?_,?_⟩
        · intro p hp
          exact ⟨fwd p hp,(consists p.X p.inh (readObj p)).mp hp b hb⟩
        · rintro p ho ⟨h,g⟩ Q (rfl|mem)
          · exact g
          · exact holds p ho h Q mem
  obtain ⟨U,hu,fwd,holds⟩ := combine
  intro C c A ha
  apply change_ok (hu C c A ha)
  intro p
  let q := packObj p.inh (A p)
  constructor
  · intro h
    by_contra he
    exact bad ⟨q,holds q he h⟩
  · exact fwd q

end OMA.S_mo_474587

namespace OMA.S_mo_474587

variable {L : Lang} {X : Type}

def duo (x y : X) : Bool → X := fun i => if i then y else x

/-- The first-order graph conditions, displayed with finite blocks of
variables. Equality of inputs iff equality of outputs handles both
single-valuedness and injectivity. -/
def CheckGraph (A : Obj L X) (G : Graph X) : Prop :=
  (∀ w : Bool → X, G (w false) (w true) → A.dom (w false) ∧ A.dom (w true)) ∧
  (∀ w : Unit → X, A.dom (w ()) →
    (∃ v : Unit → X, G (w ()) (v ())) ∧ (∃ v : Unit → X, G (v ()) (w ()))) ∧
  (∀ u v : Bool → X, G (u false) (u true) → G (v false) (v true) →
    (u false = v false ↔ u true = v true)) ∧
  ∀ (i : L.Sym) (u v : L.ar i → X), (∀ j, G (u j) (v j)) → (A.rel i u ↔ A.rel i v)

lemma graph_test (A : Obj L X) (G : Graph X) : CheckGraph A G ↔ Auto A G := by
  classical
  constructor
  · rintro ⟨dom,total,same,atoms⟩
    have dg (x y : X) (h : G x y) : A.dom x ∧ A.dom y := dom (duo x y) h
    have one (x y z w : X) (a : G x y) (b : G z w) : x = z ↔ y = w :=
      same (duo x y) (duo z w) a b
    have chooseY (x : X) : ∃ y, A.dom x → G x y := by
      by_cases hx : A.dom x
      · obtain ⟨v,hv⟩ := (total (fun _ => x) hx).1
        exact ⟨v (),fun _ => hv⟩
      · exact ⟨x,fun h => (hx h).elim⟩
    choose f hf using chooseY
    refine ⟨f,⟨fun x h => (dg x _ (hf x h)).2,?_,?_,?_⟩,?_⟩
    · exact fun x y hx hy eq => (one x _ y _ (hf x hx) (hf y hy)).mpr eq
    · intro y hy
      obtain ⟨u,hu⟩ := (total (fun _ => y) hy).2
      have h := (dg (u ()) _ hu).1
      exact ⟨u (),h,(one _ _ _ _ (hf _ h) hu).mp rfl⟩
    · exact fun i u h => atoms i u (f ∘ u) fun j => hf _ (h j)
    · funext x y
      apply propext
      constructor
      · intro g
        have h := (dg _ _ g).1
        exact ⟨h,(one _ _ _ _ (hf x h) g).mp rfl⟩
      · rintro ⟨hx,rfl⟩
        exact hf x hx
  · rintro ⟨f,h,rfl⟩
    refine ⟨?_,?_,?_,?_⟩
    · rintro w ⟨hw,eq⟩
      exact ⟨hw,eq ▸ h.into _ hw⟩
    · intro w hw
      obtain ⟨x,hx,eq⟩ := h.onto _ hw
      exact ⟨⟨fun _ => f (w ()),hw,rfl⟩,fun _ => x,hx,eq⟩
    · rintro u v ⟨hu,eu⟩ ⟨hv,ev⟩
      rw [← eu,← ev]
      exact ⟨congrArg f,h.inj _ _ hu hv⟩
    · intro i u v hv
      have ev : f ∘ u = v := funext fun j => (hv j).2
      rw [← ev]
      exact h.preserves i u (fun j => (hv j).1)

abbrev GraphScheme (c : Ctx) := (p : Pt c) → Graph p.X

def Known (C : Calc) {c : Ctx} (G : GraphScheme c) : Prop :=
  C.ok (asFormula (I := Bool) (c := c) fun p v => G p (v false) (v true))

variable {c : Ctx} {C : Calc} {G : GraphScheme c} {A : Scheme c L}

lemma edge_ok (g : Known C G) (x y : c.V) :
    C.ok (c := c) (fun p => G p (p.val x) (p.val y)) :=
  use_family (R := fun p (u : Bool → p.X) => G p (u false) (u true)) g (duo x y)

lemma graph_more (g : Known C G) (I : Type) [Finite I] :
    Known C (c := more c I) (fun p => G (base p)) := by
  apply subst_family (R := fun p (u : Bool → p.X) => G p (u false) (u true))
    (weakening c I) _ g
  intro i
  exact C.atom (c := more (more c I) (c.L.ar i)) i Sum.inr

lemma guard_ok [Finite L.Sym] (h : Presented C A) (g : Known C G) :
    C.ok (c := c) (fun p => Auto (A p) (G p)) := by
  apply change_ok (P := (fun p => CheckGraph (A p) (G p))) _ (fun p => graph_test _ _)
  unfold CheckGraph
  refine C.conj ?_ (C.conj ?_ (C.conj ?_ ?_))
  · have dom := pres_more h Bool
    exact all_ok (impl_ok (edge_ok (graph_more g Bool) (.inr false) (.inr true))
      (C.conj (dom_ok dom (.inr false)) (dom_ok dom (.inr true))))
  · have gg := graph_more (graph_more g Unit) Unit
    exact all_ok (impl_ok (dom_ok (pres_more h Unit) (.inr ())) (C.conj
      (C.ex (edge_ok gg (.inl (.inr ())) (.inr ())))
      (C.ex (edge_ok gg (.inr ()) (.inl (.inr ()))))))
  · have gg := graph_more (graph_more g Bool) Bool
    exact all_ok (all_ok (impl_ok (edge_ok gg (.inl (.inr false)) (.inl (.inr true)))
      (impl_ok (edge_ok gg (.inr false) (.inr true))
        (iff_ok (C.equal (c := more (more c Bool) Bool) (.inl (.inr false)) (.inr false))
          (C.equal (c := more (more c Bool) Bool) (.inl (.inr true)) (.inr true))))))
  · apply index_ok
    intro i
    have gg := graph_more (graph_more g (L.ar i)) (L.ar i)
    have aa := pres_more (pres_more h (L.ar i)) (L.ar i)
    exact all_ok (all_ok (impl_ok
      (index_ok (c := more (more c (L.ar i)) (L.ar i)) (ι := L.ar i) (R := fun j p => G (base (base p))
          (p.val (.inl (.inr j))) (p.val (.inr j)))
        (fun j => edge_ok gg (.inl (.inr j)) (.inr j)))
      (iff_ok (rel_ok aa i (fun j => .inl (.inr j))) (rel_ok aa i Sum.inr))))

end OMA.S_mo_474587

namespace OMA.S_mo_474587

variable {L K : Lang} {T : ClassOf L} {S : ClassOf K}
variable (s : Separation T S) {X : Type}

instance : Finite s.P := s.parFin
instance : Finite s.V := s.varFin

/-- Compare profiles over the base using the proposed automorphism
of that base and two guesses for a parameter tuple and its image. -/
def recover (A : Obj L X) (H : Graph X) (a b : s.P → X) : Graph X :=
  fun x y => A.dom x ∧ A.dom y ∧
    ∀ u v : s.V → X, (∀ i, H (u i) (v i)) →
      (s.test X A a x u ↔ s.test X A b y v)

lemma recover_action {A : Obj L X} (model : T X A) {f : X → X} (hf : Acts A f) :
    ∃ a b : s.P → X,
      recover s A (graphOf (s.core X A) f) a b = graphOf A f := by
  obtain ⟨a,ha,sep⟩ := s.separates X A model
  refine ⟨a,f ∘ a,?_⟩
  funext x y
  apply propext
  constructor
  · rintro ⟨hx,hy,cmp⟩
    obtain ⟨z,hz,rfl⟩ := hf.onto _ hy
    refine ⟨hx,congrArg f (sep x z hx hz ?_)⟩
    intro u hu
    have test := cmp u (f ∘ u) (fun i => ⟨hu i,rfl⟩)
    exact test.trans (s.invariant _ _ model f hf a ha z hz u hu).symm
  · rintro ⟨hx,rfl⟩
    refine ⟨hx,hf.into _ hx,?_⟩
    intro u v h
    have h1 : f ∘ u = v := funext fun i => (h i).2
    rw [← h1]
    exact s.invariant _ _ model f hf a ha x hx u (fun i => (h i).1)

variable {c : Ctx} {C : Calc} {G : GraphScheme c} {A : Scheme c L}

/-- The candidate graph has a first-order definition over the
base graph, uniformly in the two parameter tuples. -/
lemma recover_ok (h : Presented C A) (g : Known C G) (a b : s.P → c.V) :
    Known C (c := c) (fun p => recover s (A p) (G p) (p.val ∘ a) (p.val ∘ b)) := by
  have aa := pres_more h Bool
  have aaa := pres_more (pres_more aa s.V) s.V
  have gg := graph_more (graph_more (graph_more g Bool) s.V) s.V
  let t := more (more (more c Bool) s.V) s.V
  let lift : c.V → t.V := fun i => .inl (.inl (.inl i))
  let x : t.V := .inl (.inl (.inr false))
  let y : t.V := .inl (.inl (.inr true))
  let u : s.V → t.V := fun i => .inl (.inr i)
  let v : s.V → t.V := Sum.inr
  have block := index_ok (c := t) (ι := s.V)
    (R := fun i p => G (base (base (base p))) (p.val (u i)) (p.val (v i)))
    (fun i => edge_ok gg (u i) (v i))
  have left := s.test_def C t _ aaa (lift ∘ a) x u
  have right := s.test_def C t _ aaa (lift ∘ b) y v
  exact C.conj (dom_ok aa (.inr false)) (C.conj (dom_ok aa (.inr true))
    (all_ok (all_ok (impl_ok block (iff_ok left right)))))

end OMA.S_mo_474587

namespace OMA.S_mo_474587

variable {c d : Ctx} {C : Calc}

def stripH (c : Ctx) : Subst (bindGraph c) c :=
  ⟨id,fun i p => p.rel (some i)⟩

lemma strip_ok (C : Calc) (c : Ctx) :
    ∀ i, C.ok (asFormula ((stripH c).sym i)) := by
  intro i
  exact C.atom (c := more (bindGraph c) (c.L.ar i)) (some i) Sum.inr

def readH (c : Ctx) : GraphScheme (bindGraph c) :=
  fun p x y => p.rel none (duo x y)

lemma readH_ok (C : Calc) (c : Ctx) : Known C (readH c) := by
  apply change_ok (C.atom (c := more (bindGraph c) Bool) none Sum.inr)
  intro p
  have eq : duo (p.val (.inr false)) (p.val (.inr true)) = p.val ∘ Sum.inr := by
    funext b
    cases b <;> rfl
  change p.rel none (p.val ∘ Sum.inr) ↔
    p.rel none (duo (p.val (.inr false)) (p.val (.inr true)))
  rw [eq]
  rfl

def addH (t : Subst d c) (G : GraphScheme d) : Subst d (bindGraph c) where
  vars := t.vars
  sym := fun i => match i with
    | none => fun p v => G p (v false) (v true)
    | some j => t.sym j

lemma replace_ok (t : Subst d c) (rs : ∀ i, C.ok (asFormula (t.sym i)))
    {G : GraphScheme d} (hg : Known C G) {P : Formula (bindGraph c)} (hp : C.ok P) :
    C.ok (c := d) (fun p => P (assign (applySub t p) (G p))) := by
  have ok : ∀ i, C.ok (asFormula ((addH t G).sym i)) := by
    intro i
    change Option c.L.Sym at i
    cases i with
    | none => exact hg
    | some j => exact rs j
  apply change_ok (C.subst (addH t G) ok hp)
  intro p
  have eq : applySub (addH t G) p = assign (applySub t p) (G p) := by
    unfold assign applySub
    congr 1
    funext i
    change Option c.L.Sym at i
    cases i <;> rfl
  change P (applySub (addH t G) p) ↔ _
  rw [eq]

variable {L K : Lang} {T : ClassOf L} {S : ClassOf K}
variable (s : Separation T S) {A : Scheme c L} {P : Formula (bindGraph c)}

def testBody (A : Scheme c L) (P : Formula (bindGraph c)) : Formula (bindGraph c) :=
  fun p =>
    let q := applySub (stripH c) p
    ∃ a b : s.P → p.X,
      let G := recover s (A q) (readH c p) a b
      Auto (A q) G ∧ P (assign q G)

lemma body_ok [Finite L.Sym] (h : Presented C A) (hp : C.ok P) :
    C.ok (testBody s A P) := by
  let d := more (more (bindGraph c) s.P) s.P
  let t : Subst d c :=
    ⟨fun i => .inl (.inl i),fun i p => p.rel (some i)⟩
  have rs : ∀ i, C.ok (asFormula (t.sym i)) := by
    intro i
    exact C.atom (c := more d (c.L.ar i)) (some i) Sum.inr
  have ad := subst_pres t rs h
  have gd := graph_more (graph_more (readH_ok C c) s.P) s.P
  have candidate := recover_ok s ad gd (fun i => .inl (.inr i)) Sum.inr
  have both := C.conj (guard_ok ad candidate) (replace_ok t rs candidate hp)
  exact C.ex (C.ex both)

end OMA.S_mo_474587

namespace OMA.S_mo_474587

variable {L K : Lang} {T : ClassOf L} {S : ClassOf K}

/-- A model check followed by a single base quantifier suffices.
The inner automorphism check discards bad guesses and base actions
that do not extend. -/
lemma translate [Finite L.Sym] (s : Separation T S) (singleT : First T)
    {C : Calc} (support : Supports C S) : Supports C T := by
  intro c A P h hp
  have outer := support c _ _ (s.core_def C c A h) (body_ok s h hp)
  apply change_ok (impl_ok (singleT C c A h) outer)
  intro p
  constructor
  · intro solve model
    obtain ⟨H,_,a,b,valid,truth⟩ := solve model (s.models p.X (A p) model)
    exact ⟨_,valid,truth⟩
  · intro solve model _
    obtain ⟨G,⟨f,hf,rfl⟩,truth⟩ := solve model
    let H := graphOf (s.core p.X (A p)) f
    obtain ⟨a,b,eq⟩ := recover_action s model hf
    refine ⟨H,⟨f,s.restricts _ _ model f hf,rfl⟩,a,b,?_⟩
    change Auto (A p) (recover s (A p) H a b) ∧ P (assign p (recover s (A p) H a b))
    unfold H
    rw [eq]
    exact ⟨⟨f,hf,rfl⟩,truth⟩

lemma sufficient [Finite L.Sym] (s : Separation T S) (singleT : First T) (h : Nice S) :
    Nice T := by
  intro J laws legal
  apply h J laws
  intro P hp C support
  exact legal P hp C (translate s singleT support)

end OMA.S_mo_474587

open OMA.S_mo_474587

theorem OMA.solution : type_of% @OMA.S_mo_474587.main := by
  rintro L K _ _ T S e h ⟨s⟩
  exact ⟨necessary e,fun a => sufficient s a h⟩
