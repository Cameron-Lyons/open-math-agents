import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod

/-!
# A criterion for compactness of automorphism quantifiers

Source: https://mathoverflow.net/questions/474587 (Noah Schweber)
Credit: @Cameron-Lyons

We formulate a transfer principle for any fixed nice base S, for
example ordered fields as in the question. The sufficient condition
uses a definable S-structure and separation by a definable family
indexed by tuples in it. Within the given class of elementary theories
finite axiomatizability is also necessary.

Signatures are relational (use graphs for functions). A context has
any set of symbols and finitely many free variables. Formulas are
identified by their meanings on all nonempty domains with assignments.
A calculus contains equality and atomic formulas and is closed under
first-order operations and simultaneous substitution with parameters.
The logic is the intersection of all such calculi closed under the
specified quantifier. Adding a binary symbol to the ambient signature
binds the graph of the automorphism in its body.
-/

namespace OMA.S_mo_474587

structure Lang where
  Sym : Type
  ar : Sym → Type
  finite : ∀ i, Finite (ar i)

abbrev Model (L : Lang) (X : Type) := (i : L.Sym) → (L.ar i → X) → Prop

structure Ctx where
  L : Lang
  V : Type
  finite : Finite V

instance (c : Ctx) : Finite c.V := c.finite

structure Pt (c : Ctx) where
  X : Type
  inh : Nonempty X
  rel : Model c.L X
  val : c.V → X

abbrev Formula (c : Ctx) := Pt c → Prop

def more (c : Ctx) (I : Type) [Finite I] : Ctx := ⟨c.L,c.V ⊕ I,inferInstance⟩

variable {c d : Ctx} {I : Type} [Finite I]

def base (p : Pt (more c I)) : Pt c := ⟨p.X,p.inh,p.rel,p.val ∘ Sum.inl⟩

def tailVal (p : Pt (more c I)) : I → p.X := p.val ∘ Sum.inr

def push (p : Pt c) (v : I → p.X) : Pt (more c I) :=
  ⟨p.X,p.inh,p.rel,Sum.elim p.val v⟩

abbrev Family (c : Ctx) (I : Type) := (p : Pt c) → (I → p.X) → Prop

def asFormula (F : Family c I) : Formula (more c I) :=
  fun p => F (base p) (tailVal p)

structure Subst (c d : Ctx) where
  vars : d.V → c.V
  sym : ∀ i : d.L.Sym, Family c (d.L.ar i)

def applySub (s : Subst c d) (p : Pt c) : Pt d :=
  ⟨p.X,p.inh,fun i => s.sym i p,p.val ∘ s.vars⟩

instance (L : Lang) (i : L.Sym) : Finite (L.ar i) := L.finite i

structure Calc where
  ok : {c : Ctx} → Formula c → Prop
  top : ∀ {c}, ok (c := c) (fun _ => True)
  equal : ∀ {c} (i j : c.V), ok (c := c) (fun p => p.val i = p.val j)
  atom : ∀ {c} (i : c.L.Sym) (v : c.L.ar i → c.V),
    ok (c := c) (fun p => p.rel i (p.val ∘ v))
  neg : ∀ {c} {P : Formula c}, ok P → ok (fun p => ¬P p)
  conj : ∀ {c} {P Q : Formula c}, ok P → ok Q → ok (fun p => P p ∧ Q p)
  ex : ∀ {c} {I : Type} [Finite I] {P : Formula (more c I)},
    ok P → ok (c := c) (fun p => ∃ v, P (push p v))
  subst : ∀ {c d} (s : Subst c d) {P : Formula d},
    (∀ i, ok (asFormula (s.sym i))) → ok P → ok (P ∘ applySub s)

structure Obj (L : Lang) (X : Type) where
  dom : X → Prop
  rel : Model L X

abbrev ClassOf (L : Lang) := (X : Type) → Obj L X → Prop

abbrev Scheme (c : Ctx) (L : Lang) := (p : Pt c) → Obj L p.X

variable {L K : Lang} {X : Type}

def Presented (C : Calc) (A : Scheme c L) : Prop :=
  C.ok (asFormula (I := Unit) (c := c) fun p u => (A p).dom (u ())) ∧
    ∀ i : L.Sym, C.ok (asFormula (I := L.ar i) (c := c) fun p => (A p).rel i)

/-- One ordinary first-order test on the presented structure. -/
def First (T : ClassOf L) : Prop :=
  ∀ (C : Calc) (c : Ctx) (A : Scheme c L), Presented C A →
    C.ok (c := c) (fun p => T p.X (A p))

/-- A class axiomatized by a set of ordinary tests. -/
def Elementary (T : ClassOf L) : Prop :=
  ∃ B : Set (ClassOf L), (∀ b ∈ B, First b) ∧
    ∀ (X : Type), Nonempty X → ∀ A, T X A ↔ ∀ b ∈ B, b X A

abbrev Graph (X : Type) := X → X → Prop

structure Acts (A : Obj L X) (f : X → X) : Prop where
  into : ∀ x, A.dom x → A.dom (f x)
  inj : ∀ x y, A.dom x → A.dom y → f x = f y → x = y
  onto : ∀ y, A.dom y → ∃ x, A.dom x ∧ f x = y
  preserves : ∀ (i : L.Sym) (u : L.ar i → X), (∀ j, A.dom (u j)) →
    (A.rel i u ↔ A.rel i (f ∘ u))

def graphOf (A : Obj L X) (f : X → X) : Graph X :=
  fun x y => A.dom x ∧ f x = y

def Auto (A : Obj L X) (G : Graph X) : Prop :=
  ∃ f, Acts A f ∧ G = graphOf A f

def plus (L : Lang) (I : Type) [Finite I] : Lang where
  Sym := Option L.Sym
  ar := fun i => i.elim I L.ar
  finite := by intro i; cases i <;> simp only [Option.elim] <;> infer_instance

def bindGraph (c : Ctx) : Ctx := ⟨plus c.L Bool,c.V,c.finite⟩

def assign (p : Pt c) (G : Graph p.X) : Pt (bindGraph c) where
  X := p.X
  inh := p.inh
  rel := fun i => match i with
    | none => fun v => G (v false) (v true)
    | some j => p.rel j
  val := p.val

def quant (T : ClassOf L) (A : Scheme c L) (P : Formula (bindGraph c)) : Formula c :=
  fun p => T p.X (A p) → ∃ G, Auto (A p) G ∧ P (assign p G)

def Supports (C : Calc) (T : ClassOf L) : Prop :=
  ∀ (c : Ctx) (A : Scheme c L) (P : Formula (bindGraph c)),
    Presented C A → C.ok P → C.ok (quant T A P)

def closedCtx (J : Lang) : Ctx := ⟨J,Empty,inferInstance⟩

def Sentence (T : ClassOf L) (J : Lang) (P : Formula (closedCtx J)) : Prop :=
  ∀ C : Calc, Supports C T → C.ok P

def Sat {J : Lang} (s : Set (Formula (closedCtx J))) : Prop :=
  ∃ p, ∀ P ∈ s, P p

def Nice (T : ClassOf L) : Prop :=
  ∀ (J : Lang) (s : Set (Formula (closedCtx J))), (∀ P ∈ s, Sentence T J P) →
    (∀ t ⊆ s, t.Finite → Sat t) → Sat s

/-- The base structure and the membership test are given by fixed
parameter-free first-order formulas. The first argument of the
test is a tuple of adjustable parameters. -/
structure Separation (T : ClassOf L) (S : ClassOf K) where
  P : Type
  V : Type
  parFin : Finite P
  varFin : Finite V
  core : (X : Type) → Obj L X → Obj K X
  test : (X : Type) → Obj L X → (P → X) → X → (V → X) → Prop
  core_def : ∀ (C : Calc) (c : Ctx) (A : Scheme c L), Presented C A →
    Presented C (c := c) (fun p => core p.X (A p))
  test_def : ∀ (C : Calc) (c : Ctx) (A : Scheme c L), Presented C A →
    ∀ (a : P → c.V) (x : c.V) (u : V → c.V),
    C.ok (c := c) (fun p => test p.X (A p) (p.val ∘ a) (p.val x) (p.val ∘ u))
  models : ∀ X A, T X A → S X (core X A)
  inside : ∀ X A, T X A → ∀ x, (core X A).dom x → A.dom x
  restricts : ∀ X A, T X A → ∀ f, Acts A f → Acts (core X A) f
  invariant : ∀ X A, T X A → ∀ f, Acts A f →
    ∀ (a : P → X), (∀ i, A.dom (a i)) → ∀ x, A.dom x → ∀ u,
    (∀ i, (core X A).dom (u i)) →
      (test X A a x u ↔ test X A (f ∘ a) (f x) (f ∘ u))
  separates : ∀ X A, T X A → ∃ a : P → X, (∀ i, A.dom (a i)) ∧
    ∀ x y, A.dom x → A.dom y →
    (∀ u : V → X, (∀ i, (core X A).dom (u i)) →
      (test X A a x u ↔ test X A a y u)) → x = y

/-- For elementary classes with this separation property, niceness
is equivalent to one first-order axiom. The forward implication
in fact needs no separation hypothesis. -/
theorem main : ∀ {L K : Lang} [Finite L.Sym] [Finite K.Sym]
    (T : ClassOf L) (S : ClassOf K), Elementary T → Nice S →
    Nonempty (Separation T S) → (Nice T ↔ First T) := by
  sorry

end OMA.S_mo_474587
