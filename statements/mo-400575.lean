import Mathlib.Data.Set.Countable
import Mathlib.Order.WellFounded
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Choose

/-!
# The first countable ordinal omitted by a superstructure test

Source: https://mathoverflow.net/questions/400575 (Noah Schweber)
Credit: @Cameron-Lyons

Use the countable admissibles with infinity, as in the question.
For each transitive B in L_alpha containing omega, allow an ordinary
first-order membership formula with parameters in B and one marked
ordinal. Look at transitive sets containing B as a subset, closed
under arbitrary countable sequences of their members, satisfying
the formula. Take the downward closure of the marked ordinals.

Answer: the least alpha at which NONE of these downward spectra
equals [0,alpha). No infinitary syntax occurs in this test.

We give the two uniform translations and the least-ordinal argument.
I is omega one. The first translation takes a monotone enumeration
of sentences by levels, continuous at a. Use the actual alpha-c.e.
enumeration cut off at L_i, extended to all countable i by using
the same existential bounded definition, retaining well-formed
sentences. Every early list belongs to L_alpha, and collection
bounds the stages of every sublist in L_alpha.

Net uses a well-founded syntax graph. Atomic relations take finite
lists of arguments. An existential block may change any specified
countable set of variables. The output Table uses just five local
truth clauses with countably supported environments. These are
ordinary first-order set conditions inside a sufficiently closed
transitive set. In particular no purported internal evaluation of
arbitrary infinitary truth is needed. The accompanying solution
gives the set coding of these clauses, with explicit correctness
requirements on the computing superstructure.

In the other direction Test is an ordinary first-order formula,
with the fixed membership parameters and the marked object.
Presentations of the transitive sets are extensional well-founded
relations. Closed demands actual graphs of all omega sequences.
The corresponding infinitary theory is explicit, with a fixed
core and one extra assertion per earlier ordinal. The assertions
in any L_alpha subtheory have bounded indices, and all bounded
prefixes are themselves available in L_alpha. The second translation
avoids even the new ordinal constants. It uses recursively nested
height formulas over the single fixed vocabulary on B.

Finally we prove existence of the least omission using only
countability of the parameters available by each stage. The
interpretation of the two translations over the constructible
hierarchy, including the coding of syntax and Mostowski collapse,
is detailed in the accompanying proof.
-/

namespace OMA.S_mo_400575

variable {I : Type} [LinearOrder I]

def Initial (S : Set I) (a : I) := ∀ i, i ∈ S ↔ i < a

inductive Arg (A : Type) where
  | var (i : A)
  | const (c : A)

inductive Op (A : Type) where
  | eq (x y : Arg A)
  | rel (s : A) (xs : List (Arg A))
  | neg (t : A)
  | conj (ts : Set A)
  | block (vs : Set A) (t : A)

variable {A : Type}

def Op.children : Op A → Set A
  | .neg t | .block _ t => {t}
  | .conj ts => ts
  | _ => ∅

structure Net (A : Type) where
  op : A → Op A
  wf : WellFounded (fun t s => t ∈ (op s).children)
  short : ∀ s vs t, op s = .block vs t → vs.Countable

structure Obj (A : Type) where
  D : Type
  d : D
  c : A → D
  R : A → List D → Prop

variable {W : Net A} {M : Obj A}

def arg (M : Obj A) (v : A → M.D) : Arg A → M.D
  | .var i => v i
  | .const c => M.c c

def Agree (U : Set A) (v w : A → M.D) := ∀ i ∉ U, v i = w i

def evalOp (M : Obj A) (v : A → M.D) (o : Op A)
    (h : ∀ t ∈ o.children, (A → M.D) → Prop) : Prop :=
  match o with
  | .eq x y => arg M v x = arg M v y
  | .rel s xs => M.R s (xs.map (arg M v))
  | .neg t => ¬ h t rfl v
  | .conj ts => ∀ t (ht : t ∈ ts), h t ht v
  | .block U t => ∃ w, Agree (M := M) U v w ∧ h t rfl w

noncomputable def holds (W : Net A) (M : Obj A) (s : A) (v : A → M.D) : Prop :=
  W.wf.fix (C := fun _ => (A → M.D) → Prop)
    (fun t h w => evalOp M w (W.op t) h) s v

def Models (W : Net A) (S : Set A) :=
  ∃ M : Obj A, ∀ s ∈ S, holds W M s (fun _ => M.d)

def Sparse (M : Obj A) (v : A → M.D) := {i | v i ≠ M.d}.Countable

def Rule (M : Obj A) (H : A → (A → M.D) → Prop) (v : A → M.D) : Op A → Prop
  | .eq x y => arg M v x = arg M v y
  | .rel s xs => M.R s (xs.map (arg M v))
  | .neg t => ¬ H t v
  | .conj ts => ∀ t ∈ ts, H t v
  | .block U t => ∃ w, Sparse M w ∧ Agree (M := M) U v w ∧ H t w

def Table (W : Net A) (S : Set A) :=
  ∃ (M : Obj A) (H : A → (A → M.D) → Prop),
    (∀ s v, Sparse M v → (H s v ↔ Rule M H v (W.op s))) ∧
    ∀ s ∈ S, H s (fun _ => M.d)

def Exhausts (e : I → Set A) (a : I) :=
  Monotone e ∧ ∀ x ∈ e a, ∃ i < a, x ∈ e i

def SmallLists (e : I → Set A) (a : I) (F : Set (Set A)) :=
  (∀ i < a, e i ∈ F) ∧ ∀ S ∈ F, ∃ i < a, S ⊆ e i

def Counter (W : Net A) (e : I → Set A) (a : I) (F : Set (Set A)) :=
  (∀ S ∈ F, Models W S) ∧ ¬Models W (e a)

structure Data where
  B : Type
  count : Countable B
  mem : B → B → Prop
  num : ℕ → B

inductive Term (B : Type) where
  | obj (b : B)
  | var (n : ℕ)
  | mark

inductive Test (B : Type) where
  | eq (x y : Term B)
  | mem (x y : Term B)
  | neg (p : Test B)
  | both (p q : Test B)
  | some (p : Test B)

structure Space (B : Type) where
  X : Type
  E : X → X → Prop
  ref : B → X
  g : X

variable {B : Type}

def push {X : Type} (x : X) (v : ℕ → X) : ℕ → X
  | 0 => x
  | n+1 => v n

def val (P : Space B) (v : ℕ → P.X) : Term B → P.X
  | .obj b => P.ref b
  | .var n => v n
  | .mark => P.g

def sat (P : Space B) : Test B → (ℕ → P.X) → Prop
  | .eq x y, v => val P v x = val P v y
  | .mem x y, v => P.E (val P v x) (val P v y)
  | .neg p, v => ¬sat P p v
  | .both p q, v => sat P p v ∧ sat P q v
  | .some p, v => ∃ x, sat P p (push x v)

def Exact (D : Data) (P : Space D.B) :=
  Function.Injective P.ref ∧ ∀ b z, P.E z (P.ref b) ↔ ∃ c, D.mem c b ∧ z = P.ref c

def Upair (P : Space B) (s x y : P.X) := ∀ z, P.E z s ↔ z = x ∨ z = y

def GraphPair (P : Space B) (z x y : P.X) :=
  ∃ s t, Upair P s x x ∧ Upair P t x y ∧ Upair P z s t

def Closed (D : Data) (P : Space D.B) :=
  ∀ f : ℕ → P.X, ∃ u, ∀ z, P.E z u ↔ ∃ n, GraphPair P z (P.ref (D.num n)) (f n)

/-- All indicated ordered pairs must actually exist. -/
def Pairs (D : Data) (P : Space D.B) :=
  ∀ n y, ∃ z, GraphPair P z (P.ref (D.num n)) y

def Marked (P : Space B) :=
  (∀ x y, P.E x y → P.E y P.g → P.E x P.g) ∧
  (∀ x y z, P.E x y → P.E y z → P.E z P.g → P.E x z) ∧
  (∀ x y, P.E x P.g → P.E y P.g → x = y ∨ P.E x y ∨ P.E y x)

def Sound (D : Data) (P : Space D.B) :=
  WellFounded P.E ∧ (∀ x y, (∀ z, P.E z x ↔ P.E z y) → x = y) ∧
  Exact D P ∧ Pairs D P ∧ Closed D P ∧ Marked P

def Reach (P : Space B) (i : I) :=
  ∃ f : I → P.X, (∀ j < i, P.E (f j) P.g) ∧
    ∀ j < i, ∀ k < j, P.E (f k) (f j)

def spectrum (D : Data) (p : Test D.B) : Set I :=
  {i | ∃ P : Space D.B, Sound D P ∧ sat P p (fun _ => P.g) ∧ Reach P i}

inductive Expr (B I : Type) where
  | basic (t : Term B)
  | name (i : I)
  | col (n : ℕ)

inductive Inf (B I : Type) : Type 1 where
  | eq (x y : Expr B I)
  | mem (x y : Expr B I)
  | neg (p : Inf B I)
  | both (p q : Inf B I)
  | some (p : Inf B I)
  | seq (p : Inf B I)
  | any (K : Type) (small : Countable K) (f : K → Inf B I)

structure Env (P : Space B) (I : Type) where
  v : ℕ → P.X
  label : I → P.X
  col : ℕ → P.X

def read (P : Space B) (e : Env P I) : Expr B I → P.X
  | .basic t => val P e.v t
  | .name i => e.label i
  | .col n => e.col n

def trueAt (P : Space B) : Inf B I → Env P I → Prop
  | .eq x y, e => read P e x = read P e y
  | .mem x y, e => P.E (read P e x) (read P e y)
  | .neg p, e => ¬trueAt P p e
  | .both p q, e => trueAt P p e ∧ trueAt P q e
  | .some p, e => ∃ x, trueAt P p {e with v := push x e.v}
  | .seq p, e => ∃ f, trueAt P p {e with col := f}
  | .any _ _ f, e => ∃ k, trueAt P (f k) e

def Valid (p : Inf B I) (P : Space B) (f : I → P.X) :=
  trueAt P p ⟨fun _ => P.g,f,fun _ => P.g⟩

def Fits (p : Inf B I) (F : I → Inf B I) (S : Set I) :=
  ∃ (P : Space B) (f : I → P.X), Valid p P f ∧ ∀ i ∈ S, Valid (F i) P f

def DiagramGap (p : Inf B I) (F : I → Inf B I) (a : I) :=
  (∀ i < a, Fits p F (Set.Iio i)) ∧ ¬Fits p F (Set.Iio a)

def Translation (D : Data) (t : Test D.B) (I : Type) [LinearOrder I] :=
  ∃ (p : Inf D.B I) (F : I → Inf D.B I),
    (∀ (P : Space D.B) (f : I → P.X), Valid p P f ↔ Sound D P ∧ sat P t (fun _ => P.g)) ∧
    (∀ (P : Space D.B) (f : I → P.X) i, Valid (F i) P f ↔
      P.E (f i) P.g ∧ ∀ j < i, P.E (f j) (f i)) ∧
    (∀ a : I, Initial (spectrum D t) a ↔ DiagramGap p F a)

def Fixed (D : Data) (t : Test D.B) (I : Type) [LinearOrder I] :=
  ∃ (p : Inf D.B Empty) (F : I → Inf D.B Empty),
    (∀ (P : Space D.B), Valid p P Empty.elim ↔ Sound D P ∧ sat P t (fun _ => P.g)) ∧
    (∀ (P : Space D.B), Sound D P → ∀ a, (∀ i < a, Valid (F i) P Empty.elim) ↔ Reach P a) ∧
    ∀ a : I, a ∈ spectrum D t ↔ ∃ P : Space D.B, Valid p P Empty.elim ∧
      ∀ i < a, Valid (F i) P Empty.elim

def LeastAbove (k : Type) (rank : k → I) (s : k → Set I) (limit : I → Prop) (a : I) :=
  limit a ∧ (∀ j, rank j < a → ¬Initial (s j) a) ∧
  ∀ b < a, limit b → ∃ j, rank j < b ∧ Initial (s j) b

theorem main : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Uncountable I],
    (∀ i : I, (Set.Iio i).Countable) →
    (∀ (A : Type) (W : Net A) (e : I → Set A) (a : I) (F : Set (Set A)),
      Exhausts e a → SmallLists e a F →
      (Counter W e a F ↔ Initial {i | Table W (e i)} a)) ∧
    (∀ (D : Data) (p : Test D.B), Translation D p I ∧ Fixed D p I) ∧
    (∀ (k : Type) (rank : k → I) (s : k → Set I) (limit club : I → Prop),
      (∀ i, {j | rank j < i}.Countable) →
      (∀ i, club i → limit i) →
      (∀ i, ∃ j, i < j ∧ club j) →
      (∀ f : ℕ → I, StrictMono f → ∀ a, IsLUB (Set.range f) a → (∀ n, club (f n)) → club a) →
      (∀ b : I, ∃ a, b < a ∧ limit a ∧ ∀ j, rank j < a → ¬Initial (s j) a) ∧
      ∃! a, LeastAbove k rank s limit a) := by
  sorry

end OMA.S_mo_400575
