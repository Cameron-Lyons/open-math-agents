import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fin.Basic

/-!
# Is restricting class parameters to arguments of set functions consistent?

Source: https://mathoverflow.net/questions/412215 (Zuhair Al-Johar)
Credit: @Cameron-Lyons

Yes relative to Bernays reflection, and just as strong. The restriction
is that after fixing the class parameters, the other arguments range
over sets, and the values are sets. Arbitrary definable total functions
are allowed. A separate assertion treats the effect of dropping the
restriction on the other arguments.

We use the set and class normal form of the one-sorted question.
U is the domain of sets. By extensionality, objects are classes of
sets C, with a set represented by el x. C need not be the whole
external power set. In reflection over a transitive set d, class
variables range over objects included in D = el d. The formula
saying that an object is a member of some object now means it is a
member of D, since D itself is one of the objects. Set quantifiers
are thus restricted to D. Class equality is extensional, and a class
in a left membership position can first be equated with a set.
These reductions work also over the restricted domain.

There are separate stacks of set and class variables. emptyCtx resets
the free class slots to the empty class. Designated class parameters
use mark. In the Bernays formula this tests membership in a parameter
traced on D and ignores the second slot. In the function formula it
tests a graph atom with the original interpretation, without tracing
any parameter. Pairing reduces finite arities to one. A finite set of
formulas means their conjunction. We include the harmless requirements
that the domain contain the finitely many parameters and tags and be
closed under pairing and the displayed functions. These follow by
conjoining existence and totality statements. Thus graph syntax also
covers nested terms.

Sep is the part of Separation used below, with quantifiers bounded
to the objects over a given set. Class comprehension is a conclusion.
OpenArguments records just two necessary reflection instances if a
function can instead take a bound arbitrary class as input.
-/

namespace OMA.S_mo_412215

variable {U : Type*}

structure World (U : Type*) where
  el : U → Set U
  C : Set (Set U)
  zero : U
  one : U
  pair : U → U → U
  ext : Function.Injective el
  sets : ∀ x, el x ∈ C
  tags : zero ≠ one
  empty : el zero = ∅
  unit : el one = {zero}
  unordered : ∀ x y, ∃ z, el z = {x,y}
  code : ∀ x y z, z ∈ el (pair x y) ↔ el z = {x} ∨ el z = {x,y}
  inj : ∀ x y u v, pair x y = pair u v → x = u ∧ y = v

inductive Fm (n : ℕ) where
  | eq (i j : ℕ)
  | zero (i : ℕ)
  | one (i : ℕ)
  | mem (i j : ℕ)
  | member (i j : ℕ)
  | pair (i j k : ℕ)
  | mark (t : Fin n) (i j : ℕ)
  | neg (p : Fm n)
  | both (p q : Fm n)
  | emptyCtx (p : Fm n)
  | exS (p : Fm n)
  | exC (p : Fm n)

def push {V : Type*} (x : V) (e : ℕ → V) : ℕ → V
  | 0 => x
  | i+1 => e i

def blank : ℕ → Set U := fun _ => ∅

variable (W : World U) {n : ℕ}

def val (D : Set U) (R : Fin n → U → U → Prop) :
    Fm n → (ℕ → U) → (ℕ → Set U) → Prop
  | .eq i j, e, _ => e i = e j
  | .zero i, e, _ => e i = W.zero
  | .one i, e, _ => e i = W.one
  | .mem i j, e, _ => e i ∈ W.el (e j)
  | .member i j, e, u => e i ∈ u j
  | .pair i j k, e, _ => W.pair (e i) (e j) = e k
  | .mark t i j, e, _ => R t (e i) (e j)
  | .neg p, e, u => ¬val D R p e u
  | .both p q, e, u => val D R p e u ∧ val D R q e u
  | .emptyCtx p, e, _ => val D R p e blank
  | .exS p, e, u => ∃ x ∈ D, val D R p (push x e) u
  | .exC p, e, u => ∃ A ∈ W.C, A ⊆ D ∧ val D R p e (push A u)

def Traced (B : Fin n → Set U) (D : Set U) (t : Fin n) (x _ : U) :=
  x ∈ B t ∩ D

def Frozen (f : Fin n → U → U) (t : Fin n) (x y : U) := f t x = y

def Nice (D : Set U) :=
  (∀ x ∈ D, W.el x ⊆ D) ∧ W.zero ∈ D ∧ W.one ∈ D ∧
    ∀ x ∈ D, ∀ y ∈ D, W.pair x y ∈ D

def LocalTruth (D : Set U) (B : Fin n → Set U) (e : ℕ → U) (p : Fm n) :=
  {x | x ∈ D ∧ val W D (Traced B D) p (push x e) blank}

def Sep :=
  ∀ n (B : Fin n → Set U), (∀ i, B i ∈ W.C) →
    ∀ (e : ℕ → U), (Set.range e).Finite → ∀ (p : Fm n) d,
      ∃ a, W.el a = LocalTruth W (W.el d) B e p

def Comprehension :=
  ∀ n (B : Fin n → Set U), (∀ i, B i ∈ W.C) →
    ∀ (e : ℕ → U), (Set.range e).Finite → ∀ p : Fm n,
      LocalTruth W Set.univ B e p ∈ W.C

def Graph (f : U → U) := {z | ∃ x, W.pair x (f x) = z}

def Defined (f : U → U) :=
  ∃ (n : ℕ) (B : Fin n → Set U), (∀ i, B i ∈ W.C) ∧
    ∃ (e : ℕ → U), (Set.range e).Finite ∧
      ∃ p : Fm n, Graph W f = LocalTruth W Set.univ B e p

def TrueOn (D : Set U) (R : Fin n → U → U → Prop) (e : ℕ → U) (L : Set (Fm n)) :=
  ∀ p ∈ L, val W D R p e blank

def Bernays :=
  ∀ n (B : Fin n → Set U), (∀ i, B i ∈ W.C) →
    ∀ (e : ℕ → U), (Set.range e).Finite → ∀ L : Set (Fm n), L.Finite →
    TrueOn W Set.univ (Traced B Set.univ) e L →
    ∃ d, Nice W (W.el d) ∧ (∀ i, e i ∈ W.el d) ∧
      TrueOn W (W.el d) (Traced B (W.el d)) e L

def Guarded :=
  ∀ n (f : Fin n → U → U), (∀ i, Defined W (f i)) →
    ∀ (e : ℕ → U), (Set.range e).Finite → ∀ L : Set (Fm n), L.Finite →
    TrueOn W Set.univ (Frozen f) e L →
    ∃ d, Nice W (W.el d) ∧ (∀ i, e i ∈ W.el d) ∧
      (∀ i, ∀ x ∈ W.el d, f i x ∈ W.el d) ∧
      TrueOn W (W.el d) (Frozen f) e L

def OpenArguments :=
  ((∀ A ∈ W.C, ∃ x, W.el x = A) →
    ∃ d, ∀ A ∈ W.C, A ⊆ W.el d → ∃ x ∈ W.el d, W.el x = A) ∧
  (∀ f : Set U → U, (∀ x, f (W.el x) = x) →
    (∀ A, (¬∃ x, W.el x = A) → f A = W.zero) →
    (∃ A ∈ W.C, W.el (f A) ≠ A) →
    ∃ d, ∃ A ∈ W.C, A ⊆ W.el d ∧ W.el (f A) ≠ A)

theorem main : ∀ (U : Type*) (W : World U), Sep W →
    (Guarded W ↔ Bernays W) ∧ (Guarded W → Comprehension W) ∧ ¬ OpenArguments W := by
  sorry

end OMA.S_mo_412215
