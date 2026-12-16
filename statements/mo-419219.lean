import Mathlib.Data.Set.Countable
import Mathlib.Order.Bounds.Defs

/-!
# A countable relatively computable shadow is principal

Source: https://mathoverflow.net/questions/419219 (Noah Schweber)
Credit: @Cameron-Lyons

We obtain a countable potentially isomorphic copy, a stronger conclusion.
Use a finite relational language, replacing functions by graphs. The
natural number d(v) records length and the full atomic diagram on the
tuple v, including equalities. Lists are in reverse extension order.

J is a Harrison order at the least ordinal not generically computable
from the given structure. Clock records only the properties needed of
its well-founded part. Low is the usual effective bound on failure of
back-and-forth: a failed pair is lost at a clock in that part. In a
collapse with a copy not computing the ordinal, use the search tree
for an automorphism carrying one tuple to the other. A well-founded
search has Kleene-Brouwer order below the ordinal. The first assertion
checks the passage from such ranked searches to the loss predicate.
Loss is absolute by recursion on the well-founded initial segment.

The remaining argument takes place in the ground universe. Our only
auxiliary structures are padded unfoldings of a single explicit
edge-labelled transition system. At each step include infinitely
many copies of every outgoing edge. Isomorphism of the resulting
rooted trees is precisely bisimilarity. The system uses just the
atomic diagram, the clock order and finite parameters.

View represents the generic Muchnik preorder on isomorphism types,
including X and its substructures. The small types are the countably
infinite ones. We use only invariance under potential isomorphism,
faithfulness of the padded tree coding, and that a countable tree
with a presentation by a state of this computable system lies below
the source. These coding and computability facts and the choice of
the Harrison order are justified in the accompanying argument.
No assumption bounds the number of tuple types, or gives a small
presentation for the initial state of any tuple.
-/

namespace OMA.S_mo_419219

variable {U J A B : Type} [LinearOrder J]

structure Clock (J : Type) [LinearOrder J] where
  good : Set J
  down : ∀ {i j}, j ∈ good → i < j → i ∈ good
  wf : WellFounded (fun i j => i < j ∧ j ∈ good)
  next : ∀ i ∈ good, ∃ j ∈ good, i < j
  tail : ∀ i, i ∉ good → ∃ j, j < i ∧ j ∉ good

abbrev Tup (U : Type) := List U
abbrev Diagram (U : Type) := Tup U → ℕ

def System (d : Diagram U) (R : Tup U → Tup U → Prop) : Prop :=
  ∀ v w, R v w → d v = d w ∧
    (∀ x, ∃ y, R (x::v) (y::w)) ∧ (∀ y, ∃ x, R (x::v) (y::w))

def Twin (d : Diagram U) (v w : Tup U) : Prop := ∃ R, System d R ∧ R v w

def Copy (d : Diagram U) (S : Set U) : Prop :=
  ∃ R : Tup U → Tup U → Prop, R [] [] ∧ ∀ v w, R v w →
    (∀ y ∈ w, y ∈ S) ∧ d v = d w ∧
    (∀ x, ∃ y ∈ S, R (x::v) (y::w)) ∧ (∀ y ∈ S, ∃ x, R (x::v) (y::w))

inductive Loss (d : Diagram U) : J → Tup U → Tup U → Prop where
  | atom {i v w} : d v ≠ d w → Loss d i v w
  | left {i v w} (x : U) (f : U → J) : (∀ y, f y < i) →
      (∀ y, Loss d (f y) (x::v) (y::w)) → Loss d i v w
  | right {i v w} (y : U) (f : U → J) : (∀ x, f x < i) →
      (∀ x, Loss d (f x) (x::v) (y::w)) → Loss d i v w

def Low (H : Clock J) (d : Diagram U) : Prop :=
  ∀ v w, ¬ Twin d v w → ∃ i ∈ H.good, Loss d i v w

/-- The nodes of a search for an automorphism, including terminal failures.
A nonterminal node challenges one side and branches over all replies. -/
structure Search (H : Clock J) (d : Diagram U) (A : Type) where
  l : A → Tup U
  r : A → Tup U
  rank : A → J
  bounded : ∀ a, rank a ∈ H.good
  next : ∀ a, d (l a) = d (r a) →
    (∃ x, ∀ y, ∃ b, rank b < rank a ∧ l b = x::l a ∧ r b = y::r a) ∨
    (∃ y, ∀ x, ∃ b, rank b < rank a ∧ l b = x::l a ∧ r b = y::r a)

abbrev Net (A : Type) := ℕ → A → A → Prop

def Matches (E : Net A) (F : Net B) (R : A → B → Prop) : Prop :=
  ∀ a b, R a b → ∀ n,
    (∀ x, E n a x → ∃ y, F n b y ∧ R x y) ∧
    (∀ y, F n b y → ∃ x, E n a x ∧ R x y)

def Sim (E : Net A) (F : Net B) (a : A) (b : B) : Prop :=
  ∃ R, Matches E F R ∧ R a b

inductive State (U J : Type) where
  | root (v : Tup U)
  | cell (z i : J) (v : Tup U)
  | tick (i : J) (n : ℕ)

open State

/-- The first index of a cell stays fixed throughout a run.
Its second index decreases when the tuple grows. -/
inductive Step (d : Diagram U) : ℕ → State U J → State U J → Prop where
  | start {v} (i : J) : Step d 0 (root v) (cell i i v)
  | clock {z i v} : Step d 1 (cell z i v) (tick i 0)
  | read {z i v} : Step d 2 (cell z i v) (tick z (d v))
  | move {z i v j} (x : U) : j < i → Step d 3 (cell z i v) (cell z j (x::v))
  | lower {i n j} : j < i → Step d 4 (tick i n) (tick j 0)
  | count {i n m} : m < n → Step d 4 (tick i n) (tick i m)

structure View (U J D : Type) [LinearOrder J] [Preorder D] (d : Diagram U) where
  src : D
  small : Set D
  sub : Set U → D
  tree : Net ℕ → ℕ → D
  subCount : ∀ S, S.Countable → S.Infinite → sub S ∈ small
  invariant : ∀ S, Copy d S → sub S ≤ src ∧ src ≤ sub S
  treeCount : ∀ E i, tree E i ∈ small
  reflect : ∀ E F i j, tree E i = tree F j → Sim E F i j
  effective : ∀ E i (s : State U J), Sim (Step d) E s i → tree E i ≤ src

def shadow {D : Type} [Preorder D] {d : Diagram U} (V : View U J D d) : Set D :=
  {a | a ∈ V.small ∧ a ≤ V.src}

theorem main : ∀ (U J : Type) [LinearOrder J] (H : Clock J) (d : Diagram U),
    (∀ (A : Type) (T : Search H d A) (a : A), Loss d (T.rank a) (T.l a) (T.r a)) ∧
    (Infinite U → Countable J → Low H d →
      ∀ (D : Type) [Preorder D] (V : View U J D d), (shadow V).Countable →
        (∃ S : Set U, S.Countable ∧ S.Infinite ∧ Copy d S) ∧
        ∃ a, IsGreatest (shadow V) a) := by
  sorry

end OMA.S_mo_419219
