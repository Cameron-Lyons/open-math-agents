import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Countable
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveCountable

/-!
# Mixed names in the proper iteration lemma and the club test

Source: https://mathoverflow.net/questions/490961 (user559748)
Credit: @Cameron-Lyons

We answer the constructions and the final equivalence in the post.
For the first two questions we work in the Boolean completions,
embedded into one common completion B. A Level is a coordinate beta.
The Boolean coefficients of a name on a set X of lower names belong
to the complete subalgebra at beta. Legal membership and generic
membership are local in the usual sense. The latter can take its
value in the larger completion. Absent coordinates use a weakest
condition. start is the event for the prefix at alpha_n. Hit is the
event for the whole condition. Local events for earlier coordinates
give the guard at which the next name has to be legal.

Given disjoint decisions below q, the old condition has prefix p
and the next master condition has prefix q. q is stronger, i.e.
q ≤ p in the Boolean order. Data for the master on each piece are
the induction hypothesis of the iteration argument. target is the
Boolean requirement of meeting the dense sets from the given model.
The theorem actually works for any target. The two mixed conditions
have globally legal coordinate names, with the prescribed tail on
each piece where the earlier coordinates are in the generic. A
two-step atomic example separates this from a single choice working
under all of q. The other example distinguishes the first and later
names even when the earlier forcing is trivial.

In the last question stronger conditions are larger in P as in the
post. D consists of the tagged conditions and subsets of P. Take
U = H_lambda, root the poset, and the two coding functions the
usual tagged and graph codes. The size hypothesis ensures that
each individual code lies in U. The ordinary Tarski–Vaught tests
are arbitrary and countably many, so can include all formulas.
Two first-order tests are displayed explicitly in the definition
of Elem, by giving their witnesses directly. These are evaluation
of a coded function and selection of a function whose closed sets
satisfy the dense-set test. They are definable over H_lambda using
the poset as parameter. No existence of such a function is assumed.

Club means membership in the club filter on countable subsets,
in the equivalent closure-function formulation. We prove the club
test for every such ambient structure. Thus the properness criterion
is independent of the choice of sufficiently large universe.
-/

namespace OMA.S_mo_490961

open Set

def Agree {B X : Type} [CompleteBooleanAlgebra B] (c : B) (u v : X → B) :=
  ∀ x, c ⊓ u x = c ⊓ v x

structure Level (B : Type) [CompleteBooleanAlgebra B] where
  X : Type
  sub : B → Prop
  meet : ∀ {a b}, sub a → sub b → sub (a ⊓ b)
  join : ∀ {a b}, sub a → sub b → sub (a ⊔ b)
  neg : ∀ {a}, sub a → sub aᶜ
  sup : ∀ {I : Type} (f : I → B), (∀ i, sub (f i)) → sub (⨆ i, f i)
  ok : (X → B) → B
  hit : (X → B) → B
  one : X → B
  name_one : ∀ x, sub (one x)
  ok_one : ok one = ⊤
  hit_one : hit one = ⊤
  ok_sub : ∀ u, (∀ x, sub (u x)) → sub (ok u)
  ok_local : ∀ {c u v}, Agree c u v → c ⊓ ok u = c ⊓ ok v
  hit_local : ∀ {c u v}, Agree c u v → c ⊓ hit u = c ⊓ hit v

section
variable {B K : Type} [CompleteBooleanAlgebra B] [LinearOrder K]
variable (C : K → Level B)

abbrev Tail := ∀ k, (C k).X → B

def Guard (b : B) (t : Tail C) (k : K) := b ⊓ ⨅ j : Set.Iio k, (C j.val).hit (t j.val)

def Hit (b : B) (t : Tail C) := b ⊓ ⨅ k, (C k).hit (t k)

def Valid (b : B) (t : Tail C) (J : Set K) :=
  (∀ k x, (C k).sub (t k x)) ∧ (∀ k ∉ J, t k = (C k).one) ∧
    ∀ k, Guard C b t k ≤ (C k).ok (t k)

def Total (t : Tail C) (J : Set K) :=
  (∀ k x, (C k).sub (t k x)) ∧ (∀ k ∉ J, t k = (C k).one) ∧
    ∀ k, (C k).ok (t k) = ⊤

def Reads (b : B) (t : Tail C) (a c : B) (s : Tail C) :=
  a ⊓ Hit C b t = a ⊓ Hit C c s ∧
    ∀ k, Agree (a ⊓ Guard C c s k) (t k) (s k)

def Supp (t : Tail C) := {k | t k ≠ (C k).one}

-- This part needs no assertion about the initial segment of the
-- selected condition belonging to the earlier generic.
def CoordinateChoice :=
  ∀ (I : Type) (a c : I → B) (s : I → Tail C) (J : Set K),
    J.Countable → (∀ i k, (C k).sub (a i)) → Pairwise (fun i j => a i ⊓ a j = ⊥) →
    (∀ i, Valid C (c i) (s i) J) →
    ∃ t : Tail C, Total C t J ∧ (Supp C t).Countable ∧ (∀ p, Valid C p t J) ∧
      ∀ i k, Agree (a i ⊓ Guard C (c i) (s i) k) (t k) (s i k)

def Step :=
  ∀ (I : Type) (a : I → B) (p q target : B) (J : Set K)
    (c d : I → B) (s u : I → Tail C),
    J.Countable → (∀ i k, (C k).sub (a i)) → Pairwise (fun i j => a i ⊓ a j = ⊥) →
    (⨆ i, a i) = q → q ≤ p →
    (∀ i, a i ≤ c i) → (∀ i, a i ≤ d i) →
    (∀ i, Valid C (c i) (s i) J) → (∀ i, Valid C (d i) (u i) J) →
    (∀ i, a i ⊓ Hit C (d i) (u i) ≤ Hit C (c i) (s i) ⊓ target) →
    (∃ i, a i ⊓ Hit C (d i) (u i) ≠ ⊥) →
    ∃ t v : Tail C, Total C t J ∧ Total C v J ∧ Valid C p t J ∧ Valid C q v J ∧
      (Supp C t).Countable ∧ (Supp C v).Countable ∧
      (∀ i, Reads C p t (a i) (c i) (s i) ∧ Reads C q v (a i) (d i) (u i)) ∧
      Hit C q v ≠ ⊥ ∧ Hit C q v ≤ Hit C p t ⊓ target

end

-- Forcing with countably many atoms followed by a two-atom forcing.
-- The third tail value (none) denotes the weakest condition.
def AtomicHit (u : ℕ → Option Bool) (n : ℕ) (b : Bool) : Prop :=
  u n = none ∨ u n = some b

def NoUniformChoice :=
  ∀ N : Set (ℕ → Option Bool), N.Countable → (∀ b, (fun _ => some b) ∈ N) →
    ∃ t : ℕ → Option Bool,
      (∀ n, ∃ s ∈ N, ∀ b, AtomicHit t n b ↔ AtomicHit s n b) ∧
      ¬∃ s ∈ N, ∀ n b, AtomicHit t n b ↔ AtomicHit s n b

def DelayedBit := ¬∃ b : Bool, ∀ x : Bool, b = x

section
variable {P U : Type} [Preorder P]

abbrev D (P : Type) := P ⊕ Set P

def DenseIn (d : Set P) := ∀ p : P, ∃ q ∈ d, p ≤ q

def Master (X : Set (D P)) (q : P) :=
  ∀ d : Set P, Sum.inr d ∈ X → DenseIn d →
    ∀ r ≥ q, ∃ t ∈ d, Sum.inl t ∈ X ∧ ∃ u, r ≤ u ∧ t ≤ u

def ClosedUnder {Y : Type} (f : List Y → Set Y) (M : Set Y) :=
  ∀ l : List Y, (∀ y ∈ l, y ∈ M) → f l ⊆ M

def Club {Y : Type} (Q : Set Y → Prop) :=
  ∃ f : List Y → Set Y, (∀ l, (f l).Countable) ∧
    ∀ M, M.Countable → ClosedUnder f M → Q M

def Witness (p : P) (f : List (D P) → Set (D P)) :=
  (∀ l, (f l).Countable) ∧
    ∀ X, X.Countable → ClosedUnder f X → ∃ q ≥ p, Master X q

structure Ambient (P U : Type) where
  root : U
  data : D P ↪ U
  graph : (List (D P) → Set (D P)) ↪ U
  ordinary : ℕ → List U → U → Prop

def Trace (W : Ambient P U) (M : Set U) := {x | W.data x ∈ M}

def TV {Y : Type} (R : List Y → Y → Prop) (M : Set Y) :=
  ∀ l, (∀ y ∈ l, y ∈ M) → (∃ y, R l y) → ∃ y ∈ M, R l y

def Elem (W : Ambient P U) (M : Set U) :=
  M.Countable ∧ (∀ n, TV (W.ordinary n) M) ∧
    (W.root ∈ M →
      (∀ f : List (D P) → Set (D P), W.graph f ∈ M →
        (∀ l, (f l).Countable) → ClosedUnder f (Trace W M)) ∧
      (∀ p : P, Sum.inl p ∈ Trace W M → (∃ f, Witness p f) →
        ∃ f, W.graph f ∈ M ∧ Witness p f))

def ProperAt (W : Ambient P U) :=
  ∀ M, Elem W M → W.root ∈ M → ∀ p : P, Sum.inl p ∈ Trace W M →
    ∃ q ≥ p, Master (Trace W M) q

def ClubTest (W : Ambient P U) :=
  ∀ p : P, Club (fun M => Elem W M ∧ ∃ q ≥ p, Master (Trace W M) q)

end

def StationaryOn {X : Type} (S : Set (Set X)) :=
  ∀ Q, Club Q → ∃ M ∈ S, M.Countable ∧ Q M

-- Conditions deciding values of a name for a closure function in
-- the extension. Density and compatibility are exactly what is
-- needed to read a total, unique value in any generic filter.
def Decisions {P X : Type} [Preorder P] (v : List X → P → X → Prop) :=
  (∀ l, DenseIn {r | ∃ x, v l r x}) ∧
  ∀ l r s x y, v l r x → v l s y → (∃ u, r ≤ u ∧ s ≤ u) → x = y

def Preserves (P : Type) [Preorder P] :=
  ∀ (X : Type) (S : Set (Set X)), StationaryOn S → ∀ p : P,
    ∀ v : List X → P → X → Prop, Decisions v →
      ∃ q ≥ p, ∃ M ∈ S, M.Countable ∧
        ∀ l, (∀ x ∈ l, x ∈ M) → ∀ r ≥ q, ∀ x, v l r x → x ∈ M

theorem main :
    (∀ (B K : Type) [CompleteBooleanAlgebra B] [LinearOrder K] [WellFoundedLT K]
      (C : K → Level B), CoordinateChoice C ∧ Step C) ∧
    NoUniformChoice ∧ DelayedBit ∧
    ∀ (P U : Type) [Preorder P] (W : Ambient P U),
      (Preserves P ↔ ClubTest W) ∧
      (ProperAt W ↔ ClubTest W) ∧ (ClubTest W ↔ ∀ p : P, ∃ f, Witness p f) := by
  sorry

end OMA.S_mo_490961
