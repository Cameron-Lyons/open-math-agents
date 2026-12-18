import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Choose

/-!
# Distributivity of ground club shooting at a countable limit

Source: https://mathoverflow.net/questions/296938, both questions by Otto
Credit: @Cameron-Lyons

The answers are no, then yes. The order convention is smaller is
stronger. W is omega one. We use nonempty closed bounded conditions
in S, a dense suborder of club shooting if the empty set is allowed.

Tests on R times CU(S) describe names for countably many open dense
sets in the old tree. Keeps says there is densely a single old node
forced into all of them. Destroys gives one sequence forced to have
empty intersection. Both are in the ground model.

For the impossibility direction use the following general properties
of a countable full support iteration. Conditions represent their own
histories by restriction. One can replace the history through stages
less than n, and mix tails along a maximal antichain of histories.
A descending sequence with stabilizing initial segments has a lower
bound. ProperSteps expresses the one-step proper iteration lemma for
countable models, with parameters for closure under specified functions.
See the accompanying proof for the passage from proper iterands to
these properties. Only the finite prefix orders are assumed distributive.

For the example use fixed ground iterands. Finite stages have dense
suborders given by ordinary finite products. Their countable chain
conditions ensure that each next factor is still ccc and thus proper.
Full uses names given by their decisions on dense sets of preceding
histories. It realizes all choices of names without a support bound.
We construct such a limit. For every such presentation we verify the
Tower and ProperSteps properties, the finite-stage assertions and
failure at the limit.
-/

namespace OMA.S_mo_296938

open Cardinal Order Set

abbrev W : Type := (ℵ₁ : Cardinal.{0}).ord.ToType

def Stationary (S : Set W) :=
  ∀ a : W, ∀ f : W → W, ∃ i ∈ S, a < i ∧ ∀ j < i, f j < i

def Acc (A : Set W) (b : W) :=
  (∃ a, a < b) ∧ ∀ a < b, ∃ i ∈ A, a < i ∧ i < b

structure Node (S : Set W) where
  pts : Set W
  top : W
  mem : top ∈ pts
  upper : ∀ i ∈ pts, i ≤ top
  sub : pts ⊆ S
  closed : ∀ i, Acc pts i → i ∈ pts

variable {S : Set W} {P : Type}

def Ends (t u : Node S) := u.top ≤ t.top ∧ ∀ i ≤ u.top, i ∈ t.pts ↔ i ∈ u.pts

def OpenTests (S : Set W) (R : P → P → Prop) (D : ℕ → P → Node S → Prop) :=
  (∀ n p t q u, R q p → Ends u t → D n p t → D n q u) ∧
  ∀ n p t, ∃ q, R q p ∧ ∃ u, Ends u t ∧ D n q u

def Meets (R : P → P → Prop) (D : ℕ → P → Node S → Prop) (p : P) (t : Node S) :=
  ∀ n q, R q p → ∃ r, R r q ∧ D n r t

def Keeps (S : Set W) (R : P → P → Prop) :=
  ∀ D, OpenTests S R D → ∀ p t, ∃ q, R q p ∧ ∃ u, Ends u t ∧ Meets R D q u

def Destroys (S : Set W) (R : P → P → Prop) :=
  ∃ D, OpenTests S R D ∧ ∀ p t, ¬ Meets R D p t

def Distributive (R : P → P → Prop) :=
  ∀ D : ℕ → Set P, (∀ n p q, R q p → p ∈ D n → q ∈ D n) →
    (∀ n p, ∃ q, R q p ∧ q ∈ D n) → ∀ p, ∃ q, R q p ∧ ∀ n, q ∈ D n

structure Tower (P : Type) [Preorder P] where
  pre : ℕ → P → P → Prop
  base : ∀ q p, pre 0 q p
  refl : ∀ n p, pre n p p
  trans : ∀ n {p q r}, pre n p q → pre n q r → pre n p r
  shrink : ∀ {n m p q}, n ≤ m → pre m p q → pre n p q
  limit : ∀ q p, q ≤ p ↔ ∀ n, pre n q p
  splice : ∀ n h p, pre n h p → ∃ r ≤ p, pre n r h ∧ pre n h r ∧
    ∀ z, pre n z r → z ≤ p → z ≤ r
  mix : ∀ n p (A : Set P), (∀ d ∈ A, d ≤ p) →
    (∀ h, pre n h p → ∃ d ∈ A, pre n d h) →
    ∃ q ≤ p, pre n p q ∧ ∀ h, pre n h q → ∃ k, pre n k h ∧
      ∃ d ∈ A, pre n k d ∧ ∀ z, pre n z k → (z ≤ q ↔ z ≤ d)
  fuse : ∀ f : ℕ → P, (∀ n, f (n+1) ≤ f n ∧ pre n (f n) (f (n+1))) →
    ∃ q, ∀ n, q ≤ f n

def Master [Preorder P] (T : Tower P) (E : Set P) (L : Set (Set P)) (n : ℕ) (p : P) :=
  ∀ B ∈ L, ∀ h, T.pre n h p → (∃ b ∈ B, T.pre n h b) →
    ∃ k, T.pre n k h ∧ ∃ d ∈ E, d ∈ B ∧ T.pre n k d

def ProperSteps [Preorder P] (T : Tower P) :=
  ∀ (V : Set W), Stationary V → ∀ (p : P) (X : Type) (x : X) (ht : X → W)
    (f : P → P → X → W → ℕ → X) (test : P → X → ℕ → ℕ → Set P),
    ∃ δ ∈ V, ∃ E : Set P, ∃ Y : Set X, ∃ L : Set (Set P),
      E.Countable ∧ Y.Countable ∧ L.Countable ∧ p ∈ E ∧ x ∈ Y ∧
      (∀ y ∈ Y, ht y < δ) ∧
      (∀ r ∈ E, ∀ d ∈ E, ∀ y ∈ Y, ∀ i < δ, ∀ m, f r d y i m ∈ Y) ∧
      (∀ r ∈ E, ∀ y ∈ Y, ∀ n m, test r y n m ∈ L) ∧
      Master T E L 0 p ∧ ∀ n h, Master T E L n h → ∀ d ∈ E, T.pre n h d →
        ∃ z, T.pre n h z ∧ T.pre n z h ∧ T.pre (n+1) z d ∧ Master T E L (n+1) z

def ChainCondition (R : P → P → Prop) :=
  ∀ f : W → P, ∃ i j, i < j ∧ ∃ p, R p (f i) ∧ R p (f j)

abbrev Section (Q : ℕ → Type) := ∀ n, Q n

def FiniteStage (Q : ℕ → Type) [∀ n, Preorder (Q n)] (n : ℕ)
    (q p : Section Q) := ∀ i < n, q i ≤ p i

def Table {X : Type} (R : P → P → Prop) (F : P → X → Prop) :=
  (∀ h, ∃ k, R k h ∧ ∃ x, F k x) ∧
  (∀ h k x, R k h → F h x → F k x) ∧
  ∀ h x y, F h x → F h y → x = y

structure Full (Q : ℕ → Type) [∀ n, Preorder (Q n)] (P : Type) [Preorder P] where
  pre : ℕ → P → P → Prop
  val : P → ∀ n, P → Q n → Prop
  refl : ∀ n p, pre n p p
  trans : ∀ n {p q r}, pre n p q → pre n q r → pre n p r
  name : ∀ p i, Table (pre i) (val p i)
  compare : ∀ n q p, pre n q p ↔ ∀ i < n, ∀ h, pre i h q →
    ∀ s t, val q i h s → val p i h t → s ≤ t
  limit : ∀ q p, q ≤ p ↔ ∀ n, pre n q p
  realize : ∀ F : ∀ i, P → Q i → Prop, (∀ i, Table (pre i) (F i)) →
    ∃ p, ∀ i h s, F i h s → val p i h s

theorem main : ∀ S : Set W, Stationary S → Stationary Sᶜ →
    (∀ (P : Type) [Preorder P] (T : Tower P), ProperSteps T →
      (∀ n, Distributive (T.pre n)) → Keeps S (fun p q : P => p ≤ q)) ∧
    ∃ (Q : ℕ → Type) (_ : ∀ n, Preorder (Q n)), (∀ n, Nonempty (Q n)) ∧
      (∀ n, ChainCondition (FiniteStage Q n) ∧ Keeps S (FiniteStage Q n)) ∧
      (∃ (P : Type) (_ : Preorder P), Nonempty P ∧ Nonempty (Full Q P)) ∧
      ∀ (P : Type) [Preorder P] [Nonempty P] (F : Full Q P),
        (∃ T : Tower P, T.pre = F.pre ∧ ProperSteps T) ∧
        (∀ n, ChainCondition (F.pre n) ∧ Keeps S (F.pre n)) ∧
        Destroys S (fun p q : P => p ≤ q) := by
  sorry

end OMA.S_mo_296938
