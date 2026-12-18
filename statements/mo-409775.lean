import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic.DeriveCountable
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Choose

/-!
# An atomless nonclosed model sequence poset preserving omega one

Source: https://mathoverflow.net/questions/409775 (skew)
Definitions 2.2, 2.4 and 2.7 of Itay Neeman,
https://math.ucla.edu/~ineeman/ttms.pdf/
Credit: @Cameron-Lyons

Take kappa = omega one, k at least the continuum and lambda = k^+.
Use the allowed special case T empty. Take K = H(theta), theta regular
above lambda. World records just the operations and size assumptions
needed of K. Pass as A any set of parameters of size at most k, in
particular all countable ordinals and the two cardinals kappa, lambda.
Elem is the Tarski-Vaught criterion with ordinary membership formulas
and some redundant definable tests for set operations and graph lookup.
The coding and witness construction adapt my MO 486529 submission.

The small models are indexed injectively by Node. Each omits a
countable subset, so even closure under omega sequences fails.
Membership among the small nodes implies inclusion. Thus the cofinal
membership requirement on a sequence makes all earlier nodes members
of each later one by induction. Intersections are automatic. We can
represent a condition by its countable set of indices. The order of
the nodes and that of every earlier segment are recovered by membership
or by rank. Hence earlier segments belong to a model just when their
sets of nodes do. This gives exactly Legal below, with extension by
adding nodes. The code of a set of size at most k is pack.

A Job simply lists the chosen indices, with no coherence built in.
Shape expresses the resulting exact product description. In particular
requiring the middle node gives the product of Cohen forcing and the
countably closed tail. Preserves is the forcing assertion via dense
decisions for the values of names for omega sequences in omega one.
One countable ground set of labels suffices on a stronger cone.
-/

namespace OMA.S_mo_409775

open Cardinal

structure World where
  U : Type
  k : Cardinal
  inf : ℵ₀ ≤ k
  large : Order.succ k < #U
  el : U → Set U
  ext : Function.Injective el
  wf : WellFounded (fun x y => x ∈ el y)
  pack : Set U → U
  sets : ∀ S : Set U, #S ≤ k → el (pack S) = S
  pair : U × U ↪ U

inductive Fm where
  | eq (m n : ℕ)
  | mem (m n : ℕ)
  | neg (p : Fm)
  | both (p q : Fm)
  | some (p : Fm)
  deriving Countable

inductive Query where
  | ordinary (p : Fm)
  | empty
  | add
  | pair
  | left
  | right
  | cover
  | lookup
  deriving Countable

variable (W : World)

def entry (l : List W.U) (n : ℕ) := l[n]?.getD (W.pack ∅)

def Holds : Fm → List W.U → Prop
  | .eq i j, v => entry W v i = entry W v j
  | .mem i j, v => entry W v i ∈ W.el (entry W v j)
  | .neg p, v => ¬Holds p v
  | .both p q, v => Holds p v ∧ Holds q v
  | .some p, v => ∃ x, Holds p (x::v)

def Maps (g b a : W.U) :=
  (∀ x ∈ W.el a, ∃ y ∈ W.el b, W.pair (y,x) ∈ W.el g) ∧
  ∀ y x z, W.pair (y,x) ∈ W.el g → W.pair (y,z) ∈ W.el g → x = z

def Test : Query → List W.U → W.U → Prop
  | .ordinary p, l, x => Holds W p (x::l)
  | .empty, _, x => W.el x = ∅
  | .add, [a,b], x => W.el x = insert a (W.el b)
  | .pair, [a,b], x => x = W.pair (a,b)
  | .left, [z], x => ∃ y, z = W.pair (x,y)
  | .right, [z], y => ∃ x, z = W.pair (x,y)
  | .cover, [b,a], g => Maps W g b a
  | .lookup, [g,y], x => W.pair (y,x) ∈ W.el g
  | _, _, _ => False

def Elem (M : Set W.U) :=
  ∀ q l, (∀ x ∈ l, x ∈ M) → (∃ x, Test W q l x) → ∃ x ∈ M, Test W q l x

def X : Set (Set W.U) := {M | #M = W.k ∧ Elem W M}


abbrev I := (ℵ₁ : Cardinal.{0}).ord.ToType

inductive Node where
  | early (u : ℕ × Bool)
  | middle
  | late (v : I × Bool)

structure Front where
  bits : Set (ℕ × Bool)
  mark : Prop

abbrev Tail := Set (I × Bool)
abbrev Job := Front × Tail

def used (p : Job) : Set Node
  | .early u => u ∈ p.1.bits
  | .middle => p.1.mark
  | .late v => v ∈ p.2

def graphs {D : Type} (s : Set (D × Bool)) :=
  ∀ i a b, (i,a) ∈ s → (i,b) ∈ s → a = b

def FrontOK (f : Front) := graphs f.bits ∧ (f.mark → f.bits.Finite)
def TailOK (t : Tail) := graphs t ∧ t.Countable
def Shape (p : Job) := FrontOK p.1 ∧ TailOK p.2

def More (r s : Front) := s.bits ⊆ r.bits ∧ (s.mark → r.mark)
def Extends (q p : Job) := More q.1 p.1 ∧ p.2 ⊆ q.2

def Misses (M : Set W.U) := ∃ s ⊆ M, s.Countable ∧ W.pack s ∉ M

def Appropriate (A : Set W.U) (F : Node → Set W.U) :=
  Function.Injective F ∧ (∀ i, F i ∈ X W ∧ A ⊆ F i ∧ Misses W (F i)) ∧
    ∀ i j, W.pack (F i) ∈ F j → F i ⊆ F j

def earlier (F : Node → Set W.U) (p : Job) (j : Node) :=
  (fun i => W.pack (F i)) '' {i | i ∈ used p ∧ W.pack (F i) ∈ F j}

def Legal (F : Node → Set W.U) (p : Job) :=
  (used p).Countable ∧
  (∀ i ∈ used p, ∀ j ∈ used p, i ≠ j → W.pack (F i) ∈ F j ∨ W.pack (F j) ∈ F i) ∧
  ∀ j ∈ used p, W.pack (earlier W F p j) ∈ F j

def Preserves (P : Job → Prop) :=
  ∀ d : ℕ → I → Job → Prop,
    (∀ n p, P p → ∃ q, P q ∧ Extends q p ∧ ∃ i, d n i q) →
    ∀ p, P p → ∃ q, P q ∧ Extends q p ∧ ∃ B : Set I, B.Countable ∧
      ∀ n r, P r → Extends r q → ∃ t, P t ∧ Extends t r ∧
        ∃ i ∈ B, ∃ s, P s ∧ Extends t s ∧ d n i s

def Atomless (P : Job → Prop) :=
  ∀ p, P p → ∃ q r, P q ∧ P r ∧ Extends q p ∧ Extends r p ∧
    ¬ ∃ t, P t ∧ Extends t q ∧ Extends t r

def NonClosed (P : Job → Prop) :=
  ∃ p : ℕ → Job, (∀ n, P (p n) ∧ Extends (p (n+1)) (p n)) ∧
    ¬ ∃ q, P q ∧ ∀ n, Extends q (p n)

theorem main : ∀ K : World, 𝔠 ≤ K.k → ∀ A : Set K.U, #A ≤ K.k →
    ∃ F, Appropriate K A F ∧ Legal K F = Shape ∧
      Atomless (Legal K F) ∧ NonClosed (Legal K F) ∧ Preserves (Legal K F) := by
  sorry

end OMA.S_mo_409775
