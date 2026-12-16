import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.DeriveCountable
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Choose

/-!
# Sequential generalized clubs of elementary submodels

Source: https://mathoverflow.net/questions/486529 (Attila Joó)
Credit: @Cameron-Lyons

The displayed successor condition on an xi-sequence mentions M_(alpha+1)
for alpha < xi. At a last index this model is outside the sequence.
We give both answers. Testing all nonempty lengths, with the condition
at every successor IN the sequence, the answer is NO even for Y = X.
Lengths 2, omega and omega+1 already contradict the requested conclusion.
If only nonzero LIMIT lengths are tested, the answer is YES. In fact
the long-sequence hypothesis as written forces Y = X. No continuity or
monotonicity condition at limit indices is in the question.

Take U = H(Theta), el to give the elements of a set, pair to give
Kuratowski pairs and pack to give the set with the specified elements
when it has size at most kappa. These sets belong to H(Theta) by
regularity. Its size exceeds kappa-plus. We need no additional hypotheses
on the continuum. Elem uses the Tarski–Vaught test on membership formulas
with finite parameter lists. The extra witness tests in Query are a
definitional expansion spelling out the empty set, adjunction, ordered
pairs and projections, and the existence and evaluation of a partial
function with given source bound covering a given set.

Take J to be kappa-plus, with the usual ordinal names nu. Long imposes
the condition exactly at successor indices. The limit-only conclusion
even permits arbitrary names for the indices of the shorter histories.
For the negative result one2 codes the length-one history and past
uses the finite von Neumann ordinals. The term at omega in a sequence
of length omega+1 has no predecessor.
-/

namespace OMA.S_mo_486529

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

def Cofinal (Z : Set (Set W.U)) :=
  ∀ M ∈ X W, ∃ N ∈ Z, W.pack M ∈ N

variable {J : Type} [LinearOrder J]

def Pred (i : J) := ∃ j < i, ∀ k < i, k ≤ j

def history (nu : J → W.U) (f : J → Set W.U) (i : J) : W.U :=
  W.pack ((fun j => W.pair (nu j,W.pack (f j))) '' Set.Iio i)

def Run (nu : J → W.U) (f : J → Set W.U) :=
  ∀ i, Pred i → history W nu f i ∈ f i

def Club (C : Set J) :=
  (∀ i, ∃ j ∈ C, i < j) ∧
  ∀ i, (∃ j, j < i) → (∀ j < i, ∃ k ∈ C, j < k ∧ k < i) → i ∈ C

def Long (nu : J → W.U) (Y : Set (Set W.U)) :=
  ∀ f : J → Set W.U, (∀ i, f i ∈ X W) → Run W nu f → ∃ C, Club C ∧ ∀ i ∈ C, f i ∈ Y

def LimitClosed (Z : Set (Set W.U)) :=
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [NoMaxOrder I], #I ≤ W.k →
    ∀ (nu : I → W.U) (f : I → Set W.U), (∀ i, f i ∈ Z) → Run W nu f → (⋃ i, f i) ∈ Z

def one2 (A : Set W.U) := W.pack {W.pair (W.pack ∅,W.pack A)}

def num : ℕ → W.U
  | 0 => W.pack ∅
  | n+1 => W.pack (insert (num n) (W.el (num n)))

def past (f : ℕ → Set W.U) (n : ℕ) :=
  W.pack ((fun j => W.pair (num W j,W.pack (f j))) '' Set.Iio n)

def FiniteSteps (f : ℕ → Set W.U) := ∀ n, past W f (n+1) ∈ f (n+1)

def ThreeLengths (Z : Set (Set W.U)) :=
  (∀ A ∈ Z, ∀ B ∈ Z, one2 W A ∈ B → A ∪ B ∈ Z) ∧
  ∀ f : ℕ → Set W.U, (∀ n, f n ∈ Z) → FiniteSteps W f →
    (⋃ n, f n) ∈ Z ∧ ∀ B ∈ Z, (⋃ n, f n) ∪ B ∈ Z

theorem main : ∀ W : World, (¬∃ Z ⊆ X W, Cofinal W Z ∧ ThreeLengths W Z) ∧
    ∀ (J : Type) [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J],
      #J = Order.succ W.k → (∀ i : J, #(Set.Iio i) ≤ W.k) →
      (∀ f : ℕ → J, ∃ b, ∀ n, f n ≤ b) → ∀ (nu : J → W.U),
      Long W nu (X W) ∧ ∀ Y ⊆ X W, Long W nu Y →
        Y = X W ∧ ∃ Z ⊆ Y, Cofinal W Z ∧ LimitClosed W Z := by
  sorry

end OMA.S_mo_486529
