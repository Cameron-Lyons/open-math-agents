import Mathlib.Order.Ideal
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Choose

/-!
# Countable ambiguity and weak projective uniformisation

Source: https://mathoverflow.net/questions/423144 (Sam Sanders)
Credit: @Cameron-Lyons

Distinguish preserving the projection, as in the displayed equivalence,
from selecting actual witnesses. Literal projection at a Sigma class
closed under existential real quantification is easy, even with one
answer. For the substantive projection problem at Sigma-one-three,
the input to the existential real quantifier is Pi-one-two.

Here is the forcing obstruction. In L[c] for one Cohen real over L,
take the relation y outside L[p] in variables p,y. Even its projection
has no Pi-one-two countable replacement (without new parameters).
And no definable countable selection of actual witnesses is possible.
The latter applies also if the relation is viewed as Sigma-one-three.

Use a condition forcing the proposed rule, fixing its formula. Factor
the Cohen real into p and another Cohen real, arranging that p and
the full code both extend that condition. In L[p] the section at p
must be empty. In the full extension it must be nonempty and countable.
The theorem below proves the incompatibility inside L[p], for arbitrary
Pi-one-two trees, and proves the selection obstruction even for arbitrary
shift-invariant predicates on names requiring a new real.

Stem is the Cohen order with longer conditions stronger. A reading
gives coherent, densely defined finite decisions of a name. Covered
allows even an external list of names covering each forced member
on just one condition of its own. An enumeration forced to work
everywhere certainly suffices. The proof shows in fact that any name
whose translates are covered has an old value on some condition.

Pi-one-two is given in the usual tree normal form with the parameter
fixed. Real and Baire witnesses are coded as usual in second-order
arithmetic. Readings need decide each argument only on a dense set.
Forced uses the maximum principle for the existential Baire witness.
Each finite test must hold as soon as the relevant values are decided.
The model-theoretic application and normal forms are explained in
the accompanying proof.
-/

namespace OMA.S_mo_423144

abbrev Ray := ℕ → Bool

def SigmaThree (R : Ray → Ray → Ray → Ray → Prop) (x : Ray) :=
  ∃ a, ∀ b, ∃ d, R x a b d

def folded (R : Ray → Ray → Ray → Ray → Prop) (y : Ray) :=
  ∃ xa : Ray × Ray, ∀ b, ∃ d, y = (fun _ => false) ∧ R xa.1 xa.2 b d

structure Stem where
  len : ℕ
  bit : Fin len → Bool

def below (x : Ray) (s : Stem) := ∀ i : Fin s.len, x i = s.bit i

def flip (r : Ray) (s : Stem) : Stem :=
  ⟨s.len,fun i => s.bit i ^^ r i⟩

instance : Preorder Stem where
  le s t := s.len ≤ t.len ∧ ∀ x, below x t → below x s
  le_refl _ := ⟨le_rfl,fun _ h => h⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,fun x hx => h.2 x (k.2 x hx)⟩

structure Reading (A : Type) where
  val : Stem → ℕ → Option A
  stable : ∀ {s t i a}, s ≤ t → val s i = some a → val t i = some a
  dense : ∀ s i, ∃ t a, s ≤ t ∧ val t i = some a

abbrev Name := Reading Bool

def Old (Y : Name) := ∃ (s : Stem) (y : Ray), ∀ t, s ≤ t →
  ∀ i a, Y.val t i = some a → y i = a

def Match (s : Stem) (Y E : Name) := ∀ t, s ≤ t →
  ∀ i a b, Y.val t i = some a → E.val t i = some b → a = b

def Moves (Y Z : Name) (r : Ray) :=
  ∀ s i, Z.val s i = Y.val (flip r s) i

def Invariant (A : Name → Prop) :=
  ∀ Y, A Y → ∀ r, ∃ Z, Moves Y Z r ∧ A Z

def Covered (A : Name → Prop) :=
  ∃ E : ℕ → Name, ∀ Y, A Y → ∃ s n, Match s Y (E n)

abbrev Tree := ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → (Fin n → ℕ) → Prop

def cut {A : Type} (x : ℕ → A) (n : ℕ) : Fin n → A := fun i => x i

def Body (T : Tree) (y : Ray) :=
  ∀ z : Ray, ∃ w : ℕ → ℕ, ∀ n, T n (cut y n) (cut z n) (cut w n)

def Reads {A : Type} (Y : Reading A) (s : Stem) {n : ℕ} (a : Fin n → A) :=
  ∀ i : Fin n, Y.val s i = some (a i)

def Forced (T : Tree) (Y : Name) :=
  ∀ Z : Name, ∃ W : Reading ℕ, ∀ s n a b d,
    Reads Y s (n := n) a → Reads Z s b → Reads W s d → T n a b d

theorem main :
    (∀ R, (∃ x, SigmaThree R x) ↔ ∃! y, folded R y) ∧
    (∀ A, Invariant A → Covered A → ∀ Y, A Y → Old Y) ∧
    (∀ A, Invariant A → (∀ Y, A Y → ¬Old Y) → (∃ Y, A Y) → ¬Covered A) ∧
    (∀ T, Invariant (Forced T)) ∧
    (∀ T, (∀ y, ¬Body T y) → (∃ Y, Forced T Y) → ¬Covered (Forced T)) := by
  sorry

end OMA.S_mo_423144
