import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Ring.Pi

/-!
# The choice strength of the Hausdorff spectrum criterion

Source: https://mathoverflow.net/questions/121887 (user30230)
Credit: @Cameron-Lyons

The author specifies that zero-dimensional means every prime is maximal.
The answer over ZF is negative. The full law, and even the implication
from zero dimension to Hausdorffness alone, have exactly the strength of
the ultrafilter theorem (equivalently the Boolean prime ideal theorem).
For the strict separation from choice use Halpern and Lévy (1971), The
Boolean prime ideal theorem does not imply the axiom of choice.

The theorem below gives both equivalences and a uniform ring construction
for each proper filter. Classical truth values and an arbitrary field of
characteristic zero are explicit parameters. In ZF take ordinary two-valued
logic and the rationals. The proof uses no choice axiom, including in its
Lean dependencies. The metatheoretic independence theorem is cited, not
formalized. The pointwise assertion also identifies exactly when the
constructed spectrum has a nonmaximal prime.

Rings are presented as unital subrings S of an ambient commutative ring,
including S equal to the whole ring. Ideals are predicates on that ring
supported on S. Closure under negatives follows by multiplication by -1.
The usual basis D(x) of the Zariski topology is used directly. Disjointness
of D(x) and D(y) means that every prime contains x or y.
-/

namespace OMA.S_mo_121887

abbrev Pred (R : Type) := R → Prop

def Sub {R : Type} (S T : Pred R) : Prop := ∀ x, S x → T x

structure RingPart {R : Type} [CommRing R] (S : Pred R) : Prop where
  zero : S 0
  one : S 1
  add : ∀ {x y}, S x → S y → S (x+y)
  neg : ∀ {x}, S x → S (-x)
  mul : ∀ {x y}, S x → S y → S (x*y)

structure Proper {R : Type} [CommRing R] (S I : Pred R) : Prop where
  sub : Sub I S
  zero : I 0
  one : ¬ I 1
  add : ∀ {x y}, I x → I y → I (x+y)
  mul : ∀ {x y}, S x → I y → I (x*y)

structure Prime {R : Type} [CommRing R] (S P : Pred R) : Prop extends Proper S P where
  split : ∀ {x y}, S x → S y → P (x*y) → P x ∨ P y

def Maximal {R : Type} [CommRing R] (S P : Pred R) : Prop :=
  ∀ J, Proper S J → Sub P J → Sub J P

def DimZero {R : Type} [CommRing R] (S : Pred R) : Prop :=
  ∀ P, Prime S P → Maximal S P

def Hausdorff {R : Type} [CommRing R] (S : Pred R) : Prop :=
  ∀ P Q, Prime S P → Prime S Q → P ≠ Q →
    ∃ x y, S x ∧ S y ∧ ¬ P x ∧ ¬ Q y ∧ ∀ J, Prime S J → J x ∨ J y

structure FilterOn {X : Type} (F : Pred (Pred X)) : Prop where
  top : F (fun _ => True)
  bot : ¬ F (fun _ => False)
  up : ∀ {A B}, F A → Sub A B → F B
  meet : ∀ {A B}, F A → F B → F (fun i => A i ∧ B i)

def Ultra {X : Type} (F : Pred (Pred X)) : Prop :=
  FilterOn F ∧ ∀ A, F A ∨ F (fun x => ¬ A x)

def UFT : Prop :=
  ∀ (X : Type) (F : Pred (Pred X)), FilterOn F → ∃ U, Ultra U ∧ Sub F U

/-- Separation of an ideal and a disjoint multiplicatively closed set. -/
def PIT : Prop :=
  ∀ (R : Type) [CommRing R] (S : Pred R), RingPart S →
    ∀ I M, Proper S I → Sub M S → M 1 → (∀ x y, M x → M y → M (x*y)) →
      (∀ x, I x → ¬ M x) → ∃ P, Prime S P ∧ Sub I P ∧ ∀ x, P x → ¬ M x

def Forward : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] (S : Pred R), RingPart S → DimZero S → Hausdorff S

def SpectrumLaw : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] (S : Pred R), RingPart S → (DimZero S ↔ Hausdorff S)

/-- Functions that take integer values in one fixed residue class modulo
six on a member of F. The class may depend on the function. -/
def Res {X : Type} (F : Pred (Pred X)) (K : Type) [Field K] (f : X → K) : Prop :=
  ∃ a : ℤ, F (fun i => ∃ b : ℤ, f i = ((a + 6 * b : ℤ) : K))

/-- Kernel of the eventual residue at p, used for p equal to 2 and 3. -/
def AtMod {X : Type} (F : Pred (Pred X)) (K : Type) [Field K] (p : ℤ) (f : X → K) : Prop :=
  Res F K f ∧ F (fun i => ∃ z : ℤ, f i = (z : K) ∧ p ∣ z)

theorem main :
    (∀ p : Prop, Decidable p) → ∀ (K : Type) [Field K] [CharZero K],
    (SpectrumLaw ↔ UFT) ∧ (Forward ↔ UFT) ∧
    ∀ (X : Type) (F : Pred (Pred X)), FilterOn F →
      RingPart (Res F K) ∧ ¬ Hausdorff (Res F K) ∧
      (¬ DimZero (Res F K) ↔ ∃ U, Ultra U ∧ Sub F U) := by
  sorry

end OMA.S_mo_121887
