import Mathlib.Data.Set.Basic

/-!
# Partial transversals of the cardinality of the partition

Source: https://mathoverflow.net/questions/486991 (Zuhair Al-Johar)
Credit: @Cameron-Lyons

The answer is negative relative to the consistency of ZF. In a surjection
f : X → Y, the range of e : Y → X is a partial transversal of full size
when f ∘ e is injective. Conversely any such transversal with a bijection
from Y gives e. This expresses the question for arbitrary partitions.

This is the internal ZF argument for the model of OpenAI, The Partition
Principle does not imply Choice (2026). Its proof of Lemma 4.3 with ideal
{1} and the coherent bijection in Theorem 6.3 supply the local diagram
data called Charts below. In particular, the probe construction supplies
an actual representative within the given row. That point is explained
in the accompanying proof, which verifies all model hypotheses externally.
The plain partition principle alone is not used as a source of sections.

Orders describes wellordering by unique least elements of nonempty
subsets. UniqueChoice is the collection of a functional relation into
a function, valid in ZF. OrdChoice is the model's choice principle for
wellordered index sets. No global wellordering or choice is used.
-/

namespace OMA.S_mo_486991

def Orders {I : Type} (r : I → I → Prop) : Prop :=
  ∀ S : I → Prop, (∃ i, S i) → ∃! i, S i ∧ ∀ j, S j → r i j

def WO (I : Type) : Prop := ∃ r : I → I → Prop, Orders r

def UniqueChoice : Prop :=
  ∀ I X : Type, ∀ R : I → X → Prop, (∀ i, ∃! x, R i x) →
    ∃ f : I → X, ∀ i, R i (f i)

def OrdChoice : Prop :=
  ∀ I X : Type, WO I → ∀ R : I → X → Prop, (∀ i, ∃ x, R i x) →
    ∃ f : I → X, ∀ i, R i (f i)

def Cover (A : Type) : Prop :=
  ∀ X : Type, Nonempty X → ∃ I : Type, WO I ∧
    ∃ s : I → A → X, ∀ x, ∃ i a, s i a = x

def Transversal {X Y : Type} (f : X → Y) : Prop :=
  ∃ e : Y → X, Function.Injective (f ∘ e)

def Local (A : Type) : Prop :=
  ∀ (Y : Type) (g : A → Y), Function.Surjective g → Transversal g

def Principle : Prop :=
  ∀ (X Y : Type) (f : X → Y), Function.Surjective f → Transversal f

/-- Every nonwellorderable image of A is equipotent to A. -/
def Classify (A : Type) : Prop :=
  ∀ (Y : Type) (f : A → Y), Function.Surjective f → ¬ WO Y → Nonempty (A ≃ Y)

def InRow {A D T : Type} (r : D → T → A) (i : D) (z : A) : Prop :=
  ∃ t, r i t = z

def Within {A D T : Type} (r : D → T → A) (i j : D) : Prop :=
  ∀ z, InRow r i z → InRow r j z

def Fresh {A D T : Type} (r : D → T → A) (i : D) (z : A) : Prop :=
  InRow r i z ∧ ∀ j, Within r j i → InRow r j z → i = j

/-- A chart for one quotient. All ranges are listed in a common
wellorder. A label in row i has a class whose assigned label
is absent from every proper subrow. -/
structure Chart {A Y : Type} (g : A → Y) (D T : Type)
    (r : D → T → A) (tag : Y → A) : Prop where
  ordered : WO T
  cover : ∀ z, ∃ i t, r i t = z
  meet : ∀ i j, ∃ k, ∀ z, InRow r k z ↔ InRow r i z ∧ InRow r j z
  visible : ∀ i, ∃ t, Fresh r i (tag (g (r i t)))

def Charts (A : Type) : Prop :=
  ∀ (Y : Type) (g : A → Y), Function.Surjective g → ¬ WO Y →
    ∃ (D T : Type) (r : D → T → A) (tag : Y → A), Chart g D T r tag

theorem main :
    (∀ p : Prop, Decidable p) → UniqueChoice → OrdChoice →
    ∀ A : Type, ¬ WO A → Cover A → Classify A → Charts A →
      (¬ ∀ X : Type, WO X) ∧ Principle := by
  sorry

end OMA.S_mo_486991
