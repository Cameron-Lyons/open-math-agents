import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Direct summands of direct sums of countably generated modules

Source: https://mathoverflow.net/questions/107819 (Ali Reza)
Credit: @Cameron-Lyons

A sufficient weak choice principle for the full direct summand theorem
is countable choice (CC) together with a well-ordered cover by countable
sets for each set (WCC). Equivalently, take the least covering index of
each element, giving a map with countable fibers. No simultaneous list
of enumerations of the fibers is assumed. Count permits empty fibers.
The decision parameter and unique choice (UC, taking the graph of a
functional relation) express reasoning available in ZF.

Independent expresses disjointness of the two sums for every partition
of the index set. Together with spanning this is the internal direct sum.
CG allows finite generating sets by padding with zero. The fixed module
of any idempotent is its image, and projecting along a chosen complement
represents every direct summand this way.

The theorem formalizes the implication from the stated weak principles.
The accompanying argument by symmetric extensions proves their strict
weakness relative to consistency of ZF. The particular sufficiency of
the Boolean prime ideal theorem alone is a separate question.
-/

namespace OMA.S_mo_107819

def CC : Prop :=
  ∀ X : Type, ∀ P : ℕ → X → Prop, (∀ n, ∃ x, P n x) → ∃ f : ℕ → X, ∀ n, P n (f n)

def UC : Prop :=
  ∀ X Y : Type, ∀ P : X → Y → Prop, (∀ x, ∃! y, P x y) → ∃ f : X → Y, ∀ x, P x (f x)

def Count {I : Type} (S : I → Prop) : Prop :=
  ∃ f : ℕ → Option I, ∀ i, S i → ∃ n, f n = some i

def Ordered {T : Type} (le : T → T → Prop) : Prop :=
  (∀ t, le t t) ∧ (∀ i j k, le i j → le j k → le i k) ∧
    (∀ i j, le i j → le j i → i = j) ∧ (∀ i j, le i j ∨ le j i) ∧
    ∀ P : T → Prop, (∃ t, P t) → ∃ t, P t ∧ ∀ s, P s → le t s

def WCC : Prop :=
  ∀ I : Type, ∃ (T : Type) (le : T → T → Prop) (b : I → T),
    Ordered le ∧ ∀ t, Count (fun i => b i = t)

def Ranking : Prop :=
  ∀ (I : Type) (D : I → I → Prop), (∀ i, Count (D i)) →
    ∃ (T : Type) (le : T → T → Prop) (b : I → T),
      Ordered le ∧ (∀ t, Count (fun i => b i = t)) ∧
        ∀ i j, D i j → le (b j) (b i)

variable {R M I : Type} [Ring R] [AddCommGroup M] [Module R M]

/-- Finite sums with summands in the indicated family. -/
def Sums (F : I → Submodule R M) (S : I → Prop) (x : M) : Prop :=
  ∀ P : M → Prop, P 0 →
    (∀ i, S i → ∀ v, v ∈ F i → ∀ u, P u → P (v+u)) → P x

def Independent (F : I → Submodule R M) : Prop :=
  ∀ (S : I → Prop) x, Sums F S x → Sums F (fun i => ¬ S i) x → x = 0

def CG (N : Submodule R M) : Prop :=
  ∃ f : ℕ → M, (∀ n, f n ∈ N) ∧ ∀ L : Submodule R M, (∀ n, f n ∈ L) → N ≤ L

def SumOfCG (F : I → Submodule R M) : Prop :=
  Independent F ∧ (∀ i, CG (F i))

def Kaplansky : Prop :=
  ∀ (R M I : Type) [Ring R] [AddCommGroup M] [Module R M] (F : I → Submodule R M),
    SumOfCG F → (∀ x, Sums F (fun _ => True) x) →
    ∀ p : M →ₗ[R] M, (∀ x, p (p x) = p x) →
      ∃ (T : Type) (G : T → Submodule R M), SumOfCG G ∧
        ∀ x, Sums G (fun _ => True) x ↔ p x = x

theorem main :
    (∀ p : Prop, Decidable p) → UC → CC → WCC → Kaplansky := by
  sorry

end OMA.S_mo_107819
