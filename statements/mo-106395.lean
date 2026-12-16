import Mathlib.Order.Ideal
import Mathlib.Data.Set.Countable

/-!
# One infinity-Borel code testing real addition

Source: https://mathoverflow.net/questions/106395 (Trevor Wilson)
Credit: @Cameron-Lyons

The question requests applications in ZFC and in generic extensions,
excluding ordinary Borel codes. Use the same code for both. In the
ground model it tests (omega,2)-distributivity of arbitrary preorders
by a single instance of preservation of emptiness. In an extension
it defines exactly the new reals. No ordinary Borel code can do this,
even if only ground truth and one Cohen extension are to be matched.

Use Cantor space. I indexes a set-sized union in a well-founded code
built from bit cylinders, complements and unions. In a reinterpretation
the index set is held fixed, as are all leaves of the tree. Thus the
old reals can be listed by e : I → RealSeq even if more reals exist.
The forcing relation is the regular open interpretation, with larger
conditions stronger. The name is given by a sequence of predicates,
one for each bit. Each is regularized before use.

The poset form of (omega,2)-distributivity says that for any sequence
of regular opens, conditions deciding them all are dense. A condition
decides U if it belongs to U or has no strengthening in U. Absolute
means that no code for the empty set can acquire a point. The proof
also exhibits an explicit forcing and name separating the codes.
-/

namespace OMA.S_mo_106395

abbrev RealSeq := ℕ → Bool

inductive Code (I : Type) where
  | bit : ℕ → Code I
  | neg : Code I → Code I
  | join : (ℕ → Code I) → Code I
  | wide : (I → Code I) → Code I

variable {I : Type}

def ev (x : RealSeq) : Code I → Prop
  | .bit n => x n = true
  | .neg a => ¬ ev x a
  | .join f => ∃ n, ev x (f n)
  | .wide f => ∃ i, ev x (f i)

def Ordinary : Code I → Prop
  | .bit _ => True
  | .neg a => Ordinary a
  | .join f => ∀ n, Ordinary (f n)
  | .wide _ => False

def singletonCode (x : RealSeq) : Code I :=
  .neg (.join fun n => if x n then .neg (.bit n) else .bit n)

def outside (e : I → RealSeq) : Code I := .neg (.wide fun i => singletonCode (e i))

def fresh : Code RealSeq := outside id

variable {P : Type} [Preorder P]

def regularize (U : P → Prop) (p : P) : Prop :=
  ∀ q, p ≤ q → ∃ r, q ≤ r ∧ U r

def avoids (U : P → Prop) (p : P) : Prop :=
  ∀ q, p ≤ q → ¬ U q

def forces (u : ℕ → P → Prop) : Code I → P → Prop
  | .bit n => regularize (u n)
  | .neg a => avoids (forces u a)
  | .join f => regularize (fun q => ∃ n, forces u (f n) q)
  | .wide f => regularize (fun q => ∃ i, forces u (f i) q)

def fixes (u : ℕ → P → Prop) (p : P) (x : RealSeq) :=
  ∀ n, if x n then regularize (u n) p else avoids (regularize (u n)) p

def omegaTwo (P : Type) [Preorder P] : Prop :=
  ∀ U : ℕ → P → Prop, (∀ n, regularize (U n) = U n) →
    ∀ p : P, ∃ q, p ≤ q ∧ ∀ n, U n q ∨ avoids (U n) q

def absolute (P : Type) [Preorder P] : Prop :=
  ∀ (J : Type) (c : Code J), (∀ x, ¬ ev x c) →
    ∀ (u : ℕ → P → Prop) (p : P), ¬ forces u c p

def test (P : Type) [Preorder P] : Prop :=
  ∀ (u : ℕ → P → Prop) (p : P), ¬ forces u fresh p

theorem main :
    (∀ (I : Type) (e : I → RealSeq) (x : RealSeq),
      ev x (outside e) ↔ x ∉ Set.range e) ∧
    (∀ x, ¬ ev x fresh) ∧
    (∀ (P : Type) [Preorder P] (u : ℕ → P → Prop) (p : P),
      forces u fresh p ↔ ∀ q, p ≤ q → ∀ x, ¬ fixes u q x) ∧
    (∀ (P : Type) [Preorder P], (omegaTwo P ↔ absolute P) ∧ (absolute P ↔ test P)) ∧
    (∀ (P J : Type) [Preorder P] (c : Code J), Ordinary c →
      (∀ x, ¬ ev x c) → ∀ (u : ℕ → P → Prop) (p : P), ¬ forces u c p) ∧
    (∃ (P : Type) (_ : Preorder P) (_ : Nonempty P) (u : ℕ → P → Prop),
      ∀ p : P, forces u fresh p) := by
  sorry

end OMA.S_mo_106395
