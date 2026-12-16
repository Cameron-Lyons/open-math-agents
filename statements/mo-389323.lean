import Mathlib.Data.Set.Countable
import Mathlib.Order.Atoms

/-!
# Relative plausibility has no coatoms

Source: https://mathoverflow.net/questions/389323 (Noah Schweber)
Credit: @Cameron-Lyons

We prove a local form in an arbitrary omega-one-preserving extension
in which the proposed degree holds. This suffices for all non-top
degrees by the characterization of the top in the question. Even the
two incompatible choices of additional requirements are explicit.

K is the old omega-one. Heights records regularity and countable
initial segments. Use a fixed constructible injection of K into the
reals, with the bits uniformly Delta-one over L_{omega-one}. For one
bit and a choice b of its value, partition K into countably many
colours. At each ordinal a where the bit differs from b, require that
no colour occurs cofinally below a. We test only nonzero a and use
strict inequalities, so at successors the requirement is automatic.

These are countable-language L_{omega1,omega} theories. The independent
propositional tests for the colour of each ordinal are realized using
its real label and countably many unary predicates. One axiom per
ordinal demands a unique colour. Each remaining axiom uses only
countably many earlier labels. The two requirements are combined in
the semantics below, choosing one colour per ordinal at the outset.

The theorem first supplies, without any degree or forcing assumptions,
a bit for which BOTH theories pass every countable subtest, neither
has a model here, and both have explicit countably distributive forcing
presentations. No pair of opposite choices has a simultaneous model.
The presentations use bounded assignments ordered by end extension.
Generic union solves all the requirements by unbounded heights.
Countable distributivity preserves omega-one.

The order assertion uses the original degree semilattice. A View
records satisfaction here and possibility in a further preserving
extension. It uses persistence, the top characterization, and the
generic-union rule for ground presentations. It can refer to any
collection of presented tests containing the displayed bit tests.
No hypothesis supplies a split, an omitted model or a distributive
forcing for those tests. The interpretation in the forcing semantics
and the syntactic coding over L_{omega-one} are detailed separately.
-/

namespace OMA.S_mo_389323

abbrev Label := ℕ → Bool
abbrev Colour (K : Type) := K → ℕ
abbrev Test (K : Type) := K → Colour K → Prop

variable {K : Type} [LinearOrder K]

structure Heights (K : Type) [LinearOrder K] where
  start : K
  short : ∀ a : K, (Set.Iic a).Countable
  above : ∀ f : ℕ → K, ∃ b, ∀ n, f n < b
  sup : ∀ f : ℕ → K, ∃ a, (∀ n, f n ≤ a) ∧ ∀ b, (∀ n, f n ≤ b) → a ≤ b

def side (r : K → Label) (i : ℕ) (b : Bool) : Set K := {a | r a i = b}

def LimitHit (f : Colour K) (a : K) (n : ℕ) : Prop :=
  (∃ x, x < a) ∧ ∀ x, x < a → ∃ y, x < y ∧ y < a ∧ f y = n

def avoid (S : Set K) : Test K := fun a f => ∀ n, LimitHit f a n → a ∈ S

def Small (R : Test K) : Prop :=
  ∀ J : Set K, J.Countable → ∃ f, ∀ a ∈ J, R a f

def Solved (R : Test K) : Prop := ∃ f, ∀ a, R a f

structure Piece (K : Type) [LinearOrder K] where
  height : K
  val : Colour K
  outside : ∀ x, height ≤ x → val x = 0

def Extends (p q : Piece K) : Prop :=
  p.height ≤ q.height ∧ ∀ x, x < p.height → q.val x = p.val x

def Valid (R : Test K) (p : Piece K) : Prop :=
  ∀ a, a ≤ p.height → ∀ f, (∀ x, x < p.height → f x = p.val x) → R a f

def DenseOpen (B D : Set (Piece K)) : Prop :=
  (∀ p ∈ B, ∃ q ∈ B, Extends p q ∧ q ∈ D) ∧
    ∀ p ∈ B, ∀ q ∈ B, Extends p q → p ∈ D → q ∈ D

def Distributive (B : Set (Piece K)) : Prop :=
  ∀ (D : ℕ → Set (Piece K)), (∀ n, DenseOpen B (D n)) →
    ∀ p ∈ B, ∃ q ∈ B, Extends p q ∧ ∀ n, q ∈ D n

def Certificate (R : Test K) : Prop :=
  ∃ B : Set (Piece K), B.Nonempty ∧ (∀ p ∈ B, Valid R p) ∧
    (∀ a, DenseOpen B {p | a < p.height}) ∧ Distributive B

def Split (r : K → Label) (i : ℕ) : Prop :=
  ∀ b, Small (avoid (side r i b)) ∧ ¬ Solved (avoid (side r i b)) ∧
    Certificate (avoid (side r i b))

structure View (K D : Type) [LinearOrder K] [SemilatticeSup D] [OrderTop D] where
  here : D → Prop
  later : D → Prop
  ground : Set (Test K)
  lower : ∀ x y, x ≤ y → here y → here x
  persist : ∀ x y, here x → later y → later (x ⊔ y)
  preserves : ¬ later ⊤
  interpret : ∀ R ∈ ground, Small R → ∃ y, (here y ↔ Solved R) ∧ (Certificate R → later y)

theorem main : ∀ (K : Type) [LinearOrder K], Heights K → ∀ r : K → Label,
    Function.Injective r →
    (∃ i, Split r i) ∧
    (∀ i, ¬ (Solved (avoid (side r i false)) ∧ Solved (avoid (side r i true)))) ∧
    (∀ (R : Test K) (G : Set (Piece K)), (∀ p ∈ G, Valid R p) →
      (∀ p ∈ G, ∀ q ∈ G, ∃ t ∈ G, Extends p t ∧ Extends q t) →
      (∀ a, ∃ p ∈ G, a < p.height) → Solved R) ∧
    (∀ (D : Type) [SemilatticeSup D] [OrderTop D] (V : View K D),
      (∀ i b, avoid (side r i b) ∈ V.ground) →
      ∀ x, V.here x → (∃ y, x < y ∧ y < ⊤) ∧ ¬ IsCoatom x) := by
  sorry

end OMA.S_mo_389323
