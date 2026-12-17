import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic.Choose

/-!
# Bounding the number of cofinal branches after closed forcing

Source: https://mathoverflow.net/questions/508677 (George Marangelis)
Credit: @Cameron-Lyons

The answer is yes. We prove a stronger upper bound for any tree of
height omega one with countable levels. No assumption about the
existence of a first tree with exactly mu branches is needed.

We use the ground-model formulation in terms of decisions. Work
below any condition alleged to force a counterexample. Use names
for a family of distinct branches, with a ground index set X. Use
an injection of each level into the natural numbers in the extension.
E x p i n means that p forces the node on branch x at i to have
number n. Smaller conditions are stronger.

At level d each node determines the lower-level numbers of its
predecessors. These countably many countable sequences can be
decided together on a dense set, since the forcing is countably
closed. Pad the list with repetitions and entries beyond its domain
with zeros. For each stronger condition r and branch x, at least one
sequence agrees with all the values already decided by r below d
(strengthen to choose a node at d). This gives the levels clause.
No assumption about the full tree belonging to the ground model
is made.

The chain condition and closure preserve cardinals. In particular a
putative list of mu-plus many names would violate the conclusion,
even for the restriction of the forcing to a cone of size less than mu.
-/

namespace OMA.S_mo_508677

open Cardinal Order Set

abbrev W : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
noncomputable abbrev mu : Cardinal.{0} := ℵ_ (ℵ₁ : Cardinal.{0}).ord

def GCH := ∀ c : Cardinal.{0}, ℵ₀ ≤ c → 2 ^ c = succ c

variable {P X : Type} [PartialOrder P]

def ClosedForcing (P : Type) [PartialOrder P] :=
  ∀ f : ℕ → P, Antitone f → ∃ q, ∀ n, q ≤ f n

def ChainCondition (P : Type) [PartialOrder P] :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r, r ≤ p ∧ r ≤ q) → #A ≤ ℵ₁

def ListsAt (E : X → P → W → ℕ → Prop) (d : W) (p : P) : Prop :=
  ∃ L : ℕ → W → ℕ, ∀ r ≤ p, ∀ x, ∃ n, ∀ i < d, ∀ k, E x r i k → L n i = k

structure BranchNames (E : X → P → W → ℕ → Prop) : Prop where
  persist : ∀ x p q i n, q ≤ p → E x p i n → E x q i n
  unique : ∀ x p i n m, E x p i n → E x p i m → n = m
  decide : ∀ p x i, ∃ q ≤ p, ∃ n, E x q i n
  separate : ∀ p x y, x ≠ y →
    ∃ q ≤ p, ∃ i n m, E x q i n ∧ E y q i m ∧ n ≠ m
  levels : ∀ p d, ∃ q ≤ p, ListsAt E d q

theorem main : GCH → ∀ (P X : Type) [PartialOrder P] [Nonempty P],
    #P ≤ mu → ClosedForcing P → ChainCondition P →
    ∀ E : X → P → W → ℕ → Prop, BranchNames E → #X ≤ mu := by
  sorry

end OMA.S_mo_508677
