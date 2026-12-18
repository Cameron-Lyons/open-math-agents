import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Tactic.Group
import Mathlib.Tactic.Choose

/-!
# Countable OD sets in the full Solovay collapse extension

Source: https://mathoverflow.net/questions/189215 (Vladimir Kanovei)
Credit: @Cameron-Lyons

Ground Boolean formulation, with no restriction on the ranks of the
members. I is an inaccessible cardinal k with its natural well order.
Take one coordinate for each pair (i,j) in I times I, with possible
values the ordinals at most i. A fixed bijection lab turns these into
coordinates indexed by I. Use finite conditions. This is the full
Levy collapse with k copies of each factor. Group the repetitions
into omega-blocks and absorb extra copies into larger collapses.

Collapse presents its Boolean completion B by generators atom i v
for coordinate i having value v. Distinct legal values are disjoint,
every legal finite cylinder is nonzero and these cylinders are dense.
No chain condition, homogeneity, supports, or extension of symmetries
is assumed.

Take a name forced to be a nonempty countable OD set, uniquely
specified by a definition and ordinals. By weak homogeneity we can
work below the top condition. X consists of the names forced to be
members modulo forced equality, with their Boolean equality values.
The family is invariant, so every Boolean automorphism acts on X.
The last two clauses are the mixing lemma for compatible local
choices and a name for a surjection from omega. No enumeration
invariant under automorphisms is assumed.

The assertion is that invariant member names are dense among member
names, i.e., every member in the generic extension is the value of
an invariant name. This gives pointwise ordinal definability over L.
Indeed an invariant ground name has the same value at all generics
giving the universe, by the local Boolean isomorphism theorem and
homogeneity of cones. The name itself is constructible, hence OD.
Conversely weak homogeneity turns a unique definition of a member
from ordinals into an invariant name. See the
accompanying proof for these translations. Even the small index
assertion needed for arbitrary ranks is proved here.
-/

namespace OMA.S_mo_189215

open Set Cardinal

abbrev Aut (B : Type) [LE B] := B ≃o B

instance autGroup (B : Type) [LE B] : Group (Aut B) where
  one := OrderIso.refl B
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc _ _ _ := rfl
  one_mul x := OrderIso.ext rfl
  mul_one x := OrderIso.ext rfl
  inv_mul_cancel f := OrderIso.ext (funext f.symm_apply_apply)

variable (I B : Type) [LinearOrder I] [CompleteBooleanAlgebra B]

def Legal (lab : I ≃ I × I) (x : I → I) := ∀ i, x i ≤ (lab i).1

def cylinder (atom : I → I → B) (F : Set I) (x : I → I) :=
  ⨅ i ∈ F, atom i (x i)

structure Collapse where
  inac : IsInaccessible (#I)
  initial : ∀ i : I, #(Iio i) < #I
  lab : I ≃ I × I
  atom : I → I → B
  apart : ∀ i u v, u ≤ (lab i).1 → v ≤ (lab i).1 → u ≠ v → atom i u ⊓ atom i v = ⊥
  positive : ∀ F : Set I, F.Finite → ∀ x, Legal I lab x → cylinder I B atom F x ≠ ⊥
  dense : ∀ b, b ≠ ⊥ → ∃ (F : Set I) (x : I → I),
    F.Finite ∧ Legal I lab x ∧ cylinder I B atom F x ≤ b

structure Family (X : Type) where
  eqv : X → X → B
  refl : ∀ x, eqv x x = ⊤
  symm : ∀ x y, eqv x y = eqv y x
  trans : ∀ x y z, eqv x y ⊓ eqv y z ≤ eqv x z
  sep : ∀ x y, eqv x y = ⊤ → x = y
  act : Aut B → X → X
  unit : ∀ x, act 1 x = x
  comp : ∀ g h x, act (g * h) x = act g (act h x)
  cov : ∀ g x y, eqv (act g x) (act g y) = g (eqv x y)
  mix : ∀ D : Set (B × X),
    (∀ p ∈ D, ∀ q ∈ D, p.1 ⊓ q.1 ≤ eqv p.2 q.2) →
    ∃ x, ∀ p ∈ D, p.1 ≤ eqv x p.2
  count : ∃ e : ℕ → X, ∀ x, (⨆ n, eqv x (e n)) = ⊤

theorem main :
    ∀ (I B : Type) [LinearOrder I] [CompleteBooleanAlgebra B] [WellFoundedLT I]
      (_P : Collapse I B) (X : Type) (A : Family B X),
    ∀ x : X, ∀ b : B, b ≠ ⊥ → ∃ y : X,
      (∀ g, A.act g y = y) ∧ b ⊓ A.eqv x y ≠ ⊥ := by
  sorry

end OMA.S_mo_189215
