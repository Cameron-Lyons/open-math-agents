import Mathlib

/-!
# Membership in every maximal common independent set of two transversal matroids

Source: https://mathoverflow.net/questions/129961

A three-dimensional matching instance consists of a list of m triples in three
coordinate classes of size n. A perfect matching picks one triple for each
first coordinate, without repeating either of the other coordinates. We give
an explicit reduction to the complement of the decision problem in the title.
Both matroids are presented as set systems. Independence means that the
chosen elements admit distinct representatives in their sets of available slots.

For each triple t there are three ground elements and two private slots.
The first element may use either private slot or the shared slot indexed by
its first coordinate. The second and third elements have one private slot
each. The distinguished element x may use any shared slot. The second
matroid is a partition matroid with a single slot for each coordinate in
each class, plus a private slot for x.

The first presentation has 5m+n incidences and the second has 3m+1.
They can be listed directly from the triples in linear output size.
By Karp's NP-completeness of three-dimensional matching, the decision problem
is coNP-hard, even for the explicit transversal presentations requested.
Its complement is in NP: check the guessed common independent set and every
one-element extension by bipartite matching. In particular a polynomial-time
algorithm for this problem exists exactly if P=NP. An independence-oracle
algorithm would apply in particular to these polynomial-time oracles.
-/
namespace OMA.S_mo_129961

inductive Mark (m : ℕ)
  | first (t : Fin m) | second (t : Fin m) | third (t : Fin m) | x
  deriving DecidableEq, Fintype

inductive Slot (n m : ℕ)
  | shared (i : Fin n) | left (t : Fin m) | right (t : Fin m)
  deriving DecidableEq, Fintype

def FirstSystem {n m} (a : Fin m → Fin n) : Mark m → Slot n m → Prop
  | .first t, s => s = .left t ∨ s = .right t ∨ s = .shared (a t)
  | .second t, s => s = .left t
  | .third t, s => s = .right t
  | .x, s => ∃ i, s = .shared i

def color {n m} (a b c : Fin m → Fin n) : Mark m → Mark n
  | .first t => .first (a t)
  | .second t => .second (b t)
  | .third t => .third (c t)
  | .x => .x

def Transversal {E V : Type} (R : E → V → Prop) (S : Set E) : Prop :=
  ∃ f : E → V, S.InjOn f ∧ ∀ e ∈ S, R e (f e)

def Common {n m} (a b c : Fin m → Fin n) (S : Set (Mark m)) : Prop :=
  Transversal (FirstSystem a) S ∧
    Transversal (fun e s => s = color a b c e) S

def Perfect {n m} (a b c : Fin m → Fin n) : Prop :=
  ∃ w : Fin n → Fin m, (∀ i, a (w i) = i) ∧
    Function.Injective (b ∘ w) ∧ Function.Injective (c ∘ w)

/-- The linear-size reduction from perfect three-dimensional matching.
The one-element set test is quantified over inclusion-wise maximal sets. -/
theorem main : ∀ {n m : ℕ}, 0 < n → ∀ a b c : Fin m → Fin n,
    Perfect a b c ↔ ∃ S : Set (Mark m), Maximal (Common a b c) S ∧ Mark.x ∉ S := by
  sorry

end OMA.S_mo_129961
