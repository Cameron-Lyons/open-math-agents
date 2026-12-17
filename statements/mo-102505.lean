import Mathlib.Computability.TuringDegree
import Mathlib.Order.Basic

/-!
# An amenable set with no ordinal definitions on a cone

Source: https://mathoverflow.net/questions/102505 (Trevor Wilson)
Credit: @Cameron-Lyons

Negative consistency answer, using the length ω₁ countable-support
Sacks iteration over L. Reals are in Baire space. The rank is the
index of a constructibility degree. Rank at most i describes exactly
the reals of stage i, by the iterated Sacks degree theorem.

F indexes formulas with finite ordinal parameters. Holds is satisfaction
for membership of one real, with the indicated real parameter. At the
successor of i consider all Sacks generics over stage i generating that
same extension. On those generics truth with old parameters is local to
a ground perfect tree, by the forcing theorem. Its chart is the map from
binary splitting choices to a branch. Changing any one such choice is
an old homeomorphism, hence preserves the set of generators.

Initial sequences at countable stages have real codes. We only use
closure of L[x] under decoding, including a code for the empty set.
-/

namespace OMA.S_mo_102505

abbrev Baire := ℕ → ℕ
abbrev Bits := ℕ → Bool

def Red (x y : Baire) : Prop :=
  TuringReducible (fun i => Part.some (x i)) (fun i => Part.some (y i))

def join (x y : Baire) : Baire := fun i => Nat.pair (x i) (y i)

def change (u : Bits) (k : ℕ) : Bits :=
  fun i => if i = k then !(u i) else u i

def decode (r : Baire) : Set Baire :=
  {y | ∃ n, r (Nat.pair n 0) ≠ 0 ∧ ∀ k, y k = r (Nat.pair n (k+1))}

structure Iteration (O F : Type) [LinearOrder O] where
  rank : Baire → O
  next : O → O
  succ : ∀ i j, next i ≤ j ↔ i < j
  pair_rank : ∀ x y, rank (join x y) = max (rank x) (rank y)
  inStage : O → Set Baire → Prop
  reads : ∀ i r, rank r ≤ i → inStage i (decode r)
  s : O → Baire
  codes : ∀ i, ∃ r, rank r ≤ i ∧ ∀ y, y ∈ decode r ↔ ∃ j < i, s j = y
  gen : O → Set Baire
  generic : ∀ i, s i ∈ gen i
  degree : ∀ i, ∀ y ∈ gen i, rank y = next i
  charts : O → Set (Bits → Baire)
  inj : ∀ i, ∀ f ∈ charts i, Function.Injective f
  move : ∀ i, ∀ f ∈ charts i, ∀ u, f u ∈ gen i → ∀ k, f (change u k) ∈ gen i
  holds : O → F → Baire → Baire → Prop
  local_truth : ∀ i z, rank z ≤ i → ∀ φ, ∀ x ∈ gen i, holds (next i) φ z x →
    ∃ f ∈ charts i, x ∈ Set.range f ∧ ∀ y ∈ gen i, y ∈ Set.range f → holds (next i) φ z y

variable {O F : Type} [LinearOrder O] (M : Iteration O F)

def trace (A : Set Baire) (x : Baire) : Set Baire := {y ∈ A | M.rank y ≤ M.rank x}

def OD (x z : Baire) (B : Set Baire) : Prop :=
  M.rank z ≤ M.rank x ∧ ∃ φ, ∀ y, M.rank y ≤ M.rank x →
    (y ∈ B ↔ M.holds (M.rank x) φ z y)

theorem main :
    ∀ (O F : Type) [LinearOrder O] (M : Iteration O F),
      ∃ A : Set Baire, (∀ x, M.inStage (M.rank x) (trace M A x)) ∧
        ∀ z b : Baire, ∃ x : Baire, Red b x ∧ Red z x ∧ ¬ OD M x z (trace M A x) := by
  sorry

end OMA.S_mo_102505
