import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Int

/-!
# A uniform chain of Polishable subgroups

Source: https://mathoverflow.net/questions/429597 (Danielle Ulrich)
Credit: @Cameron-Lyons

We answer the edited question for the explicit uncountable Polish
group of integer labellings of the countably branching tree. The
author asks for Polishable subgroups and expressly allows one example
of the ambient group. Use the characterization by continuous injective
homomorphisms from Polish groups. We also require Borel range and
Borel images of all open sets.

The family is given by a fixed formula in the ordinal a itself.
There are no real codes for ordinals or choices of fundamental
sequences in this formula. A row has finitely many cuts, each just
after an index. In particular the row takes its eventual value at
every nonzero limit. At a successor time a node reads the eventual
value of its children at the preceding time. The data at time zero
are the original labelling.

Lean checks a strict antitone family with exactly this membership
test. Only for a single fixed a do we use countability to verify the
Polish presentation and separate the next subgroup. The accompanying
proof gives the choice bookkeeping in ZF + AD, including a direct
Borel argument. The formal theorem uses ordinary ambient Mathlib
semantics, with no determinacy hypothesis.
-/

namespace OMA.S_mo_429597

open Cardinal Order Set

abbrev Time := Ordinal.{0}
abbrev W := ↥(Iio (ℵ₁ : Cardinal.{0}).ord)
abbrev Node := List ℕ
abbrev G := Node → ℤ

def Steps {J : Type*} [LinearOrder J] (f : J → ℤ) : Prop :=
  ∃ s : Finset J, ∀ i j, (∀ k ∈ s, k < i ↔ k < j) → f i = f j

def start (a : Time) : Iic a := ⟨0, mem_Iic.mpr bot_le⟩

def now {a : Time} (k : Iio a) : Iic a := ⟨k, mem_Iic.mpr (le_of_lt (mem_Iio.mp k.2))⟩

def nextTime {a : Time} (k : Iio a) : Iic a := ⟨succ k.val, mem_Iic.mpr (succ_le_iff.mpr (mem_Iio.mp k.2))⟩

def Paths (a : Time) (F : Node → Iic a → ℤ) : Prop :=
  (∀ s, Steps (F s)) ∧
  ∀ s (k : Iio a), ∃ m : ℕ, ∀ n ≥ m, F (n :: s) (now k) = F s (nextTime k)

def Labelling (a : Time) (x : G) : Prop :=
  ∃ F, Paths a F ∧ ∀ s, F s (start a) = x s

def Polishable (H : AddSubgroup G) : Prop :=
  MeasurableSet (H : Set G) ∧
  ∃ (P : Type 1) (_ : AddCommGroup P) (_ : TopologicalSpace P),
    IsTopologicalAddGroup P ∧ PolishSpace P ∧
    ∃ j : P →+ G, Continuous j ∧ Function.Injective j ∧
      j.range = H ∧ ∀ u, IsOpen u → MeasurableSet (j '' u)

theorem main : PolishSpace G ∧ IsTopologicalAddGroup G ∧ Uncountable G ∧
    ∃ H : W → AddSubgroup G,
      (∀ a x, x ∈ H a ↔ Labelling a.val x) ∧
      StrictAnti H ∧ Function.Injective H ∧ ∀ a, Polishable (H a) := by
  sorry

end OMA.S_mo_429597
