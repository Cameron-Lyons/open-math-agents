import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic.Choose

/-!
# The full limit of omega one Cohen forcings

Source: https://mathoverflow.net/questions/79917 (Matteo Viale)
Credit: @Cameron-Lyons

The proposed general preservation theorem fails. Under CH and
2^(aleph one) = aleph two, the full limit of omega one copies of Cohen
forcing fails even to preserve stationary sets. More precisely, every
partition into omega one stationary sets has a part that can be made
nonstationary. This uniformity also allows an initial countably closed
collapse to arrange the cardinal arithmetic while retaining a partition
of the original ground model. See the accompanying argument.

We use a presentation of the iteration by names for finite strings,
allowing equivalent conditions. W is omega one. Smaller is stronger.

In FullCohen, pre i h p compares the restrictions of h and p to i.
A history at i is represented by any condition with that restriction.
At each coordinate i the value of the string name of p is specified
on a dense set of histories. The trailing bits beyond the indicated
length have no effect on the order. The comparison rule uses every
earlier coordinate and all deciding histories. Realization of a
sequence of names with no bound on its support gives the full limit.

Stationary uses closure points of functions on omega one. Survives
is its forcing version in terms of dense open sets. For every j use
a name for an index k of an open requirement met by the generic.
A point forced to be closed under this function gives the required
predensity. Conversely apply the test to the open sets deciding each
value of any name for a function from omega one to omega one.
-/

namespace OMA.S_mo_79917

open Cardinal Order Set

abbrev W : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
abbrev Word := ℕ × (ℕ → Bool)

def Longer (s t : Word) := t.1 ≤ s.1 ∧ ∀ n < t.1, s.2 n = t.2 n

variable {P : Type} [Preorder P]

def Table (r : P → P → Prop) (F : P → Word → Prop) : Prop :=
  (∀ h, ∃ k, r k h ∧ ∃ s, F k s) ∧
  (∀ h k s, r k h → F h s → F k s) ∧
  ∀ h s t, F h s → F h t → s = t

structure FullCohen (P : Type) [Preorder P] where
  pre : W → P → P → Prop
  val : P → W → P → Word → Prop
  refl : ∀ i h, pre i h h
  trans : ∀ i {g h k}, pre i g h → pre i h k → pre i g k
  name : ∀ p i, Table (pre i) (val p i)
  compare : ∀ i q p, pre i q p ↔ ∀ j < i, ∀ h, pre j h q →
    ∀ s t, val q j h s → val p j h t → Longer s t
  limit : ∀ q p, q ≤ p ↔ ∀ i, pre i q p
  realize : ∀ F : W → P → Word → Prop, (∀ i, Table (pre i) (F i)) →
    ∃ p, ∀ i h s, F i h s → val p i h s

def Stationary (S : Set W) :=
  ∀ a : W, ∀ f : W → W, ∃ i ∈ S, a < i ∧ ∀ j < i, f j < i

def Survives (P : Type) [Preorder P] (S : Set W) :=
  ∀ D : W → W → Set P,
    (∀ j k, IsLowerSet (D j k)) → (∀ j p, ∃ q ≤ p, ∃ k, q ∈ D j k) → ∀ p, ∀ a : W,
      ∃ q ≤ p, ∃ i ∈ S, a < i ∧ ∀ j < i, ∀ r ≤ q, ∃ t ≤ r, ∃ k < i, t ∈ D j k

def Preserves (P : Type) [Preorder P] :=
  ∀ S : Set W, Stationary S → Survives P S

theorem main : (𝔠 : Cardinal.{0}) = ℵ₁ → (2 : Cardinal.{0}) ^ ℵ₁ = succ ℵ₁ →
    ∃ (P : Type) (_ : Preorder P), Nonempty P ∧ Nonempty (FullCohen P) ∧
      ¬ Preserves P ∧
      ∀ c : W → W, (∀ y, Stationary {i | c i = y}) → ∃ y, ¬ Survives P {i | c i = y} := by
  sorry

end OMA.S_mo_79917
