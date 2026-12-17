import Mathlib.Order.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Choose

/-!
# Antichain refinement in a Prikry quotient

Source: https://mathoverflow.net/questions/501642 (skew)
Credit: @Cameron-Lyons

Work in the Prikry extension with K = κ, I = the old κ⁺, and H the
increasing cofinal Prikry sequence. Split the values of the collapse
into K and a disjoint copy of I indexing the values at least κ.
Ground describes the elementary operations on the old collapse.

A Cut represents (d, (H ↾ n, C)), with the tail restricted past the
stem and C the club of closure points of the small values of the
collapse generic function. This club belongs to every normal measure.
Test asks for a collapse extension certifying the additional stem
points up to a given finite length. Passing at all lengths is exactly
membership in the quotient for these conditions. Apart exhibits a
finite length at which simultaneous compatibility is impossible,
ruling out a common quotient extension of any form.

We do not need to assume 2^κ = κ⁺ once the family is indexed by I.
-/

namespace OMA.S_mo_501642

abbrev Col (K I : Type) := K → Option (K ⊕ I)

variable {K I : Type} [LinearOrder K]

def Ext (d c : Col K I) : Prop := ∀ a v, c a = some v → d a = some v

def Bounded (c : Col K I) (b : K) : Prop :=
  (∀ a v, c a = some v → a < b) ∧
  (∀ a x, c a = some (.inl x) → x < b)

def put (c : Col K I) (a : K) (v : K ⊕ I) : Col K I :=
  fun x => if x = a then some v else c x

def pad (c : Col K I) (a : K) (i : I) : Col K I :=
  fun x => if x < a ∧ c x = none then some (.inr i) else c x

structure Ground (K I : Type) [LinearOrder K] where
  old : Set (Col K I)
  bounded : ∀ c ∈ old, ∃ a, Bounded c a
  put : ∀ c ∈ old, ∀ a v, OMA.S_mo_501642.put c a v ∈ old
  pad : ∀ c ∈ old, ∀ a i, OMA.S_mo_501642.pad c a i ∈ old

def ClosedAt (d : Col K I) (x : K) : Prop :=
  ∀ a < x, (∃ v, d a = some v) ∧ ∀ y, d a = some (.inl y) → y < x

structure Cut (K I : Type) where
  d : Col K I
  n : ℕ

def Test (H : ℕ → K) (p : Cut K I) (l : ℕ) (d : Col K I) : Prop :=
  Ext d p.d ∧ ∀ j, p.n ≤ j → j < l → ClosedAt d (H j)

def Member (M : Ground K I) (H : ℕ → K) (p : Cut K I) : Prop :=
  p.d ∈ M.old ∧ ∀ l, ∃ d ∈ M.old, Test H p l d

def Apart (H : ℕ → K) (p q : Cut K I) : Prop :=
  ∃ l, ¬ ∃ d, Test H p l d ∧ Test H q l d

theorem main :
    ∀ (K I : Type) [LinearOrder K] [NoMaxOrder K] (M : Ground K I)
      (H : ℕ → K), StrictMono H → (∀ a, ∃ n, a < H n) →
      ∀ c : I → Col K I, (∀ i, c i ∈ M.old) →
        ∃ q : I → Cut K I, (∀ i, Member M H (q i) ∧ Ext (q i).d (c i)) ∧
          ∀ i j, i ≠ j → Apart H (q i) (q j) := by
  sorry

end OMA.S_mo_501642
