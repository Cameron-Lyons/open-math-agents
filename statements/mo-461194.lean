import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.Choose

/-!
# Disjoint very fat sets in ZFC

Source: https://mathoverflow.net/questions/461194 (Hannes Jakob)
Credit: @Cameron-Lyons

We give witnesses at kappa = aleph one and lambda = (2^kappa)^+.
Thus universal club containment is impossible, and two disjoint
examples exist even in L.

Take H = H(Theta), include the ordinals below lambda by inc, and use
code to regard a countable subset of H as an element of H. This uses
regular Theta as in the author's thesis Definition 3.4.4. We work
uniformly for arbitrary ambient types, inclusions and coding maps.
The membership requirement here is the one in the MO question.
We get membership for all earlier indices, even after thinning.

The final clause also treats a literal quantification over singular
Theta. If H has a countable subset contained in no element of H, a
club blocks even the first membership step, for every regular
uncountable kappa. Take a sequence cofinal in Theta of cofinality omega.
-/

namespace OMA.S_mo_461194

open Cardinal Order Set

abbrev W : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
abbrev Big : Type := (Order.succ (2 ^ ℵ₁ : Cardinal.{0})).ord.ToType

def Club {H : Type} (C : Set (Set H)) :=
  (∀ x ∈ C, x.Countable) ∧
  (∀ x : Set H, x.Countable → ∃ y ∈ C, x ⊆ y) ∧
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Nonempty I] [Countable I]
    (f : I → Set H), Monotone f → (∀ i, f i ∈ C) → (⋃ i, f i) ∈ C

def VeryFat (S : Set (Set Big)) :=
  (∀ x ∈ S, x.Countable) ∧
  ∀ (H : Type) (inc : Big ↪ H) (code : Set H → H) (C : Set (Set H)), Club C →
    ∃ N : W → Set H, (∀ i, N i ∈ C ∧ inc ⁻¹' N i ∈ S) ∧
      (∀ i j, i < j → N i ⊆ N j ∧ code (N i) ∈ N j) ∧
      ∀ i, IsSuccLimit i → N i = ⋃ j : Iio i, N j

def NoClub (S : Set (Set Big)) :=
  ∀ C, Club C → ¬ C ⊆ S

def ClubAt {H : Type} (k : Cardinal.{0}) (C : Set (Set H)) :=
  (∀ x ∈ C, #x < k) ∧
  (∀ x : Set H, #x < k → ∃ y ∈ C, x ⊆ y) ∧
  ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Nonempty I], #I < k →
    ∀ f : I → Set H, Monotone f → (∀ i, f i ∈ C) → (⋃ i, f i) ∈ C

def SingularObstruction :=
  ∀ (k : Cardinal.{0}), ℵ₀ < k → k.IsRegular →
    ∀ (H : Type) (el : H → Set H) (B : Set H), B.Countable → (∀ y, ¬ B ⊆ el y) →
      ∃ C : Set (Set H), ClubAt k C ∧ ∀ x ∈ C, ∀ y : H, x ≠ el y

theorem main :
    SingularObstruction ∧ ℵ₁ < #Big ∧ ∃ A B : Set (Set Big),
      VeryFat A ∧ VeryFat B ∧ Disjoint A B ∧ NoClub A ∧ NoClub B := by
  sorry

end OMA.S_mo_461194
