import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Countable
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Choose

/-!
# Countable support iteration of Cohen forcing of length omega

Source: https://mathoverflow.net/questions/315366 (Asaf Karagila)
Credit: @Cameron-Lyons

Use the ordinary proper iteration with names. Through stage n,
finite tuples of concrete binary strings form a countable dense
suborder. A name for the string at coordinate n is therefore a
monotone partial decision table with dense domain on these tuples.
We represent a tuple by an infinite array and ignore entries from
n on. A condition supplies one name at every coordinate.

Fits p n h means the concrete history h through n coordinates
decides and extends the requirements of p on those coordinates.
Stronger tests extension of the next strings on concrete histories
below the stronger initial condition where both names are decided.
These suffice by density, and this is precisely the iteration order,
up to equivalence of names.

The matrix of generic bits codes a real. Its membership in the
Borel body of condition p means that for each n a fitting tuple of
length n is an initial segment of the matrix. The first assertion
rules out membership of the generic matrix in any ccc extension
by testing each ccc Boolean name on a dense set of conditions.
In particular there is a real outside every Cohen extension.

Onto I J is the forcing formulation of a surjection from the old
I onto the old J. Values decided on compatible conditions must
agree. Every input has a value densely and every output occurs
densely. We prove the countable covering property by fusion and
rule out every collapse under CH. In the other direction a
nonmeagre family X and a pointwise dominating family D suffice
to map X times D onto all old reals in the extension. Nonmeagre
uses the dense open characterization on Cantor space. Thus in
the Sacks model the old continuum collapses to aleph one.
-/

namespace OMA.S_mo_315366
open Cardinal

abbrev Ray := ℕ → Bool
abbrev Word := List Bool
abbrev Grid := ℕ → Word

def Refines (n : ℕ) (h t : Grid) : Prop := ∀ i < n, h i <+: t i

structure Rule (n : ℕ) (A : Type) where
  val : Grid → Option A
  stable : ∀ {s t a}, Refines n s t → val s = some a → val t = some a
  total : ∀ s, ∃ t a, Refines n s t ∧ val t = some a

abbrev Cond := ∀ n, Rule n Word

def Fits (p : Cond) (n : ℕ) (h : Grid) : Prop :=
  ∀ i < n, ∃ w, (p i).val h = some w ∧ w <+: h i

def Stronger (p q : Cond) : Prop :=
  ∀ n h, Fits p n h → ∀ u v, (p n).val h = some u →
    (q n).val h = some v → v <+: u

def Compatible (p q : Cond) : Prop := ∃ r, Stronger r p ∧ Stronger r q

def Dense (S : Set Cond) : Prop := ∀ p, ∃ q ∈ S, Stronger q p

def CoversBelow (S : Set Cond) (p : Cond) : Prop :=
  ∀ q, Stronger q p → ∃ r ∈ S, Compatible q r

def Fusion : Prop :=
  ∀ p : Cond, ∀ D : ℕ → Set Cond, (∀ n, Dense (D n)) →
    ∃ q, Stronger q p ∧ ∀ n, ∃ T ⊆ D n, T.Countable ∧ CoversBelow T q

def Onto (I J : Type) : Prop :=
  ∃ E : I → Cond → J → Prop,
    (∀ i p q x y, E i p x → E i q y → Compatible p q → x = y) ∧
    (∀ i, Dense {p | ∃ x, E i p x}) ∧
    (∀ x, Dense {p | ∃ i, E i p x})

def initial (s : Ray) (n : ℕ) : Word := List.ofFn fun i : Fin n => s i.val

def Nonmeagre (X : Set Ray) : Prop :=
  ∀ D : ℕ → Word → Prop, (∀ n w, ∃ v, w <+: v ∧ D n v) →
    ∃ x ∈ X, ∀ n, ∃ k, D n (initial x k)

def Dominates (D : Set (ℕ → ℕ)) : Prop := ∀ f : ℕ → ℕ, ∃ d ∈ D, ∀ i, f i ≤ d i

variable {B : Type} [CompleteBooleanAlgebra B]

def CCC (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∀ (I : Type) (f : I → B), (∀ i, f i ≠ ⊥) → (∀ i j, i ≠ j → f i ⊓ f j = ⊥) → Countable I

def cylinder (x : ℕ → ℕ → B) (n : ℕ) (h : Grid) :=
  ⨅ i : Fin n, ⨅ j : Fin (h i.val).length,
    if (h i.val)[j.val] then x i.val j.val else (x i.val j.val)ᶜ

def body (x : ℕ → ℕ → B) (p : Cond) := ⨅ n, ⨆ h, ⨆ _ : Fits p n h, cylinder x n h

theorem main :
    (∀ (B : Type) [CompleteBooleanAlgebra B], CCC B → ∀ x : ℕ → ℕ → B,
       Dense {p | body x p = ⊥}) ∧
    Fusion ∧
    (∀ J : Type, Onto ℕ J → Countable J) ∧
    (∀ I J : Type, Onto I J → #J ≤ #I * 𝔠) ∧
    ((𝔠 : Cardinal.{0}) = ℵ_ 1 → ∀ I J : Type, Onto I J → #J ≤ #I) ∧
    (∀ X D, Nonmeagre X → Dominates D → Onto (X × D) Ray) := by
  sorry

end OMA.S_mo_315366
