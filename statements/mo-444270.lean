import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Choose

/-!
# A nonproper product under CH

Source: https://mathoverflow.net/questions/444270 (Mohammad Golshani)
Credit: @Cameron-Lyons

This gives the requested example in ZFC + GCH, in fact under CH.
The first factor is ccc. The second is proper of size at most ℵ₁,
so has the ℵ₂ properness isomorphism condition by the observation
following Definition 31 of Embeddings of Cohen Algebras.

Use the order K of countable ordinals. RealCode denotes Cantor space.
The last field of OmegaOne is CH in coding form. A partial order
uses the convention that a stronger condition is smaller.

Properness uses countable traces closed under countably many
specified operations. For countable elementary submodels the
operations can be taken inside the model by elementarity. For
the product, failure is witnessed even for arbitrary countable
traces by one fixed list of dense sets. See the written proof for
the translation, including symmetric masters on the ordinal copy.
-/

namespace OMA.S_mo_444270

abbrev RealCode := ℕ → Bool

variable {K : Type} [LinearOrder K]

def Limit (d : K) : Prop :=
  (∃ i, i < d) ∧ ∀ i, i < d → ∃ j, i < j ∧ j < d

/-- Use blocks starting at zero or at a nonzero limit.
Each i has coordinates (base i, slot i), meaning i = base i + slot i. -/
structure OmegaOne (K : Type) [LinearOrder K] where
  zero : K
  bot : ∀ i, zero ≤ i
  wf : WellFounded ((· < ·) : K → K → Prop)
  short : ∀ i : K, (Set.Iic i).Countable
  bound : ∀ S : Set K, S.Countable → ∃ b, ∀ i ∈ S, i < b
  base : K → K
  slot : K → ℕ
  prior : ∀ i, base i ≤ i
  start : ∀ i, base i = zero ∨ Limit (base i)
  blocks : ∀ i j, base i = base j → slot i = slot j → i = j
  code : K × (ℕ → RealCode) → K
  inj : Function.Injective code

variable {A B : Type}

structure Order (A : Type) where
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b

def prod (P : Order A) (Q : Order B) : Order (A × B) where
  le x y := P.le x.1 y.1 ∧ Q.le x.2 y.2
  refl _ := ⟨P.refl _, Q.refl _⟩
  trans f g := ⟨P.trans f.1 g.1, Q.trans f.2 g.2⟩
  antisymm f g := Prod.ext (P.antisymm f.1 g.1) (Q.antisymm f.2 g.2)

def Comp (P : Order A) (p q : A) := ∃ r, P.le r p ∧ P.le r q

def Dense (P : Order A) (D : Set A) := ∀ p, ∃ q ∈ D, P.le q p

def CCC (P : Order A) :=
  ∀ S : Set A, (∀ p ∈ S, ∀ q ∈ S, Comp P p q → p = q) → S.Countable

def Master (P : Order A) (X : Set A) (D : ℕ → Set A) (q : A) :=
  ∀ n r, P.le r q → ∃ s ∈ D n, s ∈ X ∧ Comp P r s

def Proper (P : Order A) :=
  ∃ (F : A → A → Set A) (G : Set A → A → Set A),
    (∀ p q, (F p q).Countable) ∧ (∀ d p, (G d p).Countable) ∧
    ∀ (X : Set A) (D : ℕ → Set A), X.Countable →
      (∀ p ∈ X, ∀ q ∈ X, F p q ⊆ X) →
      (∀ n, Dense P (D n)) → (∀ n, ∀ p ∈ X, G (D n) p ⊆ X) →
      ∀ p ∈ X, ∃ q, P.le q p ∧ Master P X D q

def Obstruction (P : Order A) :=
  ∃ D : ℕ → Set A, (∀ n, Dense P (D n)) ∧
    ∀ X : Set A, X.Countable → ∀ q, ¬ Master P X D q

theorem main :
    ∀ (K : Type) [LinearOrder K], OmegaOne K →
      ∃ (A B : Type) (P : Order A) (Q : Order B),
        Nonempty A ∧ Nonempty B ∧ CCC P ∧ Proper P ∧
        (∃ code : B → K, Function.Injective code) ∧ Proper Q ∧
        Obstruction (prod P Q) ∧ ¬ Proper (prod P Q) := by
  sorry

end OMA.S_mo_444270
