import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# Can ordinal definability be extended this way?

Source: https://mathoverflow.net/questions/510839 (Zuhair Al-Johar)
Related schemata: https://mathoverflow.net/questions/509868
Credit: @Cameron-Lyons

The rank structure in the question needs an interpretation of the
function symbols. Two readings give different answers.

For the language of the formula, yes, and every set is so definable.
In fact one parameter-free formula in a fixed three-symbol expansion
works for every set. We use only Attribution for three total pure
relations. The first two return the initial ordinal of the size of the
input's rank and the tail of the rank after that initial ordinal plus
omega. The third selects a surjection from an infinite initial ordinal
k onto V_k whenever possible, with empty default. These are schemata
from the linked question, with any unused parameters fixed at zero.
Functions in the rank really are total on the rank. The formulas below
use graph atoms. All their free variables are interpreted as y.

For a simultaneous substructure in the whole signature, no single
formula works as a test across models. We give the finite-support
obstruction and a positive external realization. Start with countably
many pairs of identical selectors for syntactically distinct unrestricted
total relations. In a countable model let the indicated ranks be cofinal
common closed ranks and let a and b denote zero and one. The two edits
can agree on any prescribed initial segment of pairs. One leaves the
ranks closed and singles out every element there by a disagreement of
two functions. The other eliminates every proper closed rank containing
zero. Each function is changed at most once.

The selection lemma supplies the finite simultaneous choices with
differences surviving those edits. The written proof gives the compactness
argument, using the common tuple of hidden parameters in Differentiability,
and explains the consistency and definability consequences.
-/

namespace OMA.S_mo_510839

open Cardinal ZFSet

abbrev Z := ZFSet.{0}
abbrev O := Ordinal.{0}

def Good (k : O) :=
  ℵ₀ ≤ k.card ∧ k.card.ord = k ∧ (V_ k).card = k.card

def Enumerates (k : O) (g : Z) :=
  IsFunc k.toZFSet (V_ k) g ∧ ∀ y ∈ V_ k, ∃ i ∈ k.toZFSet, pair i y ∈ g

def Selection (e : Z → Z) :=
  ∀ x : Z, ((IsOrdinal x ∧ Good x.rank) → Enumerates x.rank (e x)) ∧
    (¬ (IsOrdinal x ∧ Good x.rank) → e x = ∅)

noncomputable def base (x : Z) := x.rank.card.ord.toZFSet
noncomputable def index (x : Z) :=
  (x.rank - (x.rank.card.ord + Ordinal.omega0)).toZFSet

def Closed (e : Z → Z) (o : O) :=
  (∅ : Z) ∈ V_ o ∧ ∀ x ∈ V_ o, base x ∈ V_ o ∧ index x ∈ V_ o ∧ e x ∈ V_ o

inductive Fm where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | card (i j : ℕ)
  | idx (i j : ℕ)
  | enum (i j : ℕ)
  | neg (p : Fm)
  | conj (p q : Fm)
  | ex (p : Fm)

abbrev Env := ℕ → Z

def push (x : Z) (v : Env) : Env
  | 0 => x
  | i+1 => v i

def val (e : Z → Z) (M : Set Z) : Fm → Env → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => v i ∈ v j
  | .card i j, v => base (v i) = v j
  | .idx i j, v => index (v i) = v j
  | .enum i j, v => e (v i) = v j
  | .neg p, v => ¬ val e M p v
  | .conj p q, v => val e M p v ∧ val e M q v
  | .ex p, v => ∃ x ∈ M, val e M p (push x v)

def Defines (p : Fm) (e : Z → Z) (o : O) (X : Z) :=
  Closed e o ∧ ∀ y : Z, y ∈ X ↔ y ∈ V_ o ∧ val e (V_ o) p (fun _ => y)

variable {U : Type}

def Total (R : U → U → Prop) := ∀ x, ∃ y, R x y

def Separate (f g : U → U) := ∀ a b : U, ∃ x : U, x ≠ a ∧ x ≠ b ∧ f x ≠ g x

def FamilyOK {I : Type} (z : U) (R : I → U → U → Prop) (s : I → U → U) :=
  (∀ i, (Total (R i) → ∀ x, R i x (s i x)) ∧ (¬ Total (R i) → ∀ x, s i x = z)) ∧
  ∀ i j, Total (R i) → Total (R j) →
    {x | ¬ (∀ y, R i x y ↔ R j x y)}.Infinite → Separate (s i) (s j)

abbrev Pairs (U : Type) := ℕ → Bool → U → U

def Edited (s : ℕ → U → U) (f : Pairs U) :=
  ∀ i c, ∃ x, ∀ y, y ≠ x → f i c y = s i y

def Stable (f : Pairs U) (D : Set U) := ∀ i c x, x ∈ D → f i c x ∈ D

def Variations (s : ℕ → U → U) (a : U) (L : Set (Set U)) (n : ℕ) :=
  ∃ f g : Pairs U, Edited s f ∧ Edited s g ∧ (∀ i < n, f i = g i) ∧
    (∀ x, ∃ D ∈ L, x ∈ D ∧ Stable f D ∧
      ∃ i, ∀ y ∈ D, (f i false y ≠ f i true y ↔ y = x)) ∧
    ∀ D : Set U, a ∈ D → Stable g D → D = Set.univ

def Detects (s : ℕ → U → U) (a : U) (L : Set (Set U)) (test : Pairs U → Prop) :=
  (∃ n : ℕ, ∀ f g, (∀ i < n, f i = g i) → (test f ↔ test g)) ∧
  ∀ f, Edited s f → ((∃ D ∈ L, Stable f D) → test f) ∧
    (test f → ∃ D : Set U, D ≠ Set.univ ∧ a ∈ D ∧ Stable f D)

theorem main :
    ((∃ e, Selection e) ∧ ∃ p, ∀ e, Selection e → ∀ X, ∃ o, Defines p e o X) ∧
    (∀ (U I : Type) [Finite I] (a : U) (R : I → U → U → Prop), ∃ s, FamilyOK a R s) ∧
    ∀ (U : Type) [Countable U] (a b : U), a ≠ b → ∀ (s : ℕ → U → U) (L : Set (Set U)),
      (∀ x, ∃ D ∈ L, x ∈ D) →
      (∀ D ∈ L, a ∈ D ∧ b ∈ D ∧ ∀ i x, x ∈ D → s i x ∈ D) →
      (∀ n, Variations s a L n) ∧ ¬ ∃ test, Detects s a L test := by
  sorry

end OMA.S_mo_510839
