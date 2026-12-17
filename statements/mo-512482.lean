import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-!
# A two-step forcing adding a Cohen real

Source: https://mathoverflow.net/questions/512482 (Ekineme)
Credit: @Cameron-Lyons

We give the forcing formulation, so no existence of transitive models
is assumed. Stronger conditions are on the left. A real name is given
by the regular forcing decisions of its bits. NoCohen means that below
a dense set of conditions its possible prefixes form a nowhere dense tree.

The first forcing grows a set G of cuts. For each old function f, densely
some cutoff b works for all future extensions. In the second forcing a
partial binary function must leave arbitrarily late whole intervals free.
Each old dense set of strings has a finite length bound f. Once G has
the gaps for f, meeting that dense set is dense in the second forcing.
-/

namespace OMA.S_mo_512482

abbrev Word (n : ℕ) := Fin n → Bool

def Extends {m n : ℕ} (v : Word n) (u : Word m) : Prop :=
  m ≤ n ∧ ∀ (i : Fin m) (j : Fin n), i.val = j.val → v j = u i

structure RealName {P : Type} (le : P → P → Prop) where
  bit : P → ℕ → Bool → Prop
  mono : ∀ {p q i b}, le q p → bit p i b → bit q i b
  unique : ∀ {p i b c}, bit p i b → bit p i c → b = c
  dense : ∀ p i, ∃ q b, le q p ∧ bit q i b
  regular : ∀ p i b, (∀ q, le q p → ∀ c, bit q i c → c = b) → bit p i b

def NoCohen {P : Type} (le : P → P → Prop) : Prop :=
  ∀ (x : RealName le) (p : P), ∃ q, le q p ∧
    ∀ (m : ℕ) (u : Word m), ∃ (n : ℕ) (v : Word n), Extends v u ∧
      ∀ r, le r q → ¬ ∀ j : Fin n, x.bit r j.val (v j)

def Forcing {P : Type} (le : P → P → Prop) : Prop :=
  Nonempty P ∧ (∀ p, le p p) ∧ ∀ {p q r}, le p q → le q r → le p r

abbrev Stem := Finset ℕ
def Unbounded (G : Set ℕ) : Prop := ∀ b : ℕ, ∃ i ∈ G, b ≤ i
abbrev Tree := Stem → {S : Set ℕ // Unbounded S}

structure First where
  stem : Stem
  tree : Tree

def cut (s : Stem) (n : ℕ) : Stem := s.filter (· < n)

def Plays (p : First) (t : Stem) : Prop :=
  p.stem ⊆ t ∧ ∀ n ∈ t, n ∉ p.stem →
    (∀ a ∈ p.stem, a < n) ∧ n ∈ (p.tree (cut t n)).val

/-- Inclusion of the cones of finite plays in Laver trees. -/
def LE₁ (q p : First) : Prop := ∀ t, Plays q t → Plays p t

def Gaps (G : Set ℕ) (f : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ i ∈ G, b ≤ i → ∀ j ∈ G, i < j → f i ≤ j

structure Second (G : Set ℕ) where
  bits : ℕ → Option Bool
  room : ∀ b, ∃ i ∈ G, b ≤ i ∧ ∃ j ∈ G, i < j ∧
    ∀ k, i ≤ k → k < j → bits k = none

def LE₂ {G : Set ℕ} (q p : Second G) : Prop :=
  ∀ i v, p.bits i = some v → q.bits i = some v

abbrev Test := (n : ℕ) → Word n → Prop

def Dense (D : Test) : Prop :=
  ∀ m (u : Word m), ∃ (n : ℕ) (v : Word n), Extends v u ∧ D n v

def Bound (D : Test) (f : ℕ → ℕ) : Prop :=
  ∀ m (u : Word m), ∃ n ≤ f m, ∃ v : Word n, Extends v u ∧ D n v

def Meets {G : Set ℕ} (D : Test) (p : Second G) : Prop :=
  ∃ (n : ℕ) (v : Word n), D n v ∧ ∀ i : Fin n, p.bits i.val = some (v i)

theorem main :
    Forcing LE₁ ∧ NoCohen LE₁ ∧
    (∀ p : First, ∀ b, ∃ q, LE₁ q p ∧ ∃ i ∈ q.stem, b ≤ i) ∧
    (∀ f : ℕ → ℕ, ∀ p : First, ∃ q b, LE₁ q p ∧
      ∀ r, LE₁ r q → Gaps (↑r.stem) f b) ∧
    (∀ G : Set ℕ, Unbounded G → Forcing (@LE₂ G) ∧ NoCohen (@LE₂ G) ∧
      ∀ p : Second G, ∀ i, ∃ q, LE₂ q p ∧ ∃ v, q.bits i = some v) ∧
    (∀ D : Test, Dense D → ∃ f, Bound D f) ∧
    (∀ (G : Set ℕ) (D : Test) (f : ℕ → ℕ) (b : ℕ), Bound D f → Gaps G f b →
      ∀ p : Second G, ∃ q, LE₂ q p ∧ Meets D q) := by
  sorry

end OMA.S_mo_512482
