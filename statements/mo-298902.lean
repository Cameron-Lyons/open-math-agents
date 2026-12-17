import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Choose

/-!
# An inner-model proper iteration which collapses the outer ω₁

Source: https://mathoverflow.net/questions/298902 (Otto)
Credit: @Cameron-Lyons

Forcing criteria for the example. O is ω₁. Start with a normal Suslin
tree T with the unique branch property. The outer universe adds the
branch and has the same countable sequences of inner objects.
The first factor of the iteration colors the heights with ω by countable
conditions. The next m factors have the following finite product.

On limit levels of color i, factor i makes a regressive assignment
injective on chains. On the other limit levels it may place barriers
requiring later values on the cone to be at least the barrier height.
A mark records a factor, a node and either a value or a barrier.

The clauses say assignments are dense, the finite products have the
ccc criterion in the branchless case, they have master extensions at
every cut with fresh color in the one-branch case, and the combined
generic assignments contradict regularity in the presence of the branch.
The write-up interprets these criteria for the two universes and also
answers the supplementary question about Cohen iterations.
-/

namespace OMA.S_mo_298902

variable {O T : Type} [LinearOrder O] [PartialOrder T]

def LimitPt (δ : O) : Prop :=
  ∀ S : Set O, S.Finite → (∀ α ∈ S, α < δ) → ∃ β < δ, ∀ α ∈ S, α < β

structure Tree (h : T → O) : Prop where
  mono : StrictMono h
  line : ∀ x y z : T, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x
  pred : ∀ y : T, ∀ α < h y, ∃ x ≤ y, h x = α
  normal : ∀ x y : T, LimitPt (h x) → h x ≤ h y → (∀ z < x, z ≤ y) → x ≤ y

/-- No cofinal branch through this node. -/
def Short (h : T → O) (t : T) : Prop :=
  ∀ A : Set T, t ∈ A → (∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x) → BddAbove (h '' A)

def Branch (h : T → O) (b : O → T) : Prop := Monotone b ∧ ∀ α, h (b α) = α

structure Mark (O T : Type) where
  i : ℕ
  x : T
  v : Option O

abbrev Cond (O T : Type) := Set (Mark O T)

def Allowed (h : T → O) (c : O → ℕ) (m : ℕ) (a : Mark O T) : Prop :=
  a.i < m ∧ LimitPt (h a.x) ∧
    (a.v = none → c (h a.x) ≠ a.i) ∧
    ∀ v, a.v = some v → c (h a.x) = a.i ∧ v < h a.x

def Rule (h : T → O) (a b : Mark O T) : Prop :=
  a.i = b.i → a.x ≤ b.x → ∀ w, b.v = some w →
    (a.v = none → h a.x ≤ w) ∧ ∀ v, a.v = some v → (a.x = b.x ↔ v = w)

def Valid (h : T → O) (c : O → ℕ) (m : ℕ) (p : Cond O T) : Prop :=
  p.Finite ∧ (∀ a ∈ p, Allowed h c m a) ∧ ∀ a ∈ p, ∀ b ∈ p, Rule h a b

def Low (h : T → O) (δ : O) (p : Cond O T) : Prop := ∀ a ∈ p, h a.x < δ

def High (h : T → O) (D : Set (Cond O T)) (a : Cond O T) (n : ℕ) (α : O) : Prop :=
  ∃ f : Fin n → Mark O T, a ∪ Set.range f ∈ D ∧ ∀ i, α ≤ h (f i).x

def Avoids (h : T → O) {n : ℕ} (f : Fin n → Mark O T) (R : Set T) : Prop :=
  ∀ t ∈ R, ∀ i, h t ≤ h (f i).x ∧ ¬ t ≤ (f i).x

def Bound (h : T → O) (D : Set (Cond O T)) (a : Cond O T) (n : ℕ) (γ : O) : Prop :=
  ∀ R : Set T, R.Finite → (∀ t ∈ R, Short h t ∧ γ < h t) →
    ∃ f : Fin n → Mark O T, a ∪ Set.range f ∈ D ∧ Avoids h f R

/-- Three instances of elementarity for D in the countable model with
cut δ. All parameters below the cut are in the model by countable
levels. Reflecting existence of a bound does not assume one exists. -/
def Reflects (h : T → O) (δ : O) (D : Set (Cond O T)) : Prop :=
  ∀ a : Cond O T, a.Finite → Low h δ a →
    (∀ x ∈ a, ∀ v, x.v = some v → v < δ) → ∀ n : ℕ,
    ((∀ α < δ, High h D a n α) → ∀ α, High h D a n α) ∧
    ((∃ γ, Bound h D a n γ) → ∃ γ < δ, Bound h D a n γ) ∧
    ∀ R : Set T, R.Finite → (∀ t ∈ R, h t < δ) →
      (∃ f : Fin n → Mark O T, a ∪ Set.range f ∈ D ∧ Avoids h f R) →
      ∃ f : Fin n → Mark O T, a ∪ Set.range f ∈ D ∧ Avoids h f R ∧
        ∀ i, h (f i).x < δ

def Master (h : T → O) (c : O → ℕ) (m : ℕ) (δ : O) (p : Cond O T) : Prop :=
  ∀ D : Set (Cond O T), Reflects h δ D → (∀ a ∈ D, Valid h c m a) →
    (∀ q, Valid h c m q → ∃ r ∈ D, q ⊆ r) →
    ∀ q, Valid h c m q → p ⊆ q →
      ∃ r ∈ D, Low h δ r ∧ Valid h c m (q ∪ r)

def Regular (O : Type) [LinearOrder O] : Prop :=
  ∀ f : ℕ → O → O, ∃ δ, LimitPt δ ∧ ∀ i, ∀ α < δ, f i α < δ

theorem main :
    ∀ (O T : Type) [LinearOrder O] [PartialOrder T] (h : T → O), Tree h →
      ∀ c : O → ℕ,
      (∀ (m : ℕ) (p : Cond O T), Valid h c m p → ∀ x, LimitPt (h x) → c (h x) < m →
        ∃ q, Valid h c m q ∧ p ⊆ q ∧ ∃ v, Mark.mk (c (h x)) x (some v) ∈ q) ∧
      ((∀ t, Short h t) → ∀ (m : ℕ) (δ : O), LimitPt δ →
        ∀ p, Valid h c m p → Master h c m δ p) ∧
      (∀ b, Branch h b → (∀ t, ¬ Short h t → t = b (h t)) →
        ∀ (m : ℕ) (δ : O), LimitPt δ → m ≤ c δ →
          ∀ p, Valid h c m p → Low h δ p →
            ∃ q, Valid h c m q ∧ p ⊆ q ∧ Master h c m δ q) ∧
      (∀ b, Branch h b →
        ∀ f : T → O,
        (∀ x, LimitPt (h x) → f x < h x) →
        (∀ x y, LimitPt (h x) → LimitPt (h y) → x < y →
          c (h x) = c (h y) → f x ≠ f y) → ¬ Regular O) := by
  sorry

end OMA.S_mo_298902
