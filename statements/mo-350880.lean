import Mathlib.Data.Finset.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Choose

/-!
# No uniform bound for master conditions

Source: https://mathoverflow.net/questions/350880 (Rahman. M)
Credit: @Cameron-Lyons

Forcing form of a relative consistency counterexample. Work at CH with
P the tree of countable binary strings, ordered by extension. Use a
fresh block of Cohen subsets of ω₁ with countable conditions, followed
by Cohen reals to make CH fail. P denotes the old tree throughout.

Below are the local data for a countable elementary model N. A is N ∩ P.
R is the part in N of the fresh product and I indexes its columns in N.
The D n enumerate traces of dense sets in N. Freezing is possible since
any string can be extended to length at least N ∩ ω₁. A countable list p
can in particular enumerate all conditions up to the proposed bound at
that ordinal.

The diagonal constructs a descending sequence meeting every D n. Its
union is a master in the fresh forcing. No listed p i is generic in the lifted
model. We use only two families of dense-set traces in that model,
disagreement with a column and projection after finitely many columns
are fixed. The statement quantifies over every compatible realization
of the columns and every family of tests containing these traces.
-/

namespace OMA.S_mo_350880

variable {P R I : Type} [Preorder P] [Preorder R]

def Comp (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

def Predense (p : P) (D : Set P) : Prop := ∀ q ≤ p, ∃ r ∈ D, Comp q r

def Master (p : P) (tests : Set (Set P)) : Prop := ∀ D ∈ tests, Predense p D

structure Model (P R I : Type) [Preorder P] [Preorder R] where
  A : Set P
  col : R → I → P
  inside : ∀ r i, col r i ∈ A
  mono : ∀ {r s}, r ≤ s → ∀ i, col r i ≤ col s i
  D : ℕ → Set R
  dense : ∀ n r, ∃ s ∈ D n, s ≤ r
  check : ∀ i a, a ∈ A → ∃ n, ∀ s ∈ D n, col s i ≤ a ∨ ¬Comp (col s i) a
  fresh : ∀ r (z : Finset I), ∃ i ∉ z, ∀ a : P, a ≤ col r i
  freeze : ∀ p, ∃ q ≤ p, ∀ a ∈ A, Comp q a → q ≤ a

variable (M : Model P R I)

def Realizes (w : ℕ → R) (L : I → Set P) : Prop :=
  (∀ n i, M.col (w n) i ∈ L i) ∧
  (∀ i a b, a ∈ L i → a ≤ b → b ∈ L i) ∧
  (∀ i a b, a ∈ L i → b ∈ L i → Comp a b)

def Fits (L : I → Set P) (J : Finset I) (r : R) : Prop :=
  ∀ j ∈ J, M.col r j ∈ L j

def projection (L : I → Set P) (J : Finset I) (i : I) (n : ℕ) (r : R) : Set P :=
  {a | a ∈ M.A ∧ (¬Comp a (M.col r i) ∨
    ∃ s ∈ M.D n, s ≤ r ∧ Fits M L J s ∧ M.col s i = a)}

def Visible (L : I → Set P) (tests : Set (Set P)) : Prop :=
  (∀ i, {a | a ∈ M.A ∧ a ∉ L i} ∈ tests) ∧
  ∀ (J : Finset I) (i : I), i ∉ J → ∀ n r, Fits M L J r →
    projection M L J i n r ∈ tests

/-- Local data before adding Cohen reals. A is a countable initial
part of the tree enumeration. U restricts Cohen conditions to the
countably many coordinates of names for dense sets on A. D consists
of pairs (s,v) where v forces s into the corresponding dense set. -/
structure Lift (P C : Type) [Preorder P] [Preorder C] where
  A : Set P
  U : Set C
  close : ∀ x : ℕ → P, (∀ n, x (n+1) ≤ x n) → ∃ q, ∀ n, q ≤ x n
  reduce : ∀ c, ∃ u ∈ U, ∀ v ∈ U, v ≤ u → Comp c v
  D : ℕ → Set (P × C)
  dense : ∀ n p, p ∈ A → ∀ u ∈ U, ∃ s ∈ A, ∃ v ∈ U, s ≤ p ∧ v ≤ u ∧ (s,v) ∈ D n
  schedule : ℕ → ℕ × C
  covers : ∀ n u, u ∈ U → ∃ k, schedule k = (n,u)
  valid : ∀ k, (schedule k).2 ∈ U

/-- For every starting p the required bounded master extension exists. -/
def BoundedAt {O : Type} [Preorder O] (A : Set P) (tests : Set (Set P))
    (δ : O) (e : O → P) (ρ : O → O) : Prop :=
  ∀ p ∈ A, ∃ β ≤ ρ δ, e β ≤ p ∧ Master (e β) tests

/-- Properness in the Cohen extension, in product form, and the forcing
criterion refuting the uniform bound. e and b are the old enumeration
and old bound. The final enumeration f and function ρ may be new. -/
theorem main :
    (∀ (P C : Type) [Preorder P] [Preorder C] (N : Lift P C) (p : P), p ∈ N.A →
      ∃ q ≤ p, ∀ c : C, Master (q,c) (Set.range N.D)) ∧
    (∀ (P R I O : Type) [Preorder P] [Preorder R] [Preorder O]
      (M : Model P R I) (start : R) (δ : O) (e : O → P) (b : O → O),
      (∀ α : O, ∃ a : ℕ → O, ∀ β ≤ α, ∃ n, a n = β) →
      ∃ w : ℕ → R, w 0 ≤ start ∧
        (∀ n, w (n+1) ≤ w n) ∧ (∀ n, w n ∈ M.D n) ∧
        ∀ (L : I → Set P) (tests : Set (Set P)), Realizes M w L → Visible M L tests →
          ∀ (f : O → P) (ρ : O → O), (∀ β ≤ ρ δ, ∃ α ≤ b δ, e α = f β) →
            (∀ β ≤ ρ δ, ¬ Master (f β) tests) ∧ ¬ BoundedAt M.A tests δ f ρ) := by
  sorry

end OMA.S_mo_350880
