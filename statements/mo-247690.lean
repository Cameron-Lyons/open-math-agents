import Mathlib.Data.List.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Find

/-!
# A necessary condition for restoring determinacy by further set forcing

Source: https://mathoverflow.net/questions/247690 (Noah Schweber)
Credit: @Cameron-Lyons

For the basic result take the allowed ground hypothesis AD and V = L(R). Use the old Θ as
the index order. If the two-step extension satisfies AD, its Θ is the
same by Ikegami and Trang, Preservation of AD via forcings, Theorem 3.1.
It carries cofinally many measures below Θ by their Theorem 2.5.

This is the internal comparison theorem for that presentation.
In the first extension, arbitrarily high segments below Θ must pass
three tests. There is no short cofinal map, no short array of columns
separating the rows, and no rank excluding countable homogeneous
patterns in a club for a regressive coloring. A rank on the tree of
finite assignments witnesses the absence of such a pattern in the
intermediate model. Such a rank would survive further forcing.

The measures and the long homogeneous sets are used in the LAST model
only. No normality or choice of measures is required. See the written
proof for the interpretation between models and examples of forcings
which permanently destroy AD while leaving choice false.
-/

namespace OMA.S_mo_247690

def Decisions := ∀ p : Prop, Decidable p

variable {K : Type} [LinearOrder K]

/-- A nonempty ordinal with canonical minimization on its subsets. -/
structure OrdData (K : Type) [LinearOrder K] where
  zero : K
  bottom : ∀ i, zero ≤ i
  first : (K → Prop) → K
  picks : ∀ {p : K → Prop}, (∃ i, p i) → p (first p)
  minimal : ∀ {p : K → Prop} {i : K}, p i → first p ≤ i
  wf : WellFounded ((· < ·) : K → K → Prop)

/-- A nonprincipal κ-complete ultrafilter, written on predicates.
The tail and countable intersection clauses are included explicitly. -/
structure Measure (K : Type) [LinearOrder K] extends OrdData K where
  large : (K → Prop) → Prop
  hit : ∀ {p}, large p → ∃ i, p i
  up : ∀ {p q : K → Prop}, large p → (∀ i, p i → q i) → large q
  both : ∀ {p q}, large p → large q → large (fun i => p i ∧ q i)
  ultra : ∀ p, large p ∨ large (fun i => ¬ p i)
  tails : ∀ i, large (fun x => i < x)
  countable : ∀ p : ℕ → K → Prop, (∀ n, large (p n)) → large (fun x => ∀ n, p n x)
  complete : ∀ a (p : K → K → Prop), (∀ i, i < a → large (p i)) →
    large (fun x => ∀ i, i < a → p i x)

/-- Each coloring of finite increasing lists in C is extended by
the least ordinal elsewhere. Regressivity matters above zero. -/
def Regressive (o : OrdData K) (f : List K → K) :=
  ∀ a, o.zero < a → ∀ t, f (a :: t) < a

def Club (o : OrdData K) (C : K → Prop) :=
  (∀ b, ∃ i, b < i ∧ C i) ∧
  ∀ a, o.zero < a → (∀ b, b < a → ∃ i, b < i ∧ i < a ∧ C i) → C a

def Inc (s : List K) := s.Pairwise (· < ·)

def Homogeneous (C : K → Prop) (f : List K → K) (h : K → K) :=
  (∀ i, C (h i)) ∧ (∀ i j, i < j → h i < h j) ∧
  ∀ s t : List K, Inc s → Inc t → s.length = t.length → f (s.map h) = f (t.map h)

/-- A countable order is given by enumerating its points in κ.
Check a candidate assignment on just the first n variables. -/
def Fit (C : K → Prop) (f : List K → K) (e x : ℕ → K) (n : ℕ) :=
  (∀ i, i < n → C (x i)) ∧
  (∀ i j, i < n → j < n → (e i < e j ↔ x i < x j)) ∧
  ∀ s t : List ℕ, (∀ i ∈ s, i < n) → (∀ i ∈ t, i < n) →
    Inc (s.map e) → Inc (t.map e) → s.length = t.length →
    f (s.map x) = f (t.map x)

def part (x : ℕ → K) (n : ℕ) := List.ofFn (fun i : Fin n => x i.val)

/-- A certificate in the intermediate model uses only ordinals
and finite assignments. The rank function may be set arbitrarily
on lists which are not nodes of the tree. -/
def RankedFailure (C : K → Prop) (f : List K → K) (e : ℕ → K) :=
  ∃ (Z : Type) (lt : Z → Z → Prop), WellFounded lt ∧
    ∃ rank : List K → Z, ∀ x n, Fit C f e x (n+1) →
      lt (rank (part x (n+1))) (rank (part x n))

def Regular (K : Type) [LinearOrder K] :=
  ∀ a : K, ∀ f : K → K, ∃ b, ∀ i, i < a → f i < b

def Repetition (K : Type) [LinearOrder K] :=
  ∀ a : K, ∀ bit : K → K → Prop, ∃ i j, i < j ∧
    ∀ k, k < a → (bit i k ↔ bit j k)

def PatternTest (o : OrdData K) :=
  ∀ C, Club o C → ∀ f, Regressive o f →
    ∀ e, ¬ RankedFailure C f e

abbrev Segment {T : Type} [LinearOrder T] (b : T) := {i : T // i < b}

/-- Use this hypothesis in the final model, on the old index order.
The measures need not form a sequence. -/
def Spectrum (T : Type) [LinearOrder T] :=
  ∀ a : T, ∃ b, a < b ∧ Nonempty (Measure (Segment b))

def Necessary (T : Type) [LinearOrder T] :=
  ∀ a : T, ∃ b, a < b ∧ Regular (Segment b) ∧ Repetition (Segment b) ∧
    ∀ o : OrdData (Segment b), PatternTest o

/-- Injecting Θ into the power set of one smaller ordinal provides
a particularly simple obstruction. -/
def Columns (T : Type) [LinearOrder T] :=
  ∃ a : T, ∃ bit : T → T → Prop, ∀ i j, i < j →
    ∃ k, k < a ∧ ¬ (bit i k ↔ bit j k)

/-- A test for preservation of the height in the second example.
Rows are indexed by the ground ordinal K. Use a = ω₁, R = reals,
P = countable partial conditions, A = the possible contents of a row.
The last thinning property holds since any countable support eventually
misses the intervals of an increasing ω₁-sequence. -/
def LocalBound (K : Type) [LinearOrder K] :=
  ∀ (_o : OrdData K), Regular K → ∀ a : K, (∀ i, i < a → ∃ j, i < j ∧ j < a) →
  ∀ (R P A : Type) (blank : A) (row : P → K → A),
    (∀ g : R → R → K, ∃ b, ∀ r s, g r s < b) →
    (∀ d : K, ∃ code : R → K → A, ∀ p : P, ∃ s, ∀ k, k < d → code s k = row p k) →
    (∀ p : P, ∃ b : K, ∀ k, b ≤ k → row p k = blank) →
    (∀ p : P, ∀ h : K → K, (∀ i j, i < j → j < a → h i < h j) →
      ∃ i, i < a ∧ ∀ j, j < a → ∀ k, h i ≤ k → k < h j → row p k = blank) →
    ∀ forces : P → R → K → Prop,
      (∀ p q r b c, forces p r b → forces q r c →
        (∀ k, row p k = row q k ∨ row p k = blank ∨ row q k = blank) → b = c) →
      ∃ bound, ∀ p r b, forces p r b → b < bound

theorem main :
    Decisions →
    (∀ (K : Type) [LinearOrder K] (U : Measure K),
      ∀ C, Club U.toOrdData C → ∀ f, Regressive U.toOrdData f →
        ∃ h, Homogeneous C f h) ∧
    (∀ (T : Type) [LinearOrder T], Spectrum T → Necessary T ∧ ¬ Columns T) ∧
    (∀ (K : Type) [LinearOrder K], LocalBound K) := by
  sorry

end OMA.S_mo_247690
