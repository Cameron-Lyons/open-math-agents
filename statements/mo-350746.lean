import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.DeriveCountable

/-!
# Separation on all parameter-free definable sets is conservative

Source: https://mathoverflow.net/questions/350746 (Dmytro Taranovsky)
See also the question after Theorem 2.4 at
https://taranovsky.github.io/BTEE.html
Credit: @Cameron-Lyons

The question concerns (1)-(3). The defining formula for S may use j
and has no parameters. The subset formula has arbitrary parameters.
The optional stronger (3a) allows arbitrary fixed parameters even
in the definition of S. We make no such assertion.

We prove a finite transfer theorem, then the simultaneous version.
Work in a ground universe of sets. Small means set-sized in this
universe. Ground records just the rank, size and subset properties
used in the construction. The concrete case is Lean's ZFSet.
For each finite fragment we produce a set structure with the
same answers, a nonidentity automorphism and even all subsets of
each parameter-free definable set. For the simultaneous transfer
we restrict Separation to formulas, exactly as in (3).

Fm uses a graph atom for j. Substitution of the identity interprets
the pure language, including an optional redundant equality test.
An automorphism is elementary for every formula. The written proof
explains why the finite construction works inside any ground model
of ZFC with global choice, using only a fixed finite truth fragment.
Applying external compactness there gives conservativity over ZFC.
-/

namespace OMA.S_mo_350746

abbrev O := Ordinal.{0}

structure Ground (A : Type 1) where
  E : A → A → Prop
  rk : A → O
  idx : O → A
  height : ∀ i, rk (idx i) = i
  small : ∀ i, Small.{0} {x // rk x < i}
  lower : ∀ {x y}, E x y → rk x < rk y
  sep : ∀ (x : A) (R : A → Prop), ∃ y, rk y ≤ rk x ∧ ∀ z, E z y ↔ E z x ∧ R z

inductive Fm : ℕ → Type where
  | eq {n} (i k : Fin n) : Fm n
  | mem {n} (i k : Fin n) : Fm n
  | graph {n} (i k : Fin n) : Fm n
  | neg {n} (φ : Fm n) : Fm n
  | both {n} (φ ψ : Fm n) : Fm n
  | ex {n} (φ : Fm (n+1)) : Fm n
  deriving Countable

abbrev Sent := Fm 0

variable {U : Type*}

def ev (E : U → U → Prop) (j : U → U) : {k : ℕ} → Fm k → (Fin k → U) → Prop
  | _, .eq i k, v => v i = v k
  | _, .mem i k, v => E (v i) (v k)
  | _, .graph i k, v => j (v i) = v k
  | _, .neg φ, v => ¬ev E j φ v
  | _, .both φ ψ, v => ev E j φ v ∧ ev E j ψ v
  | _, .ex φ, v => ∃ x, ev E j φ (Fin.cons x v)

def TrueAt (E : U → U → Prop) (σ : Sent) := ev E id σ Fin.elim0

def Auto (E : U → U → Prop) (j : U → U) :=
  Function.Bijective j ∧ (∃ x, j x ≠ x) ∧ ∀ x y, E (j x) (j y) ↔ E x y

def Named (E : U → U → Prop) (j : U → U) (s : U) :=
  ∃ φ : Fm 1, ∀ x, ev E j φ (fun _ => x) ↔ x = s

def FullOnNamed (E : U → U → Prop) (j : U → U) :=
  ∀ s, Named E j s → ∀ R : U → Prop, ∃ y, ∀ z, E z y ↔ E z s ∧ R z

def Scheme (E : U → U → Prop) (j : U → U) :=
  ∀ s, Named E j s → ∀ (n : ℕ) (φ : Fm (n+1)) (v : Fin n → U),
    ∃ y, ∀ z, E z y ↔ E z s ∧ ev E j φ (Fin.cons z v)

def Transfer (R : U → U → Prop) :=
  (∀ F : Finset Sent, ∃ (B : Type) (E : B → B → Prop) (j : B → B),
    Auto E j ∧ FullOnNamed E j ∧ ∀ σ ∈ F, TrueAt E σ ↔ TrueAt R σ) ∧
  ∃ (B : Type) (E : B → B → Prop) (j : B → B),
    Auto E j ∧ Scheme E j ∧ ∀ σ, TrueAt E σ ↔ TrueAt R σ

def Elementary (E : U → U → Prop) (j : U → U) :=
  ∀ (n : ℕ) (φ : Fm n) (v : Fin n → U),
    ev E id φ (fun i => j (v i)) ↔ ev E id φ v

-- When viewing an internal set model from outside, only the
-- first-order scheme, with all parameters, is required.
def FiniteExpansion (R : U → U → Prop) :=
  ∀ F : Finset Sent, ∃ (B : Type) (E : B → B → Prop) (j : B → B),
    Auto E j ∧ Scheme E j ∧ ∀ σ ∈ F, TrueAt E σ ↔ TrueAt R σ

def Consequence (T : Set Sent) (σ : Sent) :=
  ∀ (B : Type) (E : B → B → Prop) (j : B → B),
    (∀ ψ ∈ T, TrueAt E ψ) → Elementary E j → (∃ x, j x ≠ x) → Scheme E j → TrueAt E σ

def ConservativeAt (R : U → U → Prop) :=
  ∀ (T : Set Sent) (σ : Sent), (∀ ψ ∈ T, TrueAt R ψ) → Consequence T σ → TrueAt R σ

theorem main :
    (∀ (A : Type 1) (W : Ground A), Transfer W.E ∧ ConservativeAt W.E) ∧
    Transfer (fun x y : ZFSet.{0} => x ∈ y) ∧
    (∀ (X : Type) (R : X → X → Prop), FiniteExpansion R → ConservativeAt R) := by
  sorry

end OMA.S_mo_350746
