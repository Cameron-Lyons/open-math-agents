import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Basic

/-!
# Completeness of Lp in the absence of countable choice
MathOverflow 415335, Ivan Feshchenko.
-/

namespace OMA.S_mo_415335

abbrev Omega (I : Type) := ℕ × (I → Prop)
abbrev Ev (I : Type) := Omega I → Prop
abbrev Trace (K : Type) := ℕ → Bool → K

def point {I : Type} (n : ℕ) (b : Bool) : Omega I := (n, fun _ => b = true)

def pref {K : Type} [Zero K] [Add K] (f : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => pref f n + f n

def val {K : Type} [Zero K] [One K] (d : ∀ p : Prop, Decidable p) (p : Prop) : K :=
  @ite K p (d p) 1 0

def mass {I K : Type} [Field K] (d : ∀ p : Prop, Decidable p) (w : ℕ → K)
    (E : Ev I) (n : ℕ) : K :=
  pref (fun i => w i * (val d (E (point i false)) + val d (E (point i true)))) n

def SigmaMass (I K : Type) [Field K] [LinearOrder K]
    (d : ∀ p : Prop, Decidable p) (w : ℕ → K) : Prop :=
  ∀ (E : ℕ → Ev I), (∀ j k x, E j x → E k x → j = k) → ∀ c : K,
    (∀ n, mass d w (fun x => ∃ j, E j x) n ≤ c) ↔
      ∀ m n, pref (fun j => mass d w (E j) n) m ≤ c

def Small {I : Type} (S : I → Prop) : Prop := ∃ l : List I, ∀ i, S i → i ∈ l

/-- In ZF take I to be the finite subsets of an amorphous set, with level
given by cardinality. Countable unions of finite subsets of I are finite. -/
def Thin (I : Type) : Prop :=
  ∀ S : ℕ → I → Prop, (∀ n, Small (S n)) → Small (fun i => ∃ n, S n i)

def Supports {I : Type} (level : I → ℕ) (S : I → Prop) (E : Ev I) : Prop :=
  ∀ (n : ℕ) (y z : I → Prop),
    (∀ i, level i = n → S i → (y i ↔ z i)) → (E (n,y) ↔ E (n,z))

def Cyl {I : Type} (level : I → ℕ) (E : Ev I) : Prop :=
  ∃ S, Small S ∧ Supports level S E

def Sigma {I : Type} (A : Ev I → Prop) : Prop :=
  A (fun _ => False) ∧ (∀ E, A E → A (fun x => ¬ E x)) ∧
    ∀ E : ℕ → Ev I, (∀ j, A (E j)) → A (fun x => ∃ j, E j x)

/-- Every endpoint has positive weight and the total mass is one.
Nonnegative sums are specified by their finite prefix bounds. -/
def Probability {K : Type} [Field K] [LinearOrder K] (w : ℕ → K) : Prop :=
  (∀ i, 0 < w i) ∧ (∀ n, pref (fun i => w i + w i) n ≤ 1) ∧
  ∀ ε : K, 0 < ε → ∃ n, 1 - ε < pref (fun i => w i + w i) n

/-- Use P(t) = |t|^p for any real 1 ≤ p < ∞. -/
def Power {K : Type} [Field K] [LinearOrder K] (P : K → K) : Prop :=
  P 0 = 0 ∧ P 1 = 1 ∧ P (-1) = 1 ∧ ∀ a, a ≠ 0 → 0 < P a

/-- Traces at the points of positive weight identify a.e. classes. -/
def Rep {I K : Type} [LinearOrder K] (A : Ev I → Prop)
    (u : Trace K) (g : Omega I → K) : Prop :=
  (∀ c, A (fun x => c < g x)) ∧ ∀ i b, g (point i b) = u i b

def integral {K : Type} [Field K] (w : ℕ → K) (P : K → K) (u : Trace K) (n : ℕ) : K :=
  pref (fun i => w i * (P (u i false) + P (u i true))) n

def InLp {I K : Type} [Field K] [LinearOrder K] (A : Ev I → Prop)
    (w : ℕ → K) (P : K → K) (u : Trace K) : Prop :=
  (∃ g, Rep A u g) ∧ ∃ c, ∀ n, integral w P u n ≤ c

/-- Test every finite prefix against ε. Quantifying over all positive ε
gives the usual Cauchy and convergence conditions for p-th powers of distances. -/
def CloseLp {K : Type} [Field K] [LinearOrder K] (w : ℕ → K) (P : K → K)
    (u v : Trace K) (ε : K) : Prop :=
  ∀ n, integral w P (fun i b => u i b - v i b) n < ε

def IsCauchyLp {K : Type} [Field K] [LinearOrder K] (w : ℕ → K) (P : K → K)
    (F : ℕ → Trace K) : Prop :=
  ∀ ε, 0 < ε → ∃ N, ∀ j k, N ≤ j → N ≤ k → CloseLp w P (F j) (F k) ε

def TendsLp {K : Type} [Field K] [LinearOrder K] (w : ℕ → K) (P : K → K)
    (F : ℕ → Trace K) (u : Trace K) : Prop :=
  ∀ ε, 0 < ε → ∃ N, ∀ j, N ≤ j → CloseLp w P (F j) u ε

theorem main :
    ∀ (d : ∀ q : Prop, Decidable q) (I : Type) (level : I → ℕ), Thin I →
    (∀ n, ∃ i, level i = n) →
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (w : ℕ → K), Probability w →
      Sigma (Cyl level) ∧ SigmaMass I K d w ∧
      ∃ F : ℕ → Trace K,
        (¬ ∃ g : ℕ → Omega I → K, ∀ j, Rep (Cyl level) (F j) (g j)) ∧
        ∀ P : K → K, Power P →
          (∀ j, InLp (Cyl level) w P (F j)) ∧ IsCauchyLp w P F ∧
          ¬ ∃ u, InLp (Cyl level) w P u ∧ TendsLp w P F u := by
  sorry

end OMA.S_mo_415335
