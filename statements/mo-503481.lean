import Mathlib.Data.Set.Basic
import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.DeriveCountable

/-!
# A quantifier requiring exactly three steps over quantifier-free logic

Source: https://mathoverflow.net/questions/503481 (Noah Schweber)
Credit: @Cameron-Lyons

Quantifiers act on all nonempty small domains, one relation at a time,
with permutation invariance on each domain. We give them a fixed false
value on empty domains so that equality tests exactly the required data.

As in the examples defining the hierarchy, a formula may use Boolean
operations and nested quantifier applications. A set of laws is arbitrary.
Each law is tested separately for validity on all structures, so one
may rename its finitely many ordinary symbols within each arity.
An environment for free variables is equivalent to extra constants.
A previous quantifier symbol is interpreted by the specified quantifier,
the new one by the candidate of the prescribed arity.

Step A q expresses existence of a theory having q as its unique such
interpretation. The three stages retain all earlier quantifier symbols.
The claim is existence at step three with neither earlier stage sufficient.
-/

namespace OMA.S_mo_503481

structure Quant where
  arity : ℕ
  run : (X : Type) → ((Fin arity → X) → Prop) → Prop
  empty : ∀ (X : Type), IsEmpty X → ∀ R, ¬run X R
  perm : ∀ (X : Type) (e : X ≃ X) (R : (Fin arity → X) → Prop),
    run X (fun a => R (e ∘ a)) ↔ run X R

/-- Bound variables occupy the initial segment of the environment.
The letFun constructor evaluates a function symbol on a list of variables
and places its value in a fresh first position. Iterating this handles
arbitrary terms, including constants, without adding a quantifier. -/
inductive Expr where
  | eq (i j : ℕ)
  | rel (k id : ℕ) (v : Fin k → ℕ)
  | letFun (k id : ℕ) (v : Fin k → ℕ) (p : Expr)
  | neg (p : Expr)
  | conj (p q : Expr)
  | new (p : Expr)
  | old (id : ℕ) (p : Expr)
  deriving Countable

structure Val (X : Type) where
  rel : (k id : ℕ) → (Fin k → X) → Prop
  fn : (k id : ℕ) → (Fin k → X) → X

def bindEnv {X : Type} {k : ℕ} (v : Fin k → X) (σ : ℕ → X) (n : ℕ) : X :=
  if h : n < k then v ⟨n,h⟩ else σ (n-k)

/-- A sentence uses finitely many ordinary symbols and finitely many
previous quantifiers, named by natural numbers. Unassigned previous
symbols denote false. Free variables serve as arbitrary constants. -/
def Law (A : Quant → Prop) := Expr × (ℕ → Option {q // A q})

def denote {A : Quant → Prop} {X : Type} (M : Val X) (Q : Quant)
    (old : ℕ → Option {q // A q}) : Expr → (ℕ → X) → Prop
  | .eq i j, σ => σ i = σ j
  | .rel k id v, σ => M.rel k id (σ ∘ v)
  | .letFun k id v p, σ =>
    denote M Q old p (bindEnv (k := 1) (fun _ => M.fn k id (σ ∘ v)) σ)
  | .neg p, σ => ¬denote M Q old p σ
  | .conj p q, σ => denote M Q old p σ ∧ denote M Q old q σ
  | .new p, σ => Q.run X (fun v => denote M Q old p (bindEnv v σ))
  | .old id p, σ => match old id with
    | none => False
    | some q => q.val.run X (fun v => denote M Q old p (bindEnv v σ))

def taut {A : Quant → Prop} (p : Law A) (Q : Quant) : Prop :=
  ∀ X : Type, Nonempty X → ∀ (M : Val X) σ, denote M Q p.2 p.1 σ

def Step (A : Quant → Prop) (q : Quant) : Prop :=
  ∃ Φ : Set (Law A), ∀ q' : Quant, q'.arity = q.arity →
    ((∀ p ∈ Φ, taut p q') ↔ q' = q)

def One := Step (fun _ => False)
def Two := Step One
def Three := Step (fun q => One q ∨ Two q)

theorem main : ∃ q : Quant, Three q ∧ ¬ (One q ∨ Two q) := by
  sorry

end OMA.S_mo_503481
