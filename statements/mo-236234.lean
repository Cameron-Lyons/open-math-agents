import Mathlib.Order.Ideal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Countable.Basic

/-!
# The finite-fragment issue for forcing in GBC

Source: https://mathoverflow.net/questions/236234
See Reitz, The Ground Axiom, Appendix A.8, pp. 114-115
https://arxiv.org/abs/math/0609064
Credit: @Cameron-Lyons

Take T to be the conjunction of a finite basis for one-sorted GBC.
Variables denote classes. Sets are objects belonging to some object.
A transitive set of classes using actual membership is the one-sorted
coding of a transitive model. Every member of its domain is externally
a set of the ambient model, even an object playing a proper class role.

The obstruction holds for any finite membership theory. From a model
with the indicated bounded Separation and Foundation consequence we
obtain one with no internal transitive set model of T. No assumption
of external well-foundedness is made. The second part gives the
incompleteness obstruction even to proving arbitrary model existence.
It uses the usual derivability conditions and diagonal sentence.

The constructive alternative starts with a forcing interpretation on
countably many names, as obtained over an arbitrary countable model.
The actual atomic relations must be supplied and the target forced.
Forcing for compound formulas is defined here. Larger conditions are
stronger. One obtains a generic quotient satisfying the target and
can simultaneously meet any further countable list of dense classes.
-/

namespace OMA.S_mo_236234

inductive Fm : ℕ → Type where
  | eq {n} (i j : Fin n) : Fm n
  | mem {n} (i j : Fin n) : Fm n
  | neg {n} (φ : Fm n) : Fm n
  | both {n} (φ ψ : Fm n) : Fm n
  | ex {n} (φ : Fm (n+1)) : Fm n
  deriving Countable

abbrev Sent := Fm 0

variable {M : Type} {n : ℕ}

def ev (E : M → M → Prop) (D : Set M) : {k : ℕ} → Fm k → (Fin k → M) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => E (v i) (v j)
  | _, .neg φ, v => ¬ev E D φ v
  | _, .both φ ψ, v => ev E D φ v ∧ ev E D ψ v
  | _, .ex φ, v => ∃ x ∈ D, ev E D φ (Fin.cons x v)

def Holds (E : M → M → Prop) (D : Set M) (φ : Sent) := ev E D φ Fin.elim0

def Models (E : M → M → Prop) (D : Set M) (T : Sent) := D.Nonempty ∧ Holds E D T

def elt (E : M → M → Prop) (D : Set M) (a : M) := {x ∈ D | E x a}

def SetIn (E : M → M → Prop) (D : Set M) (a : M) := ∃ b ∈ D, E a b

def Good (E : M → M → Prop) (D : Set M) (T : Sent) (a : M) :=
  (∀ x ∈ elt E D a, elt E D x ⊆ elt E D a) ∧ Models E (elt E D a) T

def Inside (E : M → M → Prop) (D : Set M) (T : Sent) :=
  ∃ a ∈ D, SetIn E D a ∧ Good E D T a

def within (i : Fin n) (φ : Fm (n+1)) : Fm n := .ex (.both (.mem 0 i.succ) φ)

inductive Bounded : {k : ℕ} → Fm k → Prop where
  | eq {k} (i j : Fin k) : Bounded (Fm.eq i j)
  | mem {k} (i j : Fin k) : Bounded (Fm.mem i j)
  | neg {k} {φ : Fm k} : Bounded φ → Bounded φ.neg
  | both {k} {φ ψ : Fm k} : Bounded φ → Bounded ψ → Bounded (φ.both ψ)
  | quant {k} (i : Fin k) {φ : Fm (k+1)} : Bounded φ → Bounded (within i φ)

def Regular (E : M → M → Prop) (D : Set M) :=
  ∀ a ∈ D, SetIn E D a → ∀ φ : Fm 1, Bounded φ →
  let X := {x ∈ elt E D a | ev E D φ (fun _ => x)}
  X.Nonempty → ∃ x ∈ X, ∀ y ∈ X, ¬E y x

def Consequence (T φ : Sent) :=
  ∀ (U : Type) (E : U → U → Prop) (D : Set U), Models E D T → Holds E D φ

def imp (φ ψ : Sent) : Sent := .neg (.both φ (.neg ψ))

def falsity : Sent := .neg (.ex (.eq 0 0))

def Derivability (T : Sent) (box : Sent → Sent) (g : Sent) :=
  (∀ φ, Consequence T φ → Consequence T (box φ)) ∧
  (∀ φ ψ, Consequence T (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))) ∧
  (∀ φ, Consequence T (imp (box φ) (box (box φ)))) ∧
  Consequence T (imp g (box g).neg) ∧ Consequence T (imp (box g).neg g)

variable {P N : Type} [Preorder P]

structure Atomic (P N : Type) [Preorder P] where
  eqAt : P → N → N → Prop
  memAt : P → N → N → Prop
  monoEq : ∀ {p q x y}, p ≤ q → eqAt p x y → eqAt q x y
  monoMem : ∀ {p q x y}, p ≤ q → memAt p x y → memAt q x y
  equiv : ∀ p, Equivalence (eqAt p)
  congr : ∀ {p x x' y y'}, eqAt p x x' → eqAt p y y' → memAt p x y → memAt p x' y'

def Forces (a : Atomic P N) : {k : ℕ} → Fm k → (Fin k → N) → P → Prop
  | _, .eq i j, v, p => a.eqAt p (v i) (v j)
  | _, .mem i j, v, p => a.memAt p (v i) (v j)
  | _, .neg φ, v, p => ∀ q ≥ p, ¬Forces a φ v q
  | _, .both φ ψ, v, p => Forces a φ v p ∧ Forces a ψ v p
  | _, .ex φ, v, p => ∀ q ≥ p, ∃ r ≥ q, ∃ x, Forces a φ (Fin.cons x v) r

def Result (a : Atomic P N) (G : Order.Ideal P) (T : Sent) :=
  ∃ (U : Type) (E : U → U → Prop) (f : N → U), Function.Surjective f ∧
    (∀ x y, f x = f y ↔ ∃ p ∈ G, a.eqAt p x y) ∧
    (∀ x y, E (f x) (f y) ↔ ∃ p ∈ G, a.memAt p x y) ∧
    Models E Set.univ T

theorem main :
    (∀ (T : Sent) (M : Type) (E : M → M → Prop) (D : Set M),
      Models E D T → Regular E D → ∃ B ⊆ D, Models E B T ∧ ¬Inside E B T) ∧
    (∀ (T : Sent) (M : Type) (E : M → M → Prop) (D : Set M), Models E D T →
      ∀ (box : Sent → Sent) (g : Sent), Derivability T box g →
        ¬Consequence T (box falsity).neg) ∧
    ∀ (P N : Type) [Preorder P] [Nonempty N] [Countable N] (a : Atomic P N)
      (p : P) (T : Sent), Forces a T Fin.elim0 p → ∀ d : ℕ → Order.Cofinal P,
      ∃ G : Order.Ideal P, p ∈ G ∧ (∀ i, ∃ q ∈ G, q ∈ d i) ∧ Result a G T := by
  sorry

end OMA.S_mo_236234
