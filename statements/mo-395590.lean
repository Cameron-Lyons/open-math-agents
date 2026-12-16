import Mathlib.Computability.PartrecCode
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Computable saturation of Skolem hulls of Morley sequences in PA

Source: https://mathoverflow.net/questions/395590 (James E. Hanson)
Credit: @Cameron-Lyons

The answers are no for definable types and yes for ultrafilters on
the prime model. We use genuine first-order formulas in a definitional
expansion of arithmetic by numerals, pairing and a primitive recursive
finite table lookup. Free positions outside an environment denote zero.
The two formula substitutions one and take abbreviate evaluation at
one numeral and truncation of an environment.

A scheme is a computable list of formulas indexed by all formulas.
The syntax has explicit natural number codes. Every computable sequence
can be used in this indexing (for example the first argument of an
equality may be any numeral). Computable enumerations and computable
partial types have the same realization criterion by finite conjunction
and tagging. Finite satisfiability is tested up to each code bound.

In PA the Skolem hull is the definable closure, and an elementary
submodel. Hull uses unique definition over a tuple of generators.
Saturation tests parameters and witnesses from the hull and evaluates
in the ambient model. The finite tests may use ambient witnesses by
elementarity. It suffices to use any cofinal family of finite tuples,
in the sense that they contain every finite subset of the generators.

For the negative result take V to be the reversed increasing tuples.
DefSteps records the definability rule for the newest point over the
older points and standard numerals. This necessary condition for a
Morley sequence in a parameter-free definable type already suffices
for the obstruction. We need only standard table computations in PA.

For the positive result the completion is true arithmetic, whose prime
model is the standard naturals. The witnesses include an actual model
and the sequence in it. Its index order is omega-star plus omega. Each
step adds a point at each end. Pattern specifies the full joint type
of every central interval, including the empty one. In a coheir
sequence the latest point is quantified by the OUTERMOST ultrafilter
and the earliest by the innermost. Every increasing finite tuple is a
subtuple of one of these intervals. Dummy variables in a product of
ultrafilters may be dropped.
-/

namespace OMA.S_mo_395590

open Filter
open Nat.Partrec (Code)

def table (a j : ℕ) : ℕ :=
  ((Encodable.decode (α := List ℕ) a.unpair.2).getD [])[j]?.getD 0

structure Arithmetic (A : Type) where
  num : ℕ → A
  plus : A → A → A
  times : A → A → A
  pair : A → A → A
  read : A → A → A

def std : Arithmetic ℕ := ⟨id,Nat.add,Nat.mul,Nat.pair,table⟩

variable {A : Type}

def StandardTables (M : Arithmetic A) : Prop :=
  Function.Injective M.num ∧ ∀ a j, M.read (M.num a) (M.num j) = M.num (table a j)

inductive Tm where
  | var (i : ℕ)
  | lit (n : ℕ)
  | add (s t : Tm)
  | mul (s t : Tm)
  | pair (s t : Tm)
  | read (s t : Tm)

def Tm.code : Tm → ℕ
  | .var i => Nat.pair 0 i
  | .lit n => Nat.pair 1 n
  | .add s t => Nat.pair 2 (Nat.pair s.code t.code)
  | .mul s t => Nat.pair 3 (Nat.pair s.code t.code)
  | .pair s t => Nat.pair 4 (Nat.pair s.code t.code)
  | .read s t => Nat.pair 5 (Nat.pair s.code t.code)

def Tm.val (M : Arithmetic A) (v : List A) : Tm → A
  | .var i => v[i]?.getD (M.num 0)
  | .lit n => M.num n
  | .add s t => M.plus (val M v s) (val M v t)
  | .mul s t => M.times (val M v s) (val M v t)
  | .pair s t => M.pair (val M v s) (val M v t)
  | .read s t => M.read (val M v s) (val M v t)

inductive Fm where
  | eq (s t : Tm)
  | neg (p : Fm)
  | conj (p q : Fm)
  | ex (p : Fm)
  | one (n : ℕ) (p : Fm)
  | take (k : ℕ) (p : Fm)

def Fm.code : Fm → ℕ
  | .eq s t => Nat.pair 0 (Nat.pair s.code t.code)
  | .neg p => Nat.pair 1 p.code
  | .conj p q => Nat.pair 2 (Nat.pair p.code q.code)
  | .ex p => Nat.pair 3 p.code
  | .one n p => Nat.pair 4 (Nat.pair n p.code)
  | .take k p => Nat.pair 5 (Nat.pair k p.code)

def holds (M : Arithmetic A) : Fm → List A → Prop
  | .eq s t, v => s.val M v = t.val M v
  | .neg p, v => ¬ holds M p v
  | .conj p q, v => holds M p v ∧ holds M q v
  | .ex p, v => ∃ x, holds M p (x :: v)
  | .one n p, _ => holds M p [M.num n]
  | .take k p, v => holds M p (v.take k)

def Effective (F : Fm → Fm) : Prop :=
  ∃ c : Code, ∀ p, (F p).code ∈ c.eval p.code

def Hull (M : Arithmetic A) (V : Set (List A)) : Set A :=
  {y | ∃ v ∈ V, ∃ p : Fm, ∀ x, holds M p (x :: v) ↔ x = y}

def Saturated (M : Arithmetic A) (V : Set (List A)) : Prop :=
  ∀ F : Fm → Fm, Effective F → ∀ a : List A, (∀ x ∈ a, x ∈ Hull M V) →
    (∀ k : ℕ, ∃ y, ∀ p : Fm, p.code < k → holds M (F p) (y :: a)) →
      ∃ y ∈ Hull M V, ∀ p, holds M (F p) (y :: a)

def DefSteps (M : Arithmetic A) (V : Set (List A)) : Prop :=
  (∀ x v, x :: v ∈ V → v ∈ V) ∧
    ∀ p, ∃ q, ∀ x v, x :: v ∈ V → ∀ a : List ℕ,
      holds M p (x :: (v ++ a.map M.num)) ↔ holds M q (v ++ a.map M.num)

def window (a : ℕ → A × A) : ℕ → List A
  | 0 => []
  | n+1 => (a n).1 :: (window a n ++ [(a n).2])

def product (U : Ultrafilter ℕ) : ℕ → (List ℕ → Prop) → Prop
  | 0, P => P []
  | n+1, P => ∀ᶠ c in U, product U n (fun v => ∀ᶠ b in U, P (b :: (v ++ [c])))

def Pattern (U : Ultrafilter ℕ) (M : Arithmetic A) (a : ℕ → A × A) : Prop :=
  ∀ n p, holds M p (window a n) ↔ product U n (holds std p)

theorem main : (∀ (A : Type) (M : Arithmetic A) (V : Set (List A)),
      StandardTables M → DefSteps M V → ¬ Saturated M V) ∧
    ∃ U : Ultrafilter ℕ, U.toFilter ≤ atTop ∧
      ∃ (A : Type) (M : Arithmetic A) (a : ℕ → A × A),
        StandardTables M ∧ Pattern U M a ∧ Saturated M (Set.range (window a)) := by
  sorry

end OMA.S_mo_395590
