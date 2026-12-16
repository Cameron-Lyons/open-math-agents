import Mathlib.Computability.PartrecCode
import Mathlib.Order.Ideal
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Choose

/-!
# A hard omega-model separation with no Turing bound

Source: https://mathoverflow.net/questions/154570 (Noah Schweber)
Credit: @Cameron-Lyons

Answer to Q3 (and the omega-model obstruction of Q2.2).
Take A to be arithmetical comprehension and take B to require
an arithmetically Cohen generic real relative to each real.
Take T = A + B over RCA₀. Equivalently use A and A+B for the
two systems. The arithmetic sets separate them. There is a
countable omega-model M of T in which no real even bounds all
the members of ANY omega-model of A. We also exclude a code
in M listing the members. One can take X empty in Q3.

We use sets of naturals for reals. Terms are for routing one
numeric input and its components. Arbitrary finite environments
are coded by iterated pairing. In addition to the graphs of
addition and multiplication, the primitive arithmetic tests
include finite strings, extension between finite grids of
strings, and bounded program evaluation. These are recursive
definitional abbreviations. The number quantifier some appends
one more numeric variable by pairing. Expressions have finitely
many oracle letters, and no set quantification. Thus ACA says
exactly that the second-order part is nonempty and closed under
ordinary arithmetical definitions with parameters.

Relative arithmetic definability in an omega-model of ACA is
absolute. Equivalently use the existence of finitely many sets
evaluating a formula, one set of satisfying assignments per
subformula. Finite lists of these are themselves in the model.
Genericity tests dense sets of finite strings, with no demand
that the dense sets be upward closed.

A reduction enumerates reports of either bit using a finite
segment of its oracle. Every query must get exactly the right
report. This is standard Turing reducibility by finite use in
one direction and dovetailing in the other.
-/

namespace OMA.S_mo_154570

open Encodable (encode decode)
open Nat.Partrec (Code)

abbrev Tape := Set ℕ
abbrev Word := List Bool
abbrev Family := ℕ → Tape

def word (w : ℕ) : Word := (decode w : Option Word).getD []

def row (p j : ℕ) : Word := ((decode p : Option (List Word)).getD [])[j]?.getD []

def Ext (p q : ℕ) := ∀ j, row p j <+: row q j

def bit (n i : ℕ) (b : Bool) := (word n)[i]? = some b

def agreed (Y : Tape) (s : Word) :=
  ∀ i b, s[i]? = some b → (i ∈ Y ↔ b = true)

def trial (e i w t : ℕ) (b : Bool) :=
  Code.evaln t (Code.ofNatCode e) (encode (i,b,word w)) = some 0

inductive Term where
  | id
  | const (i : ℕ)
  | pair (s t : Term)
  | left (s : Term)
  | right (s : Term)
  deriving Countable

def Term.get (n : ℕ) : Term → ℕ
  | .id => n
  | .const i => i
  | .pair s t => Nat.pair (s.get n) (t.get n)
  | .left s => (s.get n).unpair.1
  | .right s => (s.get n).unpair.2

inductive Basic where
  | eq
  | add
  | mul
  | letter (b : Bool)
  | extend
  | setbit
  | run (b : Bool)
  deriving Countable

def Basic.holds (n : ℕ) : Basic → Prop
  | .eq => n.unpair.1 = n.unpair.2
  | .add => n.unpair.1 + n.unpair.2.unpair.1 = n.unpair.2.unpair.2
  | .mul => n.unpair.1 * n.unpair.2.unpair.1 = n.unpair.2.unpair.2
  | .letter b => bit n.unpair.1 n.unpair.2 b
  | .extend => Ext n.unpair.1 n.unpair.2
  | .setbit => (row n.unpair.1 n.unpair.2.unpair.1)[n.unpair.2.unpair.2]? = some true
  | .run b => trial n.unpair.1 n.unpair.2.unpair.1
      n.unpair.2.unpair.2.unpair.1 n.unpair.2.unpair.2.unpair.2 b

inductive Expr where
  | atom (a : Basic)
  | input (j : ℕ)
  | sub (f : Term) (e : Expr)
  | neg (e : Expr)
  | both (e d : Expr)
  | some (e : Expr)
  deriving Countable

def ev (g : Family) : Expr → ℕ → Prop
  | .atom a, n => a.holds n
  | .input j, n => n ∈ g j
  | .sub f e, n => ev g e (f.get n)
  | .neg e, n => ¬ev g e n
  | .both e d, n => ev g e n ∧ ev g d n
  | .some e, n => ∃ i, ev g e (Nat.pair n i)

def sectionSet (g : Family) (e : Expr) : Tape := {n | ev g e n}

def ACA (M : Set Tape) := ∅ ∈ M ∧
  ∀ g : Family, (∀ j, g j ∈ M) → ∀ e, sectionSet g e ∈ M

def Arithmetic (X : Tape) : Set Tape := Set.range (sectionSet (fun _ => X))

def Generic (Y X : Tape) :=
  ∀ D ∈ Arithmetic X, (∀ s : Word, ∃ t, s <+: t ∧ encode t ∈ D) →
    ∃ t : Word, agreed Y t ∧ encode t ∈ D

def Principle (M : Set Tape) := ∀ X ∈ M, ∃ Y ∈ M, Generic Y X

def Report (Y : Tape) (e i : ℕ) (b : Bool) :=
  ∃ w t, agreed Y (word w) ∧ trial e i w t b

def Reduces (X Y : Tape) := ∃ e, ∀ i b, Report Y e i b ↔ (i ∈ X ↔ b = true)

def Column (Z : Tape) (a : ℕ) : Tape := {n | Nat.pair a n ∈ Z}

theorem main :
    (Arithmetic ∅).Countable ∧ ACA (Arithmetic ∅) ∧ ¬Principle (Arithmetic ∅) ∧
    ∃ M : Set Tape, M.Countable ∧ ACA M ∧ Principle M ∧
      ∀ N : Set Tape, ACA N →
        (∀ Z ∈ M, ∃ X ∈ N, ∀ a, Column Z a ≠ X) ∧
        ∀ Y ∈ M, ∃ X ∈ N, ¬Reduces X Y := by
  sorry

end OMA.S_mo_154570
