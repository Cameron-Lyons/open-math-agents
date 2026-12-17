import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# A non-acceptable numbering for a one-pass diagonal construction

Source: https://mathoverflow.net/questions/264131 (Noah Schweber)
Credit: @Cameron-Lyons

An example for the question about simplifying priority arguments.
We get a uniformly c.e. sequence of pairwise disjoint sets such that
no member is bounded truth-table reducible to the union of all the
others. The numbering handles the allocation of witnesses. With
any numbering of this form the construction of the sets just writes
a missing word at each active index, once, with no cancellations,
restraints, or revisits.

Group g codes a column, a program and a bound k on the number of
queries. It owns a band of slots of width one more than the number
of coordinates in all previous bands. An index s for a main row
gives its group, slot and simulation budget. At most one slot in
a group is activated. Activation guarantees that all the program's
answers on that slot are available, and that no later activation
in a higher band can touch the queries in those answers. This
property concerns just finite lists read off program values and
does not refer to the c.e. sets.

Inactive main rows are empty. Other rows omit a specified input
and cover all nontotal programs. A translator would computably
separate total programs from the everywhere undefined ones.

A truth-table description gives a finite query list truncated at k,
and a Boolean table indexed by the code for the list of replies.
Any usual k-query truth table has such a code. Values at malformed
codes are made total by defaults. The set family is uniformly c.e.
via a primitive recursive enumeration with one stage variable.
-/

namespace OMA.S_mo_264131

open Nat.Partrec (Code)
open Encodable (encode decode)

abbrev Word := List Bool

def queries (k y : ℕ) :=
  ((decode y.unpair.1 : Option (List ℕ)).getD []).take k

def answer (k y : ℕ) (B : ℕ → Bool) :=
  ((decode y.unpair.2 : Option Word).getD []).getD (encode ((queries k y).map B)) false

def BTT (A B : Set ℕ) :=
  ∃ (k : ℕ) (c : Code) (b : ℕ → Bool), (∀ x, b x = true ↔ x ∈ B) ∧
    ∀ x, ∃ y ∈ c.eval x, (x ∈ A ↔ answer k y b = true)

def column (g : ℕ) := g.unpair.1
def prog (g : ℕ) := Code.ofNatCode g.unpair.2.unpair.1
def bound (g : ℕ) := g.unpair.2.unpair.2

def base : ℕ → ℕ
  | 0 => 0
  | g+1 => base g + (g * ((base g + 1) * g) + 1) * (base g + 1)

def width (g : ℕ) := base g + 1
def slots (g : ℕ) := g * (width g * g) + 1
def group (s : ℕ) := s.unpair.1
def slot (s : ℕ) := s.unpair.2.unpair.1
def pos (s j : ℕ) := base (group s) + slot s * width (group s) + j
def cells (s : ℕ) := (List.range (width (group s))).map (pos s)

def run (s x : ℕ) := Code.evaln s (prog (group s)) x
def output (s x : ℕ) := (run s x).getD 0
def asks (s : ℕ) :=
  (cells s).flatMap fun x => queries (bound (group s)) (output s x)

def Good (live : ℕ → Bool) :=
  Primrec live ∧
  (∀ s, live s = true → slot s < slots (group s) ∧
    ∀ x ∈ cells s, (run s x).isSome = true) ∧
  (∀ s t, live s = true → live t = true → group s = group t → s = t) ∧
  (∀ s t, s < t → live s = true → live t = true → group s < group t →
    ∀ x ∈ cells t, x ∉ asks s) ∧
  (∀ g, (∀ x, ∃ y, y ∈ (prog g).eval x) → ∃ s, live s = true ∧ group s = g)

def IndependentFamily (live : ℕ → Bool) :=
  ∃ (F : ℕ → Set ℕ) (showAt : (ℕ × ℕ × ℕ) → Bool), Primrec showAt ∧
    (∀ i x, x ∈ F i ↔ ∃ s, showAt (i,x,s) = true) ∧
    (∀ i x s, showAt (i,x,s) = true → live s = true ∧ i = column (group s) ∧ x ∈ cells s) ∧
    (∀ i j x, x ∈ F i → x ∈ F j → i = j) ∧
    ∀ i, ¬ BTT (F i) {x | ∃ j, j ≠ i ∧ x ∈ F j}

def numbering (live : ℕ → Bool) (i x : ℕ) : Part ℕ :=
  if i.unpair.1 = 0 then
    if live i.unpair.2 then (prog (group i.unpair.2)).eval x else Part.none
  else if i.unpair.1 = x+1 then Part.none else (Code.ofNatCode i.unpair.2).eval x

def Nonacceptable (f : ℕ → ℕ →. ℕ) :=
  Partrec₂ f ∧ (∀ c : Code, ∃ i, f i = c.eval) ∧
  ¬ ∃ tr : Code → ℕ, Computable tr ∧ ∀ c, f (tr c) = c.eval

theorem main :
    (∃ live, Good live) ∧
    ∀ live, Good live → Nonacceptable (numbering live) ∧ IndependentFamily live := by
  sorry

end OMA.S_mo_264131
