import Mathlib.Order.Basic

/-!
# Can Set Theory be turned into Infinite Arithmetic?

Source: https://mathoverflow.net/questions/456029 (Zuhair Al-Johar)
Credit: @Cameron-Lyons

All three proposed elimination questions have a common obstruction.
Even before adding membership or either valuation, the retained
ordinal-sort requirements have no model. Thus there is no nonvacuous
definition of the requested kind. In a purely derivability-based
reading any proposed definition would work by explosion.

This is a first-order obstruction, including for nonstandard models.
Zero names the least element. Successor names the least strictly
greater element, which exists by Successor Cardinals and the
least-element scheme. Lim and StrictBound are exactly the two limit
conventions from the question. In particular the recursion at pairs
of limits is used only when the first argument is at least the second.

We isolate just the needed instances of the well-foundedness scheme.
Expr and Test generate terms with parameters and Boolean combinations
of comparisons and the definable limit predicate. No external
well-foundedness, associativity or distributivity is assumed.
-/

namespace OMA.S_mo_456029

variable {X : Type*} [LinearOrder X]

def Lim (b : X) :=
  (∃ a, a < b) ∧ ∀ r < b, ∃ t, r < t ∧ t < b

def StrictBound (f : X → X) (b v : X) :=
  (∀ t < b, f t < v) ∧ ∀ u, (∀ t < b, f t < u) → v ≤ u

inductive Expr (s : X → X) (a m : X → X → X) : (X → X) → Prop where
  | var : Expr s a m (fun x => x)
  | const (y : X) : Expr s a m (fun _ => y)
  | next {f} : Expr s a m f → Expr s a m (fun x => s (f x))
  | add {f g} : Expr s a m f → Expr s a m g → Expr s a m (fun x => a (f x) (g x))
  | mul {f g} : Expr s a m f → Expr s a m g → Expr s a m (fun x => m (f x) (g x))

inductive Test (s : X → X) (a m : X → X → X) : (X → Prop) → Prop where
  | equal {f g} : Expr s a m f → Expr s a m g → Test s a m (fun x => f x = g x)
  | less {f g} : Expr s a m f → Expr s a m g → Test s a m (fun x => f x < g x)
  | leq {f g} : Expr s a m f → Expr s a m g → Test s a m (fun x => f x ≤ g x)
  | limit {f} : Expr s a m f → Test s a m (fun x => Lim (f x))
  | neg {p} : Test s a m p → Test s a m (fun x => ¬p x)
  | conj {p q} : Test s a m p → Test s a m q → Test s a m (fun x => p x ∧ q x)
  | imp {p q} : Test s a m p → Test s a m q → Test s a m (fun x => p x → q x)

structure Arithmetic (z : X) (s : X → X) (a m : X → X → X) : Prop where
  first : ∀ x, z ≤ x
  after : ∀ x, x < s x
  leastAfter : ∀ x y, x < y → s x ≤ y
  minimum : ∀ P, Test s a m P → (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → x ≤ y
  infinity : ∃ w : X, Lim w
  addZero : ∀ x, a x z = x
  addNext : ∀ x y, a x (s y) = s (a x y)
  addComm : ∀ x y, a x y = a y x
  addLim : ∀ x y, Lim x → Lim y → y ≤ x → StrictBound (a x) y (a x y)
  mulZero : ∀ x, m x z = z
  mulNext : ∀ x y, m x (s y) = a x (m x y)
  mulComm : ∀ x y, m x y = m y x
  mulLim : ∀ x y, Lim x → Lim y → y ≤ x → StrictBound (m x) y (m x y)

theorem main : ∀ (X : Type*) [LinearOrder X] (z : X) (s : X → X) (a m : X → X → X),
    ¬ Arithmetic z s a m := by
  sorry

end OMA.S_mo_456029
