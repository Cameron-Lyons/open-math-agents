import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Finset.Fin

/-!
# A direct reduction from ordered optional swaps to sorting by nonadjacent swaps

Source: https://mathoverflow.net/questions/191539 (Mohammad Al-Turkistany)
Credit: @Cameron-Lyons

The second question asks for a Karp reduction from the NP-hard problem in
Scott Aaronson's post, https://cstheory.stackexchange.com/questions/25427.
This is reachability by a subsequence of arbitrary offered transpositions
in order. The adjacent-only variant is a different question. We also handle
Permutation Generation (Garey and Johnson, MS6) directly by using one class
for the offered subset at each stage and singleton classes outside it.

The first question concerns 2N positive entries with repetitions, at most
N swaps by the postscript, and distance strictly greater than one between
swapped indices. The formal witnesses for NP-completeness are a verifier
and a direct reduction. We prove the verifier correct, show an encoding of
bounded size exists for every source instance, and prove both directions
for every such encoding. Even allowing the full budget is necessary on
positive instances of the reduction, so the exact-budget reading works too.

The construction takes the head column of a table of arcs sorted by tail.
Labels are consecutive positive integers for outgoing rows, padding,
incoming rows and colors, in that order. The proof file gives the algorithm
and its polynomial running time. The standard time analysis and published
NP-hardness of MS6 are external to the formal theorem.

Prior work on the first question by Venkat-RJ uses a different reduction
from colored token swapping on cliques, linked from PR 147265.
https://github.com/Venkat-RJ/open-math-agents/blob/9d1bdccad989ccafe5359173396374f4bc6f8fea/research/mo191539/Reduction.md
-/

namespace OMA.S_mo_191539

abbrev Move (k : ℕ) := Fin k × Fin k

def legal {k : ℕ} (p : Move k) : Prop :=
  p.1.val + 1 < p.2.val ∨ p.2.val + 1 < p.1.val

/-- Forward map of the tokens, executing the list from left to right. -/
def route {k : ℕ} : List (Move k) → Equiv.Perm (Fin k)
  | [] => Equiv.refl _
  | p :: ps => (Equiv.swap p.1 p.2).trans (route ps)

def sorts {k : ℕ} (a : Fin k → ℕ) (ps : List (Move k)) : Prop :=
  (∀ p ∈ ps, legal p) ∧ Monotone (fun i => a ((route ps).symm i))

def sortable (m : ℕ) (a : Fin (2*m) → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∃ ps, ps.length ≤ m ∧ sorts a ps

/-- Trace an output position back to its input. -/
def origin {k : ℕ} : List (Move k) → Fin k → Fin k
  | [], i => i
  | p :: ps, i =>
    let j := origin ps i
    if j = p.1 then p.2 else if j = p.2 then p.1 else j

def verify (m : ℕ) (a : Fin (2*m) → ℕ) (ps : List (Move (2*m))) : Bool :=
  decide (ps.length ≤ m) &&
  ps.all (fun p => decide (p.1.val + 1 < p.2.val ∨ p.2.val + 1 < p.1.val)) &&
  (List.finRange (2*m)).all (fun i => decide (0 < a i) &&
    (List.finRange (2*m)).all (fun j =>
      decide (i ≤ j → a (origin ps i) ≤ a (origin ps j))))

abbrev Slot (n : ℕ) := Fin (2*(2*n))

def block {n : ℕ} (i : Slot n) : ℕ :=
  if i.val < n then 0 else if i.val < 2*n then 1 else if i.val < 3*n then 2 else 3

def nextClass (b : ℕ) : ℕ :=
  if b = 0 then 2 else if b = 2 then 3 else if b = 3 then 0 else 1

/-- The class labels 0,2,3 refer to the three parts. Class 1 is padding.
Balance is equality of the two multisets of endpoints. -/
structure Layout (n : ℕ) (tail head : Slot n → ℕ) (part : ℕ → ℕ) : Prop where
  positive : ∀ i, 0 < head i
  ordered : Monotone tail
  balance : ∃ e : Equiv.Perm (Slot n), ∀ i, head i = tail (e i)
  tails : ∀ i, part (tail i) = block i
  heads : ∀ i, part (head i) = nextClass (block i)
  pad : ∀ i, block i = 1 → head i = tail i

/-- A directed triangle decomposition is a choice of the next arc of
each triangle. Taking three successors returns to the original arc,
and every successor starts where its predecessor ends. The class rule
makes the three arcs distinct. Extend by the identity on padding. -/
def triangles {n : ℕ} (tail head : Slot n → ℕ) : Prop :=
  ∃ f : Slot n → Slot n, (∀ i, tail (f i) = head i) ∧
    (∀ i, f (f (f i)) = i) ∧ ∀ i, block i = 1 → f i = i

/-- A stage partitions positions according to g t. It may permute each
part independently. The target lists the initial tokens in final order.
One nonsingleton part per stage gives Permutation Generation. With that
part of size two it gives the optional arbitrary swaps in Aaronson's post. -/
def generates {m r : ℕ} (g : Fin m → Fin r → Fin r) (z : Equiv.Perm (Fin r)) : Prop :=
  ∃ a : Fin (m+1) → Equiv.Perm (Fin r), (∀ i, a 0 i = i) ∧
    (∀ i, a (Fin.last m) i = z i) ∧ ∀ t, ∃ p : Equiv.Perm (Fin r),
      (∀ i, g t (p i) = g t i) ∧ ∀ i, a t.succ i = a t.castSucc (p i)

abbrev Port (m r : ℕ) := (Fin m × Fin r × Fin r) ⊕ Fin r
abbrev Rows (m r : ℕ) := Fin m → Fin r → Equiv.Perm (Fin r)

def ink {m r : ℕ} (p : Rows m r) : Port m r → Fin r
  | .inl (t,b,i) => p t b i
  | .inr i => i

structure Wiring {m r n : ℕ} (g : Fin m → Fin r → Fin r) (z : Equiv.Perm (Fin r))
    (X Y : Port m r → Slot n) (w : Fin (m+1) → Fin r → Slot n) : Prop where
  start : ∀ i, X (.inr i) = w 0 i
  finish : ∀ i, Y (.inr (z i)) = w (Fin.last m) i
  outGate : ∀ t i, X (.inl (t,g t i,i)) = w t.succ i
  inGate : ∀ t i, Y (.inl (t,g t i,i)) = w t.castSucc i
  idle : ∀ t b i, b ≠ g t i → X (.inl (t,b,i)) = Y (.inl (t,b,i))
  cover : ∀ e, ∃ d, X e = Y d
  unique : Function.Injective Y

def painted {m r n : ℕ} (X Y : Port m r → Slot n) : Prop :=
  ∃ p q : Rows m r, ∀ e d, X e = Y d → ink p e = ink q d

def row {m r : ℕ} : Port m r → (Fin m × Fin r) ⊕ Fin r
  | .inl (t,b,_) => .inl (t,b)
  | .inr i => .inr i

def col {m r : ℕ} : Port m r → Fin r
  | .inl (_,_,i) => i
  | .inr i => i

def paint {m r : ℕ} (p : Rows m r) : Port m r → Port m r
  | .inl (t,b,i) => .inl (t,b,p t b i)
  | .inr i => .inr i

/-- An enumeration of exactly one block of the array. -/
structure Indexing {m r n : ℕ} (X : Port m r → Slot n) (b : ℕ) : Prop where
  inj : Function.Injective X
  atBlock : ∀ e, block (X e) = b
  onto : ∀ i, block i = b → ∃ e, X e = i

/-- X and Y enumerate the same wires by outgoing and incoming ports.
U and V enumerate the two lists of palette arcs. The last three fields
specify endpoint equality exactly, independently of vertex numbering. -/
structure Graph {m r n : ℕ} (tail head : Slot n → ℕ) (X Y U V : Port m r → Slot n) : Prop where
  left : Indexing X 0
  right : Indexing Y 0
  entry : Indexing U 2
  exit : Indexing V 3
  into : ∀ d a, head (Y d) = tail (U a) ↔ row d = row a
  matchColor : ∀ a b, head (U a) = tail (V b) ↔ col a = col b
  back : ∀ b e, head (V b) = tail (X e) ↔ row b = row e

/-- Each of the m stages has r classes with r ports, plus r boundary
ports across the entire network. Every output has exactly 4(mr²+r)
entries. Sorting equal tails in any order is allowed. -/
def encodes {m r : ℕ} (g : Fin m → Fin r → Fin r) (z : Equiv.Perm (Fin r))
    (head : Slot (m*r*r+r) → ℕ) : Prop :=
  ∃ (tail : Slot (m*r*r+r) → ℕ) (part : ℕ → ℕ)
    (X Y U V : Port m r → Slot (m*r*r+r)) (w : Fin (m+1) → Fin r → Slot (m*r*r+r)),
    Layout (m*r*r+r) tail head part ∧ Graph tail head X Y U V ∧ Wiring g z X Y w

/-- Group only the two ends of the offered swap. -/
def foldPair {r : ℕ} (d : Move r) (i : Fin r) : Fin r :=
  if i = d.2 then d.1 else i

def selected {m r : ℕ} (offer : Fin m → Move r) (take : Fin m → Bool) : Fin (m+1) → List (Move r) :=
  Fin.induction [] (fun i l => if take i then l ++ [offer i] else l)

theorem main :
    (∀ (m : ℕ) (a : Fin (2*m) → ℕ), sortable m a ↔
      ∃ ps : List (Move (2*m)), ps.length ≤ m ∧ verify m a ps = true) ∧
    (∀ (m r : ℕ) (g : Fin m → Fin r → Fin r) (z : Equiv.Perm (Fin r)),
      (∃ head, encodes g z head ∧ ∀ i, head i ≤ 2*(m*r+r)+r+1) ∧
      ∀ head, encodes g z head →
        (generates g z ↔ sortable (2*(m*r*r+r)) head) ∧
        (generates g z ↔ ∃ ps : List (Move (2*(2*(m*r*r+r)))),
          ps.length = 2*(m*r*r+r) ∧ sorts head ps) ∧
        (∀ ps, sorts head ps → 2*(m*r*r+r) ≤ ps.length)) ∧
    (∀ (m r : ℕ) (offer : Fin m → Move r) (z : Equiv.Perm (Fin r)) (head : Slot (m*r*r+r) → ℕ),
      encodes (fun t => foldPair (offer t)) z head →
      ((∃ take, (route (selected offer take (Fin.last m))).symm = z) ↔
        sortable (2*(m*r*r+r)) head)) := by
  sorry

end OMA.S_mo_191539
