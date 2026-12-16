import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod
import Mathlib.Order.WellFounded

/-!
# A finite observation alphabet for transfinite pebble games

Source: https://mathoverflow.net/questions/444819 (Noah Schweber)
Credit: @Cameron-Lyons

Use any well order of observation times. At time t we inspect the
history strictly before t. Thus order type theta gives the literal
start-of-stage test in the question. An extra final observation can
be included by using theta+1. The strict convention requires a bound
below the supremum, equivalently a strictly larger defined time for
that pebble. We also prove the result for inclusive bounds.

The language uses a repeated infinitary game quantifier. A sentence
labels every node of a tree with a set of permitted colours. There
are two kinds of branches for each variable i. In the first kind
take the conjunction over labels followed by existential binding
of x_i. In the second kind universally bind x_i, then take the
disjunction over labels. Take the conjunction over i and both kinds.
The chosen value is a fresh entry of the history of variable i.
At all nodes including limit nodes check the local colour constraint.
Truth uses coherent Skolem choices on prefixes, so witnesses never
depend on future universal choices. There is no other structure in
the syntax or semantics of a sentence.

A colour records availability of thresholds and which complete
atomic diagrams occur in every late rectangle. In a finite relational
signature this is finite information. Quantifier-free formulas use atoms,
truth, negation and binary conjunction. The proof verifies that every
Boolean test of atomic diagrams is expressible.

Record and Rule are also used for the two sides of the pebble game.
A true direction means left input, right response. A false direction
means right input, left response.
-/

namespace OMA.S_mo_444819

structure Language where
  Sym : Type
  finite : Finite Sym
  ar : Sym → ℕ

instance (L : Language) : Finite L.Sym := L.finite

abbrev Model (L : Language) (X : Type) :=
  (i : L.Sym) → (Fin (L.ar i) → X) → Prop

abbrev Atom (L : Language) (n : ℕ) :=
  (Fin n × Fin n) ⊕ ((i : L.Sym) × (Fin (L.ar i) → Fin n))

abbrev Diagram (L : Language) (n : ℕ) := Atom L n → Prop
inductive QF (L : Language) (n : ℕ) where
  | yes
  | atom (a : Atom L n)
  | neg (q : QF L n)
  | conj (p q : QF L n)
abbrev Colour (L : Language) (n : ℕ) := Prop × Set (Diagram L n)

variable {L : Language} {n : ℕ} {X Y I : Type}

def evalQ (d : Diagram L n) : QF L n → Prop
  | .yes => True
  | .atom a => d a
  | .neg q => ¬evalQ d q
  | .conj p q => evalQ d p ∧ evalQ d q

def diag (M : Model L X) (v : Fin n → X) : Diagram L n
  | .inl e => v e.1 = v e.2
  | .inr a => M a.1 (v ∘ a.2)

abbrev Past {T : Type} [LT T] (t : T) (Z : Type) :=
  (r : T) → r < t → Z

variable {T : Type} [LinearOrder T] {t : T}

def cut {Z : Type} (h : Past t Z) (r : T) (hr : r < t) : Past r Z :=
  fun s hs => h s (hs.trans hr)

def Last (h : Past t (Option X)) (u : {r // r < t}) : Prop :=
  (h u.val u.property).isSome = true ∧
  ∀ (r : T) (hr : r < t), (h r hr).isSome = true → r ≤ u.val

noncomputable def carry (h : Past t (Option X)) : Option X := by
  classical
  exact if e : ∃ u, Last h u then h e.choose.val e.choose.property else none

variable [WellFoundedLT T]

abbrev Move (n : ℕ) (X : Type) := Fin n × X

/-- Value entered at one stage, with exactly the carry rule of the
question. At a limit a nonempty earlier domain may have no last time. -/
noncomputable def entry (i : Fin n) (r : T) :
    Past r (Move n X) → Move n X → Option X :=
  wellFounded_lt.fix (C := fun s : T => Past s (Move n X) → Move n X → Option X)
    (fun _ rec h m => if i = m.1 then some m.2
      else carry (fun s hs => rec s hs (cut h s hs) (h s hs))) r

abbrev Values {T : Type} [LT T] (t : T) (n : ℕ) (X : Type) :=
  Fin n → Past t (Option X)

noncomputable def history (h : Past t (Move n X)) : Values t n X :=
  fun i r hr => entry i r (cut h r hr) (h r hr)

def Legal (strict : Bool) (v : Values t n X) (b : Fin n → T) : Prop :=
  ∀ i, ∃ (r : T) (hr : r < t), (if strict then b i < r else b i ≤ r) ∧
    (v i r hr).isSome = true

def Late (v : Values t n X) (b : Fin n → T) (x : Fin n → X) : Prop :=
  ∀ i, ∃ (r : T) (hr : r < t), b i ≤ r ∧ v i r hr = some (x i)

def Eventually (strict : Bool) (M : Model L X) (v : Values t n X) (q : QF L n) : Prop :=
  ∃ b, Legal strict v b ∧ ∀ x, Late v b x → evalQ (diag M x) q

def colour (strict : Bool) (M : Model L X) (v : Values t n X) : Colour L n :=
  (∃ b, Legal strict v b,
    {d | ∀ b, Legal strict v b → ∃ x, Late v b x ∧ diag M x = d})

structure Record (n : ℕ) (X Y : Type) where
  i : Fin n
  dir : Bool
  x : X
  y : Y

abbrev Rule (T : Type) [LT T] (n : ℕ) (X Y : Type) :=
  (r : T) → Past r (Record n X Y) → Fin n → (X → Y) × (Y → X)

def Obeys (f : (X → Y) × (Y → X)) (m : Record n X Y) : Prop :=
  if m.dir then f.1 m.x = m.y else f.2 m.y = m.x

def Follows (f : Rule T n X Y) (h : Past t (Record n X Y)) : Prop :=
  ∀ (r : T) (hr : r < t), Obeys (f r (cut h r hr) (h r hr).i) (h r hr)

def leftMoves (h : Past t (Record n X Y)) : Past t (Move n X) :=
  fun r hr => ((h r hr).i,(h r hr).x)

def rightMoves (h : Past t (Record n X Y)) : Past t (Move n Y) :=
  fun r hr => ((h r hr).i,(h r hr).y)

def Duplicates (strict : Bool) (T : Type) [LinearOrder T] [WellFoundedLT T]
    (n : ℕ) (A : Model L X) (B : Model L Y) : Prop :=
  ∃ f : Rule T n X Y, ∀ (r : T) (h : Past r (Record n X Y)), Follows f h →
    ∀ q : QF L n, Eventually strict A (history (leftMoves h)) q ↔
      Eventually strict B (history (rightMoves h)) q

abbrev Branch (n : ℕ) (I : Type) := Fin n × Bool × I
abbrev Sentence (T : Type) [LT T] (L : Language) (n : ℕ) (I : Type) :=
  (r : T) → Past r (Branch n I) → Set (Colour L n)

def path (h : Past t (Record n I X)) : Past t (Branch n I) :=
  fun r hr => ((h r hr).i,(h r hr).dir,(h r hr).x)

def Holds (strict : Bool) (M : Model L X) (φ : Sentence T L n I) : Prop :=
  ∃ f : Rule T n I X, ∀ (r : T) (h : Past r (Record n I X)), Follows f h →
    colour strict M (history (rightMoves h)) ∈ φ r (path h)

/-- A single characteristic sentence and full equivalence in the
fragment, for every well order and finite number of variables. -/
theorem main : ∀ (T : Type) [LinearOrder T] [WellFoundedLT T] (n : ℕ)
    (strict : Bool) (L : Language) {X : Type} [Nonempty X] (A : Model L X),
    Finite (Colour L n) ∧ ∃ χ : Sentence T L n X, Holds strict A χ ∧
    ∀ {Y : Type} [Nonempty Y] (B : Model L Y),
      (Duplicates strict T n A B ↔ Holds strict B χ) ∧
      (Duplicates strict T n A B ↔
        ∀ (I : Type) (φ : Sentence T L n I), Holds strict A φ ↔ Holds strict B φ) := by
  sorry

end OMA.S_mo_444819
