import Mathlib.Data.Finset.Max
import Mathlib.Data.Prod.Lex
import Mathlib.Order.WithBot
import Mathlib.Computability.Partrec

/-!
# A generically undetermined analytic game below zero sharp

Source: https://mathoverflow.net/questions/509789 (Noah Schweber)
Credit: @Cameron-Lyons

A game on binary reals with an effective test for each oracle program.
Each genuine challenge uses two successive admissible levels. The first
player has to read a string from the higher level by a program over the
lower level. The graph of the string must escape the lower level's
semidecidable relations.

This is the comparison theorem in the forcing presentation. The external
inputs are specified below, including the computable verification of
countable diagrams, admissible closure, the strong coding data and the
interpretation of names by generic filters. See the accompanying proof
for these set-theoretic inputs. In particular, no invariance of forcing
under a change of labels is part of the inputs.

References: S. D. Friedman, Strong Coding, APAL 35 (1987), especially
1A, 1B, 1F and 2E. For the tree method see S. Geschke, Analytic
Determinacy and sharps, section 2, after Steel and Harrington.
-/

namespace OMA.S_mo_509789

abbrev Bits := ℕ → Bool
abbrev Strategy := List Bool → Bool
abbrev Payoff := Bits → Bits → Prop

def initial {X : Type} (x : ℕ → X) (n : ℕ) := List.ofFn (fun i : Fin n => x i.val)
def play (σ : Strategy) (y : Bits) : Bits := fun n => σ (initial y n)
def answer (τ : Strategy) (x : Bits) : Bits := fun n => τ (initial x (n+1))

structure World where
  real : Bits → Prop
  strat : Strategy → Prop
  constant : ∀ x, real x → strat (fun w => x w.length)

def First (W : World) (A : Payoff) (σ : Strategy) :=
  W.strat σ ∧ ∀ y, W.real y → A (play σ y) y

def Second (W : World) (A : Payoff) (τ : Strategy) :=
  W.strat τ ∧ ∀ x, W.real x → ¬ A x (answer τ x)

def Determined (W : World) (A : Payoff) :=
  (∃ σ, First W A σ) ∨ (∃ τ, Second W A τ)

/-! One row of a Baire witness per machine. The first three entries of
a row record escape from the lower level (zero for escape), validity
of the program, and agreement on every coordinate. -/
abbrev Check := ℕ × List Bool × List Bool × List ℕ → Bool
def Branch (c : Check) (x y : Bits) (e : ℕ) (z : ℕ → ℕ) :=
  ∀ n, c (e, initial x n, initial y n, initial z n) = true
def Marked (z : ℕ → ℕ) := z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 1
def Lightface (A : Payoff) :=
  ∃ c : Check, Computable c ∧ ∀ x y,
    A x y ↔ ∃ z : ℕ → ℕ → ℕ, ∀ e, Marked (z e) ∧ Branch c x y e (z e)

/-! A tag in block r at offset n represents ω*r+n. Infinity may have
children of any tag. Values outside the finite domain are ignored. -/
abbrev Node := List ℕ
abbrev Label (R : Type) := WithTop (R ×ₗ ℕ)
def cut {R : Type} (r : R) : Label R := ↑(toLex (r, 0))

structure Tree (R : Type) [LinearOrder R] where
  dom : Finset Node
  h : Node → Label R
  root : [] ∈ dom
  top : h [] = ⊤
  sub : ∀ {a b}, a <+: b → b ∈ dom → a ∈ dom
  fall : ∀ {a b}, a <+: b → a ≠ b → b ∈ dom → h a ≠ ⊤ → h b < h a

variable {R : Type} [LinearOrder R] {P : Type}

def Small (c : R) (t : Tree R) :=
  ∀ a ∈ t.dom, t.h a = ⊤ ∨ t.h a < cut c

def Extends (u t : Tree R) :=
  t.dom ⊆ u.dom ∧ ∀ a ∈ t.dom, u.h a = t.h a

/-! Infinitary formulas on stream bits, or on a product of a ground
forcing with tagged trees. Tree atoms assert absence. -/
inductive Formula (X : Type) : Type 1
  | atom (x : X)
  | neg (f : Formula X)
  | meet {J : Type} (f : J → Formula X)

def Eval {X : Type} (v : X → Prop) : Formula X → Prop
  | .atom a => v a
  | .neg f => ¬ Eval v f
  | .meet f => ∀ i, Eval v (f i)

abbrev Atom (P : Type) := (P → Prop) ⊕ Node

structure Name (P : Type) where
  le : P → P → Prop
  refl : ∀ p, le p p
  trans : ∀ {p q r}, le r q → le q p → le r p
  input : ℕ → Formula (Atom P)

def translate (D : Name P) : Formula ℕ → Formula (Atom P)
  | .atom a => D.input a
  | .neg f => .neg (translate D f)
  | .meet f => .meet (fun i => translate D (f i))

def Ranked {X : Type} : Formula X → R → Prop
  | .atom _, b => ∃ d, d < b
  | .neg f, b => ∃ d, d < b ∧ Ranked f d
  | .meet f, b => ∀ i, ∃ d, d < b ∧ Ranked (f i) d

def Below (D : Name P) (c : R) (q : P) (u : Tree R) (p : P) (t : Tree R) :=
  D.le q p ∧ Small c u ∧ Extends u t

def Force (D : Name P) (c : R) : Formula (Atom P) → P → Tree R → Prop
  | .atom (.inl v), p, _ => ∀ q, D.le q p → v q
  | .atom (.inr a), _, t => ∀ u, Small c u → Extends u t → a ∉ u.dom
  | .neg f, p, t => ∀ q u, Below D c q u p t → ¬ Force D c f q u
  | .meet f, p, t => ∀ i, Force D c (f i) p t

def Possible (D : Name P) (c : R) (p : P) (t : Tree R) (f : Formula (Atom P)) :=
  ∃ q u, Below D c q u p t ∧ Force D c f q u

/-! In the application, I indexes the sets of the lower admissible
level. Extend the strings by zero outside the ordinal interval. Each
individual test has small rank. The ranks over all witnesses k may
be cofinal in the height of the level. -/
abbrev Recipe (I : Type) := I → Bool → I → Formula ℕ

def Reads {I : Type} (F : Recipe I) (x : Bits) (s : I → Bool) :=
  ∀ i b, s i = b ↔ ∃ k, Eval (fun n => x n = true) (F i b k)

def Search {I : Type} (a : R) (D : Name P) (p : P) (t : Tree R)
    (F : Recipe I) (i : I) (b : Bool) :=
  ∃ k d r, d < r ∧ r < a ∧ Small r t ∧ Ranked (translate D (F i b k)) d ∧
    Possible D r p t (translate D (F i b k))

structure Level (R : Type) [LinearOrder R] where
  I : Type
  P : Type
  height : R
  lim : ∀ d, d < height → ∃ r, d < r ∧ r < height
  stored : (I → Bool) → Prop
  program : Recipe I → Prop
  ground : Name P → Prop
  semi : (I → Bool → Prop) → Prop
  rank : ∀ D, ground D → ∀ F, program F → ∀ i b k,
    ∃ d, d < height ∧ Ranked (translate D (F i b k)) d
  /-- Σ₁ closure under existential search through bounded computations. -/
  search : ∀ D, ground D → ∀ F, program F → ∀ p t, Small height t →
    semi (Search height D p t F)

def graph {I : Type} (s : I → Bool) (i : I) (b : Bool) := s i = b

def Pass (B : Level R) (x : Bits) :=
  ∃ s, B.stored s ∧ ¬ B.semi (graph s) ∧ ∃ F, B.program F ∧ Reads F x s

variable {J : Type}

structure Tests (R J : Type) [LinearOrder R] where
  level : J → Level R
  ask : Bits → ℕ → Option J

def game (T : Tests R J) : Payoff :=
  fun x y => ∀ e j, T.ask y e = some j → Pass (T.level j) x

/-! The verification tree for countable diagrams. For a genuine
well-order, every branch reporting a computation describes a stored
string and a candidate recipe. All stored strings and all legal recipes
are covered, even when the computation gives a negative answer. -/
structure Tables (T : Tests R J) where
  check : Check
  effective : Computable check
  skip : ∀ x y e, T.ask y e = none → ∃ z, Marked z ∧ Branch check x y e z
  sound : ∀ x y e j, T.ask y e = some j → ∀ z, Branch check x y e z →
    ∃ s F, (T.level j).stored s ∧
      (z 0 = 0 ↔ ¬ (T.level j).semi (graph s)) ∧
      (z 1 = 1 ↔ (T.level j).program F) ∧ (z 2 = 1 ↔ Reads F x s)
  total : ∀ x y e j, T.ask y e = some j → ∀ s, (T.level j).stored s →
    ∀ F, (T.level j).program F → ∃ z, Branch check x y e z ∧
      (z 0 = 0 ↔ ¬ (T.level j).semi (graph s)) ∧
      z 1 = 1 ∧ (z 2 = 1 ↔ Reads F x s)

/-! Generic filters. The dense sets needed for a meet either verify
all conjuncts or force the failure of one specified conjunct. -/
structure Point (D : Name P) (c : R) where
  mem : P → Tree R → Prop
  ok : ∀ {p t}, mem p t → Small c t
  directed : ∀ {p t q u}, mem p t → mem q u →
    ∃ r v, mem r v ∧ Below D c r v p t ∧ Below D c r v q u

variable {D : Name P} {c : R}

def Seen (G : Point D c) (f : Formula (Atom P)) :=
  ∃ p t, G.mem p t ∧ Force D c f p t

def Meets (G : Point D c) : Formula (Atom P) → Prop
  | .atom _ => True
  | .neg f => Meets G f ∧ (Seen G f ∨ Seen G (.neg f))
  | .meet f => (∀ i, Meets G (f i)) ∧ (Seen G (.meet f) ∨ ∃ i, Seen G (.neg (f i)))

def truth (G : Point D c) (a : Atom P) := Seen G (.atom a)

def report {I : Type} (D : Name P) (F : Recipe I) (s : I → Bool) : Formula (Atom P) :=
  .meet (fun ib : I × Bool =>
    let no := Formula.meet fun k : I => Formula.neg (translate D (F ib.1 ib.2 k))
    if s ib.1 = ib.2 then .neg no else no)

/-- The test real comes from forcing a tree with a node of the
specified height. Only the tree is played. The labels stay hidden. -/
structure Reading (T : Tests R J) (σ : Strategy) where
  j : J
  y : Bits
  asked : ∃ e, T.ask y e = some j
  bound : R
  high : (T.level j).height < bound
  D : Name (T.level j).P
  small : (T.level j).ground D
  G : Point D bound
  computes : ∀ n, Eval (truth G) (D.input n) ↔ play σ y n = true
  generic : ∀ s, (T.level j).stored s → ∀ F, (T.level j).program F →
    Meets G (report D F s)

/-- Shoenfield for the first player's fixed strategy, upward
well-foundedness for the second. The former is used only at the
reading real in a further forcing extension. -/
structure SetExtension (T : Tests R J) (W : World) where
  read : ∀ σ, W.strat σ → Reading T σ
  transfer : ∀ A, Lightface A → ∀ σ, ∀ h : W.strat σ, First W A σ →
    A (play σ (read σ h).y) (read σ h).y
  upward : ∀ A, Lightface A → ∀ τ, Second W A τ → ∀ x, ¬ A x (answer τ x)

/-! Inputs of strong coding for a single test. The string with the
prescribed domain belongs to the upper string family. Membership by
inheritance would require strictly shorter length. -/
structure Slice (B : Level R) (x : Bits) where
  Q : Type
  str : Q
  bits : Q → B.I → Bool
  store : B.stored (bits str)
  family : Q → Prop
  old : Q → Prop
  length : Q → R
  kp : Q → Prop
  member : family str
  full : length str = B.height
  shorter : ∀ s, old s → length s < B.height
  clause : ∀ s, family s → old s ∨ ¬ kp s
  substitution : ∀ s, B.semi (graph (bits s)) → kp s
  decode : ∃ F, B.program F ∧ Reads F x (bits str)

/-- M = L[x]. The spectrum comparison is on a long enough segment of
ordinals, separately indexed by O. Maps are the constructible Borel
codes evaluated on strategies. -/
structure Coding (T : Tests R J) (M : World) (sharp : Bits)
    (maps : (Strategy → Bits) → Prop) where
  x : Bits
  inside : M.real x
  slice : ∀ j, Slice (T.level j) x
  O : Type
  above : O → O → Prop
  adm : Bits → O → Prop
  cardinal : O → Prop
  gaps : ∀ a, ∃ b, above b a ∧ adm x b ∧ ¬ cardinal b
  inclusion : ∀ z, M.real z → ∃ a, ∀ b, above b a → adm x b → adm z b
  silver : ∀ b, adm sharp b → cardinal b
  closed : ∀ f, maps f → ∀ σ, M.strat σ → M.real (f σ)

theorem main :
    ∀ (R J : Type) [LinearOrder R] (T : Tests R J) (M : World)
      (sharp : Bits) (maps : (Strategy → Bits) → Prop),
    Tables T → Coding T M sharp maps →
    ∃ A : Payoff, Lightface A ∧
      (∀ W, SetExtension T W → ¬ Determined W A) ∧
      Determined M A ∧ ¬ M.real sharp ∧
      ∃ σ, First M A σ ∧ (∀ y, A (play σ y) y) ∧
        ∀ f, maps f → f σ ≠ sharp := by
  sorry

end OMA.S_mo_509789
