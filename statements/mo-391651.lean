import Mathlib.Order.WellFounded
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.DeriveEncodable

/-!
# Type definitions and ordinal definitions

Source: https://mathoverflow.net/questions/391651 (Zuhair Al-Johar)
Type axioms: https://math.stackexchange.com/questions/4122497
Credit: @Cameron-Lyons

Use comprehension with the defined variable fresh. The theorem also
treats the literal self-referential wording of the linked post.

Use exactly the subset presentation from the question and its
comments, with a single parameter below the level. Both languages
have finite syntax. Types in the structure at d range below d.
Type equality, and comparisons involving type terms, can be expressed
with strict comparison and the graph of the type function.

The rank law is the least strict bound rule for types. We require
only three instances of ordinary typed comprehension (initial
segments of the ordinals, pairs and a bounded family of pairs).
The type order has no last element by the constant function case
of inaccessibility. These hypotheses also hold for the canonical
expansion of ZF by the ordinals and rank.

We give uniform translations of actual formulas. We show that
the type sort identifies canonically with the ordinals, and the
two definitions pick out exactly the same sets. Under V = HTD we
give a single definable selector, via least numerical descriptions
after minimizing the level and the type. Restrict its graph to
any set by replacement to obtain the usual choice axiom.

As usual for these class arguments, well-order induction on types
means the definable inductions in the application. The accompanying
proof details the two interpretations, the internal set coding of
the syntax and satisfaction clauses, and the choice function graph.
-/

namespace OMA.S_mo_391651

inductive PureF where
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (p : PureF)
  | both (p q : PureF)
  | ex (p : PureF)
  deriving Encodable

inductive TypeF where
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | lower (i j : ℕ)
  | hasType (i j : ℕ)
  | neg (p : TypeF)
  | both (p q : TypeF)
  | exS (p : TypeF)
  | exT (p : TypeF)
  deriving Encodable

variable {S T : Type} [LinearOrder T]

structure World (S T : Type) where
  el : S → Set S
  typ : S → T

variable (m : World S T)

def TransitiveSet (x : S) := ∀ y ∈ m.el x, ∀ z ∈ m.el y, z ∈ m.el x

def IsOrd (x : S) := TransitiveSet m x ∧ ∀ y ∈ m.el x, TransitiveSet m y

def Pair (w x y : S) := ∀ z, z ∈ m.el w ↔ z = x ∨ z = y

structure Hierarchy : Prop where
  ext : Function.Injective m.el
  rank : ∀ x d, m.typ x ≤ d ↔ ∀ y ∈ m.el x, m.typ y < d
  initial : ∀ d, ∃ a, ∀ y, y ∈ m.el a ↔ m.typ y < d ∧ IsOrd m y
  pair : ∀ x y, ∃ w, Pair m w x y
  table : ∀ d, ∃ r, ∀ w, w ∈ m.el r ↔
    ∃ x a, m.typ x < d ∧ IsOrd m a ∧ m.typ x = m.typ a ∧ Pair m w x a

def push {A : Type} (x : A) (v : ℕ → A) : ℕ → A
  | 0 => x
  | i+1 => v i

def ps (d : T) : PureF → (ℕ → S) → Prop
  | .mem i j, v => v i ∈ m.el (v j)
  | .eq i j, v => v i = v j
  | .neg f, v => ¬ ps d f v
  | .both f h, v => ps d f v ∧ ps d h v
  | .ex f, v => ∃ x, m.typ x < d ∧ ps d f (push x v)

def ts (d : T) : TypeF → (ℕ → S) → (ℕ → T) → Prop
  | .mem i j, v, _ => v i ∈ m.el (v j)
  | .eq i j, v, _ => v i = v j
  | .lower i j, _, u => u i < u j
  | .hasType i j, v, u => m.typ (v i) = u j
  | .neg f, v, u => ¬ ts d f v u
  | .both f h, v, u => ts d f v u ∧ ts d h v u
  | .exS f, v, u => ∃ x, m.typ x < d ∧ ts d f (push x v) u
  | .exT f, v, u => ∃ a, a < d ∧ ts d f v (push a u)

def describes (x : S) (d a : T) (f : TypeF) :=
  a < d ∧ ∀ y, y ∈ m.el x ↔ m.typ y < d ∧ ts m d f (fun _ => y) (fun _ => a)

def ODef (x : S) :=
  ∃ (d : T) (a : S) (f : PureF), IsOrd m a ∧ m.typ a < d ∧
    ∀ y, y ∈ m.el x ↔ m.typ y < d ∧ ps m d f (push y (fun _ => a))

def TDef (x : S) := ∃ d a f, describes m x d a f

def coded (x : S) (d a : T) (n : ℕ) :=
  ∃ f, Encodable.decode (α := TypeF) n = some f ∧ describes m x d a f

def first (x y : S) :=
  y ∈ m.el x ∧ ∃ d a n, coded m y d a n ∧
    ∀ z ∈ m.el x, ∀ e b k, coded m z e b k →
      d < e ∨ (d = e ∧ (a < b ∨ (a = b ∧ n ≤ k)))

def Identifies :=
  (∀ t, ∃! a, IsOrd m a ∧ m.typ a = t) ∧
    ∀ x y, IsOrd m x → IsOrd m y → (x ∈ m.el y ↔ m.typ x < m.typ y)

def Literal :=
  ∀ d, ∃ x, ∀ y, y ∈ m.el x ↔ m.typ y < d ∧ y ∉ m.el x

theorem main :
    ∀ (S T : Type) [LinearOrder T] [WellFoundedLT T] [NoMaxOrder T]
      [Nonempty S] (m : World S T), ¬ Literal m ∧
      (Hierarchy m → Identifies m ∧
        (∀ x, TDef m x ↔ ∃ d a n, coded m x d a n) ∧
        (∀ x, TDef m x ↔ ODef m x) ∧
        ((∀ x, TDef m x) ↔ ∀ x, ODef m x) ∧
        ((∀ x, TDef m x) → ∀ x, (m.el x).Nonempty → ∃! y, first m x y)) := by
  sorry

end OMA.S_mo_391651
