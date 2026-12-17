import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Logic.Small.Set
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Choose

/-!
# A permutation submodel for Boffa anti-foundation without choice

Source: https://mathoverflow.net/questions/220466 (Thomas Benjamin)
Credit: @Cameron-Lyons

We give the submodel already in the ground universe. In particular
one may use the identity forcing. See the written proof also for a
proper class forcing adding a new class with unchanged sets.

Semantic formulation. U is the ambient universe of sets and el x
is the class of members of x. Small in the lower universe expresses
set size. The map from the ordinals expresses set-like global choice.
Fullness for small classes is ambient class replacement. Realization
is precisely BAFA with arbitrary vertex names and a prescribed
isomorphism on the old transitive part. The graph may have cycles.

The model consists of the hereditarily symmetric sets, with all
symmetric subclasses of these as classes. Correspondingly a class
map is represented by a function commuting on its domain with a
pointwise stabilizer. A small supported relation on model elements
codes a set of ordered pairs. The proof includes elementary class
comprehension with arbitrary finite class and set parameters, the
set existence and closure properties, class replacement, collection,
internal BAFA including support for its witnessing function, and
a family of pairs on which there is no supported choice function.

As usual the class semantics and the application in a possibly
nonstandard ground model are distinguished. The set-sized steps are
uniform, and the paper argument explains their internal iteration
using just elementary definitions and set recursion in the ground.
-/

namespace OMA.S_mo_220466

open Set

abbrev G := Equiv.Perm ℕ

def Down {X : Type 1} (r : X → Set X) (s : Set X) := ∀ x ∈ s, r x ⊆ s

def Diagram {X : Type 1} (r : X → Set X) (s : Set X) := Down r s ∧ InjOn r s

def Copy {X U : Type 1} (r : X → Set X) (s : Set X) (el : U → Set U) (f : X → U) :=
  InjOn f s ∧ ∀ x ∈ s, el (f x) = f '' r x

def Realization {U : Type 1} (el : U → Set U) :=
  ∀ (X : Type 1) (s : Set X), Small.{0} s →
    ∀ (r : X → Set X), Diagram r s →
      ∀ (b : Set X), b ⊆ s → Down r b →
        ∀ (f : X → U), Copy r b el f →
          ∃ h : X → U, Copy r s el h ∧ EqOn h f b

structure Ground (U : Type 1) where
  el : U → Set U
  ext : Function.Injective el
  sizes : ∀ u, Small.{0} (el u)
  full : ∀ s : Set U, Small.{0} s → ∃ u, el u = s
  enum : Ordinal.{0} → U
  covers : Function.Surjective enum
  boffa : Realization el

structure Action (X : Type 1) where
  op : G → X → X
  one : ∀ x, op 1 x = x
  mul : ∀ g h x, op (g * h) x = op g (op h x)

def Fixes (s : Set ℕ) (g : G) := ∀ n ∈ s, g n = n

def Supported (P : G → Prop) := ∃ s : Set ℕ, s.Finite ∧ ∀ g, Fixes s g → P g

variable {U : Type 1} (m : Ground U) (p : Action U)

def Auto := ∀ g x, m.el (p.op g x) = p.op g '' m.el x

def Sym (p : Action U) (s : Set U) := Supported fun g => p.op g '' s = s

def SymFn (p : Action U) (a : Set U) (f : U → U) :=
  Supported fun g => ∀ x ∈ a, f (p.op g x) = p.op g (f x)

def HS : Set U :=
  {x | ∃ s, x ∈ s ∧ Down m.el s ∧ ∀ y ∈ s, Supported (fun g => p.op g y = y)}

def ModelClass (s : Set U) := s ⊆ HS m p ∧ Sym p s

/-- First-order variables use de Bruijn indices. The class parameters
are predicates indexed by Fin n. -/
inductive Formula (n : ℕ) where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | cls (i : Fin n) (j : ℕ)
  | neg (f : Formula n)
  | and (f h : Formula n)
  | some (f : Formula n)

def put (x : U) (v : ℕ → U) : ℕ → U
  | 0 => x
  | j+1 => v j

def Sat {n : ℕ} (K : Fin n → Set U) : Formula n → (ℕ → U) → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => v i ∈ m.el (v j)
  | .cls i j, v => v j ∈ K i
  | .neg f, v => ¬ Sat K f v
  | .and f h, v => Sat K f v ∧ Sat K h v
  | .some f, v => ∃ x ∈ HS m p, Sat K f (put x v)

def parameters {k : ℕ} (x : U) (a : Fin k → U) := put x fun i =>
  if h : i < k then a ⟨i,h⟩ else x

def Comprehension :=
  ∀ (n : ℕ) (K : Fin n → Set U), (∀ i, ModelClass m p (K i)) →
    ∀ (k : ℕ) (a : Fin k → U), (∀ i, a i ∈ HS m p) →
      ∀ f : Formula n, ModelClass m p {x ∈ HS m p | Sat m p K f (parameters x a)}

def Children (e : Set (U × U)) (x : U) := {y | (y,x) ∈ e}

def SymRel (p : Action U) (e : Set (U × U)) :=
  Supported fun g => Prod.map (p.op g) (p.op g) '' e = e

def InternalBAFA :=
  ∀ (a t : Set U) (e : Set (U × U)), Small.{0} a → ModelClass m p a →
    t ⊆ a → Sym p t → Down m.el t → e ⊆ a ×ˢ a → SymRel p e →
    Diagram (Children e) a → EqOn (Children e) m.el t →
    ∃ f : U → U, Copy (Children e) a m.el f ∧ EqOn f id t ∧
      MapsTo f a (HS m p) ∧ SymFn p a f ∧ ∃ z ∈ HS m p, m.el z = f '' a

def Closure :=
  Down m.el (HS m p) ∧
  (∀ x y, m.el x = m.el y → x = y) ∧
  (∀ s, ModelClass m p s → Small.{0} s → ∃ x ∈ HS m p, m.el x = s) ∧
  (∀ s : Set U, s ⊆ HS m p → Small.{0} s → ∃ x ∈ HS m p, s ⊆ m.el x) ∧
  (∀ a ∈ HS m p, ∃ b ∈ HS m p, m.el b = {z ∈ HS m p | m.el z ⊆ m.el a}) ∧
  (∀ a ∈ HS m p, ∀ f : U → U, MapsTo f (m.el a) (HS m p) → SymFn p (m.el a) f →
    ∃ b ∈ HS m p, m.el b = f '' m.el a) ∧
  (∃ a ∈ HS m p, (∃ x ∈ m.el a, m.el x = ∅) ∧
    ∀ x ∈ m.el a, ∃ y ∈ m.el a, m.el y = insert x (m.el x))

def NoChoice :=
  ∃ a ∈ HS m p,
    (∀ x ∈ m.el a, ∃ u v, u ≠ v ∧ m.el x = {u,v}) ∧
    ¬ ∃ f : U → U, SymFn p (m.el a) f ∧ ∀ x ∈ m.el a, f x ∈ m.el x

theorem main :
    ∀ (U : Type 1) (m : Ground U), ∃ p : Action U, Auto m p ∧
      Comprehension m p ∧ Closure m p ∧ InternalBAFA m p ∧ NoChoice m p := by
  sorry

end OMA.S_mo_220466
