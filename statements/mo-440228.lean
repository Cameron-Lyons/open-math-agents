import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.WellFounded

/-!
# Iterating quantification over definable relations can miss infinitary formulas

Source: https://mathoverflow.net/questions/440228 (Noah Schweber)
Jump definition: https://mathoverflow.net/questions/438181
Credit: @Cameron-Lyons

Use ZFC classes (definitions with arbitrary set parameters). The
forcing separation below works against the larger class of ALL
set-theoretic definitions with one fixed set parameter and arbitrary
ordinal parameters. This includes all stages at once for any given
set-sized logic. Bundle its parameters and well-orderings of the
base syntax in finite vocabularies into the fixed parameter. Each
jump expression uses a finite tree of operations with ordinal labels,
including the stages referenced. For any one expression on an ordinal
structure, satisfaction is uniformly definable by set recursion up to
its stage, using the base satisfaction predicate. The detailed
interpretation and the consistency construction accompany the proof.

Word is just the fragment of infinitary first-order logic on orders
with arbitrary disjunctions, negation, and "some earlier point".
Its variables can be alternated. A point can also be named in an
expanded language to give a sentence.

Code is first-order syntax in membership and equality. We use
Boolean-valued satisfaction in the forcing construction. N consists
of names for the sets of a rank model, B is the complete Boolean
algebra, and I indexes its ordinals. At unbounded coordinates k we
add a subset of k with Boolean values bit k i. Flips preserve the
Boolean-valued structure and fix the canonical ordinals and all
names supported earlier. The fresh condition expresses that below
any nonzero Boolean value we can take a basic condition leaving one
bit at k untouched. These are elementary support and symmetry facts,
with no hypotheses about definability, jumps or expressiveness.

For each name p one coordinate suffices for all definitions at once.
The Boolean truth value of the existence of a definition of its
Cohen subset using p and any ordinal parameters is zero. The first
conclusion supplies the infinitary formula for any subset inside the
extension. The last conclusion specializes the obstruction to any
ordinal-coded logic with a definable satisfaction relation.
-/

namespace OMA.S_mo_440228

inductive Word : Type 1 where
  | neg (p : Word)
  | any (A : Type) (f : A → Word)
  | past (p : Word)

variable {I N B : Type} [LinearOrder I] [CompleteBooleanAlgebra B]

def Holds : Word → I → Prop
  | .neg p, x => ¬ Holds p x
  | .any A f, x => ∃ a : A, Holds (f a) x
  | .past p, x => ∃ y, y < x ∧ Holds p y

inductive Code where
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (q : Code)
  | both (q r : Code)
  | some (i : ℕ) (q : Code)

structure Universe (I N B : Type) [LinearOrder I] [CompleteBooleanAlgebra B] where
  mem : N → N → B
  eq : N → N → B
  ord : I → N
  support : N → I
  coords : Set I
  above : ∀ a, ∃ k ∈ coords, a < k
  bit : I → I → B
  flip : I → I → B ≃o B
  act : I → I → N ≃ N
  onMem : ∀ k i x y, flip k i (mem x y) = mem (act k i x) (act k i y)
  onEq : ∀ k i x y, flip k i (eq x y) = eq (act k i x) (act k i y)
  onOrd : ∀ k i a, act k i (ord a) = ord a
  fixed : ∀ k i p, support p < k → act k i p = p
  toggle : ∀ k ∈ coords, ∀ i, i < k → flip k i (bit k i) = (bit k i)ᶜ
  fresh : ∀ k ∈ coords, ∀ b, b ≠ ⊥ →
    ∃ c : B, c ≠ ⊥ ∧ c ≤ b ∧ ∃ i, i < k ∧ flip k i c = c

def truth (M : Universe I N B) : Code → (ℕ → N) → B
  | .mem i j, e => M.mem (e i) (e j)
  | .eq i j, e => M.eq (e i) (e j)
  | .neg q, e => (truth M q e)ᶜ
  | .both q r, e => truth M q e ⊓ truth M r e
  | .some i q, e => ⨆ x : N, truth M q (Function.update e i x)

def env (M : Universe I N B) (p : N) (k i : I) (o : ℕ → I) : ℕ → N
  | 0 => p
  | 1 => M.ord k
  | 2 => M.ord i
  | n+3 => M.ord (o n)

def agree (x y : B) : B := (x ⊓ y) ⊔ (xᶜ ⊓ yᶜ)

def captures (M : Universe I N B) (k : I) (f : I → B) : B :=
  ⨅ i : Set.Iio k, agree (f i.val) (M.bit k i.val)

def definable (M : Universe I N B) (p : N) (k : I) : B :=
  ⨆ q : Code, ⨆ o : ℕ → I, captures M k (fun i => truth M q (env M p k i o))

structure Logic (M : Universe I N B) (p : N) (E : Type) where
  sat : E → I → I → B
  code : ∀ e k, ∃ (q : Code) (o : ℕ → I), ∀ i, sat e k i = truth M q (env M p k i o)

theorem main :
    (∀ (I : Type) [LinearOrder I] [WellFoundedLT I] (S : Set I),
      ∃ f : Word, ∀ x : I, Holds f x ↔ x ∈ S) ∧
    ∀ (I N B : Type) [LinearOrder I] [CompleteBooleanAlgebra B] (M : Universe I N B)
      (p : N), ∃ k ∈ M.coords, M.support p < k ∧ definable M p k = ⊥ ∧
        ∀ (E : Type) (L : Logic M p E), (⨆ e, captures M k (L.sat e k)) = ⊥ := by
  sorry

end OMA.S_mo_440228
