import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.Choose

/-!
# A side-by-side model for a well-orderable ultrafilter base

Source: https://mathoverflow.net/questions/264311 (Vladimir Kanovei)
Credit: @Cameron-Lyons

Take L(R) in a single countable support product of Sacks forcings over L.
This gives an alternative to the iterated model in the question. In
particular distinct coordinate reals are mutually nonconstructible.

We prove the forcing assertions in the ground, with I = omega one in CH.
The input Laver is the no independent real theorem for a countable
product of perfect set forcings (Laver's infinite dimensional
Halpern–Läuchli theorem). It is only used for names given by countably
many conditions in total, hence on countably many coordinates. It makes
no mention of ultrafilters or a uniform choice of homogeneous sets.

A name for a real lists, for each bit, conditions asserting membership.
Hit is their downward closure. Decides says that on a whole cone the bit
is true or false, allowing arbitrary names without requiring regularity.
A ground base indexed by I times omega consists of infinite sets, refines
pairs and densely decides every real on one of those sets. This is the
forcing assertion that its upward closure is a free ultrafilter. In
particular it and its indexing in L belong to L(R).

For choice we give a single real name simultaneously selecting witnesses
from any sequence of locally inhabited families of real names. On a dense
set its nth row equals an actual witness at every bit. The code and its
decoding belong to L(R) since it has all reals.

A well-order in L(R) would give ordinal labels on the coordinate reals.
Its defining real parameter has a name on countably many coordinates
locally by Reading. Thus swaps elsewhere preserve the labeling relation.
We prove the stronger obstruction that even one label cannot uniquely
pick a fresh coordinate on any condition. Separate witnesses an actual
incompatible pair of initial segments of the generic reals. See the
accompanying proof for the interpretation in the inner model.
-/

namespace OMA.S_mo_264311

abbrev Word := List Bool

structure Tree where
  nodes : Set Word
  root : [] ∈ nodes
  down : ∀ {u v}, u <+: v → v ∈ nodes → u ∈ nodes
  split : ∀ u ∈ nodes, ∃ v, u <+: v ∧ ∀ b, v ++ [b] ∈ nodes

def full : Tree where
  nodes := Set.univ
  root := trivial
  down := fun _ _ => trivial
  split := fun u _ => ⟨u,List.prefix_refl _,fun _ => trivial⟩

structure Cond (I : Type) where
  tree : I → Tree
  small : {i | tree i ≠ full}.Countable

variable {I : Type}

def Below (p q : Cond I) := ∀ i, (p.tree i).nodes ⊆ (q.tree i).nodes

abbrev Name (I : Type) := ℕ → Set (Cond I)
abbrev Code (I : Type) := ℕ → {A : Set (Cond I) // A.Countable}

def expand (T : Code I) : Name I := fun n => (T n).val

def Hit (X : Name I) (n : ℕ) (p : Cond I) := ∃ r ∈ X n, Below p r

def Decides (X : Name I) (n : ℕ) (p : Cond I) (b : Bool) :=
  ∀ q, Below q p → (Hit X n q ↔ b = true)

def Same (X Y : Name I) (p : Cond I) :=
  ∀ n q b, Below q p → (Decides X n q b ↔ Decides Y n q b)

def Reading (I : Type) := ∀ (X : Name I) p, ∃ q, Below q p ∧
  ∃ T : Code I, ∀ n r, Below r q → ∃ s, Below s r ∧
    ∃ b, Decides X n s b ∧ Decides (expand T) n s b

def Solid (X : Name I) (p : Cond I) (A : Set ℕ) (b : Bool) :=
  ∀ n ∈ A, ∀ r, Below r p → ∀ c, Decides X n r c → c = b

def Laver (I : Type) := ∀ (T : Code I) (p : Cond I) (A : Set ℕ), A.Infinite →
  ∃ q, Below q p ∧ ∃ B ⊆ A, B.Infinite ∧ ∃ b, Solid (expand T) q B b

def Base (U : I × ℕ → Set ℕ) :=
  (∀ j, (U j).Infinite) ∧ (∀ j k, ∃ l, U l ⊆ U j ∧ U l ⊆ U k) ∧
  ∀ (X : Name I) (p : Cond I), ∃ q, Below q p ∧ ∃ j b, Solid X q (U j) b

def row (X : Name I) (n : ℕ) : Name I := fun k => X (Nat.pair n k)

def Selection (I : Type) :=
  ∀ (X : ℕ → Cond I → Name I → Prop) (p : Cond I),
    (∀ n q, Below q p → ∃ r, Below r q ∧ ∃ Y, X n r Y) →
    ∃ Z : Name I, ∀ n q, Below q p → ∃ s, Below s q ∧
      ∃ r Y, Below s r ∧ X n r Y ∧ Same (row Z n) Y s

def Separate (p : Cond I) (i j : I) := ∃ u ∈ (p.tree i).nodes,
  u ∉ (p.tree j).nodes ∧ ∀ v ∈ (p.tree i).nodes, u <+: v ∨ v <+: u

def Symmetric (S : Set I) (D : I → Cond I → Prop) :=
  ∀ i ∉ S, ∀ j ∉ S, i ≠ j → ∀ p, D i p →
    ∀ q, q.tree j = p.tree i → q.tree i = p.tree j →
    (∀ k, k ≠ i → k ≠ j → q.tree k = p.tree k) → D j q

def Obstruction (I : Type) :=
  ∀ (S : Set I), S.Countable → ∀ D, Symmetric S D → ∀ i ∉ S,
    ∀ p, D i p → ∃ j, j ≠ i ∧ ∃ q r, D j q ∧ Below r p ∧ Below r q ∧ Separate r i j

theorem main : ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [Uncountable I],
    (∀ i : I, (Set.Iio i).Countable) → Cardinal.mk I = Cardinal.continuum →
    Laver I → Reading I ∧ Selection I ∧ Obstruction I ∧ ∃ U : I × ℕ → Set ℕ, Base U := by
  sorry

end OMA.S_mo_264311
