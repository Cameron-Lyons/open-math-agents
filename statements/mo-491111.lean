import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find

/-!
# Cardinal representatives and a group-theoretic choice principle

Source: https://mathoverflow.net/questions/491111 (LYS)
Credit: @Cameron-Lyons

A class of cardinal representatives exists if and only if there
is a class of representatives for isomorphism of abstract full
symmetric groups on infinite sets. The groups come without an
action, a point set, or designated transpositions. Equality of
outputs is literal on both sides. The class of representatives
can equivalently be given by the function sending each object
to the unique representative of its class.

Use one universe of sets. Class assignments are functions over
that universe. Well-formed inputs to group choice are exactly
the tables isomorphic to some full permutation group on an
infinite set. No algebraic assumptions are needed for the other
inputs. Infinitude means absence of a bijection with a finite
ordinal, including possible Dedekind-finite examples.

Use classical decidability of propositions and formation of
functions from single-valued total relations. Both are ZF rules.
The proof reconstructs points via families of transpositions
described from noncommuting pairs. See also
https://mathoverflow.net/a/282390 for reconstruction in ZF.
-/

namespace OMA.S_mo_491111

def Logic := ∀ p : Prop, Decidable p

def UniqueValues := ∀ (I J : Type) (p : I → J → Prop),
  (∀ i, ∃! j, p i j) → ∃ f : I → J, ∀ i, p i (f i)

def Same (X Y : Type) := Nonempty (X ≃ Y)

def Small (X : Type) := ∃ n : ℕ, Same X (Fin n)

def Representatives : Prop :=
  ∃ R : Type → Type, (∀ X, Same X (R X)) ∧
    ∀ X Y, Same X Y → R X = R Y

structure Table where
  D : Type
  unit : D
  op : D → D → D

def full (X : Type) : Table := ⟨Equiv.Perm X,1,(· * ·)⟩

structure Iso (G H : Table) where
  iso : G.D ≃ H.D
  unit : iso G.unit = H.unit
  op : ∀ p q, iso (G.op p q) = H.op (iso p) (iso q)

def Symmetric (G : Table) := ∃ X : Type, ¬ Small X ∧ Nonempty (Iso (full X) G)

def GroupChoice : Prop :=
  ∃ R : Table → Table, (∀ G, Symmetric G → Nonempty (Iso G (R G))) ∧
    ∀ G H, Symmetric G → Symmetric H → Nonempty (Iso G H) → R G = R H

theorem main : Logic → UniqueValues → (Representatives ↔ GroupChoice) := by
  sorry

end OMA.S_mo_491111
