import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Query about extender embeddings

Source: https://mathoverflow.net/questions/484007 (Rupert)
Credit: @Cameron-Lyons

Negative answer, relative to the existence of an instance with bounded
range. This is a large cardinal hypothesis. For example a single instance
with inaccessible target suffices. Such instances follow from an extendible
cardinal with an inaccessible above it, by restricting an extendibility map
to the rank of the inaccessible. See the accompanying argument.

The theorem gives an exact existence equivalence in the bounded case.
Whenever there is such an embedding, there is one with no extension of the
kind asked for. We may retain any prescribed lower bound t on the critical
point with |t| strictly below the cofinality of the target. In particular
we may retain uncountable target cofinality by taking t = omega. Taking
t = 0 suffices for the original question. The edit mentioning cofinal maps
is treated separately in the written proof.

Use Mathlib's sets, ordinals, ranks and beths. Both languages below are
ordinary finitary first-order membership with equality. For set structures
we name variables from any set I and quantification changes one coordinate.
For the class embedding we use natural-number indices and put the newest
variable in slot zero. Functions representing maps on sets are unrestricted
off their domains. The target M of an extension is transitive. We require
pointwise agreement on the entire given rank and inclusion of the entire
target rank. No closure or correctness about embeddings is imposed on M.

The minimum argument is inspired by J. D. Hamkins's successor-rank example
at https://mathoverflow.net/a/146577. Here the target is a beth fixed point.
-/

namespace OMA.S_mo_484007

open Cardinal ZFSet

abbrev Z := ZFSet.{0}
abbrev O := Ordinal.{0}

inductive Formula (I : Z) where
  | eq (i j : I)
  | mem (i j : I)
  | neg (p : Formula I)
  | conj (p q : Formula I)
  | ex (i : I) (p : Formula I)

noncomputable def write {I : Z} (u : I → Z) (i : I) (x : Z) : I → Z :=
  fun k => @ite Z (k = i) (Classical.propDecidable _) x (u k)

def holds {I : Z} (D : Z) : Formula I → (I → Z) → Prop
  | .eq i j, u => u i = u j
  | .mem i j, u => u i ∈ u j
  | .neg p, u => ¬ holds D p u
  | .conj p q, u => holds D p u ∧ holds D q u
  | .ex i p, u => ∃ x ∈ D, holds D p (write u i x)

def SetElem (D E : Z) (j : Z → Z) :=
  (∀ x ∈ D, j x ∈ E) ∧ ∀ (I : Z) (p : Formula I) (u : I → Z),
    (∀ i, u i ∈ D) → (holds D p u ↔ holds E p (j ∘ u))

inductive Fm where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | neg (p : Fm)
  | conj (p q : Fm)
  | ex (p : Fm)

abbrev Env := ℕ → Z

def push (x : Z) (v : Env) : Env
  | 0 => x
  | i+1 => v i

def val (M : Set Z) : Fm → Env → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => v i ∈ v j
  | .neg p, v => ¬ val M p v
  | .conj p q, v => val M p v ∧ val M q v
  | .ex p, v => ∃ x ∈ M, val M p (push x v)

def Trans (M : Set Z) := ∀ x ∈ M, ∀ y ∈ x, y ∈ M

def ClassElem (M : Set Z) (J : Z → Z) :=
  (∀ x, J x ∈ M) ∧ ∀ (p : Fm) (v : Env), val Set.univ p v ↔ val M p (J ∘ v)

def Extends (a b : O) (j : Z → Z) :=
  ∃ (M : Set Z) (J : Z → Z), Trans M ∧ ClassElem M J ∧
    (∀ x ∈ V_ b, x ∈ M) ∧ (∀ x ∈ V_ a, J x = j x)

def Input (k a b : O) (j : Z → Z) :=
  k < a ∧ SetElem (V_ a) (V_ b) j ∧
    (∃ h : O, a < h ∧ j k.toZFSet = h.toZFSet) ∧ (beth b).ord = b

def Critical (k : O) (j : Z → Z) := ∀ i : O, i < k → j i.toZFSet = i.toZFSet

def Bounded (a b : O) (j : Z → Z) := ∃ c < b, ∀ x ∈ V_ a, j x ∈ V_ c

def Case (t k a b : O) (j : Z → Z) :=
  Input k a b j ∧ Critical k j ∧ t < k ∧ t.card < b.cof ∧ Bounded a b j

theorem main :
    (∀ (k a b : O) (j : Z → Z), Input k a b j →
      (preBeth a < b.cof → Bounded a b j) ∧
      (b.card.IsInaccessible → Bounded a b j)) ∧
    ∀ t : O, (∃ k a b j, Case t k a b j) ↔
      ∃ k a b j, Case t k a b j ∧ ¬ Extends a b j := by
  sorry

end OMA.S_mo_484007
