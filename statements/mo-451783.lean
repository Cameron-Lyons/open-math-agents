import Mathlib.Computability.PartrecCode

/-!
# Effective capture by a single infinitary sentence

Source: https://mathoverflow.net/questions/451783 (Noah Schweber)
Credit: @Cameron-Lyons

A concrete family of sentences suffices. For a computable language
list, uniformly in tuple length, all atomic formulas on the tuple,
with a dummy true test as needed. D v k is the truth value of test k
at tuple v. This also treats function symbols by their atomic graphs.
The theorem works for arbitrary computable tables of this form.

At a node with address p and round n, the formula is a countable
conjunction. It lists the signed atomic diagram on the current
tuple, including equality and all reindexings. For each k with
W (child p k) nonzero it also has the conjunct

  ∃ y ∀ z ⋁ m, [the child formula for the extended tuple].

The new A coordinates are m,n and the corresponding new variables
are z,y. Missing branches are empty conjunctions. Thinness says each
row of the mask is eventually zero. After the first step the row is
fixed and the second address coordinate grows, so this is a
well-founded infinitary sentence, with no free variables at the root.

The formula oracle at a conjunction is presented by W and the finite
header (round, address, paired tuple). This is a labelled-tree coding.
For recoverability, include vacuous padding conjuncts with empty
disjunction as antecedent. Their consequents record these data by
lengths of finite conjunctions and by equalities of bound variables
with themselves, which display the assigned values after substitution.
Conversely finite syntax queries are computable from these data and
the fixed computable source table. The padding is realized by every
index. The designated child slots are the numbers Nat.pair 0 k.
All other slots are diagram or padding slots.

Clause is the realizer recursion for this grammar. At other slots the
program must halt and a false diagram literal is forbidden by Match.
At a child the two successive pairs encode the existential witness and
the selected disjunct, in the order (realizer, choice). The universal
quantifier uses an ordinary program with no oracle. The predicate AtNode
is the least predicate closed under this introduction rule. The
conclusion includes well-foundedness of the recursive calls.
-/

namespace OMA.S_mo_451783

open Nat.Partrec (Code)
open Encodable (encode)

abbrev Diagram := List ℕ → ℕ → Bool
abbrev Tuple := List (ℕ × ℕ)
abbrev Mask := ℕ → ℕ
abbrev State := ℕ × ℕ × ℕ × Tuple

def Iso (A B : Diagram) : Prop :=
  ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧ Function.LeftInverse g f ∧
    Function.RightInverse g f ∧ ∀ v, A v = B (v.map f)

def Match (A B : Diagram) (v : Tuple) : Prop :=
  (∀ x ∈ v, ∀ y ∈ v, (x.1 = y.1 ↔ x.2 = y.2)) ∧
    ∀ w : Tuple, (∀ x ∈ w, x ∈ v) → A (w.map Prod.fst) = B (w.map Prod.snd)

def Thin (W : Mask) : Prop := ∀ r, ∃ N, ∀ k ≥ N, W (Nat.pair r k) = 0

def child (p k : ℕ) := Nat.pair (if p = 0 then k+1 else p.unpair.1) (p+k+1)

def start (e : ℕ) : State := (e,0,0,[])

def branch (u : State) (k : ℕ) := child u.2.2.1 k

def advance (u : State) (k y z c : ℕ) : State :=
  (c.unpair.1, u.2.1+1, branch u k, (c.unpair.2,z) :: (u.2.1,y) :: u.2.2.2)

def seg (W : Mask) (n : ℕ) := (List.range n).map W

def input (u : State) (j : ℕ) (a : List ℕ) :=
  Nat.pair u.2.1 (Nat.pair (encode (u.2.2,j)) (encode a))

def trial (W : Mask) (u : State) (j s : ℕ) : Option ℕ :=
  Code.evaln s.unpair.2 (Code.ofNatCode u.1) (input u j (seg W s.unpair.1))

noncomputable def response (W : Mask) (u : State) (j : ℕ) : Part ℕ :=
  Nat.rfindOpt (trial W u j)

def Clause (A B : Diagram) (W : Mask) (R : State → Prop) (u : State) : Prop :=
  Match A B u.2.2.2 ∧
    ∀ j, ∃ d ∈ response W u j,
      ∀ k, j = Nat.pair 0 k → W (branch u k) ≠ 0 →
        ∀ z, ∃ c ∈ (Code.ofNatCode d.unpair.1).eval z, R (advance u k d.unpair.2 z c)

def Below (W : Mask) (v u : State) : Prop :=
  ∃ k y z c, W (branch u k) ≠ 0 ∧ v = advance u k y z c

def AtNode (A B : Diagram) (W : Mask) (u : State) : Prop :=
  ∀ R : State → Prop, (∀ v, Clause A B W R v → R v) → R u

def Realizes (A B : Diagram) (W : Mask) (e : ℕ) : Prop :=
  AtNode A B W (start e)

theorem main : ∀ A : Diagram, Computable₂ A → ∃ W, Thin W ∧ WellFounded (Below W) ∧
    ∀ B : Diagram, Computable₂ B → ((∃ e, Realizes A B W e) ↔ Iso A B) := by
  sorry

end OMA.S_mo_451783
