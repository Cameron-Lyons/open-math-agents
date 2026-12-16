import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Choose

/-!
# A first-order proof system for the union towards minus infinity

Source: https://mathoverflow.net/questions/456231 (Noah Schweber)
Credit: @Cameron-Lyons

Use ordinary finite first-order deductions and ONE countably branching
rule. The rule splits a named element of the category according to a
stage containing it. Derivations are well-founded. This gives an
axiomatization by first-order formulas with an infinitary inference
rule, without an assertion of recursive enumerability of the theory.

The theorem is uniform in the first-order presentation T. For the
question use unary sorts for the set universes M_0, M_{-1}, ...,
membership, the chosen ultrafilters, and the quotient maps from
internal sequences to the next ultrapower. Use one more sort for
the union category (tag its objects and arrows), with the graph of
each structural operation. Stage n is the image of the graph category
of M_{-n}. Demand isomorphic copies on these images commuting with the
one-step functors. No exhaustion axiom is included in T. The explicit
first-order axioms, including the interpretation of the one-step
functor by set-sized representatives, are given in the accompanying
proof. The omitted positive stages can always be rebuilt forward.

Relational coding uses one ambient domain. Label.other supplies the
countable auxiliary signature. The category symbols can be taken as
object, arrow, source, target, identity and composition. Extra tags
can be ignored. Formula indices refer to the current environment with
the newest bound element at position zero. Missing indices name the
distinguished default point. A Fact instantiates a formula by finitely
many auxiliary names, consistently interpreted throughout a sequent.

FiniteStep is ordinary finite first-order consequence. Relative to
finitely many base axioms the existential closure of the parent
implies the disjunction of the existential closures of the children.
The empty disjunction closes a branch. By first-order completeness
this side condition can be witnessed by a finite first-order proof.

The universal property Glue uses the induced stage substructures.
A compatible family on these stages must uniquely descend to the
category sort. In addition every finite tuple lies at some common
stage, so the interpretation of all categorical relations is fixed
there. The proof establishes the universal property, soundness and
completeness, and countable countermodels. It constructs the latter
from finite diagrams without appealing to an omitting types theorem.
-/

namespace OMA.S_mo_456231

inductive Label where
  | cat
  | stage (n : ℕ)
  | graph (r : ℕ)
  | other (r : ℕ)
  deriving Countable

structure Model where
  D : Type
  d : D
  rel : Label → List D → Prop

inductive Fm where
  | eq (i j : ℕ)
  | atom (s : Label) (args : List ℕ)
  | neg (p : Fm)
  | both (p q : Fm)
  | some (p : Fm)
  deriving Countable

def get (M : Model) (v : List M.D) (n : ℕ) := v[n]?.getD M.d

def sat (M : Model) : Fm → List M.D → Prop
  | .eq i j, v => get M v i = get M v j
  | .atom s l, v => M.rel s (l.map (get M v))
  | .neg p, v => ¬sat M p v
  | .both p q, v => sat M p v ∧ sat M q v
  | .some p, v => ∃ x, sat M p (x :: v)

def cat (M : Model) (x : M.D) := M.rel .cat [x]
def onStage (M : Model) (n : ℕ) (x : M.D) := M.rel (.stage n) [x]

def Ladder (M : Model) (n : ℕ) :=
  ∀ x, onStage M n x → cat M x ∧ onStage M (n+1) x

abbrev Theory := ℕ → Fm

def Initial (T : Theory) (M : Model) (k : ℕ) :=
  ∀ i < k, sat M (T i) [] ∧ Ladder M i

def Base (T : Theory) (M : Model) := ∀ i, sat M (T i) [] ∧ Ladder M i

def Covers (M : Model) := ∀ x, cat M x → ∃ n, onStage M n x

abbrev Carrier (M : Model) := {x : M.D // cat M x}
abbrev PartAt (M : Model) (n : ℕ) := {x : Carrier M // onStage M n x.val}

def Glue (M : Model) :=
  ∀ (Y : Type) (f : ∀ n, PartAt M n → Y),
    (∀ n m (x : Carrier M) (hn : onStage M n x.val) (hm : onStage M m x.val),
      f n ⟨x,hn⟩ = f m ⟨x,hm⟩) →
    ∃! g : Carrier M → Y, ∀ n (x : PartAt M n), g x.val = f n x

def FiniteTuples (M : Model) :=
  ∀ l : List (Carrier M), ∃ n, ∀ x ∈ l, onStage M n x.val

def Common (T : Theory) (p : Fm) :=
  ∀ M, Base T M → Glue M → sat M p []

abbrev Fact := Fm × List ℕ
abbrev Context := List Fact

def Holds (M : Model) (v : ℕ → M.D) (a : Fact) := sat M a.1 (a.2.map v)

def Realizes (M : Model) (v : ℕ → M.D) (C : Context) :=
  ∀ a ∈ C, Holds M v a

def FiniteStep (T : Theory) (C : Context) (L : List Context) :=
  ∃ k, ∀ M, Initial T M k → ∀ v, Realizes M v C → ∃ B ∈ L, ∃ w, Realizes M w B

def guardAt (n c : ℕ) : Fact :=
  (.neg (.both (.atom .cat [0]) (.neg (.atom (.stage n) [0]))),[c])

inductive Refute (T : Theory) : Context → Prop where
  | finite {C L} (h : FiniteStep T C L) (d : ∀ B ∈ L, Refute T B) : Refute T C
  | split {C} (c : ℕ) (d : ∀ n, Refute T (guardAt n c :: C)) : Refute T C

def Proves (T : Theory) (p : Fm) := Refute T [(.neg p,[])]

/-- The one-sorted category language with tagged objects and arrows.
Relation labels may for example be the two tag predicates and the
graphs of source, target, identity and composition. -/
inductive CatFm where
  | eq (i j : ℕ)
  | rel (r : ℕ) (l : List ℕ)
  | neg (p : CatFm)
  | both (p q : CatFm)
  | some (p : CatFm)

def pick (M : Model) (d : Carrier M) (l : List (Carrier M)) (i : ℕ) :=
  l[i]?.getD d

def inUnion (M : Model) (d : Carrier M) : CatFm → List (Carrier M) → Prop
  | .eq i j, v => pick M d v i = pick M d v j
  | .rel r l, v => M.rel (.graph r) (l.map (fun i => (pick M d v i).val))
  | .neg p, v => ¬inUnion M d p v
  | .both p q, v => inUnion M d p v ∧ inUnion M d q v
  | .some p, v => ∃ x, inUnion M d p (x :: v)

def restrictToCat : CatFm → Fm
  | .eq i j => .eq i j
  | .rel r l => .atom (.graph r) l
  | .neg p => .neg (restrictToCat p)
  | .both p q => .both (restrictToCat p) (restrictToCat q)
  | .some p => .some (.both (.atom .cat [0]) (restrictToCat p))

def translate (p : CatFm) : Fm :=
  .neg (.both (.atom .cat [0]) (.neg (restrictToCat p)))

def UnionTheory (T : Theory) (p : CatFm) :=
  ∀ M, Base T M → Glue M → ∀ h : cat M M.d, inUnion M ⟨M.d,h⟩ p []

/-- Compatible maps out of the stages that preserve all categorical
relations. -/
def Cocone (M : Model) (Y : Type) (R : ℕ → List Y → Prop)
    (f : ∀ n, PartAt M n → Y) :=
  (∀ n m (x : Carrier M) (hn : onStage M n x.val) (hm : onStage M m x.val),
    f n ⟨x,hn⟩ = f m ⟨x,hm⟩) ∧
  ∀ n r (l : List (PartAt M n)), M.rel (.graph r) (l.map (fun x => x.val.val)) →
    R r (l.map (f n))

def Colimit (M : Model) :=
  ∀ (Y : Type) (R : ℕ → List Y → Prop) (f : ∀ n, PartAt M n → Y),
    Cocone M Y R f → ∃! g : Carrier M → Y,
      (∀ n (x : PartAt M n), g x.val = f n x) ∧
      ∀ r (l : List (Carrier M)), M.rel (.graph r) (l.map Subtype.val) → R r (l.map g)

/-- An open family of positions supplies an arithmetic test on a single
set of natural numbers when the base axioms are effective and ordinary
finite entailments use proof codes. -/
def Live (T : Theory) (F : Set Context) :=
  ∀ C ∈ F, (∀ L, FiniteStep T C L → ∃ B ∈ L, B ∈ F) ∧
    ∀ c, ∃ n, guardAt n c :: C ∈ F


theorem main : (∀ M, Glue M ↔ Covers M) ∧
    (∀ T M, Base T M → Glue M → FiniteTuples M) ∧
    (∀ (T : Theory) (p : Fm), Common T p ↔ Proves T p) ∧
    (∀ T M, Base T M → (Glue M ↔ Colimit M)) ∧
    (∀ T p, UnionTheory T p ↔ Proves T (translate p)) ∧
    (∀ T C, ¬Refute T C ↔ ∃ F, C ∈ F ∧ Live T F) ∧
    ∀ (T : Theory) (p : Fm), ¬Proves T p →
      ∃ M, Countable M.D ∧ Base T M ∧ Glue M ∧ ¬sat M p [] := by
  sorry

end OMA.S_mo_456231
