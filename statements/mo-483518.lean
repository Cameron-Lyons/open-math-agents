import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Instances.Discrete

/-!
# A four-quantifier sentence independent of ZF

Source: https://mathoverflow.net/questions/483518 (Pedro Sánchez Terraf)
Credit: @Cameron-Lyons

Yes. The quantifiers are exactly all x, some y, all z, some w.
Only membership and Boolean connectives occur in the matrix.
Every set x either has a membership-maximal element or can be
two-colored so that each z in x belongs to some w in x of the
opposite color. Membership in y supplies the color. In the first
case take y in x, in the second mark the coloring by putting x in y.

The first part uses choice to color the functional graph obtained
by keeping one outgoing edge per vertex. The second part constructs
a specific set x. Its membership graph reads a binary stream, one
bit at a time, with one edge for true and two for false. A coloring
induces a parity function, changing value under every one-bit flip.
The proof shows directly that its true set lacks the Baire property.

Use Mathlib's ZFSet as the ambient universe. Relativize the literal
sentence to a class D. The negative result only needs transitivity,
the specific graph in D and the Baire property for the indicated
traces. It also gives an obstruction using bit flips alone. In a
model of ZF + DC where all sets of reals have the Baire property,
the graph is constructed by ordinary recursion on the natural
numbers and the trace by separation. All the negative reasoning
works there. The relative consistency theorem for this background
is external, as explained in the accompanying proof, which also
gives a direct Cohen extension argument for the parity obstruction.
-/

namespace OMA.S_mo_483518

abbrev U := ZFSet.{0}

inductive Var where
  | x | y | z | w
  deriving DecidableEq

inductive Fm where
  | mem (i j : Var)
  | neg (a : Fm)
  | conj (a b : Fm)
  | disj (a b : Fm)
  | all (i : Var) (a : Fm)
  | some (i : Var) (a : Fm)

def quantifiers : Fm → ℕ
  | .mem .. => 0
  | .neg a => quantifiers a
  | .conj a b | .disj a b => quantifiers a + quantifiers b
  | .all _ a | .some _ a => quantifiers a + 1

def eval (D : Set U) : Fm → (Var → U) → Prop
  | .mem i j, s => s i ∈ s j
  | .neg a, s => ¬eval D a s
  | .conj a b, s => eval D a s ∧ eval D b s
  | .disj a b, s => eval D a s ∨ eval D b s
  | .all i a, s => ∀ u ∈ D, eval D a (Function.update s i u)
  | .some i a, s => ∃ u ∈ D, eval D a (Function.update s i u)

def sentence : Fm :=
  .all .x (.some .y (.all .z (.some .w
    (.disj (.neg (.mem .z .x))
      (.disj
        (.conj (.mem .y .x) (.neg (.mem .y .z)))
        (.conj (.neg (.mem .y .x))
          (.conj (.mem .w .x)
            (.conj (.mem .z .w)
              (.disj
                (.conj (.mem .z .y) (.neg (.mem .w .y)))
                (.conj (.neg (.mem .z .y)) (.mem .w .y)))))))))))

abbrev Ray := ℕ → Bool

def flip (n : ℕ) (s : Ray) : Ray :=
  fun i => if i = n then !(s i) else s i

def Parity (S : Set Ray) := ∀ s n, flip n s ∈ S ↔ s ∉ S

def Trans (D : Set U) := ∀ x ∈ D, ∀ y : U, y ∈ x → y ∈ D

def trace (v : Ray → U) (y : U) : Set Ray := {s | v s ∈ y}

inductive Vertex where
  | main (n : ℕ) (s : Ray)
  | extra (n : ℕ) (s : Ray)

def tail (s : Ray) : Ray := fun n => s (n+1)

def step : Vertex → Vertex
  | .main n s => if s 0 then .main (n+1) (tail s) else .extra n (tail s)
  | .extra n s => .main (n+1) s

def level : Vertex → ℕ
  | .main n _ => 2*n
  | .extra n _ => 2*n+1

def num : ℕ → U
  | 0 => ∅
  | n+1 => {num n}

noncomputable def stream (s : Ray) : U :=
  ZFSet.range fun i : {n // s n = true} => num i.val

noncomputable def label : Vertex → U
  | .main n s => ZFSet.pair (num (2*n)) (stream s)
  | .extra n s => ZFSet.pair (num (2*n+1)) (stream s)

noncomputable def labels : U := ZFSet.range label

noncomputable def tag (v : Vertex) : U := {labels,label v}

noncomputable def node (v : Vertex) : U :=
  insert (tag v) (ZFSet.range fun a : {u // step u = v} => node a.val)
termination_by level v
decreasing_by
  rcases a with ⟨u,rfl⟩
  change level u < level (step u)
  cases u with
  | main n s => cases h : s 0 <;> simp [step,h,level]
  | extra n s => simp [level,step]; omega

noncomputable def graph : U := ZFSet.range node

noncomputable def start (s : Ray) : U := node (.main 0 s)

theorem main :
    quantifiers sentence = 4 ∧
    (∀ a, eval Set.univ sentence a) ∧
    Function.Injective node ∧
    (∀ u v, node u ∈ node v ↔ step u = v) ∧
    (∀ s, start s ∈ graph) ∧
    (∀ z : U, z ∈ graph → ∃! w : U, w ∈ graph ∧ z ∈ w) ∧
    (∀ S, Parity S → ¬BaireMeasurableSet S) ∧
    ∀ D : Set U, Trans D → graph ∈ D →
      ((∀ a, eval D sentence a → ∃ y ∈ D, Parity (trace start y)) ∧
       ((∀ y ∈ D, BaireMeasurableSet (trace start y)) → ∀ a, ¬eval D sentence a)) := by
  sorry

end OMA.S_mo_483518
