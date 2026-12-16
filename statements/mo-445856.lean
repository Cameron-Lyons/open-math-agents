import Mathlib.Computability.PartrecCode
import Mathlib.Data.Set.Countable

/-!
# One-point extensions and entailment on a cone

Source: https://mathoverflow.net/questions/445856 (Noah Schweber)
Credit: @Cameron-Lyons

The first conclusion answers the literal question about all countable
omega-models. The others treat the reverse-mathematical convention of
working over RCA₀ throughout, i.e. requiring Turing ideals on the cone.
They give the implications under two different descriptive set theoretic
hypotheses. Regular follows from projective determinacy. Sparse holds
in the constructible universe. These background implications and the
resulting relative consistency interpretation are explained separately.

A real is a binary sequence. Programs on a finite tuple of oracles
enumerate bit reports from finite segments. A program is used only if
every bit has exactly one answer. Besides ordinary programs we include
a convenient equivalent instruction for searching a table in the first
oracle. The extra instruction is itself an oracle computation. Ideal
requires the computable constants and closure under these computations.

The two sorts use separate de Bruijn indices, with default zero or
empty set for unused free places. A closed formula is evaluated at
empty environments. Elementary is the Tarski-Vaught test in the full
structure, with all number parameters allowed. The number sort is fixed.

Two formula abbreviations are useful. test quantifies over real codes
of countable omega-models. The columns of the code are the sets, so for
fixed formulas this is an arithmetic test on the code and the parameter.
span is false off the ideals. On an ideal it asks for generation by one
real together with sets having internal certificates. This is a single
formula. Each derivation in the generated ideal is finite, and the
finitely many sets in a derivation can be coded by finite join in the
ambient ideal. These abbreviations add no expressive power.

On the disjoint union of all finite powers of Cantor space, Many means
comeager, and Smooth means continuous on some comeager subspace.
Regular asks for countably many such functions, including projections,
closed under reindexing and Skolemization with substitutions. Sparse
asks for a total coanalytic cover with a category bound. For any two
Baire measurable names for a real and a certificate, a Baire measurable
challenge forces the possible successes into a countable set off a
meagre exceptional set. Neither hypothesis refers to entailment.
-/

namespace OMA.S_mo_445856

open Encodable (encode)
open Nat.Partrec (Code)

abbrev Tape := ℕ → Bool
abbrev Args := List Tape
abbrev NameFn := Args → Tape
abbrev Program := Bool × ℕ

def blank (b : Bool) : Tape := fun _ => b

def inSet {α : Type} (v : List α) (S : Set α) : Prop := ∀ x ∈ v, x ∈ S

def seg (n : ℕ) (x : Tape) : List Bool := List.ofFn (fun i : Fin n => x i.val)
def cut (n : ℕ) (v : Args) := v.map (seg n)

def report (e : Program) (z : Tape) (v : Args) (i : ℕ) (b : Bool) : Prop :=
  if e.1 then ∃ n, z (encode (e.2,i,b,cut n v)) = true
  else ∃ n t, Code.evaln t (Code.ofNatCode e.2) (encode (i,b,cut n (z::v))) = some 0

noncomputable def result (e : Program) (z : Tape) (v : Args) : Tape := by
  classical
  exact fun i => decide (report e z v i true)

def Total (e : Program) (z : Tape) (v : Args) : Prop :=
  ∀ i b, report e z v i b ↔ result e z v i = b

def Ideal (I : Set Tape) : Prop :=
  (∀ b, blank b ∈ I) ∧
    ∀ (e : Program) (z : Tape), z ∈ I → ∀ v, inSet v I → Total e z v → result e z v ∈ I

def gen (S : Set Tape) : Set Tape := {x | ∀ I, Ideal I → S ⊆ I → x ∈ I}
def extend (M : Set Tape) (r : Tape) := gen (insert r M)

inductive Num where
  | var (i : ℕ)
  | lit (n : ℕ)
  | add (s t : Num)
  | mul (s t : Num)

def Num.val (a : List ℕ) : Num → ℕ
  | .var i => a[i]?.getD 0
  | .lit n => n
  | .add s t => val a s + val a t
  | .mul s t => val a s * val a t

def proj (i : ℕ) (v : Args) : Tape := v[i]?.getD (blank false)

inductive Ar where
  | eq (s t : Num)
  | lt (s t : Num)
  | bit (i : ℕ) (t : Num)
  | neg (p : Ar)
  | and (p q : Ar)
  | ex (p : Ar)

def Ar.holds (v : Args) : Ar → List ℕ → Prop
  | .eq s t, a => s.val a = t.val a
  | .lt s t, a => s.val a < t.val a
  | .bit i t, a => proj i v (t.val a) = true
  | .neg p, a => ¬ holds v p a
  | .and p q, a => holds v p a ∧ holds v q a
  | .ex p, a => ∃ n, holds v p (n :: a)

def check (Q : Ar) (y z w : Tape) : Prop := Q.holds [w,z,y] []
def cert (Q : Ar) (I : Set Tape) : Set Tape :=
  {y | y ∈ I ∧ ∃ z ∈ I, ∀ w ∈ I, check Q y z w}

def columns (c : Tape) : Set Tape := Set.range (fun i j => c (Nat.pair i j))

inductive Fm where
  | ar (p : Ar)
  | neg (p : Fm)
  | and (p q : Fm)
  | exNum (p : Fm)
  | exSet (p : Fm)
  | test (p q : Fm)
  | span (Q : Ar)

def sat : Fm → Set Tape → List ℕ → Args → Prop
  | .ar p, _, a, v => p.holds v a
  | .neg p, I, a, v => ¬ sat p I a v
  | .and p q, I, a, v => sat p I a v ∧ sat q I a v
  | .exNum p, I, a, v => ∃ n, sat p I (n :: a) v
  | .exSet p, I, a, v => ∃ x ∈ I, sat p I a (x :: v)
  | .test p q, I, _, v => ∀ c ∈ I, Ideal (columns c) → proj 0 v ∈ columns c →
      sat p (columns c) [] [] → sat q (columns c) [] []
  | .span Q, I, _, _ => Ideal I ∧ ∃ r ∈ I, I ⊆ extend (cert Q I) r

def Elementary (M : Set Tape) : Prop :=
  ∀ p a v, inSet v M →
    (∃ x, sat p Set.univ a (x :: v)) → ∃ x ∈ M, sat p Set.univ a (x :: v)

def One (p q : Fm) : Prop :=
  ∀ M : Set Tape, M.Countable → Elementary M → ∀ r,
    sat p (extend M r) [] [] → sat q (extend M r) [] []

def Cone (P : Set Tape → Prop) (p q : Fm) : Prop :=
  ∃ z, ∀ I : Set Tape, I.Countable → P I → z ∈ I → sat p I [] [] → sat q I [] []

def Coincide (P : Set Tape → Prop) : Prop := ∀ p q, One p q ↔ Cone P p q

def DenseTest (D : Set Args) : Prop :=
  ∀ (v : Args) (k : ℕ), ∃ w l, cut k w = cut k v ∧ ∀ u, cut l u = cut l w → u ∈ D

def Many (P : Args → Prop) : Prop :=
  ∃ ds : Set (Set Args), ds.Countable ∧ (∀ D ∈ ds, DenseTest D) ∧
    ∀ v, (∀ D ∈ ds, v ∈ D) → P v

def Smooth (f : NameFn) : Prop :=
  ∃ P : Args → Prop, Many P ∧ ∀ v, P v → ∀ i, ∃ k, ∀ w, P w →
    cut k w = cut k v → f w i = f v i

def atArgs (fs : List NameFn) (v : Args) : Args := fs.map (fun f => f v)

def Regular : Prop :=
  ∃ S : Set NameFn, S.Countable ∧ (∀ f ∈ S, Smooth f) ∧ (∀ i, proj i ∈ S) ∧
    (∀ f ∈ S, ∀ is : List ℕ, (fun v => f (is.map (fun i => proj i v))) ∈ S) ∧
    ∀ (p : Fm) (a : List ℕ) (fs : List NameFn), inSet fs S →
      ∃ g ∈ S, ∀ v, (∃ x, sat p Set.univ a (x :: atArgs fs v)) →
        sat p Set.univ a (g v :: atArgs fs v)

def Sparse : Prop :=
  ∃ Q : Ar, (∀ y, ∃ z, ∀ w, check Q y z w) ∧
    ∀ f g : NameFn, Smooth f → Smooth g → ∃ h : NameFn, Smooth h ∧
      ∃ C : Set Tape, C.Countable ∧ Many (fun v => check Q (f v) (g v) (h v) → f v ∈ C)

theorem main : ¬ Coincide (fun _ => True) ∧
    (∀ p q, Cone Ideal p q → One p q) ∧
    (Regular → Coincide Ideal) ∧ (Sparse → ¬ Coincide Ideal) := by
  sorry

end OMA.S_mo_445856
