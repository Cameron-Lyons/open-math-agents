import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Basic

/-!
# The game of mutually generic filters

Source: https://mathoverflow.net/questions/194526 (skew)
Credit: @Cameron-Lyons

We work in the extension and use the combinatorial presentation of
the forcing. A condition in the dense suborder is a binary rectangle
of countable height. A column is the union of its filter. Genericity
means hitting every dense set from the ground. The parameter K is the
row order omega-one. Data records its regularity, countable initial
segments, and a ground coding of all bounded sets by rows (CH).

Countably closed forcing adds no countable sequences. Thus all words,
bounded sets and ordinals used as parameters are shared. Ground
records the fragment of first-order comprehension used on these
shared objects. In the question take the family of ALL ground tests.
The concrete word operations below are fixed ground functions. The
proof establishes density rather than assuming it for any derived test.

The one-column extension property is the premise stated in the first
paragraph of the question, used only at finite lengths. The conclusion
exhibits a strategy for Player I. It is legal at every generic history
and prevents genericity of the entire countable product.
-/

namespace OMA.S_mo_194526

abbrev Col (K : Type) := K → Bool
abbrev Matrix (K : Type) := ℕ → Col K
abbrev Width := ℕ → Prop

def width (n : ℕ) : Width := fun i => i < n
def full : Width := fun _ => True

structure Data (K : Type) [LinearOrder K] where
  start : K
  above : ∀ f : ℕ → K, ∃ b, ∀ n, f n < b
  number : K → K → ℕ
  unique : ∀ z x y, x ≤ z → y ≤ z → number z x = number z y → x = y
  read : K → Set K
  short : ∀ k, ∃ b, ∀ x ∈ read k, x < b
  codes : ∀ (s : Set K) (b : K), (∀ x ∈ s, x < b) → ∃ k, read k = s

structure Word (K : Type) [LinearOrder K] where
  stop : K
  val : Matrix K
  closed : ∀ i x, stop ≤ x → val i x = false

abbrev Test (K : Type) [LinearOrder K] := Word K → Prop

variable {K : Type} [LinearOrder K]

noncomputable def snap (w : Width) (a : K) (M : Matrix K) : Word K := by
  classical
  exact ⟨a,fun i x => if w i ∧ x < a then M i x else false,by
    intro i x h
    simp [not_lt.mpr h]⟩

def Agree (b : K) (M N : Matrix K) : Prop := ∀ i x, x < b → M i x = N i x

def Dense (w : Width) (D : Test K) : Prop :=
  ∀ M b, ∃ N a, b ≤ a ∧ Agree b M N ∧ D (snap w a N)

def Generic (V : Set (Test K)) (w : Width) (M : Matrix K) : Prop :=
  ∀ D ∈ V, Dense w D → ∃ a, D (snap w a M)

def put (M : Matrix K) (n : ℕ) (f : Col K) : Matrix K :=
  fun i => if i = n then f else M i

def Extensible (V : Set (Test K)) : Prop :=
  ∀ n M, Generic V (width n) M → ∃ f, Generic V (width (n+1)) (put M n f)

def Next (c : Col K) (x z : K) : Prop :=
  x ≤ z ∧ c z = true ∧ ∀ r, x ≤ r → c r = true → z ≤ r

/-- Completed pieces of the nth set below a given bound. Number points
in each interval ending at the next marker without repetitions. -/
def done (d : Data K) (c : Col K) (n : ℕ) (b : K) : Set K :=
  {x | ∃ z, z < b ∧ Next c x z ∧ d.number z x = n}

noncomputable def seed (d : Data K) (M : Matrix K) : Col K := by
  classical
  exact fun x =>
    if ∀ n, ∃ k, k < x ∧ d.read k = done d (M 0) n x then M 1 x else false

noncomputable def imageWord (d : Data K) (p : Word K) : Word K :=
  snap (width 1) p.stop (fun _ => seed d p.val)

/-- Change a specified column at rows in a set, only when column zero
vanishes there. -/
noncomputable def fill (S : Set K) (n : ℕ) (M : Matrix K) : Matrix K := by
  classical
  exact put M n (fun x => if x ∈ S ∧ M 0 x = false then true else M n x)

def small (d : Data K) (k l : K) (flag : Bool) : Set K :=
  {x | x ∈ d.read k ∨ (flag = true ∧ x = l)}

noncomputable def changedWord (d : Data K) (n : ℕ) (k l b : K)
    (flag : Bool) (p : Word K) : Word K :=
  snap (width (n+1)) (min b p.stop) (fill (small d k l flag) n p.val)

/-- A small first-order test language on rows, with a word as input
and one named ground predicate. Row variables are de Bruijn indices.
Reading a word, taking images and restricting bounded changes to a
prefix all use only shared data. -/
inductive Query where
  | lt (i j : ℕ)
  | le (i j : ℕ)
  | within (i : ℕ)
  | one (i : ℕ)
  | zeroEven (i : ℕ)
  | image
  | changed (n k l b : ℕ) (flag : Bool)
  | conj (p q : Query)
  | imp (p q : Query)
  | all (p : Query)
  | ex (p : Query)

def bind (v : ℕ → K) (a : K) : ℕ → K
  | 0 => a
  | i+1 => v i

def eval (d : Data K) (D : Test K) (p : Word K) (v : ℕ → K) : Query → Prop
  | .lt i j => v i < v j
  | .le i j => v i ≤ v j
  | .within i => v i < p.stop
  | .one i => p.val 0 (v i) = true
  | .zeroEven i => ∀ n : ℕ, p.val (2*n) (v i) = false
  | .image => D (imageWord d p)
  | .changed n k l b flag => D (changedWord d n (v k) (v l) (v b) flag p)
  | .conj r s => eval d D p v r ∧ eval d D p v s
  | .imp r s => eval d D p v r → eval d D p v s
  | .all r => ∀ a, eval d D p (bind v a) r
  | .ex r => ∃ a, eval d D p (bind v a) r

def Ground (d : Data K) (V : Set (Test K)) : Prop :=
  (fun _ => True) ∈ V ∧
  ∀ D ∈ V, ∀ (v : ℕ → K) (q : Query), (fun p => eval d D p v q) ∈ V

abbrev Strategy (K : Type) := (n : ℕ) → (Fin (2*n) → Col K) → Col K

def past (M : Matrix K) (n : ℕ) : Fin (2*n) → Col K := fun i => M i.val

def Wins (V : Set (Test K)) (s : Strategy K) : Prop :=
  (∀ n M, Generic V (width (2*n)) M →
    Generic V (width (2*n+1)) (put M (2*n) (s n (past M n)))) ∧
  ∀ M : Matrix K, (∀ n, M (2*n) = s n (past M n)) → ¬Generic V full M

theorem main : ∀ (K : Type) [LinearOrder K] [WellFoundedLT K] (d : Data K)
    (V : Set (Test K)), Ground d V → Extensible V → ∃ s : Strategy K, Wins V s := by
  sorry

end OMA.S_mo_194526
