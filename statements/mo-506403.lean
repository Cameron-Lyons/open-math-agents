import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-!
# Initial segments of uncountable models of PA

Source: https://mathoverflow.net/questions/506403 (Holo)
Credit: @Cameron-Lyons

The full question has a negative answer. There is a cofinal extension
of a nonstandard prime model of PA with no proper initial
segment admitting an elementary embedding into it. The construction
uses finite cyclic groups and the method of thinning a family of Skolem
generators from Xuanheng Zhao's Order-types of uncountable models of
Peano arithmetic, section 5. For each fixed finite level the answer
is positive, even with elementary equivalence of the cut.

The formal result is relative to arithmetic background facts.
PrimeArithmetic supplies local rules for positive internal densities
and elementary limits of bounded words. Its interpretation uses one
true counting sentence in a nonstandard prime model, as explained in
the accompanying proof. The counting result Rejectable laws is proved
here over ordinary finite objects. The construction of the forest, the
category argument (including the needed analytic projection theorem),
the thinning and the contradiction for elementary embeddings are all
part of the proof. For finite levels the inputs are bounded collection,
the countable cut theorem and Gaifman splitting. The hierarchy uses
blocks with bounded quantifiers allowed at each level. Proper initial
segments are understood throughout.
-/

namespace OMA.S_mo_506403

open scoped BigOperators Classical

noncomputable def loss (p : Prop) : ℚ := if p then 0 else 1

section
variable {G H S : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype S]

/-- Fresh samples are independent even at repeated inputs. -/
noncomputable def addLoss (F : G → S → H) : ℚ :=
  𝔼 x, 𝔼 i, 𝔼 y, 𝔼 j, 𝔼 k, loss (F x i + F y j = F (x+y) k)

noncomputable def stepLoss (F : G → S → H) (e : G) (u : H) : ℚ :=
  𝔼 x, 𝔼 i, 𝔼 j, loss (F x i + u = F (x+e) j)

end

def FiniteTest : Prop :=
  ∀ {G H S : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype S] [Nonempty S]
    (F : G → S → H) (e : G) (u : H), (∀ f : G →+ H, f e ≠ u) →
      1/6 ≤ addLoss F ∨ 1/6 ≤ stepLoss F e u

section
variable {J U Z G : Type} [Fintype J] [Fintype U] [Fintype Z] [Fintype G]

/-- Centered conditional means of a function on independent uniform
coordinates. The equations only ask for tests against a single coordinate
and pairs of coordinates. -/
def Independent (x : J → Z → G) :=
  (∀ i (f : G → ℚ), (𝔼 z, f (x i z)) = 𝔼 a, f a) ∧
  ∀ i j, i ≠ j → ∀ f g : G → ℚ,
    (𝔼 z, f (x i z) * g (x j z)) = (𝔼 a, f a) * (𝔼 a, g a)

def SectionMeans (x : J → Z → G) (C : Z → ℚ) (p : J → G → ℚ) :=
  ∀ i (f : G → ℚ), (𝔼 z, C z * f (x i z)) = 𝔼 a, p i a * f a

noncomputable def spread (c : ℚ) (p : G → ℚ) : ℚ :=
  𝔼 a, (p a - c)^2

end

def SpreadBound : Prop :=
  ∀ {J U Z G : Type} [Fintype J] [Fintype U] [Fintype Z] [Fintype G] [Nonempty U]
    [Nonempty G] [Nonempty Z] (x : J → Z → G) (C : U → Z → ℚ) (p : U → J → G → ℚ),
    Independent x → (∀ u z, C u z = 0 ∨ C u z = 1) →
    (∀ u, SectionMeans x (C u) (p u)) →
    ∑ i, (𝔼 u, spread (𝔼 z, C u z) (p u i)) ≤ 1

section
variable {G H S : Type} [AddCommGroup G] [AddCommGroup H] [Fintype S]

noncomputable def mass (F : G → S → H) (e : G) (u : H) (p : G → ℚ) (a b : G) : ℚ :=
  (p a * p b * p (a+b) * p (a+e)) *
    (𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, loss (F a i + F b j = F (a+b) k ∧ F a i + u = F (a+e) l))

end

/-- The expected mass that remains after four copies have each been
restricted to the allowed section and a violation has been imposed. -/
def SplitBound : Prop :=
  ∀ {G H S : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype S] [Nonempty S]
    (F : G → S → H) (e : G) (u : H), (∀ f : G →+ H, f e ≠ u) →
    ∀ (p : G → ℚ) (m : ℚ), 0 ≤ m → m ≤ 1 → (∀ a, 0 ≤ p a) →
      m^4 / 96 ≤ (𝔼 a, 𝔼 b, mass F e u p a b) + 4 * spread m p

def Selection : Prop :=
  ∀ {J U Z G : Type} [Fintype J] [Fintype U] [Fintype Z] [Fintype G]
    [Nonempty U] [Nonempty G] [Nonempty Z]
    (x : J → Z → G) (C : U → Z → ℚ) (p : U → J → G → ℚ)
    (cost : J → G → G → U → ℚ) (d : ℚ),
    Independent x → (∀ u z, C u z = 0 ∨ C u z = 1) →
    (∀ u, SectionMeans x (C u) (p u)) →
    (∀ i u, (𝔼 z, C u z)^4 / 96 ≤
      (𝔼 a, 𝔼 b, cost i a b u) + 4 * spread (𝔼 z, C u z) (p u i)) →
    0 < d → d ≤ (𝔼 u, 𝔼 z, C u z) → 4 < (Fintype.card J : ℚ) * (d^4 / 3072) →
    ∃ i a b, d^4 / 3072 ≤ 𝔼 u, cost i a b u

/-! Arithmetic on a common ambient order. We use the definitional
expansion by powers, remainder and the standard indexed digits of
a word of length b to base b, read most significant first. -/

structure Arithmetic (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  pow : A → A → A
  rem : A → A → A
  digit : A → A → ℕ → A

inductive Tm where
  | var (n : ℕ)
  | zero
  | one
  | add (a b : Tm)
  | mul (a b : Tm)
  | pow (a b : Tm)
  | rem (a b : Tm)
  | digit (b w : Tm) (n : ℕ)

inductive Fm where
  | eq (a b : Tm)
  | lt (a b : Tm)
  | neg (p : Fm)
  | both (p q : Fm)
  | ex (p : Fm)

variable {A : Type}

def val (L : Arithmetic A) (v : ℕ → A) : Tm → A
  | .var n => v n
  | .zero => L.zero
  | .one => L.one
  | .add a b => L.add (val L v a) (val L v b)
  | .mul a b => L.mul (val L v a) (val L v b)
  | .pow a b => L.pow (val L v a) (val L v b)
  | .rem a b => L.rem (val L v a) (val L v b)
  | .digit b w n => L.digit (val L v b) (val L v w) n

def push (x : A) (v : ℕ → A) : ℕ → A
  | 0 => x
  | n+1 => v n

variable [LinearOrder A]

def holds (L : Arithmetic A) (M : Set A) : Fm → (ℕ → A) → Prop
  | .eq a b, v => val L v a = val L v b
  | .lt a b, v => val L v a < val L v b
  | .neg p, v => ¬ holds L M p v
  | .both p q, v => holds L M p v ∧ holds L M q v
  | .ex p, v => ∃ x ∈ M, holds L M p (push x v)

def closed (L : Arithmetic A) (M : Set A) :=
  L.zero ∈ M ∧ L.one ∈ M ∧ ∀ x ∈ M, ∀ y ∈ M,
    L.add x y ∈ M ∧ L.mul x y ∈ M ∧ L.pow x y ∈ M ∧ L.rem x y ∈ M ∧ ∀ n, L.digit x y n ∈ M

def peano (L : Arithmetic A) (M : Set A) :=
  closed L M ∧
  (∀ x ∈ M, L.add x L.one ≠ L.zero ∧ L.add x L.zero = x ∧ L.mul x L.zero = L.zero ∧
    ∀ y ∈ M, (L.add x L.one = L.add y L.one → x = y) ∧
      L.add x (L.add y L.one) = L.add (L.add x y) L.one ∧
      L.mul x (L.add y L.one) = L.add (L.mul x y) x ∧
      (x < y ↔ ∃ z ∈ M, L.add x (L.add z L.one) = y)) ∧
  ∀ p v, (∀ n, v n ∈ M) → holds L M p (push L.zero v) →
    (∀ x ∈ M, holds L M p (push x v) → holds L M p (push (L.add x L.one) v)) →
      ∀ x ∈ M, holds L M p (push x v)

def elementary (L : Arithmetic A) (K M : Set A) (f : A → A) :=
  Set.MapsTo f K M ∧ ∀ p v, (∀ n, v n ∈ K) →
    (holds L K p v ↔ holds L M p (f ∘ v))

def properCut (L : Arithmetic A) (K M : Set A) :=
  K ⊆ M ∧ (∃ x ∈ M, x ∉ K) ∧ (∀ x ∈ K, ∀ y ∈ M, y ≤ x → y ∈ K) ∧ closed L K

def noEmbedding (L : Arithmetic A) (M : Set A) :=
  ∀ (K : Set A), properCut L K M → ∀ f, ¬ elementary L K M f

def numeral (L : Arithmetic A) : ℕ → A
  | 0 => L.zero
  | n+1 => L.add (numeral L n) L.one

def large (L : Arithmetic A) (d : A) := ∀ n, numeral L n < d

def denseSize (L : Arithmetic A) (M : Set A) :=
  Cardinal.mk M = Cardinal.continuum ∧
    ∀ a ∈ M, ∀ b ∈ M, (∀ n, L.add a (numeral L n) < b) →
      Cardinal.mk {x : A // x ∈ M ∧ a < x ∧ x < b} = Cardinal.continuum

def inTheory (L : Arithmetic A) (K M : Set A) :=
  ∀ p, holds L K p (fun _ => L.zero) ↔ holds L M p (fun _ => L.zero)

def usual (L : Arithmetic A) (M : Set A) :=
  ∀ b ∈ M, L.pow b L.zero = L.one ∧
    ∀ w ∈ M, L.pow b (L.add w L.one) = L.mul (L.pow b w) b ∧
      (b = L.zero → L.rem w b = w) ∧
      (b ≠ L.zero → L.rem w b < b ∧ ∃ q ∈ M, L.add (L.mul q b) (L.rem w b) = w) ∧
      ∀ n, (b < numeral L (n+1) → L.digit b w n = L.zero) ∧
        ∀ e ∈ M, L.add e (numeral L (n+1)) = b →
          ∀ q ∈ M, L.mul q (L.pow b e) ≤ w → w < L.mul (L.add q L.one) (L.pow b e) →
            L.digit b w n = L.rem q b

/-- A countable family of cyclic alphabets. Symbol indices are external
naturals. The alphabets represented inside the prime model are internally
finite, of size N = B! in the application. The target Y is N+1. -/
structure Bases (A : Type) where
  B : ℕ → A
  Y : ℕ → A
  sym : ℕ → ℕ → A
  plus : ℕ → ℕ → ℕ → ℕ
  unit : ℕ → ℕ

def modAdd (L : Arithmetic A) (d a b : A) := L.rem (L.add a b) d

def respects (L : Arithmetic A) (b : Bases A) (l : ℕ) (g : ℕ → A) :=
  g (b.unit l) = L.one ∧
    ∀ i j, g (b.plus l i j) = modAdd L (b.Y l) (g i) (g j)

def matchesWord (L : Arithmetic A) (Y : A) (r : ℕ → ℕ) (g : ℕ → A) (w : A) :=
  w < L.pow Y Y ∧ ∀ n, L.digit Y w n = g (r n)

/-- Consequences of factorial divisibility, and definable elements
witnessing arbitrarily large bounds. -/
def arithmeticData (L : Arithmetic A) (M : Set A) (b : Bases A) :=
  (∀ x ∈ M, ∃ l, b.B l ∈ M ∧ x ≤ b.B l) ∧
  ∀ l, large L (b.Y l) ∧ b.Y l ∈ M ∧
    (∃ p, ∀ x ∈ M, holds L M p (push x (fun _ => L.zero)) ↔ x = b.Y l) ∧
    ∀ d ∈ M, large L d → d ≤ b.B l →
      (∀ i, L.rem (b.sym l i) d ∈ M ∧ L.rem (b.sym l i) d < d) ∧
      L.rem (b.sym l (b.unit l)) d = L.one ∧
      ∀ i j, L.rem (b.sym l (b.plus l i j)) d =
        modAdd L d (L.rem (b.sym l i) d) (L.rem (b.sym l j) d)

def projects (L : Arithmetic A) (M : Set A) (b : Bases A) (l : ℕ) (r : ℕ → ℕ) :=
  ∀ d ∈ M, large L d → d ≤ b.B l →
    ∃ z ∈ M, z < L.pow d d ∧ ∀ n, L.digit d z n = L.rem (b.sym l (r n)) d


def liftVar : Tm → Tm
  | .var n => .var (n+1)
  | .zero => .zero
  | .one => .one
  | .add x y => .add (liftVar x) (liftVar y)
  | .mul x y => .mul (liftVar x) (liftVar y)
  | .pow x y => .pow (liftVar x) (liftVar y)
  | .rem x y => .rem (liftVar x) (liftVar y)
  | .digit x y n => .digit (liftVar x) (liftVar y) n


/-- A signed arithmetical hierarchy. True allows an existential
block, false a universal block. Bounded quantifiers cost nothing. -/
inductive Low : ℕ → Bool → Fm → Prop
  | eq {n s} (a b) : Low n s (.eq a b)
  | lt {n s} (a b) : Low n s (.lt a b)
  | neg {n s p} : Low n (!s) p → Low n s (.neg p)
  | both {n s p q} : Low n s p → Low n s q → Low n s (.both p q)
  | block {n p} : Low (n+1) true p → Low (n+1) true (.ex p)
  | bound {n s p} (t : Tm) : Low n s p →
      Low n s (.ex (.both (.lt (.var 0) (liftVar t)) p))
  | up {n s t p} : Low n s p → Low (n+1) t p

def agrees (L : Arithmetic A) (K M : Set A) (n : ℕ) :=
  ∀ s p, Low n s p → ∀ v, (∀ i, v i ∈ K) → (holds L K p v ↔ holds L M p v)

def below (M K : Set A) := {x ∈ M | ∃ b ∈ K, x ≤ b}

/-- Uniform bounds on witnesses over boxes. The precise finite
overhead in the level of the formula giving the bound is immaterial. -/
def CollectionGraphs (L : Arithmetic A) (M : Set A) :=
  ∀ n, ∃ k, ∀ s p, Low n s (.ex p) → ∃ q, Low k true q ∧ Low k true (.ex q) ∧
    (∀ b ∈ M, holds L M (.ex q) (push b fun _ => L.zero)) ∧
      ∀ b ∈ M, ∀ c ∈ M, holds L M q (push c (push b fun _ => L.zero)) →
        ∀ v, (∀ i, v i ∈ M ∧ v i ≤ b) → holds L M (.ex p) v →
          ∃ y ∈ M, y ≤ c ∧ holds L M p (push y v)

/-- Countable elementary substructure and the countable initial
self-embedding theorem at a prescribed finite level. -/
def CountableCuts (L : Arithmetic A) (M : Set A) :=
  ∀ a ∈ M, ∀ k, ∃ N K, N.Countable ∧ elementary L N M id ∧ a ∈ K ∧
    properCut L K N ∧ peano L K ∧ inTheory L K N ∧ agrees L K N k

def Splitting (L : Arithmetic A) (M : Set A) :=
  ∀ K, K ⊆ M → peano L K → elementary L K (below M K) id ∧ closed L (below M K)

def finiteLevels (L : Arithmetic A) (M : Set A) :=
  ∀ n, ∀ a ∈ M, ∃ I, a ∈ I ∧ properCut L I M ∧ inTheory L I M ∧ agrees L I M n



/-! Uniform tests on four outputs. The test is finite syntax, so
one fixed test, with all instances quantified, can be interpreted
in arithmetic by a single sentence. -/

inductive Letter where
  | a | b | c | d | unit
  | add (x y : Letter)

inductive Test where
  | eq (x y : Letter)
  | both (p q : Test)
  | neg (p : Test)

def value {H : Type} (op : H → H → H) (e a b c d : H) : Letter → H
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .unit => e
  | .add x y => op (value op e a b c d x) (value op e a b c d y)

def accepts {H : Type} (op : H → H → H) (e a b c d : H) : Test → Prop
  | .eq x y => value op e a b c d x = value op e a b c d y
  | .both p q => accepts op e a b c d p ∧ accepts op e a b c d q
  | .neg p => ¬accepts op e a b c d p

def laws : Test := .both (.eq (.add .a .b) .c) (.eq (.add .a .unit) .d)

noncomputable def survive {m : ℕ} {S : Type} [Fintype S] (t : Test)
    (F : ZMod m → S → ZMod (m+1)) (p : ZMod m → ℚ) (a b : ZMod m) : ℚ :=
  (p a * p b * p (a+b) * p (a+1)) *
    (𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, loss (accepts (· + ·) 1 (F a i) (F b j) (F (a+b) k) (F (a+1) l) t))

/-- Uniform positive remaining density after requiring rejection
of a test on the four copies in a common fresh coordinate. -/
def Rejectable (t : Test) :=
  ∀ {m : ℕ} [NeZero m] {J U Z S : Type} [Fintype J] [Fintype U] [Fintype Z] [Fintype S]
    [Nonempty U] [Nonempty Z] [Nonempty S]
    (x : J → Z → ZMod m) (C : U → Z → ℚ) (p : U → J → ZMod m → ℚ)
    (F : J → U → ZMod m → S → ZMod (m+1)) (d : ℚ),
    Independent x → (∀ u z, C u z = 0 ∨ C u z = 1) →
    (∀ u, SectionMeans x (C u) (p u)) → (∀ u i a, 0 ≤ p u i a) →
    0 < d → d ≤ (𝔼 u, 𝔼 z, C u z) → 4 < (Fintype.card J : ℚ) * (d^4 / 3072) →
    ∃ i a b, d^4 / 3072 ≤ 𝔼 u, survive t (F i u) (p u i) a b


abbrev Tape := ℕ → Bool
abbrev Args := List Tape

def blank (b : Bool) : Tape := fun _ => b

def inSet {α : Type} (v : List α) (S : Set α) : Prop := ∀ x ∈ v, x ∈ S

def seg (n : ℕ) (x : Tape) : List Bool := List.ofFn (fun i : Fin n => x i.val)
def cut (n : ℕ) (v : Args) := v.map (seg n)

def DenseTest (D : Set Args) : Prop :=
  ∀ (v : Args) (k : ℕ), ∃ w l, cut k w = cut k v ∧ ∀ u, cut l u = cut l w → u ∈ D

def Many (P : Args → Prop) : Prop :=
  ∃ ds : Set (Set Args), ds.Countable ∧ (∀ D ∈ ds, DenseTest D) ∧
    ∀ v, (∀ D ∈ ds, v ∈ D) → P v


abbrev Path := ℕ × Tape

def row (l : ℕ) (x : Tape) : Path := (l,x)

def Same (k : ℕ) (x y : Path) := x.1 = y.1 ∧ seg k x.2 = seg k y.2

def Cylinder (s : List Bool) (x : Tape) := seg s.length x = s

def Nearby (R : Path → List Path → Prop) :=
  ∃ F : Finset Path, ∀ x v, ∃ k, ∀ f : Path → Path,
    (∀ z ∈ F, f z = z) → (∀ z, Same k (f z) z) →
      (R x v ↔ R (f x) (v.map f))

/-- Elementary generators of a Borel class on a path and a finite
tuple. For Nearby restrict first to each equality pattern among
the variables and the finite set of constants. -/
inductive Meas : (Path → List Path → Prop) → Prop
  | basic {R} : Nearby R → Meas R
  | conj {R S} : Meas R → Meas S → Meas (fun x v => R x v ∧ S x v)
  | all {R : ℕ → Path → List Path → Prop} : (∀ n, Meas (R n)) → Meas (fun x v => ∀ n, R n x v)
  | some {R : ℕ → Path → List Path → Prop} : (∀ n, Meas (R n)) → Meas (fun x v => ∃ n, R n x v)

/-- R e x v records a match by term e on x with auxiliary tuple v. -/
abbrev Matches := ℕ → Path → List Path → Prop

def hit (R : Matches) (x : Path) (S : Set Path) :=
  ∃ e v, inSet v S ∧ R e x v

def minimal (R : Matches) (D : Set Path) (x : Path) (F : Finset Path) :=
  hit R x (D ∪ ↑F) ∧ ∀ H : Finset Path, H ⊂ F → ¬ hit R x (D ∪ ↑H)

def supports (R : Matches) (D : Set Path) (x : Path) : Set Path :=
  {z | ∃ F, minimal R D x F ∧ z ∈ F}

def covered (R : Matches) (D : Set Path) (l : ℕ) : Args → Prop
  | [] => False
  | x :: v => ∃ F, minimal R D (row l x) F ∧
      ∀ z ∈ F, ∃ y ∈ v, z ∈ supports R D (row l y)

def avoided (p : Tape → Prop) :=
  ∃ ds : Set (Set Tape), ds.Countable ∧
    (∀ D ∈ ds, ∀ x k, ∃ y m, seg k y = seg k x ∧ ∀ z, seg m z = seg m y → z ∈ D) ∧
    ∀ x, (∀ D ∈ ds, x ∈ D) → ¬p x

/-- Instance of the category Fubini theorem for analytic sets.
For each finite arity the relation on the first point and the tail
is a projection of a Borel relation on finitely many extra tuples. -/
def AnalyticFubini : Prop :=
  ∀ (R : Matches) (D : Set Path) (l : ℕ), (∀ e, Meas (R e)) → D.Countable →
    (∀ v, avoided (fun x => covered R D l (x :: v))) →
    Many (fun v => ¬covered R D l v)



/-- A countable presentation by terms and generators in an ambient
elementary extension. Each natural number names a Skolem term, which
can be a projection or can ignore some of its arguments. -/
structure System (A : Type) where
  L : Arithmetic A
  base : Bases A
  term : ℕ → List Path → A
  raw : Path → ℕ → ℕ

def System.hull (E : System A) (J : Set Path) : Set A :=
  {w | ∃ e v, inSet v J ∧ E.term e v = w}

def System.output (E : System A) (l e n : ℕ) (x : Path) (v : List Path) :=
  E.L.digit (E.base.Y l) (E.term e (x :: v)) n

def System.interval (E : System A) (l : ℕ) (g : ℕ → A) (x : Path) :=
  matchesWord E.L (E.base.Y l) (E.raw x) g

def System.tests (E : System A) (l : ℕ) (g : ℕ → A) : Matches :=
  fun e x v => E.interval l g x (E.term e (x :: v))

/-- Arithmetic and locality facts about completed diagrams. No
restriction here on cyclic homomorphisms or on embeddings. -/
structure Sound (E : System A) : Prop where
  size : Cardinal.mk A ≤ Cardinal.continuum
  models : ∀ J, peano E.L (E.hull J) ∧ usual E.L (E.hull J) ∧
    arithmeticData E.L (E.hull J) E.base
  project : ∀ J x, x ∈ J → projects E.L (E.hull J) E.base x.1 (E.raw x)
  traces : ∀ J, ∃ read : A → Tape, ∀ x, row 0 x ∈ J → ∃ w ∈ E.hull J, read w = x
  packed : ∀ J a b, a ∈ E.hull J → b ∈ E.hull J →
    (∀ n, E.L.add a (numeral E.L n) < b) →
    ∃ read : A → Tape, ∀ x, row 0 x ∈ J → ∃ w ∈ E.hull J, a < w ∧ w < b ∧ read w = x
  rearrange : ∀ x S w, w ∈ E.hull (insert x S) →
    ∃ e v, inSet v S ∧ E.term e (x :: v) = w
  convex : ∀ l g x a b c, a ≤ b → b ≤ c → E.interval l g x a →
    E.interval l g x c → E.interval l g x b
  compare : ∀ e j v u, ∃ k, ∀ f : Path → Path, (∀ z, Same k (f z) z) →
    E.term e v ≤ E.term j u → E.term e (v.map f) ≤ E.term j (u.map f)
  rawDigit : ∀ n i, Nearby (fun x _ => E.raw x n = i)
  outputDigit : ∀ l e n a, Nearby (fun x v => E.output l e n x v = a)
  inRange : ∀ l e, Nearby (fun x v =>
    E.term e (x :: v) < E.L.pow (E.base.Y l) (E.base.Y l))

def densePaths (D : Set Path) :=
  D.Countable ∧ ∀ x k, ∃ z ∈ D, Same k z x



/-! The finite-forest form of the arithmetic transfer and compactness
inputs. Positions use finitely many active leaves, each with a finite
set of frozen standard places, and an internal set of positive
relative density on the free places. A job specifies a cylinder,
auxiliary arity, resolution and term. See the accompanying proof for
the interpretation by finite products in a prime model. -/
abbrev Job := ℕ × List Bool × ℕ × ℕ × ℕ

def Eligible (j : Job) (v : List Path) :=
  v.length = j.2.2.1 ∧
    (∀ z ∈ v, z.1 ≠ j.1 ∨ ¬Cylinder j.2.1 z.2) ∧
    (∀ z ∈ v, z.1 ≤ j.2.2.2.1) ∧
    ∀ z ∈ v, ∀ w ∈ v, Same j.2.2.2.1 z w → z = w

def failure (E : System A) (t : Test) (l e : ℕ) (v : List Path)
    (n : ℕ) (x : Fin 4 → Tape) :=
  let r := fun i => E.raw (row l (x i)) n
  let a := fun i => E.output l e n (row l (x i)) v
  r 2 = E.base.plus l (r 0) (r 1) ∧
  r 3 = E.base.plus l (r 0) (E.base.unit l) ∧
  ¬ accepts (modAdd E.L (E.base.Y l)) E.L.one (a 0) (a 1) (a 2) (a 3) t

def splitAt (E : System A) (t : Test) (j : Job) (v : List Path) :=
  ∃ (u : Fin 4 → Tape) (k n : ℕ), (∀ i, Cylinder j.2.1 (u i)) ∧
    ∀ x : Fin 4 → Tape, (∀ i, seg k (x i) = seg k (u i)) →
      failure E t j.1 j.2.2.2.2 v n x

/-! Background arithmetic. Names are pairs of a layer and a variable
number. They range over old words, with only finitely many variables
in any one condition. The three kinds of atomic queries are order,
equality of output digits and being a word of the prescribed size. -/
abbrev Name := ℕ × ℕ
abbrev Query := ℕ × ℕ × ℕ × ℕ × ℕ

structure Setting (A : Type) where
  L : Arithmetic A
  b : Bases A
  old : ℕ → Set A
  read : ℕ → A → ℕ → ℕ
  color : ℕ → ℕ → Bool
  val : ℕ → List A → A

def Setting.system (W : Setting A) (z : Path → A) : System A :=
  ⟨W.L,W.b,fun e v => W.val e (v.map z),fun x => W.read x.1 (z x)⟩

def Setting.ask (W : Setting A) (q : Query) (u v : List A) :=
  let a := W.val q.2.1 u
  let b := W.val q.2.2.1 v
  let Y := W.b.Y q.2.2.2.1
  match q.1 with
  | 0 => a ≤ b
  | 1 => W.L.digit Y a q.2.2.2.2 = W.L.digit Y b q.2.2.2.2
  | _ => a < W.L.pow Y Y

def Setting.fails (W : Setting A) (t : Test) (l e n : ℕ) (v : List A) (w : Fin 4 → A) :=
  let r := fun j => W.read l (w j) n
  let a := fun j => W.L.digit (W.b.Y l) (W.val e (w j :: v)) n
  r 2 = W.b.plus l (r 0) (r 1) ∧ r 3 = W.b.plus l (r 0) (W.b.unit l) ∧
    ¬accepts (modAdd W.L (W.b.Y l)) W.L.one (a 0) (a 1) (a 2) (a 3) t

def eventuallyOn (P : ℕ → Prop) := ∃ k, ∀ m ≥ k, P m

def stabilizes (W : Setting A) (f : ℕ → Path → A) :=
  ∀ x n, ∃ r, eventuallyOn (fun i => W.read x.1 (f i x) n = r)

/-- Only the elementary limit rule and arithmetic of Skolem hulls
are used about an ultrapower of the countable prime model. Read a
standard digit by its external symbol number when it is old. The
stabilization condition guarantees this for every digit in use. -/
structure LimitFacts (W : Setting A) (f : ℕ → Path → A) (z : Path → A) : Prop where
  digits : ∀ x n r, eventuallyOn (fun i => W.read x.1 (f i x) n = r) → W.read x.1 (z x) n = r
  atoms : ∀ q (u v : List Path) (P : Prop),
    eventuallyOn (fun i => W.ask q (u.map (f i)) (v.map (f i)) ↔ P) →
      (W.ask q (u.map z) (v.map z) ↔ P)
  tests : ∀ t l e n (u : List Path) (v : Fin 4 → Tape),
    eventuallyOn (fun i => W.fails t l e n (u.map (f i)) (fun j => f i (row l (v j)))) →
      W.fails t l e n (u.map z) (fun j => z (row l (v j)))
  models : ∀ J, peano W.L ((W.system z).hull J) ∧ usual W.L ((W.system z).hull J) ∧
    arithmeticData W.L ((W.system z).hull J) W.b
  project : ∀ J x, x ∈ J → projects W.L ((W.system z).hull J) W.b x.1 (W.read x.1 (z x))
  packed : ∀ J a b, a ∈ (W.system z).hull J → b ∈ (W.system z).hull J →
    (∀ n, W.L.add a (numeral W.L n) < b) →
    ∃ read : A → Tape, ∀ x, row 0 x ∈ J →
      ∃ w ∈ (W.system z).hull J, a < w ∧ w < b ∧
        read w = fun n => W.color 0 (W.read 0 (z (row 0 x)) n)
  traces : ∀ J, ∃ read : A → Tape, ∀ x, row 0 x ∈ J →
    ∃ w ∈ (W.system z).hull J, read w = fun n => W.color 0 (W.read 0 (z (row 0 x)) n)
  rearrange : ∀ x S w, w ∈ (W.system z).hull (insert x S) →
    ∃ e v, inSet v S ∧ W.val e ((x :: v).map z) = w
  convex : ∀ l g x a b c, a ≤ b → b ≤ c → (W.system z).interval l g x a →
    (W.system z).interval l g x c → (W.system z).interval l g x b

/-- Local rules for internal positive relative density. Each member
of R describes a set of assignments on finitely many names, extended
freely elsewhere. The split uses only one specified name, with
three extra copies and a fresh standard coordinate. -/
structure Pools (W : Setting A) (R : Type) (t : Test) where
  initial : R
  supports : R → (Name → A) → Prop
  inhabited : ∀ p, ∃ a, supports p a
  bounded : ∀ p a, supports p a → ∀ i, a i ∈ W.old i.1
  freeze : ∀ p i n, ∃ q r, ∀ a, supports q a → supports p a ∧ W.read i.1 (a i) n = r
  decide : ∀ p (d : Query) (u v : List Name), ∃ q P, ∀ a, supports q a →
    supports p a ∧ (W.ask d (u.map a) (v.map a) ↔ P)
  split : ∀ p (i : Name) (e : ℕ) (u : List Name), i ∉ u → ∀ F : Set Name, F.Finite →
    ∃ (q : R) (c : Fin 4 → Name) (n : ℕ), Function.Injective c ∧
      (∀ j, (c j).1 = i.1 ∧ c j ∉ F) ∧
      (∀ a, supports q a → ∀ j, supports p (Function.update a i (a (c j)))) ∧
      (∀ j k, j ≠ k → ∃ m, ∀ a, supports q a →
        W.color i.1 (W.read i.1 (a (c j)) m) ≠ W.color i.1 (W.read i.1 (a (c k)) m)) ∧
      ∀ a, supports q a → W.fails t i.1 e n (u.map a) (a ∘ c)

def PrimeArithmetic : Prop :=
  ∀ t, Rejectable t → ∃ (A R : Type) (_ : LinearOrder A) (W : Setting A),
    Cardinal.mk A ≤ Cardinal.continuum ∧ Nonempty (Pools W R t) ∧
    ∀ f, (∀ i x, f i x ∈ W.old x.1) → stabilizes W f → ∃ z, LimitFacts W f z


def counterexample :=
  ∃ (A : Type) (_ : LinearOrder A) (L : Arithmetic A) (M : Set A),
    peano L M ∧ usual L M ∧ (∃ x ∈ M, large L x) ∧
    (∃ c : ℕ → A, ∀ x ∈ M, ∃ i, c i ∈ M ∧ x ≤ c i) ∧
    denseSize L M ∧ noEmbedding L M

theorem main :
    Rejectable laws ∧
    (PrimeArithmetic → counterexample) ∧
    ∀ (A : Type) (_ : LinearOrder A) (L : Arithmetic A) (M : Set A),
      CollectionGraphs L M → CountableCuts L M → Splitting L M → finiteLevels L M := by
  sorry


end OMA.S_mo_506403
