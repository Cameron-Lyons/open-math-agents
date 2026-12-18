import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.Choose

/-!
# Definable pseudo-standard predicates in Internal Set Theory

Source: https://mathoverflow.net/questions/482829 (Z. A. K.)
Credit: @Cameron-Lyons

We use semantic consequence (first-order completeness). T, I and S
below are Nelson's three schemata on a fixed pure universe. Parameters
are arbitrary in I and S and standard in T. A variable can store a tuple
of arbitrary finite length, using ordered pairs. A new quantifier pushes
its witness on the left. The only initial argument of the proposed
predicate is its subject. In particular there are no parameters.

We use definitional abbreviations in the pure language. fin means
internally finite. level means V_delta for a nonzero limit ordinal delta.
nat and num are omega membership and numerals. The two tests concern
a finite list of pure formulas with all their subformulas included.
compare n a b means agreement between levels a and b on the list, on
parameters in both. reflects m a compares a to the universe, for each
fixed actual natural m separately. This last abbreviation is a finite
conjunction, with no uniform truth predicate. For compare one uses
ordinary set satisfaction. Lists can use any fixed effective injective
coding c, with the maximum subformula code as the bound. We prove the
result for every injection on actual syntax.

Basis states just consequences of pure ZFC used in the proof. Its
reflection clause is finite Levy reflection. The tests are required
to have the correct semantics for every actual list, without assuming
the natural numbers of a model are standard. Start includes elementary
closure facts following from the schemata. This gives stronger
preservation and impossibility results, valid already on this fragment.
The output tests Transfer for the original pure language (the additional
test abbreviations are turned off). All ordinary membership formulas
are present. Input and output Standardization allow external formulas.

For the countermodel the pure universe is required to be an elementary
extension of Mathlib's actual ZFSet, fixing all the displayed pure
operations. This witnesses nonprovability without relying on the
adequacy of any weakening of ZFC. The accompanying argument also gives
the relative consistency proof using finite fragments of ZFC.
-/

namespace OMA.S_mo_482829

inductive Tm where
  | v
  | z
  | l (t : Tm)
  | r (t : Tm)
  | mk (s t : Tm)
  deriving Countable

inductive Fm where
  | eq (s t : Tm)
  | mem (s t : Tm)
  | fin (t : Tm)
  | lev (t : Tm)
  | nat (t : Tm)
  | st (t : Tm)
  | cmp (n s t : Tm)
  | ref (m : ℕ) (t : Tm)
  | neg (p : Fm)
  | conj (p q : Fm)
  | sub (t : Tm) (p : Fm)
  | ex (p : Fm)
  deriving Countable

def weight (c : Fm ↪ ℕ) : Fm → ℕ
  | .neg p => max (c (.neg p)) (weight c p)
  | .conj p q => max (c (.conj p q)) (max (weight c p) (weight c q))
  | .sub t p => max (c (.sub t p)) (weight c p)
  | .ex p => max (c (.ex p)) (weight c p)
  | p => c p

structure World (U : Type 1) where
  zero : U
  pair : U → U → U
  left : U → U
  right : U → U
  mem : U → U → Prop
  fin : U → Prop
  level : U → Prop
  nat : U → Prop
  num : ℕ → U

structure Tests (U : Type 1) where
  compare : U → U → U → Prop
  reflects : ℕ → U → Prop

variable {U : Type 1}

def off : Tests U := ⟨fun _ _ _ => False,fun _ _ => False⟩
def no : U → Prop := fun _ => False
def allU : U → Prop := fun _ => True

variable (W : World U)

def term : Tm → U → U
  | .v, x => x
  | .z, _ => W.zero
  | .l t, x => W.left (term t x)
  | .r t, x => W.right (term t x)
  | .mk s t, x => W.pair (term s x) (term t x)

def val (E : Tests U) (D S : U → Prop) : Fm → U → Prop
  | .eq s t, x => term W s x = term W t x
  | .mem s t, x => W.mem (term W s x) (term W t x)
  | .fin t, x => W.fin (term W t x)
  | .lev t, x => W.level (term W t x)
  | .nat t, x => W.nat (term W t x)
  | .st t, x => S (term W t x)
  | .cmp n s t, x => E.compare (term W n x) (term W s x) (term W t x)
  | .ref m t, x => E.reflects m (term W t x)
  | .neg p, x => ¬ val E D S p x
  | .conj p q, x => val E D S p x ∧ val E D S q x
  | .sub t p, x => val E D S p (term W t x)
  | .ex p, x => ∃ y, D y ∧ val E D S p (W.pair y x)

def part (k : U) (x : U) := W.mem x k

def Reflects (c : Fm ↪ ℕ) (n : ℕ) (k : U) :=
  ∀ p, weight c p ≤ n → ∀ x, W.mem x k →
    (val W off (part W k) no p x ↔ val W off allU no p x)

def Matches (c : Fm ↪ ℕ) (n : ℕ) (k l : U) :=
  ∀ p, weight c p ≤ n → ∀ x, W.mem x k → W.mem x l →
    (val W off (part W k) no p x ↔ val W off (part W l) no p x)

def Shut (A : U → Prop) :=
  A W.zero ∧ (∀ x, A x → A (W.left x) ∧ A (W.right x)) ∧
    ∀ x y, A x → A y → A (W.pair x y)

variable (E : Tests U) (S : U → Prop)

abbrev readFm := val W E allU S

def T :=
  ∀ p a, S a → (∃ x, val W E allU no p (W.pair x a)) →
    ∃ x, S x ∧ val W E allU no p (W.pair x a)

def I :=
  ∀ p a, (∀ b, S b → W.fin b → ∃ y, ∀ x, W.mem x b →
    val W E allU no p (W.pair y (W.pair x a))) →
    ∃ y, ∀ x, S x → val W E allU no p (W.pair y (W.pair x a))

def Std :=
  ∀ p a b, S b → ∃ d, S d ∧ ∀ x, S x →
    (W.mem x d ↔ W.mem x b ∧ readFm W E S p (W.pair x a))

structure Basis (c : Fm ↪ ℕ) : Prop where
  fst : ∀ x y, W.left (W.pair x y) = x
  snd : ∀ x y, W.right (W.pair x y) = y
  tag : W.zero ≠ W.pair W.zero W.zero
  irr : ∀ x, ¬W.mem x x
  numerals : ∀ i, W.nat (W.num i)
  small : ∀ a, W.fin a → ∀ b, (∀ x, W.mem x b → W.mem x a) → W.fin b
  sep : ∀ p a b, ∃ d, ∀ x, W.mem x d ↔ W.mem x b ∧ val W E allU no p (W.pair x a)
  closed : ∀ k, W.level k → Shut W (part W k)
  trans : ∀ k, W.level k → ∀ x y, W.mem y k → W.mem x y → W.mem x k
  subs : ∀ k, W.level k → ∀ x y, W.mem y k → (∀ z, W.mem z x → W.mem z y) → W.mem x k
  finite : ∀ k, W.level k → ∀ b, W.fin b → (∀ x, W.mem x b → W.mem x k) → W.mem b k
  actual : ∀ n k, E.reflects n k ↔ Reflects W c n k
  agree : ∀ n k l, E.compare (W.num n) k l ↔ Matches W c n k l
  levy : ∀ n x, ∃ k, W.level k ∧ W.mem x k ∧ E.reflects n k

structure Start (c : Fm ↪ ℕ) : Prop where
  basis : Basis W E c
  transfer : T W E S
  ideal : I W E S
  standardize : Std W E S
  closed : Shut W S
  nums : ∀ n, S (W.num n)
  finite : ∀ b, S b → W.fin b → ∀ x, W.mem x b → S x

def Scheme := T W off S ∧ I W E S ∧ Std W E S

def Pseudo (c : Fm ↪ ℕ) (p : Fm) :=
  ∀ (U : Type 1) (W : World U) (E : Tests U) (S : U → Prop),
    Start W E S c → Scheme W E (readFm W E S p)

abbrev Z := ZFSet.{0}
abbrev O := Ordinal.{0}

noncomputable def unpack (x : Z) : Z × Z := by
  classical
  exact if h : ∃ t : Z × Z, ZFSet.pair t.1 t.2 = x then h.choose else (∅,∅)

noncomputable def universeZ : World Z where
  zero := ∅
  pair := ZFSet.pair
  left x := (unpack x).1
  right x := (unpack x).2
  mem x y := x ∈ y
  fin x := {y : Z | y ∈ x}.Finite
  level k := ∃ a : O, Order.IsSuccLimit a ∧ k = ZFSet.vonNeumann a
  nat x := ∃ n : ℕ, (n : O).toZFSet = x
  num n := (n : O).toZFSet

def original (c : Fm ↪ ℕ) : Tests Z where
  compare i k l := ∃ n : ℕ, (n : O).toZFSet = i ∧ Matches universeZ c n k l
  reflects := Reflects universeZ c

def ExtendsZ (c : Fm ↪ ℕ) :=
  ∃ j : Z → U, Function.Injective j ∧ (∀ u, S u ↔ ∃ x, j x = u) ∧
    j ∅ = W.zero ∧ (∀ x y, j (ZFSet.pair x y) = W.pair (j x) (j y)) ∧
    (∀ n, j (universeZ.num n) = W.num n) ∧
    ∀ p x, val W E allU no p (j x) ↔ val universeZ (original c) allU no p x

def Below (c : Fm ↪ ℕ) (p : Fm) :=
  ∀ (U : Type 1) (W : World U) (E : Tests U) (S : U → Prop),
    Start W E S c → ∀ x, readFm W E S p x → S x

def Above (c : Fm ↪ ℕ) (p : Fm) :=
  ∀ (U : Type 1) (W : World U) (E : Tests U) (S : U → Prop),
    Start W E S c → ∀ x, S x → readFm W E S p x

theorem main : Nonempty (Fm ↪ ℕ) ∧ ∀ c : Fm ↪ ℕ,
    (∃ p, Pseudo c p ∧ ¬ Above c p ∧
      ∃ (U : Type 1) (W : World U) (E : Tests U) (S : U → Prop),
        Start W E S c ∧ ExtendsZ W E S c ∧ ∃ x, S x ∧ ¬readFm W E S p x) ∧
    (¬ ∃ p, Pseudo c p ∧ ¬ Below c p) ∧
    (¬ ∃ p, Pseudo c p ∧ ¬ Above c p ∧ ¬ Below c p) := by
  sorry

end OMA.S_mo_482829
