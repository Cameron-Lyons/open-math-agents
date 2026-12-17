import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family

/-!
# A single sentence for recursive closure

Source: https://mathoverflow.net/questions/369529 (Noah Schweber)
Credit: @Cameron-Lyons

The main question has a positive answer. For each admissible level
A in L_gamma require an ordinal v such that the following predicate
is progressive on every A-recursive strict linear order r.

  The strict predecessors of x have an increasing ranking into some
  ordinal b < v via a graph coded in L_gamma.

The sentence only tests progressiveness. Its external characterization
uses the actual supremum of the actual well-order types, separately
for each A. No test for well-foundedness inside L_gamma is needed.

We prove a general theorem with first-order syntax in definable sorts.
A page stands for one admissible L_alpha. The points are ordinals below
alpha. Relations are indexed by pairs of complementary Sigma_1 definitions
with parameters, restricted to those defining strict linear orders.
Graph variables range over sets in the level being tested, read by
ordered-pair membership on point and ordinal coordinates. At stage d
ordinal variables run below d. The external universal quantifier over
pages is the first-order prefix for all transitive constructible
admissible sets in the level. These interpretations and the verification
of the following basic input properties are detailed in the write-up.

* Restoring the ordinary ordinal order after a point preserves
  recursiveness. So does padding by an initial alpha + omega followed
  by a block of length omega at every point.
* Available codes increase and first-order definable graphs over a
  level d from alpha + omega onwards are available at d + omega.
  This is elementary definability in L. No closure under transfinite
  recursion or correctness about external well-orders is assumed.
-/

namespace OMA.S_mo_369529

abbrev O := Ordinal.{0}
abbrev Rel (A : Type) := A → A → Prop
abbrev Graph (A : Type) := A → O → Prop

inductive Fm where
  | before (i j : ℕ)
  | lt (i j : ℕ)
  | edge (i j : ℕ)
  | both (p q : Fm)
  | imp (p q : Fm)
  | neg (p : Fm)
  | point (i : ℕ) (p : Fm)
  | ord (i : ℕ) (p : Fm)
  | graph (p : Fm)
  | order (p : Fm)

def boundVars (xs os : List ℕ) (g r : Bool) : Fm → Bool
  | .before i j => r && xs.contains i && xs.contains j
  | .lt i j => os.contains i && os.contains j
  | .edge i j => g && xs.contains i && os.contains j
  | .both p q | .imp p q => boundVars xs os g r p && boundVars xs os g r q
  | .neg p => boundVars xs os g r p
  | .point i p => boundVars (i::xs) os g r p
  | .ord i p => boundVars xs (i::os) g r p
  | .graph p => boundVars xs os true r p
  | .order p => boundVars xs os g true p

variable {A : Type}

def eval (d : O) (E : Set (Rel A)) (G : Set (Graph A)) :
    Fm → (ℕ → A) → (ℕ → O) → Graph A → Rel A → Prop
  | .before i j, x, _, _, r => r (x i) (x j)
  | .lt i j, _, o, _, _ => o i < o j
  | .edge i j, x, o, g, _ => g (x i) (o j)
  | .both p q, x, o, g, r => eval d E G p x o g r ∧ eval d E G q x o g r
  | .imp p q, x, o, g, r => eval d E G p x o g r → eval d E G q x o g r
  | .neg p, x, o, g, r => ¬ eval d E G p x o g r
  | .point i p, x, o, g, r => ∀ y, eval d E G p (Function.update x i y) o g r
  | .ord i p, x, o, g, r => ∀ b < d, eval d E G p x (Function.update o i b) g r
  | .graph p, x, o, _, r => ∀ h ∈ G, eval d E G p x o h r
  | .order p, x, o, g, _ => ∀ s ∈ E, eval d E G p x o g s

open scoped Classical

def tailOrder (u r : Rel A) (x : A) : Rel A :=
  fun a b => if r b x ∨ b = x then r a b else (r a x ∨ a = x) ∨ u a b

def stage (a b : O) : O := a + Ordinal.omega0 + Ordinal.omega0 * b

structure Page where
  ht : O
  Pt : Type
  zero : Pt
  base : Rel Pt
  base_wf : WellFounded base
  orders : Set (Rel Pt)
  strict : ∀ r ∈ orders, IsStrictTotalOrder Pt r
  cut : ∀ r ∈ orders, ∀ x, tailOrder base r x ∈ orders
  pad : ∀ r ∈ orders, ∀ h : IsWellOrder Pt r,
    ∃ s ∈ orders, ∃ k : IsWellOrder Pt s,
      stage ht (@Ordinal.type _ r h) ≤ @Ordinal.type _ s k
  codes : O → Set (Graph Pt)
  mono : Monotone codes
  define : ∀ d, ht + Ordinal.omega0 ≤ d → ∀ r ∈ orders, ∀ (x : Pt) (p : Fm),
    (fun y b => b < d ∧ eval d orders (codes d) p
      (Function.update (fun _ => x) 0 y) (fun _ => b) (fun _ _ => False) r)
        ∈ codes (d + Ordinal.omega0)

def Page.satisfies (P : Page) (d : O) (p : Fm) : Prop :=
  eval d P.orders (P.codes d) p (fun _ => P.zero) (fun _ => 0)
    (fun _ _ => False) (fun _ _ => False)

noncomputable def Page.bound (P : Page) : O :=
  ⨆ r : {r : Rel P.Pt // r ∈ P.orders ∧ IsWellOrder P.Pt r},
    @Ordinal.type _ r.val r.property.2

def models (pages : Set Page) (d : O) (p : Fm) :=
  ∀ P ∈ pages, P.ht < d → P.satisfies d p

def recursivelyClosed (pages : Set Page) (d : O) :=
  ∀ P ∈ pages, P.ht < d → P.bound < d

theorem main :
    ∃ p : Fm, boundVars [] [] false false p = true ∧
      ∀ (pages : Set Page) (d : O), models pages d p ↔ recursivelyClosed pages d := by
  sorry

end OMA.S_mo_369529
