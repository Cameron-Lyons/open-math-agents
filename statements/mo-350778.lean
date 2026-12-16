import Mathlib.Computability.PartrecCode
import Mathlib.Order.WellFounded

/-!
# Barwise compactness with a merely semantic extension of infinitary logic

Source: https://mathoverflow.net/questions/350778 (Noah Schweber)
Credit: @Cameron-Lyons

The answer is yes. We state a strengthening, using only a fragment
of each hypothesis. The signature is finite and relational, with
graphs used for functions. EF is the ranked back-and-forth criterion
for the game with clock omega-one. It suffices to have positions at
all levels of every countable well order, with extension to any
smaller level. An actual strategy for omega-one successive moves
also supplies such positions by restriction to finite plays.

Pages represent a fixed finite expanded signature with two structures,
an auxiliary sort for graphs of partial maps with levels in omega,
a standard arithmetic sort, a real, a number, and a sequence of
numbers. These conventions on sorts and coding are enforceable by
one L_{omega1,omega} sentence. Basic lists only ordinary infinitary
tests. The local data clause expresses unions of basic cylinders.
Safety and each move test are first order on the sorts. Expressibility
is existential, with NO effectiveness requirement on the choice of
representatives. The two sort tests for the original property are
provided by regularity.

Compact is the indexed consequence of Barwise compactness at HYP(r).
For any sequence of sentences there is a real r coding the sequence
of hereditarily countable objects. A lightface Pi¹₁(r) set of indices
gives a Sigma-one theory over HYP(r). For an HYP(r)-finite subtheory,
Sigma-one collection of index witnesses covers it by the image of a
Delta¹₁(r) subset of the prescribed indices. Hence it suffices to
test these sublists. This applies with repeated representatives too.
The signature and the fixed sort guard can be included in the code.
The background admissible set facts are detailed in the submission.

Analytic uses the effective tree normal form, existence of an infinite
descending chain in an oracle-c.e. binary relation. Programs see a
finite oracle prefix and an extra copy of the bit at the index.
The index space consists of three tagged copies of the naturals.
-/

namespace OMA.S_mo_350778

open Nat.Partrec (Code)
open Encodable (encode)

abbrev Tape := ℕ → Bool
abbrev Clock := ℕ → ℕ → Prop
abbrev Path := ℕ → ℕ
abbrev Index := ℕ ⊕ (Bool × ℕ)

def bits (r : Tape) (k : ℕ) := (List.range k).map r

def input (r : Tape) (i a b k : ℕ) :=
  Nat.pair i (Nat.pair (r i).toNat (encode (a,b,bits r k)))

def edge (r : Tape) (e i : ℕ) : Clock :=
  fun a b => ∃ k, 1 ∈ (Code.ofNatCode e).eval (input r i a b k)

def Falls (R : Clock) (d : Path) : Prop := ∀ n, R (d (n+1)) (d n)

def Analytic (r : Tape) (T : Set ℕ) : Prop :=
  ∃ e, ∀ i, i ∈ T ↔ ∃ d, Falls (edge r e i) d

def Light (r : Tape) (T : Set Index) : Prop :=
  Analytic r {i | Sum.inl i ∈ T} ∧ ∀ b, Analytic r {i | Sum.inr (b,i) ∈ T}

structure Lang where
  Sym : Type
  finite : Finite Sym
  ar : Sym → ℕ

structure Obj (L : Lang) where
  X : Type
  inhabited : Nonempty X
  rel : (s : L.Sym) → (Fin (L.ar s) → X) → Prop

variable {L : Lang}

def Iso (A B : Obj L) : Prop :=
  ∃ f : A.X ≃ B.X, ∀ s v, A.rel s v ↔ B.rel s (f ∘ v)

def Invariant (P : Obj L → Prop) : Prop := ∀ A B, Iso A B → (P A ↔ P B)

abbrev Graph (A B : Obj L) := Set (A.X × B.X)
abbrev Levels (A B : Obj L) := ℕ → Set (Graph A B)

variable {A B : Obj L}

def Partial (g : Graph A B) : Prop :=
  (∀ x y u v, (x,y) ∈ g → (u,v) ∈ g → (x = u ↔ y = v)) ∧
    ∀ s v w, (∀ j, (v j,w j) ∈ g) → (A.rel s v ↔ B.rel s w)

def Safe (S : Levels A B) : Prop :=
  ∀ i, ∅ ∈ S i ∧ ∀ g ∈ S i, Partial (A := A) (B := B) g

def Move (S : Levels A B) (i j : ℕ) : Prop :=
  ∀ g ∈ S i, (∀ x, ∃ h ∈ S j, g ⊆ h ∧ ∃ y, (x,y) ∈ h) ∧
    ∀ y, ∃ h ∈ S j, g ⊆ h ∧ ∃ x, (x,y) ∈ h

def Net (R : Clock) (S : Levels A B) : Prop :=
  Safe (A := A) (B := B) S ∧ ∀ i j, R j i → Move (A := A) (B := B) S i j

def EF (A B : Obj L) : Prop :=
  ∀ R : Clock, IsWellOrder ℕ R → ∃ S : Levels A B, Net (A := A) (B := B) R S

structure Page (L : Lang) where
  left : Obj L
  right : Obj L
  maps : Levels left right
  real : Tape
  mark : ℕ
  path : Path

def Local (D : Tape → ℕ → Path → Prop) : Prop :=
  ∀ r i d, D r i d → ∃ k, ∀ t f, bits t k = bits r k →
    (∀ j, j < k → f j = d j) → D t i f

inductive Basic (L : Lang) : (Page L → Prop) → Prop where
  | safe : Basic L (fun w => Safe (A := w.left) (B := w.right) w.maps)
  | move (i j) : Basic L (fun w => Move (A := w.left) (B := w.right) w.maps i j)
  | data (D) (h : Local D) : Basic L (fun w => D w.real w.mark w.path)
  | neg {P} (h : Basic L P) : Basic L (fun w => ¬ P w)
  | conj {P Q} (h : Basic L P) (g : Basic L Q) : Basic L (fun w => P w ∧ Q w)
  | all {F : ℕ → Page L → Prop} (h : ∀ i, Basic L (F i)) : Basic L (fun w => ∀ i, F i w)

structure Book (L : Lang) where
  Sent : Type
  sat : Sent → Page L → Prop
  basic : ∀ P, Basic L P → ∃ s, ∀ w, sat s w ↔ P w
  neg : ∀ p, ∃ s, ∀ w, sat s w ↔ ¬ sat p w
  conj : ∀ p q, ∃ s, ∀ w, sat s w ↔ sat p w ∧ sat q w

def OnSorts (C : Book L) (P : Obj L → Prop) : Prop :=
  (∃ s, ∀ w, C.sat s w ↔ P w.left) ∧ (∃ s, ∀ w, C.sat s w ↔ P w.right)

def SmallModels (C : Book L) : Prop :=
  ∀ s, (∃ w, C.sat s w) → ∃ w, C.sat s w ∧ Countable w.left.X ∧ Countable w.right.X

def HasModel (C : Book L) (f : Index → C.Sent) (T : Set Index) : Prop :=
  ∃ w, ∀ i ∈ T, C.sat (f i) w

def Compact (C : Book L) : Prop :=
  ∀ f, ∃ r, ∀ T, Light r Tᶜ →
    (∀ H, H ⊆ T → Light r H → Light r Hᶜ → HasModel C f H) → HasModel C f T

theorem main : ∀ (L : Lang) (C : Book L), SmallModels C → Compact C →
    ∀ P, Invariant (L := L) P → OnSorts C P → ∀ A B, EF A B → (P A ↔ P B) := by
  sorry

end OMA.S_mo_350778
