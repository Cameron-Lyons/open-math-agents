import Mathlib.Data.Set.Countable
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Choose

/-!
# A CH-preserving powerfully ccc forcing of large size

Source: https://mathoverflow.net/questions/500330 (Elliot Glazer)
Credit: @Cameron-Lyons

Positive consistency answer in forcing form. Start with GCH, K = ω₂.
The auxiliary forcing consists of countable levels with surjective
restrictions of rows. The rows give binary values on countable supports
depending on a finite Cohen word. Pasting on cones is permitted.

In the generic extension use the regular open completion of Q, whose
conditions are Nodes supported by the generic levels. The finite-power
clause is the forcing statement for ccc in its dense-set formulation.
The real-name clause gives local reading by countable Cohen names. The
last clause separates the K Boolean values given by the individual bits.
The generic interpretation and cardinal arithmetic are in the write-up.
-/

namespace OMA.S_mo_500330

abbrev W := List Bool
abbrev Row (K : Type) := K → W → Bool

variable {K : Type} {m : ℕ}

def Same (u : Set K) (f g : Row K) : Prop := ∀ i ∈ u, f i = g i

noncomputable def flip (a : K) (f : Row K) : Row K := by
  classical
  exact fun i x => if i = a then !(f i x) else f i x

def paste (s : W) (f g : Row K) : Row K :=
  fun i x => if s <+: x then f i x else g i x

def Settles (f : W → Bool) : Prop :=
  ∀ s : W, ∃ t : W, s <+: t ∧ ∃ b, ∀ x, t <+: x → f x = b

structure Level (K : Type) where
  u : Set K
  small : u.Countable
  rows : Set (Row K)
  many : rows.Countable
  has : rows.Nonempty
  off : ∀ f ∈ rows, ∀ i ∉ u, ∀ x, f i x = false
  stable : ∀ f ∈ rows, ∀ i, Settles (f i)
  change : ∀ i ∈ u, ∀ f ∈ rows, flip i f ∈ rows
  combine : ∀ s, ∀ f ∈ rows, ∀ g ∈ rows, paste s f g ∈ rows

def Ref (q p : Level K) : Prop :=
  p.u ⊆ q.u ∧
  (∀ f ∈ q.rows, ∃ g ∈ p.rows, Same p.u f g) ∧
  (∀ g ∈ p.rows, ∃ f ∈ q.rows, Same p.u f g)

def Twins (p q : Level K) : Prop :=
  (∀ f ∈ p.rows, ∃ g ∈ q.rows, Same (p.u ∩ q.u) f g) ∧
  (∀ g ∈ q.rows, ∃ f ∈ p.rows, Same (p.u ∩ q.u) f g)

structure Node (K : Type) where
  s : W
  u : Set K
  f : Row K
  off : ∀ i ∉ u, ∀ x, f i x = false

def On (p : Level K) (a : Node K) : Prop :=
  a.u ⊆ p.u ∧ ∃ f ∈ p.rows, Same a.u f a.f

def Le (a b : Node K) : Prop :=
  b.s <+: a.s ∧ b.u ⊆ a.u ∧ ∀ i ∈ b.u, ∀ x, a.s <+: x → a.f i x = b.f i x

abbrev Power (K : Type) (m : ℕ) := Fin m → Node K

def Here (p : Level K) (a : Power K m) : Prop := ∀ i, On p (a i)
def Below (a b : Power K m) : Prop := ∀ i, Le (a i) (b i)

/-- Positive forcing decisions for membership in a dense set of Q^m.
Every tuple is old since the auxiliary forcing is countably closed. -/
structure DenseName (K : Type) (m : ℕ) where
  yes : Level K → Power K m → Prop
  valid : ∀ p a, yes p a → Here p a
  mono : ∀ p q a, Ref q p → yes p a → yes q a
  dense : ∀ p a, Here p a → ∃ q, Ref q p ∧ ∃ b, yes q b ∧ Below b a

def PoweredCCC (K : Type) : Prop :=
  ∀ (m : ℕ) (D : DenseName K m) (p : Level K),
    ∃ q, Ref q p ∧ ∃ B : Set (Power K m), B.Countable ∧
      (∀ b ∈ B, D.yes q b) ∧ ∀ r, Ref r q → ∀ a, Here r a →
        ∃ b ∈ B, ∃ c, Here r c ∧ Below c a ∧ Below c b

def Q (G : Set (Level K)) (a : Node K) : Prop := ∃ p ∈ G, On p a

def Covered (G : Set (Level K)) : Prop :=
  (∀ u : Set K, u.Countable → ∃ p ∈ G, u ⊆ p.u) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, Ref r p ∧ Ref r q)

/-- Countable predense sets of deciding conditions, one per bit. -/
structure BitName (G : Set (Level K)) where
  A : ℕ → Set (Node K)
  small : ∀ n, (A n).Countable
  valid : ∀ n, ∀ a ∈ A n, Q G a
  predense : ∀ n a, Q G a → ∃ b ∈ A n, ∃ c, Q G c ∧ Le c a ∧ Le c b
  val : ℕ → Node K → Bool

def stem (a : Node K) (s : W) : Node K := { a with s := s }

/-- Below a dense set of conditions, further decisions require only
extending the word, without increasing the support or changing the row. -/
def CohenReading (G : Set (Level K)) : Prop :=
  ∀ (d : BitName G) (a : Node K), Q G a →
    ∃ b, Q G b ∧ Le b a ∧ ∀ n s, b.s <+: s →
      ∃ t, s <+: t ∧ ∃ v : Bool, ∃ c ∈ d.A n, d.val n c = v ∧ Le (stem b t) c

def Says (a : Node K) (i : K) (v : Bool) : Prop :=
  i ∈ a.u ∧ ∀ x, a.s <+: x → a.f i x = v

theorem main :
    (∀ K : Type, Nonempty (Level K)) ∧
    (∀ (K : Type) (p : Level K) (u : Set K), u.Countable → ∃ q, Ref q p ∧ u ⊆ q.u) ∧
    (∀ (K : Type) (p q : Level K), Twins p q → ∃ r, Ref r p ∧ Ref r q) ∧
    (∀ (K : Type) (p : ℕ → Level K), (∀ n, Ref (p (n+1)) (p n)) →
      ∃ q, ∀ n, Ref q (p n)) ∧
    (∀ K : Type, PoweredCCC K) ∧
    (∀ (K : Type) (G : Set (Level K)), Covered G → CohenReading G ∧
      ∀ i j : K, i ≠ j → ∃ a, Q G a ∧ Says a i true ∧ Says a j false) := by
  sorry

end OMA.S_mo_500330
