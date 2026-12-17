import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.CountableInter
import Mathlib.Tactic.Choose

/-!
# No real generic over every finite stage

Source: https://mathoverflow.net/questions/304276 (Stefan Hoffelner)
Credit: @Cameron-Lyons

We use a common Boolean formulation for the Cohen iteration and the
random iteration. B contains the finite prefix algebras, with existential
projection pr n to stage n. A full support condition is a coherent thread
of nonzero Boolean conditions. No nonzero meet at the limit is required.

Represent a joint event on the first n factors and a test real by its
sections x ↦ b(x) in B. The large sets of test reals are the comeager
sets or the conull sets. The section laws below follow respectively from
Kuratowski-Ulam or Fubini on the countable supports. The countable sup
law is the ccc property of the joint algebra, expressed on representatives.

If a condition forces a name to be generic over each finite stage, the
prefix and that name are jointly generic at each stage. Hence the forcing
decisions for joint events obey Interpretation, in particular respecting
inclusions modulo the large-set filter. The theorem rules this out.
-/

namespace OMA.S_mo_304276

open Filter

abbrev Ray := ℕ → Bool
abbrev Event (B : Type) := Ray → B

variable {B : Type} [CompleteBooleanAlgebra B]

structure Tower (B : Type) [CompleteBooleanAlgebra B] where
  pr : ℕ → B → B
  extensive : ∀ n a, a ≤ pr n a
  nested : ∀ {n m}, n ≤ m → ∀ a, pr n (pr m a) = pr n a
  fixed : ∀ {n m}, n ≤ m → ∀ a, pr m (pr n a) = pr n a
  zero : ∀ n, pr n ⊥ = ⊥
  mono : ∀ n, Monotone (pr n)
  join : ∀ n (a : ℕ → B), pr n (⨆ i, a i) = ⨆ i, pr n (a i)
  pull : ∀ n a b, pr n b = b → pr n (a ⊓ b) = pr n a ⊓ b

structure Cond (T : Tower B) where
  val : ℕ → B
  positive : ∀ n, val n ≠ ⊥
  projects : ∀ {n m}, n ≤ m → T.pr n (val m) = val n

variable {T : Tower B}

def Below (p q : Cond T) : Prop := ∀ n, p.val n ≤ q.val n

def bit (i : ℕ) (b : Bool) : Event B := fun x => if x i = b then ⊤ else ⊥

structure Sections (T : Tower B) (F : Filter Ray) where
  event : ℕ → Set (Event B)
  supported : ∀ n u, u ∈ event n → ∀ x, T.pr n (u x) = u x
  lift : ∀ n u, u ∈ event n → u ∈ event (n+1)
  project : ∀ n u, u ∈ event (n+1) → (fun x => T.pr n (u x)) ∈ event n
  const : ∀ n a, T.pr n a = a → (fun _ => a) ∈ event n
  digits : ∀ n i b, bit i b ∈ event n
  neg : ∀ n u, u ∈ event n → (fun x => (u x)ᶜ) ∈ event n
  both : ∀ n u v, u ∈ event n → v ∈ event n → (fun x => u x ⊓ v x) ∈ event n
  all : ∀ n (u : ℕ → Event B), (∀ i, u i ∈ event n) → (fun x => ⨅ i, u i x) ∈ event n
  sup : ∀ n (u : ℕ → Event B), (∀ i, u i ∈ event n) → (fun x => ⨆ i, u i x) ∈ event n
  ccc : ∀ n (A : Set (Event B)), A.Nonempty → A ⊆ event n →
    ∃ u : ℕ → Event B, (∀ i, u i ∈ A) ∧ ∀ a ∈ A, ∀ᶠ x in F, a x ≤ ⨆ i, u i x

variable {F : Filter Ray}

/-- Membership forced by p for the pair (prefix generic, proposed real).
All decisions take place below the putative witness condition root. -/
structure Interpretation (S : Sections T F) (root : Cond T) where
  sat : ℕ → Cond T → Event B → Prop
  possible : ∀ n p, Below p root → ¬sat n p (fun _ => ⊥)
  condition : ∀ n p, Below p root → sat n p (fun _ => p.val n)
  stronger : ∀ n p q u, Below p root → Below q p → sat n p u → sat n q u
  inclusion : ∀ n p u v, Below p root → u ∈ S.event n → v ∈ S.event n →
    (∀ᶠ x in F, u x ≤ v x) → sat n p u → sat n p v
  conj : ∀ n p u v, Below p root → sat n p u → sat n p v →
    sat n p (fun x => u x ⊓ v x)
  countable : ∀ n p (u : ℕ → Event B), Below p root → (∀ i, sat n p (u i)) →
    sat n p (fun x => ⨅ i, u i x)
  extend : ∀ n p u, Below p root → u ∈ S.event n → ¬sat n p u →
    ∃ q, Below q p ∧ sat n q (fun x => (u x)ᶜ)
  same : ∀ n p u, Below p root → u ∈ S.event n → (sat n p u ↔ sat (n+1) p u)

theorem main :
    ∀ (B : Type) [CompleteBooleanAlgebra B] (T : Tower B)
      (F : Filter Ray) [CountableInterFilter F], (∀ y : Ray, ∀ᶠ x in F, x ≠ y) →
      ∀ (S : Sections T F) (root : Cond T), ¬ Nonempty (Interpretation S root) := by
  sorry

end OMA.S_mo_304276
