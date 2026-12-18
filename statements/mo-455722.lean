import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Can the images of increasing critical points decrease infinitely?

Source: https://mathoverflow.net/questions/455722
Definitions 10.1 and 10.4, and Lemma 8.5 in
https://arxiv.org/abs/1707.02613
Credit: @Cameron-Lyons

No for genuine ordinals, even without Foundation. The first assertion
uses only transitivity and local well-ordering below the first image.
E need not be well-founded on the universe. It may even have cycles.
C can be all subsets, or just subsets available in a model containing
the range of the tail. This applies to arbitrary different source
models as soon as the critical images are compared as actual ordinals.

There is an important external qualification. An ill-founded structure
may call things ordinals that are not ordinals of the ambient universe.
For that reading we give both finite witnesses and a single elementary
extension carrying a whole external sequence of elementary self-maps.
The formulas o and r define ordinalhood and the comparison on ordinals.
The language can include additional predicates. Tail shifts are the
behavior on the critical sequence of the finite application iterates
in the I0 example in the written proof. The new maps use composition.
The extension has the same complete first-order theory as the input.
-/

namespace OMA.S_mo_455722

open FirstOrder

universe u

def OrderedBelow {U : Type u} (E : U → U → Prop) (C : Set (Set U)) (x : U) :=
  (∀ y z, E y z → E z x → E y x) ∧
    ∀ A ∈ C, A ⊆ {y | E y x} → A.Nonempty → ∃ t ∈ A, ∀ s ∈ A, ¬E s t

variable {L : Language.{0,0}} {M : Type u} [L.Structure M]
variable (o : L.Formula (Fin 1)) (r : L.Formula (Fin 2))

def OrdAt (x : M) := o.Realize (fun _ => x)

def Before (x y : M) := r.Realize (fun i => if i = 0 then x else y)

def Critical (j : M ↪ₑ[L] M) (x : M) :=
  OrdAt o x ∧ j x ≠ x ∧ Before r x (j x) ∧
    ∀ y, OrdAt o y → Before r y x → j y = y

def Shifts (k : ℕ → M) (j : ℕ → M ↪ₑ[L] M) :=
  (∀ i t, Before r (k i) (k t) ↔ i < t) ∧ (∀ i, Critical o r (j i) (k i)) ∧
    ∀ i t, i ≤ t → j i (k t) = k (t+1)

def Pattern {I : Type} [LT I] (k : I → M) (g : I → M ↪ₑ[L] M) :=
  (∀ i, Critical o r (g i) (k i)) ∧
    ∀ i t, i < t → Before r (k i) (k t) ∧ Before r (g t (k t)) (g i (k i))

theorem main :
    (∀ (U : Type u) (E : U → U → Prop) (C : Set (Set U)) (a : ℕ → U),
      OrderedBelow E C (a 0) → Set.range (fun n => a (n+1)) ∈ C → ¬∀ n, E (a (n+1)) (a n)) ∧
    ∀ (L : Language.{0,0}) (o : L.Formula (Fin 1)) (r : L.Formula (Fin 2))
      (M : Type u) [L.Structure M] (k : ℕ → M) (j : ℕ → M ↪ₑ[L] M), Shifts o r k j →
      (∀ n, ∃ g : Fin n → M ↪ₑ[L] M, Pattern o r (fun i => k i.val) g) ∧
      ∃ (N : Type u) (_ : L.Structure N) (e : M ↪ₑ[L] N) (g : ℕ → N ↪ₑ[L] N),
        Pattern o r (e ∘ k) g := by
  sorry

end OMA.S_mo_455722
