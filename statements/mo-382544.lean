import Mathlib.ModelTheory.Bundled
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.Encoding
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Computability.Halting

/-!
# Relative axiomatizability with prescribed reducts

Source: https://mathoverflow.net/questions/382544
Credit: @Cameron-Lyons

The Question and author-confirmed formulation in the last comments.
P is the class obeying the side condition, for example Fixed below.
K is the class to be characterized within P. Is there a structure in
P outside K satisfying all the common first-order sentences of K?

There is a general method. Test finite agreement, equivalently take
an ultraproduct of members of K and look for an elementarily equivalent
outsider in P. One fixed ultrafilter suffices. In a countable signature
one can instead use a sequence. There is no general decision procedure
even for the explicit family below over the one-point empty reduct.
-/

namespace OMA.S_mo_382544

open FirstOrder Filter

universe u v w

abbrev Str (L : Language.{u,v}) := Language.Theory.ModelType.{u,v,w} (∅ : L.Theory)

variable {L : Language.{u,v}}

def Fixed {L₀ : Language} (i : L₀ →ᴸ L) (B : Type*) [L₀.Structure B] : Set (Str.{u,v,w} L) :=
  {A | Nonempty (@Language.Equiv L₀ A B (i.reduct A) _)}

def Common (K : Set (Str L)) : L.Theory :=
  {φ | ∀ B ∈ K, B ⊨ φ}

def Extra (P K : Set (Str L)) :=
  ∃ A ∈ P, A ∉ K ∧ A ⊨ Common K

def Relative (P K : Set (Str L)) :=
  ∃ T : L.Theory, ∀ A ∈ P, A ∈ K ↔ A ⊨ T

def Approximated (K : Set (Str L)) (A : Str L) :=
  ∀ F : Finset L.Sentence, ∃ B ∈ K, ∀ φ ∈ F, A ⊨ φ ↔ B ⊨ φ

def LimitOf (K : Set (Str L)) (A : Str L) :=
  ∃ f : ℕ → Str L, (∀ n, f n ∈ K) ∧
    ∀ φ : L.Sentence, ∀ᶠ n in atTop, A ⊨ φ ↔ (f n) ⊨ φ

def Ultra (K : Set (Str L)) (A : Str L) (U : Ultrafilter (Finset L.Sentence)) :=
  ∃ f : Finset L.Sentence → Str L, (∀ F, f F ∈ K) ∧
    (A ≅[L] (U : Filter (Finset L.Sentence)).Product (fun F => (f F).Carrier))

def Tests (P K : Set (Str L)) :=
  (¬Extra P K ↔ Relative P K) ∧
  (Extra P K ↔ ∃ A ∈ P, A ∉ K ∧ Approximated K A) ∧
  (∀ U : Ultrafilter (Finset L.Sentence), (U : Filter (Finset L.Sentence)) ≤ atTop →
    (Extra P K ↔ ∃ A ∈ P, A ∉ K ∧ Ultra K A U)) ∧
  (Countable L.Symbols → (Extra P K ↔ ∃ A ∈ P, A ∉ K ∧ LimitOf K A))

-- A fixed countable language. In the one-point structure with tag k,
-- exactly the relations numbered k are true (at every arity).
def tags : Language.{0,0} := ⟨fun _ => Empty, fun _ => ℕ⟩

def one : Set (Str.{0,0,0} tags) := {A | Subsingleton A.Carrier}

abbrev values (a : Option ℕ) : tags.Structure Unit where
  funMap := fun f => nomatch f
  RelMap k _ := a = some k

def point (a : Option ℕ) : Str.{0,0,0} tags :=
  let _ := values a
  Language.Theory.ModelType.of _ Unit

open Nat.Partrec (Code)

-- Only a bounded computation is required to include the kth pattern.
def Family (c : Code) : Set (Str.{0,0,0} tags) :=
  {A | A ∈ one ∧ ∃ k : ℕ, Code.evaln k c 0 = none ∧ (A ≅[tags] point (some k))}

theorem main :
    (∀ (L : Language.{u,v}) (P K : Set (Str.{u,v,w} L)), K ⊆ P → Tests P K) ∧
    (∀ c : Code, Extra one (Family c) ↔ ¬(Code.eval c 0).Dom) ∧
    (¬REPred fun c : Code => Extra one (Family c)) ∧
    (¬ComputablePred fun c : Code => Relative one (Family c)) := by
  sorry

end OMA.S_mo_382544
