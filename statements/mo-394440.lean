import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Baire.Lemmas

/-!
# A fixed first-jet test for Morse projection of a transverse inverse image

Source: https://mathoverflow.net/questions/394440 (Balloon)
Credit: @Cameron-Lyons

Use local product coordinates E on the source, with time given up to
a constant by a nonzero covector t. In adapted target coordinates
g is the normal component of the map, so the inverse image is g = 0.
A normal first jet consists of the normal value and derivative.
The omitted base and tangential coordinates are unrestricted.

The fixed locus consists of zero normal value and an onto map whose
kernel is killed by time. We prove that it is locally a smooth
regular zero set, and identify the first-jet transversality test with
the actual Hessian test on any local parametrization of the level.

The residual statement uses the standard jet transversality theorem
as background, in the local form Thom below. It is a general statement
about *all* regular loci. It mentions neither time nor Morse functions.
See the written proof for passing from the full jet bundle to these
coordinates, including open patches depending on the map.
-/

noncomputable section

namespace OMA.S_mo_394440

open Filter Topology
open scoped ContDiff

variable {E F H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev Jet (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := F × (E →L[ℝ] F)

def jet (g : E → F) (x : E) : Jet E F := (g x, fderiv ℝ g x)

def locus (t : E →L[ℝ] ℝ) : Set (Jet E F) :=
  {p | p.1 = 0 ∧ Function.Surjective p.2 ∧ ∀ v, p.2 v = 0 → t v = 0}

/-- J parametrizes the kernel of A. -/
def Tangent (A : E →L[ℝ] F) (J : H →L[ℝ] E) :=
  Function.Injective J ∧ (∀ u, A (J u) = 0) ∧ ∀ v, A v = 0 → ∃ u, J u = v

def multiplier (t : E →L[ℝ] ℝ) (s : F →L[ℝ] E) (B : E →L[ℝ] F) :=
  (t.comp s).comp (B.comp s).inverse

/-- Regular local equations at a jet (0,A). Here A s = id, A J = 0. -/
def equations (t : E →L[ℝ] ℝ) (s : F →L[ℝ] E) (J : H →L[ℝ] E)
    (p : Jet E F) : F × (H →L[ℝ] ℝ) :=
  (p.1, t.comp J - (multiplier t s p.2).comp (p.2.comp J))

def Defines (S : Set (Jet E F)) (p : Jet E F) (R : Jet E F → H) :=
  (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ R q ∧ (q ∈ S ↔ R q = 0)) ∧
    Function.Surjective (fderiv ℝ R p)

def Regular (S : Set (Jet E F)) :=
  ∀ p ∈ S, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (R : Jet E F → V), Defines S p R

def Transverse (g : E → F) (U : Set E) (S : Set (Jet E F)) :=
  ∀ x ∈ U, jet g x ∈ S →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (R : Jet E F → V), Defines S (jet g x) R →
        Function.Surjective (fderiv ℝ (R ∘ jet g) x)

def Thom {T : Type} [TopologicalSpace T] (g : T → E → F) (U : T → Set E) :=
  ∀ S : Set (Jet E F), Regular S → ∀ᶠ a in residual T, Transverse (g a) (U a) S

/-- The local data of a smooth sheet in the regular level. -/
def Sheet (g : E → F) (e : H → E) (y : H) :=
  ContDiffAt ℝ 2 e y ∧ (∀ᶠ z in 𝓝 y, g (e z) = 0) ∧
    Tangent (fderiv ℝ g (e y)) (fderiv ℝ e y)

def MorseAt (f : H → ℝ) (y : H) :=
  fderiv ℝ f y = 0 → Function.Injective (fderiv ℝ (fderiv ℝ f) y)

def Good (t : E →L[ℝ] ℝ) (g : E → F) (U : Set E) :=
  Transverse g U (locus t) ∧
  (∀ x ∈ U, g x = 0 → Function.Surjective (fderiv ℝ g x)) ∧
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V → E) (y : V), e y ∈ U → Sheet g e y → MorseAt (t ∘ e) y

theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (t : E →L[ℝ] ℝ), t ≠ 0 →
    Regular (F := F) (locus t) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
       (g : E → F) (e : H → E) (y : H) (s : F →L[ℝ] E),
       ContDiffAt ℝ 2 g (e y) → Sheet g e y →
       (∀ w, fderiv ℝ g (e y) (s w) = w) →
       fderiv ℝ (t ∘ e) y = 0 →
       let R := equations t s (fderiv ℝ e y)
       jet g (e y) ∈ locus t ∧ Defines (locus t) (jet g (e y)) R ∧
         (Function.Surjective (fderiv ℝ (R ∘ jet g) (e y)) ↔ MorseAt (t ∘ e) y)) ∧
    (∀ (T : Type) [TopologicalSpace T] (g : T → E → F) (U : T → Set E),
      (∀ a, ∀ x ∈ U a, ContDiffAt ℝ 2 (g a) x) → Thom g U →
        ∀ᶠ a in residual T, Good t (g a) (U a)) := by
  sorry

end OMA.S_mo_394440
