import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFounded
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# Choice and boundary extensions

Source: https://mathoverflow.net/questions/299898 (Morteza Azad)
Credit: @Cameron-Lyons

1. A simultaneous ball version is equivalent to AC. For each nonempty
subset S of a transitive set of pure sets take E = real l^1(S) and L =
summation. Extend the identity on the common unit sphere in ker L from
the closed ball to the radial ball of the affine hyperplane L = 1.
The latter is represented by the cap with L v ≥ 0 and ‖v‖ + L v = 1.
Every individual extension exists. A family of them for all S is
equivalent to a choice operator. The rank data are ordinary set ranks.
The finite-set selection argument is separated from the analysis.

2. For the ordinary Carathéodory theorem, the answer is no. We verify
the absolute numerical criterion used to transfer the homeomorphic
extension in the written ZF proof. Use X = closed disk, D = open disk,
Y = closure of the bounded Jordan domain, f the given map on D with
irrelevant values elsewhere. Only rational comparisons of sample
distances occur on the right. Apply the criterion separately in L[r]
and in V. The construction of r, the classical theorem in L[r], and
the metatheoretic absoluteness argument are external to this file.
-/

namespace OMA.S_mo_299898

structure Pure where
  U : Type
  R : Type
  [ord : LinearOrder R]
  wf : WellFounded ((· < ·) : R → R → Prop)
  rank : U → R
  mem : U → U → Prop
  ext : ∀ a b, (∀ x, mem x a ↔ mem x b) → a = b
  drop : ∀ x y, mem x y → rank x < rank y

instance pureOrd (P : Pure) : LinearOrder P.R := P.ord

abbrev Ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) := {v : E // L v = 0 ∧ ‖v‖ ≤ 1}

abbrev Cap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) := {v : E // 0 ≤ L v ∧ ‖v‖ + L v = 1}

structure Extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) where
  homeo : Ball L ≃ₜ Cap L
  fixes : ∀ v : Ball L, ‖v.val‖ = 1 → (homeo v).val = v.val

abbrev Fill (A : Type) := Extension (lp.tsumCLM (α := A) (𝕜 := ℝ) (E := ℝ))

def Simultaneous (P : Pure) :=
  Nonempty ((s : Set P.U) → s.Nonempty → Fill s)

def Select (P : Pure) :=
  Nonempty ((s : Set P.U) → s.Nonempty → s)

def Test {X Y : Type} [MetricSpace X] [MetricSpace Y] (a : ℕ → X) (b : ℕ → Y) :=
  ∀ e : ℚ, 0 < e → ∃ d : ℚ, 0 < d ∧ ∀ i j : ℕ,
    dist (a i) (a j) < (d : ℝ) → dist (b i) (b j) < (e : ℝ)

def TraceCriterion :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    (D : Set X) (f : X → Y) (a : ℕ → X),
    ContinuousOn f D → (∀ i, a i ∈ D) → DenseRange a → DenseRange (f ∘ a) →
    ((∃ h : X ≃ₜ Y, ∀ x ∈ D, h x = f x) ↔ Test a (f ∘ a) ∧ Test (f ∘ a) a)

theorem main :
    (∀ p : Prop, Decidable p) →
    (∀ (A : Type), Nonempty A → Nonempty (Fill A)) ∧
    (∀ P, Simultaneous P ↔ Select P) ∧ TraceCriterion := by
  sorry

end OMA.S_mo_299898
