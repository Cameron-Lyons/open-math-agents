import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.NNReal.Defs

/-!
# Stability of a motion under a time-dependent coordinate change

For a fixed initial time (zero), solutions can be arbitrary families of curves,
including solutions of inclusions without uniqueness. A forward estimate uniform
in time along the reference motion and an inverse estimate only at the initial
point suffice to transfer Lyapunov stability and local attraction. The latter
uses a neighborhood common to solutions, with individual times of convergence.

Motivation: M. Sparavalo, arXiv:1403.5761, Definition 3, equation (65).
Desk notes #582574 and #584746 illustrate why timewise smoothness alone fails.
-/
namespace LyapunovCoordinates

abbrev Time := NNReal
abbrev Curve (X : Type*) := Time → X

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Nearby solutions stay near the reference motion at every future time. -/
def Stable (S : Set (Curve X)) (a : Curve X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ S, dist (x 0) (a 0) < δ →
    ∀ t, dist (x t) (a t) < ε

/-- Every solution starting in a fixed ball converges to the reference motion. -/
def Attracting (S : Set (Curve X)) (a : Curve X) : Prop :=
  ∃ r > (0 : ℝ), ∀ x ∈ S, dist (x 0) (a 0) < r →
    ∀ ε > (0 : ℝ), ∃ T : Time, ∀ t ≥ T, dist (x t) (a t) < ε

def AsymptoticallyStable (S : Set (Curve X)) (a : Curve X) : Prop :=
  Stable S a ∧ Attracting S a

def UniformAlong (F : Time → X → Y) (a : Curve X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t x, dist x (a t) < δ →
    dist (F t x) (F t (a t)) < ε

def InitialControl (f : X → Y) (a : X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x, dist x a < δ → dist (f x) (f a) < ε

theorem UniformAlong.initial {F : Time → X → Y} {a : Curve X} (h : UniformAlong F a) :
    InitialControl (F 0) (a 0) := by
  intro ε hε
  obtain ⟨δ,hδ,hF⟩ := h ε hε
  exact ⟨δ,hδ,hF 0⟩

/-- Every target solution lifts. A source curve may have many local continuations. -/
def Lifts (F : (t : Time) → X ≃ Y) (S : Set (Curve X)) (R : Set (Curve Y)) : Prop :=
  ∀ y ∈ R, ∃ x ∈ S, ∀ t, F t (x t) = y t

theorem stable_of_lifts {F : (t : Time) → X ≃ Y} {S : Set (Curve X)}
    {R : Set (Curve Y)} {a : Curve X} {b : Curve Y} (hab : ∀ t, F t (a t) = b t)
    (lift : Lifts F S R) (forward : UniformAlong (fun t => F t) a)
    (initial : InitialControl (F 0).symm (b 0)) (h : Stable S a) : Stable R b := by
  intro ε hε
  obtain ⟨η,hη,hF⟩ := forward ε hε
  obtain ⟨δ,hδ,hs⟩ := h η hη
  obtain ⟨r,hr,hi⟩ := initial δ hδ
  refine ⟨r,hr,?_⟩
  intro y hy hy0 t
  obtain ⟨x,hx,hxy⟩ := lift y hy
  have hx0 := hi (y 0) hy0
  rw [← hxy 0, ← hab 0] at hx0
  simp only [Equiv.symm_apply_apply] at hx0
  simpa only [hxy,hab] using hF t (x t) (hs x hx hx0 t)

theorem attracting_of_lifts {F : (t : Time) → X ≃ Y} {S : Set (Curve X)}
    {R : Set (Curve Y)} {a : Curve X} {b : Curve Y} (hab : ∀ t, F t (a t) = b t)
    (lift : Lifts F S R) (forward : UniformAlong (fun t => F t) a)
    (initial : InitialControl (F 0).symm (b 0)) (h : Attracting S a) : Attracting R b := by
  obtain ⟨δ,hδ,ha⟩ := h
  obtain ⟨r,hr,hi⟩ := initial δ hδ
  refine ⟨r,hr,?_⟩
  intro y hy hy0 ε hε
  obtain ⟨x,hx,hxy⟩ := lift y hy
  have hx0 := hi (y 0) hy0
  rw [← hxy 0, ← hab 0] at hx0
  simp only [Equiv.symm_apply_apply] at hx0
  obtain ⟨η,hη,hF⟩ := forward ε hε
  obtain ⟨T,hT⟩ := ha x hx hx0 η hη
  exact ⟨T,fun t ht => by simpa only [hxy,hab] using hF t (x t) (hT t ht)⟩

theorem conjugacy_iff {F : (t : Time) → X ≃ Y} {S : Set (Curve X)}
    {R : Set (Curve Y)} {a : Curve X} {b : Curve Y} (hab : ∀ t, F t (a t) = b t)
    (lift : Lifts F S R) (back : Lifts (fun t => (F t).symm) R S)
    (forward : UniformAlong (fun t => F t) a) (inverse : UniformAlong (fun t => (F t).symm) b) :
    (Stable S a ↔ Stable R b) ∧ (Attracting S a ↔ Attracting R b) ∧
    (AsymptoticallyStable S a ↔ AsymptoticallyStable R b) := by
  have hba (t) : (F t).symm (b t) = a t := by rw [← hab, Equiv.symm_apply_apply]
  have hs : Stable S a ↔ Stable R b :=
    ⟨stable_of_lifts hab lift forward inverse.initial,
     stable_of_lifts hba back inverse forward.initial⟩
  have ha : Attracting S a ↔ Attracting R b :=
    ⟨attracting_of_lifts hab lift forward inverse.initial,
     attracting_of_lifts hba back inverse forward.initial⟩
  exact ⟨hs,ha,and_congr hs ha⟩

#print axioms stable_of_lifts
#print axioms attracting_of_lifts
#print axioms conjugacy_iff
end LyapunovCoordinates
