import CoordinateStability
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# A converse criterion for uniform stability of nonautonomous evolutions

For every everywhere-defined deterministic forward evolution, the largest
future displacement (capped at one before taking the supremum) gives an
explicit scalar certificate. Its value decreases weakly along each solution.
It is uniformly small near the reference motion exactly when the motion is
uniformly stable. Tending to zero of the same certificate along an orbit is
equivalent to convergence to the reference motion. This construction requires
no differentiability. Related supremum constructions appear in Hafstein, Kellett
and Li, "Continuous and Piecewise Affine Lyapunov Functions using the
Yoshizawa Construction" (2013).
-/
namespace LyapunovCoordinates

variable {X : Type*} [PseudoMetricSpace X]

/-- The second time argument is the elapsed time. -/
structure Evolution (X : Type*) where
  run : Time → Time → X → X
  initial (s x) : run s 0 x = x
  compose (s h k x) : run (s+h) k (run s h x) = run s (h+k) x

namespace Evolution

variable (E : Evolution X) (a : Curve X)

/-- A single initial displacement bound works uniformly in the initial time. -/
def UniformStable : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ s x, dist x (a s) < δ →
    ∀ h, dist (E.run s h x) (a (s+h)) < ε

noncomputable def futureSup (s : Time) (x : X) : ℝ :=
  ⨆ h : Time, min (dist (E.run s h x) (a (s+h))) 1

private theorem bounded (s : Time) (x : X) :
    BddAbove (Set.range (fun h : Time => min (dist (E.run s h x) (a (s+h))) 1)) := by
  exact ⟨1, fun _ ⟨_,ht⟩ => ht ▸ min_le_right _ _⟩

theorem displacement_le (s : Time) (x : X) (h : Time) :
    min (dist (E.run s h x) (a (s+h))) 1 ≤ E.futureSup a s x :=
  le_ciSup (E.bounded a s x) h

theorem initial_le (s : Time) (x : X) : min (dist x (a s)) 1 ≤ E.futureSup a s x := by
  simpa only [E.initial,add_zero] using E.displacement_le a s x 0

theorem decreases (s h : Time) (x : X) :
    E.futureSup a (s+h) (E.run s h x) ≤ E.futureSup a s x := by
  apply ciSup_le
  intro k
  simpa only [E.compose,add_assoc] using E.displacement_le a s x (h+k)

/-- The supremum is the least nonincreasing majorant of capped displacement. -/
theorem least_majorant {V : Time → X → ℝ}
    (major : ∀ s x, min (dist x (a s)) 1 ≤ V s x)
    (mono : ∀ s h x, V (s+h) (E.run s h x) ≤ V s x) (s : Time) (x : X) :
    E.futureSup a s x ≤ V s x := by
  apply ciSup_le
  exact fun h => (major _ _).trans (mono s h x)

theorem zero_on_motion (ha : ∀ s h, E.run s h (a s) = a (s+h)) (s : Time) :
    E.futureSup a s (a s) = 0 := by
  apply le_antisymm
  · apply ciSup_le
    intro h
    simp [ha]
  · simpa using E.initial_le a s (a s)

def SmallAlong (a : Curve X) (V : Time → X → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ s x, dist x (a s) < δ → V s x < ε

/-- A comparison from below, upper control near the motion, and orbital monotonicity. -/
def Certificate (V : Time → X → ℝ) : Prop :=
  (∀ s x, min (dist x (a s)) 1 ≤ V s x) ∧ SmallAlong a V ∧
  ∀ s h x, V (s+h) (E.run s h x) ≤ V s x

private theorem uncapped {r ε : ℝ} (hr : min r 1 < min ε 1) : r < ε := by
  by_contra! h
  exact (not_lt_of_ge (min_le_min_right 1 h)) hr

theorem futureSup_small (hs : E.UniformStable a) : SmallAlong a (E.futureSup a) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hs (ε/2) (by linarith)
  refine ⟨δ,hδ,fun s x hx => lt_of_le_of_lt (ciSup_le (fun t => ?_)) (by linarith : ε/2 < ε)⟩
  exact (min_le_left _ _).trans (h s x hx t).le

theorem stable_of_certificate {V : Time → X → ℝ} (hc : E.Certificate a V) :
    E.UniformStable a := by
  intro ε hε
  obtain ⟨hl,hs,hm⟩ := hc
  obtain ⟨δ,hδ,hd⟩ := hs (min ε 1) (lt_min hε zero_lt_one)
  refine ⟨δ,hδ,fun s x hx h => uncapped ?_⟩
  exact lt_of_le_of_lt ((hl _ _).trans (hm s h x)) (hd s x hx)

theorem uniformStable_iff : E.UniformStable a ↔ ∃ V, E.Certificate a V := by
  refine ⟨fun hs => ⟨E.futureSup a, E.initial_le a, E.futureSup_small a hs, E.decreases a⟩, ?_⟩
  rintro ⟨V,hV⟩
  exact E.stable_of_certificate a hV

/-- Pointwise convergence along each orbit also has an exact scalar criterion. -/
theorem attracting_orbit_iff (s : Time) (x : X) :
    (∀ ε > (0:ℝ), ∃ T : Time, ∀ h ≥ T, dist (E.run s h x) (a (s+h)) < ε) ↔
    (∀ ε > (0:ℝ), ∃ T : Time, ∀ h ≥ T, E.futureSup a (s+h) (E.run s h x) < ε) := by
  constructor
  · intro ha ε hε
    obtain ⟨T,hT⟩ := ha (ε/2) (by linarith)
    refine ⟨T,fun h hh => lt_of_le_of_lt (ciSup_le (fun k => ?_)) (by linarith : ε/2 < ε)⟩
    have hk : T ≤ h+k := hh.trans (le_self_add)
    simpa only [E.compose,add_assoc] using
      (min_le_left (dist (E.run s (h+k) x) (a (s+(h+k)))) 1).trans (hT (h+k) hk).le
  · intro hv ε hε
    obtain ⟨T,hT⟩ := hv (min ε 1) (lt_min hε zero_lt_one)
    exact ⟨T,fun h hh => uncapped (lt_of_le_of_lt (E.initial_le a _ _) (hT h hh))⟩

#print axioms least_majorant
#print axioms decreases
#print axioms zero_on_motion
#print axioms uniformStable_iff
#print axioms attracting_orbit_iff
end Evolution
end LyapunovCoordinates
