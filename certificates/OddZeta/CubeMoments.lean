import EulerKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The product-coordinate variable on the s-dimensional unit cube has the
reciprocal-power moments entering the Euler transform of odd zeta values. -/
namespace OddZetaEuler
open MeasureTheory Set Filter Finset
open scoped Topology

noncomputable abbrev side : Measure ℝ := volume.restrict (Ioc 0 1)
noncomputable abbrev cube (s : ℕ) := Measure.pi (fun _ : Fin s => side)
noncomputable def coordinateProduct (s : ℕ) (x : Fin s → ℝ) := ∏ i, x i

theorem reciprocal_moment (s j : ℕ) :
    (∫ x, (coordinateProduct s x)^j ∂cube s) = 1/(j+1:ℝ)^s := by
  have h : (∫ t, t^j ∂side) = 1/(j+1:ℝ) := by
    rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_pow]
    simp
  simp_rw [coordinateProduct, ←Finset.prod_pow]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin s) (t : ℝ) => t^j)]
  simp [h,one_div]

theorem cube_bounds (s : ℕ) :
    ∀ᵐ x ∂cube s, 0 < coordinateProduct s x ∧ coordinateProduct s x ≤ 1 := by
  have h (i : Fin s) : ∀ᵐ x ∂cube s, x i ∈ Ioc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin s => side) i).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact ⟨Finset.prod_pos (fun i _ => (hx i).1),Finset.prod_le_one (fun i _ => (hx i).1.le) (fun i _ => (hx i).2)⟩

theorem cube_euler_error (s : ℕ) :
    Tendsto (fun n : ℕ => ∫ x, 2^n * (1/(1+coordinateProduct s x) - approx n (coordinateProduct s x)) ∂cube s)
      atTop (𝓝 0) := by
  apply integrated_scaled_remainder _ _ _ (cube_bounds s)
  unfold coordinateProduct
  fun_prop

#print axioms reciprocal_moment
#print axioms cube_euler_error
end OddZetaEuler
