import EulerApproximant

/-! A uniform lower bound on the positive Euler error follows by keeping a
single coordinate of the cube and integrating its complementary power. -/
namespace OddZetaEuler
open Finset MeasureTheory Set Filter

private theorem coord_ae (s : ℕ) : ∀ᵐ x ∂cube s, ∀ i, x i ∈ Ioc (0:ℝ) 1 :=
  ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin s => side) i).ae
    (ae_restrict_mem measurableSet_Ioc)

theorem one_coordinate (s n : ℕ) (i : Fin s) :
    (∫ x, (1-x i)^n ∂cube s) = 1/(n+1:ℝ) := by
  let : IsProbabilityMeasure side := ⟨by simp [side,Real.volume_Ioc]⟩
  have mp := measurePreserving_eval (fun _ : Fin s => side) i
  calc
    _ = ∫ t, (1-t)^n ∂side := by
      conv_rhs => rw [←mp.map_eq]
      exact (integral_map (f:=fun t : ℝ => (1-t)^n) mp.measurable.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)).symm
    _ = _ := by
      rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
        intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^n) 1]
      simp [integral_pow]

theorem scaled_lower (s n : ℕ) (hs : 0<s) :
    1/(2*(n+1:ℝ)) ≤ 2^n*(targetIntegral s - (eulerQ s n:ℝ)) := by
  let i : Fin s := ⟨0,hs⟩
  let u := coordinateProduct s
  have mu : Measurable u := measurable_product _
  have hint : Integrable (fun x => approx n (u x)) (cube s) :=
    integrable_finsetSum (range n) (fun r _ => row_integrable s r)
  have hi : Integrable (fun x => (1-x i)^n / 2) (cube s) := by
    apply Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1
    filter_upwards [coord_ae s] with x hx
    obtain ⟨h0,h1⟩ := hx i
    have non : 0 ≤ (1-x i)^n := pow_nonneg (by linarith) _
    have le := pow_le_one₀ (sub_nonneg.mpr h1) (by linarith : 1-x i ≤ 1) (n:=n)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith
  calc
    1/(2*(n+1:ℝ)) = ∫ x, (1-x i)^n / 2 ∂cube s := by rw [integral_div,one_coordinate,div_div,mul_comm (2:ℝ)]
    _ ≤ ∫ x, 2^n*(1/(1+u x) - approx n (u x)) ∂cube s := by
      apply integral_mono_ae hi (((target_integrable s).sub hint).const_mul _)
      filter_upwards [coord_ae s,cube_bounds s] with x hx hu
      change (1-x i)^n/2 ≤ 2^n*(1/(1+coordinateProduct s x) - approx n (coordinateProduct s x))
      rw [scaled_remainder n _ hu.1.le]
      have ux : u x ≤ x i := by
        change (∏ j, x j) ≤ x i
        rw [←Finset.mul_prod_erase univ (fun j => x j) (mem_univ i)]
        exact mul_le_of_le_one_right (hx i).1.le (prod_le_one (fun j _ => (hx j).1.le) (fun j _ => (hx j).2))
      have hpow := pow_le_pow_left₀ (sub_nonneg.mpr (hx i).2) (sub_le_sub_left ux 1) n
      exact div_le_div₀ (pow_nonneg (sub_nonneg.mpr hu.2) n) hpow (by linarith [hu.1]) (by linarith [hu.2])
    _ = _ := by rw [integral_const_mul,integral_sub (target_integrable s) hint,integral_approx]; rfl

#print axioms one_coordinate
#print axioms scaled_lower
end OddZetaEuler
