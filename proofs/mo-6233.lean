import OMAStatements.S_mo_6233
import Mathlib

/-!
Peel off one spherical angle. The first coordinate either spends one of the
allowed exceedances or spends none, and the remaining coordinates have radius
r sin θ. In the plane the largest coordinate is at most x on the interval
[arccos x, arcsin x]. The smallest exceeds x on (arcsin x, arccos x).
-/

open OMA.S_mo_6233 Real Set MeasureTheory

private theorem scaled (d i : ℕ) (r x : ℝ) :
    (surfaceMean d fun w => if (∑ j, if x < r * w j then 1 else 0 : ℕ) < i
      then 1 else 0) = quadrature d i r x := by
  induction d generalizing i r with
  | zero => simp [surfaceMean, quadrature]
  | succ d ih =>
    simp only [surfaceMean, quadrature]
    congr 1
    funext θ
    rw [← ih]
    congr 1
    funext w
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc]
    apply if_congr _ rfl rfl
    omega

private theorem planar (i : ℕ) (x : ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (sub : s ⊆ Icc 0 (π / 2))
    (event : ∀ θ ∈ Icc 0 (π / 2), ((if x < cos θ then 1 else 0 : ℕ) +
      (if x < sin θ then 1 else 0) < i) ↔ θ ∈ s) :
    rankCDF 1 i x = volume.real s / (π / 2) := by
  classical
  have hπ : 0 ≤ π / 2 := by positivity
  simp only [rankCDF, surfaceMean, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_one, angleIntegral, pow_zero,
    one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  congr 1
  calc
    _ = ∫ θ in (0 : ℝ)..π / 2, s.indicator (fun _ => (1 : ℝ)) θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le hπ] at hθ
      simp only [indicator_apply, ← event θ hθ]
    _ = volume.real s := by
      rw [intervalIntegral.integral_of_le hπ, ← integral_Icc_eq_integral_Ioc,
        setIntegral_indicator hs, inter_eq_right.mpr sub, setIntegral_const]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_6233.main := by
  constructor
  · intro d i x
    simpa only [rankCDF, one_mul] using scaled d i 1 x
  · intro x hx
    have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hπ : 0 ≤ π / 2 := by positivity
    have A : arcsin x ∈ Icc 0 (π / 2) := ⟨arcsin_nonneg.mpr hx.1, arcsin_le_pi_div_two x⟩
    have C : arccos x ∈ Icc 0 (π / 2) := ⟨arccos_nonneg x, arccos_le_pi_div_two.mpr hx.1⟩
    have trigs (θ : ℝ) (hθ : θ ∈ Icc 0 (π / 2)) :
        (x < sin θ ↔ arcsin x < θ) ∧ (x < cos θ ↔ θ < arccos x) := by
      constructor
      · exact (arcsin_lt_iff_lt_sin hx' ⟨by linarith [hθ.1],hθ.2⟩).symm
      · constructor
        · intro h
          by_contra! h'
          have z := cos_le_cos_of_nonneg_of_le_pi C.1 (show θ ≤ π by linarith [hθ.2]) h'
          rw [cos_arccos hx'.1 hx'.2] at z
          exact (not_lt_of_ge z) h
        · intro h
          have z := cos_lt_cos_of_nonneg_of_le_pi hθ.1 (arccos_le_pi x) h
          rwa [cos_arccos hx'.1 hx'.2] at z
    constructor
    · rw [planar 1 x (Icc (arccos x) (arcsin x)) measurableSet_Icc
          (Icc_subset_Icc C.1 A.2), volume_real_Icc, max_comm]
      intro θ hθ
      simp only [(trigs θ hθ).1, (trigs θ hθ).2, mem_Icc]
      split_ifs <;> simp_all
    · let whole := Icc (0 : ℝ) (π / 2)
      let gap := Ioo (arcsin x) (arccos x)
      have hg : gap ⊆ whole := fun _ h => ⟨A.1.trans h.1.le, h.2.le.trans C.2⟩
      rw [planar 2 x (whole \ gap) (measurableSet_Icc.diff measurableSet_Ioo) sdiff_subset]
      · rw [measureReal_sdiff (μ := volume) hg measurableSet_Ioo (show volume whole ≠ ⊤ by simp [whole, Real.volume_Icc])]
        simp only [whole, gap, volume_real_Icc_of_le hπ, volume_real_Ioo, sub_zero]
        rw [sub_div, div_self (by positivity : π / 2 ≠ 0), max_comm]
      · intro θ hθ
        simp only [(trigs θ hθ).1, (trigs θ hθ).2, mem_sdiff, whole, hθ, true_and]
        change _ ↔ ¬ (arcsin x < θ ∧ θ < arccos x)
        split_ifs <;> simp_all
