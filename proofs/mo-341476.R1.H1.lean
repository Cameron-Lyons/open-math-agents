import OMAReductions.R_mo_341476_R1

/-!
# Integrability and measurability for the 3D Helmholtz resolvent (`mo-341476.R1.H1`)

For any compactly supported smooth test function `f : E → ℂ` on `E = ℝ³`:
1. For every `x : E`, `core f x` is integrable on `E`: `f` is bounded by a constant `C` and
   vanishes outside a closed ball `Metric.closedBall x R`, while `‖y‖⁻¹` is integrable on
   `Metric.closedBall 0 R` in dimension `3` by summing over dyadic shells
   `B(0, R / 2^k) \ B(0, R / 2^(k + 1))`, whose volumes scale as `(R / 2^k)^3` via
   `Measure.addHaar_closedBall`.
2. For every `n : ℕ`, `reg n f` is `AEStronglyMeasurable` on `E` by Fubini/Tonelli measurability
   of parameter-dependent Bochner integrals (`StronglyMeasurable.integral_prod_right'`).
-/

namespace OMA_mo_341476_R1_H1

open MeasureTheory Filter OMA.S_mo_341476
open scoped Topology

private lemma lintegral_inv_norm_closedBall_lt_top (R : ℝ) (hR : 0 < R) :
    ∫⁻ y in Metric.closedBall (0 : E) R, ENNReal.ofReal ‖y‖⁻¹ < ⊤ := by
  have hzero : volume ({(0 : E)} : Set E) = 0 := measure_singleton 0
  have hdiff : ∫⁻ y in Metric.closedBall (0 : E) R, ENNReal.ofReal ‖y‖⁻¹ =
      ∫⁻ y in Metric.closedBall (0 : E) R \ {(0 : E)}, ENNReal.ofReal ‖y‖⁻¹ := by
    symm
    refine setLIntegral_congr ?_
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by simp, measure_mono_null (fun x hx => ?_) hzero⟩
    by_contra h
    exact hx.2 ⟨hx.1, h⟩
  rw [hdiff]
  let A : ℕ → Set E := fun k =>
    Metric.closedBall (0 : E) (R / (2 : ℝ) ^ k) \
      Metric.closedBall (0 : E) (R / (2 : ℝ) ^ (k + 1))
  have hcov : Metric.closedBall (0 : E) R \ {(0 : E)} ⊆ ⋃ k : ℕ, A k := by
    intro y ⟨hy_ball, hy_ne⟩
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (Set.mem_singleton_iff.not.mp hy_ne)
    have hy_le : ‖y‖ ≤ R := by simpa using hy_ball
    have hex : ∃ k : ℕ, R / (2 : ℝ) ^ (k + 1) < ‖y‖ := by
      have ht : Filter.Tendsto (fun k : ℕ => R * ((1 / 2 : ℝ) ^ k)) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul R
      obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hy_pos)).exists
      refine ⟨k, ?_⟩
      have hle' : R / (2 : ℝ) ^ (k + 1) ≤ R * (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow, div_eq_mul_inv, pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h1 : ((2 : ℝ) ^ k * 2)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := by
          apply inv_anti₀ hpos
          linarith
        exact mul_le_mul_of_nonneg_left h1 hR.le
      exact lt_of_le_of_lt hle' hk
    classical
    let k₀ := Nat.find hex
    have hk₀_spec : R / (2 : ℝ) ^ (k₀ + 1) < ‖y‖ := Nat.find_spec hex
    have hk₀_le : ‖y‖ ≤ R / (2 : ℝ) ^ k₀ := by
      cases hk : k₀ with
      | zero => simpa using hy_le
      | succ m =>
        have hnot := Nat.find_min hex (show m < k₀ by omega)
        linarith
    refine Set.mem_iUnion.mpr ⟨k₀, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hk₀_le
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le]
      exact hk₀_spec
  have hfin_unit : volume (Metric.closedBall (0 : E) 1) < ⊤ :=
    (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hdim : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hshell : ∀ k : ℕ,
      ∫⁻ y in A k, ENNReal.ofReal ‖y‖⁻¹ ≤
        ENNReal.ofReal (2 * R ^ 2) * volume (Metric.closedBall (0 : E) 1) *
          (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
    intro k
    have hpt : ∀ y ∈ A k, ENNReal.ofReal ‖y‖⁻¹ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) := by
      intro y hy
      have hlt : R / (2 : ℝ) ^ (k + 1) < ‖y‖ := by
        have := hy.2
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at this
        exact this
      apply ENNReal.ofReal_le_ofReal
      have hpos : (0 : ℝ) < R / (2 : ℝ) ^ (k + 1) := by positivity
      have hinv := inv_anti₀ hpos hlt.le
      rwa [inv_div] at hinv
    have hle1 : ∫⁻ y in A k, ENNReal.ofReal ‖y‖⁻¹ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) * volume (A k) := by
      calc
        ∫⁻ y in A k, ENNReal.ofReal ‖y‖⁻¹
            ≤ ∫⁻ _y in A k, ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) :=
              setLIntegral_mono_ae'
                (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
                (Filter.Eventually.of_forall hpt)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) * volume (A k) := by
              rw [setLIntegral_const]
    have hvol : volume (A k) ≤
        ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3 * volume (Metric.closedBall (0 : E) 1) := by
      have hsub : A k ⊆ Metric.closedBall (0 : E) (R / (2 : ℝ) ^ k) := Set.sdiff_subset
      have hball : volume (Metric.closedBall (0 : E) (R / (2 : ℝ) ^ k)) =
          ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3 * volume (Metric.ball (0 : E) 1) := by
        rw [Measure.addHaar_closedBall volume (0 : E) (by positivity), hdim,
          ENNReal.ofReal_pow (by positivity)]
      have hbsub : volume (Metric.ball (0 : E) 1) ≤ volume (Metric.closedBall (0 : E) 1) :=
        measure_mono Metric.ball_subset_closedBall
      exact (measure_mono hsub).trans (hball.le.trans (mul_le_mul' le_rfl hbsub))
    have halg : ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) * ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3 =
        ENNReal.ofReal (2 * R ^ 2) * (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hRne : R ≠ 0 := hR.ne'
      have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      have h4k : (1 / 4 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ := by
        rw [one_div, inv_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv]
      rw [h4k]
      field_simp [hRne, h2k]
      ring
    calc
      ∫⁻ y in A k, ENNReal.ofReal ‖y‖⁻¹
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) * volume (A k) := hle1
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) *
            (ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3 * volume (Metric.closedBall (0 : E) 1)) :=
            mul_le_mul' le_rfl hvol
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (k + 1) / R) * ENNReal.ofReal (R / (2 : ℝ) ^ k) ^ 3) *
            volume (Metric.closedBall (0 : E) 1) := by ring
      _ = ENNReal.ofReal (2 * R ^ 2) * volume (Metric.closedBall (0 : E) 1) *
            (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
            rw [halg]
            ring
  have hsum_le : ∫⁻ y in Metric.closedBall (0 : E) R \ {(0 : E)}, ENNReal.ofReal ‖y‖⁻¹ ≤
      ENNReal.ofReal (2 * R ^ 2) * volume (Metric.closedBall (0 : E) 1) *
        ∑' k : ℕ, (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
    calc
      ∫⁻ y in Metric.closedBall (0 : E) R \ {(0 : E)}, ENNReal.ofReal ‖y‖⁻¹
          ≤ ∫⁻ y in ⋃ k : ℕ, A k, ENNReal.ofReal ‖y‖⁻¹ := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal ‖y‖⁻¹ := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * R ^ 2) * volume (Metric.closedBall (0 : E) 1) *
            (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := ENNReal.tsum_le_tsum hshell
      _ = ENNReal.ofReal (2 * R ^ 2) * volume (Metric.closedBall (0 : E) 1) *
            ∑' k : ℕ, (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := ENNReal.tsum_mul_left
  refine lt_of_le_of_lt hsum_le ?_
  apply ENNReal.mul_lt_top
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_unit
  · rw [ENNReal.tsum_geometric]
    rw [ENNReal.inv_lt_top]
    have hlt1 : ENNReal.ofReal (1 / 4 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    exact tsub_pos_of_lt hlt1

private lemma core_measurable (f : E → ℂ) (hf : Continuous f) :
    Measurable (fun p : E × E => core f p.1 p.2) := by
  unfold core
  have hnorm : Measurable (fun p : E × E => ‖p.1 - p.2‖) :=
    (continuous_fst.sub continuous_snd).norm.measurable
  have hnum : Measurable (fun p : E × E => Complex.exp (Complex.I * (‖p.1 - p.2‖ : ℝ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hnorm))
  have hden : Measurable (fun p : E × E => ((4 * Real.pi * ‖p.1 - p.2‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.mul hnorm)
  exact (hnum.div hden).mul (hf.measurable.comp measurable_snd)

end OMA_mo_341476_R1_H1

open MeasureTheory Filter OMA.S_mo_341476 OMA_mo_341476_R1_H1

theorem OMA.solution : OMA.R_mo_341476_R1.H1 := by
  intro f hf
  have hf_cont : Continuous f := hf.1.continuous
  have hf_cpt : IsCompact (tsupport f) := hf.2
  constructor
  · intro x
    obtain ⟨C₀, hC₀⟩ := hf_cpt.exists_bound_of_continuousOn hf_cont.continuousOn
    let C : ℝ := max C₀ 0
    have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
    have hf_bd : ∀ y : E, ‖f y‖ ≤ C := by
      intro y
      by_cases hy : y ∈ tsupport f
      · exact (hC₀ y hy).trans (le_max_left C₀ 0)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
        exact hC_nonneg
    obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall x |>.mp hf_cpt.isBounded
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have htsupp_sub : tsupport f ⊆ Metric.closedBall x R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
    have hmeas : AEStronglyMeasurable (core f x) volume :=
      ((core_measurable f hf_cont).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    unfold HasFiniteIntegral
    have hsupp_zero : ∀ y : E, y ∉ Metric.closedBall x R → core f x y = 0 := by
      intro y hy
      have hy' : y ∉ tsupport f := fun h => hy (htsupp_sub h)
      simp [core, image_eq_zero_of_notMem_tsupport hy']
    have hpt_bound : ∀ y : E,
        ‖core f x y‖ₑ ≤
          (Metric.closedBall x R).indicator (fun z => ENNReal.ofReal C * ENNReal.ofReal ‖x - z‖⁻¹) y := by
      intro y
      by_cases hy : y ∈ Metric.closedBall x R
      · rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul hC_nonneg, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        unfold core
        rw [norm_mul, norm_div]
        have hexp1 : ‖Complex.exp (Complex.I * (‖x - y‖ : ℝ))‖ = 1 := by
          rw [mul_comm]
          exact Complex.norm_exp_ofReal_mul_I ‖x - y‖
        rw [hexp1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        by_cases hxy : ‖x - y‖ = 0
        · simp [hxy]
        · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
          have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
          have hdiv : 1 / (4 * Real.pi * ‖x - y‖) ≤ ‖x - y‖⁻¹ := by
            rw [one_div]
            apply inv_anti₀ hpos
            nlinarith
          calc
            1 / (4 * Real.pi * ‖x - y‖) * ‖f y‖
                ≤ ‖x - y‖⁻¹ * C := mul_le_mul hdiv (hf_bd y) (norm_nonneg _) (by positivity)
            _ = C * ‖x - y‖⁻¹ := mul_comm _ _
      · rw [Set.indicator_of_notMem hy, hsupp_zero y hy, enorm_zero]
    have hle : ∫⁻ y : E, ‖core f x y‖ₑ ≤
        ENNReal.ofReal C * ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal ‖x - y‖⁻¹ := by
      calc
        ∫⁻ y : E, ‖core f x y‖ₑ
            ≤ ∫⁻ y : E, (Metric.closedBall x R).indicator
                (fun z => ENNReal.ofReal C * ENNReal.ofReal ‖x - z‖⁻¹) y :=
              lintegral_mono hpt_bound
        _ = ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal C * ENNReal.ofReal ‖x - y‖⁻¹ :=
              lintegral_indicator Metric.isClosed_closedBall.measurableSet _
        _ = ENNReal.ofReal C * ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal ‖x - y‖⁻¹ :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                ((continuous_const.sub continuous_id).norm.measurable.inv))
    have hshift : ∫⁻ y in Metric.closedBall x R, ENNReal.ofReal ‖x - y‖⁻¹ =
        ∫⁻ z in Metric.closedBall (0 : E) R, ENNReal.ofReal ‖z‖⁻¹ := by
      rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet,
        ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
      have h := MeasureTheory.lintegral_sub_left_eq_self (μ := volume)
        (fun z : E => (Metric.closedBall (0 : E) R).indicator (fun w => ENNReal.ofReal ‖w‖⁻¹) z)
        x
      rw [← h]
      congr 1
      ext y
      by_cases hy : y ∈ Metric.closedBall x R
      · have hxy : x - y ∈ Metric.closedBall (0 : E) R := by
          simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, norm_sub_rev] using hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
      · have hxy : x - y ∉ Metric.closedBall (0 : E) R := by
          simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, norm_sub_rev] using hy
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy]
    rw [hshift] at hle
    exact lt_of_le_of_lt hle
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_inv_norm_closedBall_lt_top R hR_pos))
  · intro n
    have hdamp_meas : Measurable (fun p : E × E => (damp n p.1 p.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          ((continuous_fst.sub continuous_snd).norm.neg.mul continuous_const))).measurable
    have hg_meas : StronglyMeasurable (fun p : E × E => (damp n p.1 p.2 : ℂ) * core f p.1 p.2) :=
      (hdamp_meas.mul (core_measurable f hf_cont)).stronglyMeasurable
    exact hg_meas.integral_prod_right'.aestronglyMeasurable
