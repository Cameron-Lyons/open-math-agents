import OMAReductions.R_mo_203178_R1

/-!
# Uniform H¹ extension on the unit interval with independent endpoints (`mo-203178.R1.H2`)

Proves `OMA.R_mo_203178_R1.H2` with explicit constant `K = 4`. Given `a ≥ 1` and endpoints
`x, y ∈ ℝ`, define `u t = c₁ * exp (-a * t) + c₂ * exp (-a * (1 - t))` where
`r = exp (-a)`, `D = 1 - r^2 > 0`, `c₁ = (x - r * y) / D`, and `c₂ = (y - r * x) / D`.
Then `u` is smooth (`ContDiff ℝ 1 u`), satisfies `u 0 = x` and `u 1 = y`, and the cross term
in `(deriv u t)^2 + (a * u t)^2` cancels identically, leaving
`bulk a u = a * D * (c₁^2 + c₂^2) ≤ 4 * a * (x^2 + y^2)`.
-/

open OMA.S_mo_203178

private lemma exp_neg_le_half {a : ℝ} (ha : 1 ≤ a) : Real.exp (-a) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp a := by
    have := Real.add_one_le_exp a
    linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp a := Real.exp_pos a
  rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem OMA.solution : OMA.R_mo_203178_R1.H2 := by
  refine ⟨4, by norm_num, ?_⟩
  intro a ha x y
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ha_pos.ne'
  let r : ℝ := Real.exp (-a)
  have hr_pos : 0 < r := Real.exp_pos (-a)
  have hr_le : r ≤ 1 / 2 := exp_neg_le_half ha
  let D : ℝ := 1 - r ^ 2
  have hD_pos : 0 < D := by
    dsimp only [D]
    nlinarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let c₁ : ℝ := (x - r * y) / D
  let c₂ : ℝ := (y - r * x) / D
  let u : ℝ → ℝ := fun t => c₁ * Real.exp (-a * t) + c₂ * Real.exp (-a * (1 - t))
  have hreg : regular u := by
    dsimp only [regular, u]
    have h1 : ContDiff ℝ 1 (fun t : ℝ => -a * t) := contDiff_const.mul contDiff_id
    have h2 : ContDiff ℝ 1 (fun t : ℝ => -a * (1 - t)) :=
      contDiff_const.mul (contDiff_const.sub contDiff_id)
    exact (contDiff_const.mul h1.exp).add (contDiff_const.mul h2.exp)
  have hu0 : u 0 = x := by
    have h0 : u 0 = c₁ + c₂ * r := by
      dsimp only [u, r]
      simp only [mul_zero, Real.exp_zero, mul_one, sub_zero]
    rw [h0]
    dsimp only [c₁, c₂]
    field_simp [hD_ne]
    dsimp only [D]
    ring
  have hu1 : u 1 = y := by
    have h1 : u 1 = c₁ * r + c₂ := by
      dsimp only [u, r]
      simp only [mul_one, sub_self, mul_zero, Real.exp_zero]
    rw [h1]
    dsimp only [c₁, c₂]
    field_simp [hD_ne]
    dsimp only [D]
    ring
  have hderiv : ∀ t : ℝ, deriv u t = -a * c₁ * Real.exp (-a * t) + a * c₂ * Real.exp (-a * (1 - t)) := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have hd2 : HasDerivAt (fun s : ℝ => -a * (1 - s)) a t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using hsub.const_mul (-a)
    have hdu : HasDerivAt u
        (c₁ * (Real.exp (-a * t) * (-a)) + c₂ * (Real.exp (-a * (1 - t)) * a)) t :=
      (hd1.exp.const_mul c₁).add (hd2.exp.const_mul c₂)
    rw [hdu.deriv]
    ring
  have h2a_ne : (2 * a : ℝ) ≠ 0 := by positivity
  have hint1 : (∫ t in (0 : ℝ)..1, Real.exp (-2 * a * t)) = D / (2 * a) := by
    let F : ℝ → ℝ := fun t => -Real.exp (-2 * a * t) / (2 * a)
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (-2 * a * t)) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ => -2 * a * s) (-2 * a) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * a)
      have h1 : HasDerivAt F (-(Real.exp (-2 * a * t) * (-2 * a)) / (2 * a)) t :=
        (hd.exp.neg).div_const (2 * a)
      have hval : -(Real.exp (-2 * a * t) * (-2 * a)) / (2 * a) = Real.exp (-2 * a * t) := by
        rw [show -(Real.exp (-2 * a * t) * (-2 * a)) = Real.exp (-2 * a * t) * (2 * a) by ring,
          mul_div_cancel_right₀ _ h2a_ne]
      rwa [hval] at h1
    have hcont : Continuous (fun t : ℝ => Real.exp (-2 * a * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
    dsimp only [F, D, r]
    have hexp2 : Real.exp (-2 * a * 1) = Real.exp (-a) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp2]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hint2 : (∫ t in (0 : ℝ)..1, Real.exp (-2 * a * (1 - t))) = D / (2 * a) := by
    let G : ℝ → ℝ := fun t => Real.exp (-2 * a * (1 - t)) / (2 * a)
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (Real.exp (-2 * a * (1 - t))) t := by
      intro t _
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hd : HasDerivAt (fun s : ℝ => -2 * a * (1 - s)) (2 * a) t := by
        simpa using hsub.const_mul (-2 * a)
      have h1 : HasDerivAt G (Real.exp (-2 * a * (1 - t)) * (2 * a) / (2 * a)) t :=
        hd.exp.div_const (2 * a)
      rw [mul_div_cancel_right₀ _ h2a_ne] at h1
      exact h1
    have hcont : Continuous (fun t : ℝ => Real.exp (-2 * a * (1 - t))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 1)]
    dsimp only [G, D, r]
    have hexp2 : Real.exp (-2 * a * (1 - 0)) = Real.exp (-a) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp2]
    simp only [sub_self, mul_zero, Real.exp_zero]
    ring
  have hbulk_eq : bulk a u = a * D * (c₁ ^ 2 + c₂ ^ 2) := by
    dsimp only [bulk]
    have hpt : ∀ t : ℝ, (deriv u t) ^ 2 + (a * u t) ^ 2 =
        (2 * a ^ 2 * c₁ ^ 2) * Real.exp (-2 * a * t) +
          (2 * a ^ 2 * c₂ ^ 2) * Real.exp (-2 * a * (1 - t)) := by
      intro t
      rw [hderiv t]
      dsimp only [u]
      have hsq1 : Real.exp (-a * t) ^ 2 = Real.exp (-2 * a * t) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have hsq2 : Real.exp (-a * (1 - t)) ^ 2 = Real.exp (-2 * a * (1 - t)) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [← hsq1, ← hsq2]
      ring
    simp_rw [hpt]
    have hcont1 : Continuous (fun t : ℝ => (2 * a ^ 2 * c₁ ^ 2) * Real.exp (-2 * a * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hcont2 : Continuous (fun t : ℝ => (2 * a ^ 2 * c₂ ^ 2) * Real.exp (-2 * a * (1 - t))) :=
      continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 1) (hcont2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint1, hint2]
    field_simp [ha_ne]
  refine ⟨u, hreg, hu0, hu1, ?_⟩
  rw [hbulk_eq]
  dsimp only [ends, c₁, c₂]
  have hnum : (x - r * y) ^ 2 + (y - r * x) ^ 2 ≤ (1 + r) ^ 2 * (x ^ 2 + y ^ 2) := by
    have hsq : 0 ≤ 2 * r * (x + y) ^ 2 := by positivity
    nlinarith
  have hfrac : (1 + r) ^ 2 / D ≤ 4 := by
    dsimp only [D]
    rw [div_le_iff₀ hD_pos]
    nlinarith
  have hcsq : c₁ ^ 2 + c₂ ^ 2 ≤ ((1 + r) ^ 2 / D) * (x ^ 2 + y ^ 2) / D := by
    dsimp only [c₁, c₂]
    have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD_pos
    have : ((x - r * y) / D) ^ 2 + ((y - r * x) / D) ^ 2 =
        ((x - r * y) ^ 2 + (y - r * x) ^ 2) / D ^ 2 := by
      field_simp [hD_ne]
    rw [this]
    have hstep : ((x - r * y) ^ 2 + (y - r * x) ^ 2) / D ^ 2 ≤
        ((1 + r) ^ 2 * (x ^ 2 + y ^ 2)) / D ^ 2 :=
      div_le_div_of_nonneg_right hnum hD2.le
    calc
      ((x - r * y) ^ 2 + (y - r * x) ^ 2) / D ^ 2
          ≤ ((1 + r) ^ 2 * (x ^ 2 + y ^ 2)) / D ^ 2 := hstep
      _ = ((1 + r) ^ 2 / D) * (x ^ 2 + y ^ 2) / D := by field_simp [hD_ne]
  have hbound1 : a * D * (c₁ ^ 2 + c₂ ^ 2) ≤ ((1 + r) ^ 2 / D) * (a * (x ^ 2 + y ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hcsq (mul_nonneg ha_pos.le hD_pos.le)
    calc
      a * D * (c₁ ^ 2 + c₂ ^ 2)
          ≤ a * D * (((1 + r) ^ 2 / D) * (x ^ 2 + y ^ 2) / D) := h1
      _ = ((1 + r) ^ 2 / D) * (a * (x ^ 2 + y ^ 2)) := by field_simp [hD_ne]
  exact hbound1.trans (mul_le_mul_of_nonneg_right hfrac (by positivity))
