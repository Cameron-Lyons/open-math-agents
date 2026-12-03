import OMAStatements.S_mo_440673

open Real Set MeasureTheory Filter
open scoped Topology BigOperators
open OMA.S_mo_440673

private lemma affine_tail (f : ℝ → ℝ) (s ν : ℝ) (hs : 0 < s) :
    (∫ u in Ioi ν, f u) = ∫ x in Ioi (0 : ℝ), s * f (s*x+ν) := by
  have image_eq : (fun x : ℝ => s*x+ν) '' Ioi 0 = Ioi ν := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact lt_add_of_pos_left _ (mul_pos hs hx)
    · intro hy
      exact ⟨(y-ν)/s, div_pos (sub_pos.mpr hy) hs, by field_simp; ring⟩
  rw [← image_eq]
  have deriv : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun u : ℝ => s*u+ν) s (Ioi 0) x := by
    intro x _
    simpa using (((hasDerivAt_id x).const_mul s).add_const ν).hasDerivWithinAt
  simpa [abs_of_pos hs] using integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    deriv (fun x _ y _ h => by change s*x+ν = s*y+ν at h; nlinarith) f

private lemma exp_square (s ν x : ℝ) :
    exp (-(s^2)*x^2+(-2*s*ν)*x) = exp (ν^2) * exp (-(s*x+ν)^2) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma expansion_fails (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ¬ Tendsto (laplaceTerm a b c t) atTop (𝓝 0) := by
  intro h
  let z := -c*(a/b)^2
  have hexp : HasSum (fun j : ℕ => z^j / (j.factorial : ℝ)) (Real.exp z) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp z
  have idx : Tendsto (fun n : ℕ => n/2+1) atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨2*k, ?_⟩
    intro n hn
    omega
  have htend := (hexp.tendsto_sum_nat.comp idx).div_const (a*t)
  have hzero := h.mul (FloorSemiring.tendsto_pow_div_factorial_atTop (-a*t/b))
  have scale (n : ℕ) :
      laplaceTerm a b c t n * ((-a*t/b)^n / (n.factorial : ℝ)) =
        (∑ j ∈ Finset.range (n/2+1), z^j / (j.factorial : ℝ)) / (a*t) := by
    have hp : (-b/a)^n * (-a*t/b)^n = t^n := by
      rw [← mul_pow]
      congr 1
      field_simp
    unfold laplaceTerm coeff
    change (-b/a)^n / a * _ * _ / t^(n+1) * _ = _
    set S := ∑ j ∈ Finset.range (n/2+1), z^j / (j.factorial : ℝ)
    have fac : (n.factorial : ℝ) ≠ 0 := by positivity
    calc
      _ = ((-b/a)^n * (-a*t/b)^n) * S / (a*(t^n*t)) := by
        rw [pow_succ]
        field_simp
      _ = _ := by rw [hp]; field_simp
  have hz : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (n/2+1),
      z^j / (j.factorial : ℝ)) / (a*t)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hzero.congr (fun n => scale n)
  exact (ne_of_gt (div_pos (Real.exp_pos z) (mul_pos ha ht))) (tendsto_nhds_unique htend hz)

theorem OMA.solution : type_of% @OMA.S_mo_440673.main := by
  have hπ : sqrt π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, fun a b c t ha hb _ ht => expansion_fails a b c t ha hb ht⟩
  · intro a b c d ha hab hc
    have hc2 : 0 < c/2 := by positivity
    have major := (integrable_exp_neg_mul_sq hc2).integrableOn (s := Ioi (0 : ℝ))
    refine (major.const_mul (exp (d^2/(2*c)) / |a|)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    change 0 < x at hx
    have hden : |a| ≤ |a+b*x| := by
      rw [show a+b*x = a*(1+b/a*x) by field_simp, abs_mul,
        abs_of_nonneg (show 0 ≤ 1+b/a*x by positivity)]
      nlinarith [mul_nonneg (abs_nonneg a) (mul_nonneg hab hx.le)]
    have hnum : exp (-c*x^2+d*x) ≤ exp (d^2/(2*c)) * exp (-(c/2)*x^2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hsq := sq_nonneg (c*x-d)
      have hpos : 0 < 2*c := by positivity
      apply (mul_le_mul_iff_of_pos_right hpos).mp
      field_simp
      nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (exp (d^2/(2*c)) * exp (-(c/2)*x^2)) / |a| :=
        div_le_div₀ (by positivity) hnum (abs_pos.mpr ha) hden
      _ = _ := by ring
  · intro a b s ν hs hab
    have hb : b ≠ 0 := by rintro rfl; simp at hab
    unfold OMA.S_mo_440673.integral plasma
    rw [affine_tail _ s ν hs]
    rw [show sqrt π * exp (ν^2) / b * ((∫ x in Ioi (0 : ℝ), s *
        (exp (-(s*x+ν)^2) / (s*x+ν-(ν-a*s/b)))) / sqrt π) =
        exp (ν^2) / b * (∫ x in Ioi (0 : ℝ), s *
        (exp (-(s*x+ν)^2) / (s*x+ν-(ν-a*s/b)))) by field_simp]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hD : a+b*x ≠ 0 := by
      have hh : 0 < a/b+x := add_pos hab hx
      intro h
      apply hh.ne'
      field_simp
      linarith
    have hE : s*x+ν-(ν-a*s/b) ≠ 0 := by
      have : s*x+ν-(ν-a*s/b) = (a+b*x)*s/b := by field_simp; ring
      rw [this]; exact div_ne_zero (mul_ne_zero hD hs.ne') hb
    dsimp only
    rw [exp_square s ν x]
    field_simp [hD,hE,hb] <;> ring <;> field_simp [hD] <;> ring
  · intro a s ν ha hs
    unfold OMA.S_mo_440673.integral erfc
    rw [affine_tail _ s ν hs, integral_const_mul]
    simp only [zero_mul,add_zero,exp_square,div_eq_mul_inv]
    rw [integral_mul_const, integral_const_mul]
    field_simp
  · intro a b t ht hab
    have hb : b ≠ 0 := by rintro rfl; simp at hab
    unfold OMA.S_mo_440673.integral E₁
    rw [affine_tail _ t (t*a/b) ht, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hD : a+b*x ≠ 0 := by
      have hh : 0 < a/b+x := add_pos hab hx
      intro h
      apply hh.ne'; field_simp; linarith
    have hE : t*x+t*a/b ≠ 0 := by
      have : t*x+t*a/b=(a+b*x)*t/b := by field_simp; ring
      rw [this]; exact div_ne_zero (mul_ne_zero hD ht.ne') hb
    simp only [neg_zero,zero_mul,zero_add]
    rw [show -t*x = t*a/b + -(t*x+t*a/b) by ring, Real.exp_add]
    field_simp [hD,hE,hb] <;> ring <;> field_simp [hD] <;> ring
  · intro a t ha ht
    unfold OMA.S_mo_440673.integral
    simp only [neg_zero,zero_mul,zero_add,add_zero,div_eq_mul_inv]
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
    simp
