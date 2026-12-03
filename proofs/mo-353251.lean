import OMAStatements.S_mo_353251

open Set MeasureTheory Filter
open scoped Topology
namespace OMA.S_mo_353251

private lemma gamma_at_nat (n : ℕ) :
    Real.Gamma ((n : ℝ) + 2) = ((n+1).factorial : ℝ) := by
  convert Real.Gamma_nat_eq_factorial (n+1) using 1
  push_cast
  ring

private lemma gamma_atTop : Tendsto (fun t : ℝ => Real.Gamma (t+2)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n, hn⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht
  have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn
    (a := (n:ℝ)+2) (b := t+2) (by simp)
    (by simp only [mem_Ici]; linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  rw [gamma_at_nat] at hmono
  have hfac : (n : ℝ) ≤ ((n+1).factorial : ℝ) := by
    exact_mod_cast (Nat.le_succ n).trans (Nat.self_le_factorial (n+1))
  exact hn.trans (hfac.trans hmono)

private lemma primitive_deriv_nonneg (α : ℝ) (hα : 1 < α) {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv (primitive α) t := by
  have hmono : MonotoneOn (primitive α) (Ici 0) := by
    intro x hx y hy hxy
    apply neg_le_neg
    exact Real.rpow_le_rpow_of_nonpos (Real.Gamma_pos_of_pos (by linarith [hx.out]))
      (Real.Gamma_strictMonoOn_Ici.monotoneOn (by simpa using hx) (by simpa using hy)
        (by linarith)) (by linarith)
  have hn := hmono.derivWithin_nonneg (x:=t)
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at hn

private lemma tail (α : ℝ) (hα : 1 < α) (n : ℕ) :
    IntegrableOn (deriv (primitive α)) (Ici (n : ℝ)) ∧
    ∫ t in Ici (n : ℝ), deriv (primitive α) t = ((n+1).factorial : ℝ) ^ (-α) := by
  have hd (t : ℝ) (ht : t ∈ Ici (n:ℝ)) :
      HasDerivAt (primitive α) (deriv (primitive α) t) t := by
    have ht' : 0 < t + 2 := by linarith [ht.out, Nat.cast_nonneg (α := ℝ) n]
    have hg := Real.differentiableAt_Gamma (s:=t+2) (fun m ↦ by linarith [Nat.cast_nonneg (α:=ℝ) m])
    have hcomp : DifferentiableAt ℝ (fun x : ℝ ↦ Real.Gamma (x+2)) t :=
      by
      change DifferentiableAt ℝ (Real.Gamma ∘ fun x : ℝ => x + 2) t
      exact hg.comp t (differentiableAt_id.add_const 2)
    exact ((hcomp.rpow_const (Or.inl (Real.Gamma_pos_of_pos ht').ne')).neg).hasDerivAt
  have hpos (t : ℝ) (ht : t ∈ Ioi (n:ℝ)) : 0 ≤ deriv (primitive α) t :=
    primitive_deriv_nonneg α hα (lt_of_le_of_lt (Nat.cast_nonneg n) ht)
  have htend : Tendsto (primitive α) atTop (𝓝 0) := by
    unfold primitive
    simpa only [Function.comp_def, neg_zero] using
      (((tendsto_rpow_neg_atTop (by linarith : 0 < α)).comp gamma_atTop).neg)
  constructor
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg' hd hpos htend
  · rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos htend]
    simp [primitive, gamma_at_nat]

private noncomputable def term (α : ℝ) (z : ℂ) (n : ℕ) : ℝ → ℂ :=
  (Ici (n : ℝ)).indicator (fun t ↦ z ^ n * Complex.ofReal (deriv (primitive α) t))

private lemma weight_summable (α : ℝ) (hα : 1 < α) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun n : ℕ ↦ r ^ n * ((n+1).factorial : ℝ) ^ (-α)) := by
  apply (Real.summable_pow_div_factorial r).of_nonneg_of_le
  · intro n; positivity
  intro n
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
  have h₁ : (1 : ℝ) ≤ ((n+1).factorial : ℝ) := by exact_mod_cast (n+1).factorial_pos
  calc
    _ ≤ ((n+1).factorial : ℝ) ^ (-(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
    _ = _ := Real.rpow_neg_one _
    _ ≤ _ := inv_anti₀ (by exact_mod_cast n.factorial_pos)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))

private lemma term_int (α : ℝ) (hα : 1 < α) (z : ℂ) (n : ℕ) :
    Integrable (term α z n) ∧
    (∫ t, term α z n t) = z ^ n * Complex.ofReal (((n+1).factorial : ℝ) ^ (-α)) ∧
    (∫ t, ‖term α z n t‖) = ‖z‖ ^ n * ((n+1).factorial : ℝ) ^ (-α) := by
  have ht := tail α hα n
  refine ⟨(integrable_indicator_iff measurableSet_Ici).2 (ht.1.ofReal.const_mul _), ?_, ?_⟩
  · rw [term, integral_indicator measurableSet_Ici, integral_const_mul, integral_complex_ofReal, ht.2]
  · simp only [term, norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    simp_rw [norm_mul, norm_pow, Complex.norm_real]
    rw [integral_const_mul]
    congr 1
    rw [← ht.2, integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht' ↦ Real.norm_of_nonneg (primitive_deriv_nonneg α hα (lt_of_le_of_lt (Nat.cast_nonneg n) ht'))

private lemma term_sum (α : ℝ) (z : ℂ) (t : ℝ) :
    (∑' n, term α z n t) = (Ici 0).indicator (integrand α z) t := by
  classical
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem (s:=Ici 0) ht, tsum_eq_sum (s:=Finset.range (⌊t⌋₊+1))]
    · calc
        _ = ∑ n ∈ Finset.range (⌊t⌋₊+1),
              z ^ n * Complex.ofReal (deriv (primitive α) t) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          exact indicator_of_mem ((Nat.le_floor_iff ht).1 (by simpa using hn)) _
        _ = _ := by
          rw [← Finset.sum_mul, integrand, geometricKernel]
          by_cases hz : z = 1
          · simp [hz]
          · rw [if_neg hz, geom_sum_eq hz]
    · intro n hn
      apply indicator_of_notMem
      simp only [Finset.mem_range, not_lt] at hn
      exact fun h ↦ by have := (Nat.le_floor_iff ht).2 h; omega
  · rw [indicator_of_notMem (s:=Ici 0) ht]
    have he (n : ℕ) : term α z n t = 0 :=
      indicator_of_notMem (s:=Ici (n:ℝ)) (fun h ↦ ht ((Nat.cast_nonneg n).trans h)) _
    simp [he]

end OMA.S_mo_353251

open OMA.S_mo_353251 in
theorem OMA.solution : type_of% @OMA.S_mo_353251.main := by
  intro α hα z
  let g := term α z
  have hparts := term_int α hα z
  have hi (n : ℕ) : Integrable (g n) := (hparts n).1
  have hn : Summable (fun n : ℕ ↦ ∫ t, ‖g n t‖) := by
    simp_rw [show ∀ n : ℕ, (∫ t, ‖g n t‖) = _ from fun n ↦ (hparts n).2.2]
    exact weight_summable α hα ‖z‖ (norm_nonneg _)
  have hpoint (t : ℝ) : Summable (fun n ↦ ‖g n t‖) := by
    refine summable_of_ne_finset_zero (s:=Finset.range (⌊t⌋₊+1)) fun n hn ↦ ?_
    simp only [g, term, norm_eq_zero]
    apply indicator_of_notMem
    simp only [Finset.mem_range, not_lt] at hn
    intro h
    have : n ≤ ⌊t⌋₊ := (Nat.le_floor_iff ((Nat.cast_nonneg n).trans h)).2 h
    omega
  have hmajor := hasSum_integral_of_summable_integral_norm
    (fun n ↦ (hi n).norm) (by simpa only [Real.norm_eq_abs, abs_norm] using hn)
  have hpositive : 0 < ∫ t, ∑' n, ‖g n t‖ := by
    rw [← hmajor.tsum_eq]
    apply hn.tsum_pos (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) 0
    rw [(hparts 0).2.2]
    simp
  have hmajor_int : Integrable (fun t ↦ ∑' n, ‖g n t‖) := by
    by_contra h
    exact hpositive.ne' (integral_undef h)
  have hint : Integrable (fun t ↦ ∑' n, g n t) :=
    hmajor_int.mono' (AEStronglyMeasurable.tsum fun n ↦ (hi n).1)
      (ae_of_all _ fun t ↦ norm_tsum_le_tsum_norm (hpoint t))
  have hpointwise : (fun t ↦ ∑' n, g n t) = (Ici 0).indicator (integrand α z) :=
    funext (term_sum α z)
  rw [hpointwise, integrable_indicator_iff measurableSet_Ici] at hint
  refine ⟨hint, ?_⟩
  have hsum := hasSum_integral_of_summable_integral_norm hi hn
  rw [hpointwise, integral_indicator measurableSet_Ici] at hsum
  apply (hasSum_nat_add_iff' 1).1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
    Complex.ofReal_one, div_one, add_sub_cancel_left]
  apply (hsum.mul_left z).congr_fun
  intro n
  rw [(hparts n).2.1, Real.rpow_neg (by positivity), Complex.ofReal_inv, pow_succ]
  ring

