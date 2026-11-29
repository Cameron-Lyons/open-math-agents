import EtaPositive

/-! Positivity of the central Mellin integral for the eta-product base curve.
@kaleidoKurt previously proved nonvanishing for the literal eta form and
weak BSD for E₁ in BSDCongruentBase.lean at
89a234a8ff53a683ad4863c97cfc0d811aa7dfde. The independent disk-product
proof here transfers the value to every positive-index matching cusp form
allowed by the current Taylor/cardinality statement, at any Γ₀ level. -/

namespace EtaCentral
open UpperHalfPlane hiding I
open Complex TunnellEtaValue MeasureTheory Set MatrixGroups CongruenceSubgroup

theorem central_nonzero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (F : CuspForm Γ 2)
    (hF : ⇑F = etaValue) : ModularForm.L (by decide : (0:ℤ)<2) F 1 ≠ 0 := by
  let hk : (0:ℤ)<2 := by decide
  let g (t : ℝ) := F (ofComplex (I*t))
  have hm := (CuspForm.isStrongFEPair hk F).hasMellin 1
  change HasMellin g 1 (ModularForm.Λ hk F 1) at hm
  have hi : IntegrableOn g (Ioi 0) := by
    simpa only [MellinConvergent,sub_self,cpow_zero,one_smul] using hm.1
  have he : ∫ t in Ioi (0:ℝ), g t = ModularForm.Λ hk F 1 := by
    simpa only [mellin,sub_self,cpow_zero,one_smul] using hm.2
  have hp (t : ℝ) (ht : 0 < t) : 0 < (g t).re := by
    obtain ⟨x,hx,heq⟩ := positive_axis ht
    change 0 < ((⇑F) _).re
    rw [hF,heq]
    exact hx
  have hsupport : Function.support (fun t => (g t).re) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr (fun t ht => (hp t ht).ne')
  have pos : 0 < ∫ t in Ioi (0:ℝ), (g t).re := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi.re).mpr
    · simp only [RCLike.re_eq_complex_re]
      rw [hsupport,Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx using (hp x hx).le
  have hpΛ : 0 < (ModularForm.Λ hk F 1).re := by
    rw [← he]
    have re_eq := integral_re hi
    simp only [RCLike.re_eq_complex_re] at re_eq
    rwa [← re_eq]
  have hΛ : ModularForm.Λ hk F 1 ≠ 0 := fun e => by simp [e] at hpΛ
  rw [ModularForm.L,Gammaℂ_one]
  exact mul_ne_zero hΛ (div_ne_zero (by norm_num) (div_ne_zero one_ne_zero (by exact_mod_cast Real.pi_ne_zero)))

/-- Every level and every matching representative has the same positive-axis
eta values, since the width-one q-expansion determines it pointwise. -/
theorem all_matching_forms {N : ℕ} [NeZero N] (F : CuspForm (Gamma0 N) 2)
    (match_coeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 F).coeff n =
      ((BSDTwistPointTrace.curve (1:ℚ)).LFunction n : ℂ)) :
    ModularForm.L (by decide : (0:ℤ)<2) F 1 ≠ 0 := by
  obtain ⟨G,hG,hall⟩ := BSDEtaLevel32.base_eta_level32
  have period (n : ℕ) [NeZero n] :
      (1:ℝ) ∈ ((Gamma0 n).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods :=
    (strictWidthInfty_Gamma0 n) ▸ Subgroup.strictWidthInfty_mem_strictPeriods _
  have coeff (n : ℕ) : (qExpansion 1 F).coeff n = (qExpansion 1 G).coeff n := by
    cases n with
    | zero => rw [CuspFormClass.qExpansion_coeff_zero F one_pos (period N),
        CuspFormClass.qExpansion_coeff_zero G one_pos (period 32)]
    | succ n => exact (match_coeff (n+1) (by omega)).trans (hall _).symm
  apply central_nonzero F
  rw [←hG]
  funext z
  refine (ModularForm.hasSum_qExpansion F one_pos (period N) z).unique ?_
  exact (ModularForm.hasSum_qExpansion G one_pos (period 32) z).congr_fun (fun n => by rw [coeff])

#print axioms all_matching_forms

#print axioms central_nonzero
end EtaCentral
