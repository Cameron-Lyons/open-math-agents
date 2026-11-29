import SquarefreeModularity

/-! Width-one forms at different levels with identical positive coefficients
have identical L-functions, including all Taylor derivatives at the center. -/
namespace MatchingGerms
open UpperHalfPlane MatrixGroups CongruenceSubgroup

theorem L_eq {M N : ℕ} [NeZero M] [NeZero N]
    (F : CuspForm (Gamma0 M) 2) (G : CuspForm (Gamma0 N) 2)
    (same : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 F).coeff n = (qExpansion 1 G).coeff n) :
    ModularForm.L (by decide : (0:ℤ)<2) F = ModularForm.L (by decide : (0:ℤ)<2) G := by
  have period (k : ℕ) [NeZero k] :
      (1:ℝ) ∈ ((Gamma0 k).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods :=
    (strictWidthInfty_Gamma0 k) ▸ Subgroup.strictWidthInfty_mem_strictPeriods _
  have coeff (n : ℕ) : (qExpansion 1 F).coeff n = (qExpansion 1 G).coeff n := by
    cases n with
    | zero => rw [CuspFormClass.qExpansion_coeff_zero F one_pos (period M),
        CuspFormClass.qExpansion_coeff_zero G one_pos (period N)]
    | succ n => exact same (n+1) (by omega)
  have hFg : (F : ℍ → ℂ) = ⇑G := by
    funext z
    refine (ModularForm.hasSum_qExpansion F one_pos (period M) z).unique ?_
    exact (ModularForm.hasSum_qExpansion G one_pos (period N) z).congr_fun (fun n => by rw [coeff])
  funext s
  simp only [ModularForm.L,CuspForm.Λ_eq_mellin,hFg]

/-- For E₃₄ one fixed form suffices for all the desk's matching-form tests. -/
theorem fixed_model_34 :
    ∃ G : CuspForm (Gamma0 (32*(4*34)^2)) 2,
      (∀ n : ℕ, (qExpansion 1 G).coeff n = ((BSDTwistPointTrace.curve (34:ℚ)).LFunction n : ℂ)) ∧
      ∀ (N : ℕ) [NeZero N] (F : CuspForm (Gamma0 N) 2),
        (∀ n : ℕ, 1 ≤ n → (qExpansion 1 F).coeff n =
          ((BSDTwistPointTrace.curve (34:ℚ)).LFunction n : ℂ)) →
        ∀ j, iteratedDeriv j (ModularForm.L (by decide : (0:ℤ)<2) F) 1 =
          iteratedDeriv j (ModularForm.L (by decide : (0:ℤ)<2) G) 1 := by
  obtain ⟨G,hG,_,_⟩ := CongruentDyadic.squarefree_modularity 34 (by decide +kernel)
  refine ⟨G,hG,?_⟩
  intro N _ F hF j
  rw [L_eq F G (fun n hn => (hF n hn).trans (hG n).symm)]

#print axioms L_eq
#print axioms fixed_model_34
end MatchingGerms
