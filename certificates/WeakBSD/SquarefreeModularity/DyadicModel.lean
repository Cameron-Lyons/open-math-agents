import DyadicFricke
import SquarefreeModularity

/-! The shifted eta form realizes the registered twist by 2, including its
precise level-64 Fricke relation for every matching modular witness. -/
namespace DyadicFricke
open UpperHalfPlane hiding I
open MatrixGroups CongruenceSubgroup Complex
open BSDTwistPointTrace

noncomputable def phase := Function.Periodic.qParam 1 (1/8:ℂ)

private theorem phase_pow : phase^4 = -1 := by
  unfold phase Function.Periodic.qParam
  rw [← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

private theorem phase_ne : phase≠0 := Complex.exp_ne_zero _

theorem expansion (z : ℍ) :
    HasSum (fun n : ℕ => ((curve (2:ℚ)).LFunction n:ℂ) *
        Function.Periodic.qParam 1 z ^ n) (phase⁻¹*shifted z) := by
  obtain ⟨G,hG,hc⟩ := BSDEtaLevel32.base_eta_level32
  let v : ℍ := ⟨(z:ℂ)+1/8,by simpa using z.im_pos⟩
  have hp : (1:ℝ) ∈ ((Gamma0 32).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods :=
    (strictWidthInfty_Gamma0 32) ▸ Subgroup.strictWidthInfty_mem_strictPeriods _
  have hq : Function.Periodic.qParam 1 v = phase*Function.Periodic.qParam 1 z := by
    unfold phase Function.Periodic.qParam
    rw [← exp_add]
    congr 1
    change _ * ((z:ℂ)+1/8) / _ = _
    push_cast
    ring
  have hv : G v = shifted z := by
    change (G:ℍ→ℂ) v=_
    rw [hG,TunnellEtaLevel.physical]
    unfold shifted
    congr 1
    change 4*((z:ℂ)+1/8) = _
    ring
  have hh := (ModularForm.hasSum_qExpansion G one_pos hp v).mul_left phase⁻¹
  rw [hv] at hh
  refine hh.congr_fun (fun n => ?_)
  have hd := dyadic_phase phase phase_pow n
  have ht := CongruentDyadic.all_lfunction_coeff_twist 2 (by decide +kernel) n
  norm_num at ht
  rw [hc,hq,mul_pow,ht]
  symm
  change phase⁻¹*((BSDTwistBaseCoefficients.base n:ℂ)*(phase^n*Function.Periodic.qParam 1 z^n)) = _
  rw [←mul_assoc (BSDTwistBaseCoefficients.base n:ℂ) (phase^n) (Function.Periodic.qParam 1 z^n),hd]
  push_cast
  change _ = ((jacobiSym 2 n:ℤ):ℂ)*(BSDTwistBaseCoefficients.base n:ℂ)*Function.Periodic.qParam 1 z^n
  field_simp [phase_ne]

#print axioms expansion
end DyadicFricke
