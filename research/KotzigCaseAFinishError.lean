import research.KotzigCaseAFinishCatalogue
import research.KotzigCaseAFinishAmplification
import research.KotzigThresholdTails

/-! # Vanishing of the complete catalogue-scale exact-finishing error -/
namespace KotzigCaseAFinishError
open Filter Topology KotzigThreshold KotzigCaseAFinishScales KotzigCaseAFinishGeometry

theorem coefficients : ∀ᶠ n in atTop,
    (1/8:ℝ)/(scale n:ℝ)^6800 ≤ eta n*u n/8 ∧
    (1/8:ℝ)/(scale n:ℝ)^5800 ≤ (auxiliary n).middle*u n/8 ∧
    (1/4:ℝ)/(scale n:ℝ)^5000 ≤ (auxiliary n).middle/4 ∧
    (1/12:ℝ)/(scale n:ℝ)^15000 ≤ (min (auxiliary n).absorber (u n))^3/12 ∧
    (1/4:ℝ)/(scale n:ℝ)^5000 ≤ (auxiliary n).absorber/4 ∧
    1/(scale n:ℝ)^12000 ≤ (t n)^2 := by
  filter_upwards [KotzigCaseAFinishScales.inputs,KotzigCaseAFinishScales.lower_bounds,
    KotzigCaseAFinishGeometry.lower_bounds,sampling_coefficients] with n inp aux geometry sample
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have first := mul_le_mul geometry.1 inp.2.1 (by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^800)
    ((by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^6000).trans geometry.1)
  have second := mul_le_mul aux.2.1 inp.2.1 (by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^800)
    ((by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^5000).trans aux.2.1)
  have eq1 : (1/(scale n:ℝ)^6000)*(1/(scale n:ℝ)^800)=1/(scale n:ℝ)^6800 := by ring
  have eq2 : (1/(scale n:ℝ)^5000)*(1/(scale n:ℝ)^800)=1/(scale n:ℝ)^5800 := by ring
  rw [eq1] at first
  rw [eq2] at second
  have square := pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^6000) geometry.2.2 2
  have eq3 : (1/(scale n:ℝ)^6000)^2=1/(scale n:ℝ)^12000 := by
    simp only [div_pow,one_pow,← pow_mul]
  rw [eq3] at square
  refine ⟨?_,?_,?_,?_,?_,square⟩
  · have eq : (1/8:ℝ)/(scale n:ℝ)^6800=(1/(scale n:ℝ)^6800)/8 := by ring
    rw [eq]; linarith only [first]
  · have eq : (1/8:ℝ)/(scale n:ℝ)^5800=(1/(scale n:ℝ)^5800)/8 := by ring
    rw [eq]; linarith only [second]
  · have eq : (1/4:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/4 := by ring
    rw [eq]; linarith only [aux.2.1]
  · have eq : (1/12:ℝ)/(scale n:ℝ)^15000=(1/(scale n:ℝ)^15000)/12 := by ring
    rw [eq]; linarith only [sample.2.2]
  · have eq : (1/4:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/4 := by ring
    rw [eq]; linarith only [aux.1]

theorem tendsto_error : Tendsto KotzigCaseAFinishCatalogue.error atTop (𝓝 0) := by
  have regularity := (KotzigThresholdTails.regularity 180000 0 (1/54) (by norm_num)).const_mul 4
  have a1 := KotzigThresholdVariable.concentration 6800 1 (1/8) (by norm_num)
    (fun n => eta n*u n/8) (coefficients.mono (fun _ h => h.1))
  have a0 := KotzigThresholdVariable.concentration 6800 0 (1/8) (by norm_num)
    (fun n => eta n*u n/8) (coefficients.mono (fun _ h => h.1))
  have t0 := KotzigThresholdVariable.concentration 12000 0 1 (by norm_num)
    (fun n => (t n)^2) (coefficients.mono (fun _ h => h.2.2.2.2.2))
  have b1 := KotzigThresholdVariable.concentration 5800 1 (1/8) (by norm_num)
    (fun n => (auxiliary n).middle*u n/8) (coefficients.mono (fun _ h => h.2.1))
  have b0 := KotzigThresholdVariable.concentration 5800 0 (1/8) (by norm_num)
    (fun n => (auxiliary n).middle*u n/8) (coefficients.mono (fun _ h => h.2.1))
  have middle := KotzigThresholdVariable.concentration 5000 0 (1/4) (by norm_num)
    (fun n => (auxiliary n).middle/4) (coefficients.mono (fun _ h => h.2.2.1))
  have c2 := KotzigThresholdVariable.concentration 15000 2 (1/12) (by norm_num)
    (fun n => (min (auxiliary n).absorber (u n))^3/12) (coefficients.mono (fun _ h => h.2.2.2.1))
  have c1 := KotzigThresholdVariable.concentration 15000 1 (1/12) (by norm_num)
    (fun n => (min (auxiliary n).absorber (u n))^3/12) (coefficients.mono (fun _ h => h.2.2.2.1))
  have c0 := KotzigThresholdVariable.concentration 15000 0 (1/12) (by norm_num)
    (fun n => (min (auxiliary n).absorber (u n))^3/12) (coefficients.mono (fun _ h => h.2.2.2.1))
  have absorber := KotzigThresholdVariable.concentration 5000 0 (1/4) (by norm_num)
    (fun n => (auxiliary n).absorber/4) (coefficients.mono (fun _ h => h.2.2.2.2.1))
  have almost := ((regularity.add KotzigCaseAFinishAmplification.tendsto_error).add
    ((a1.const_mul 4).add (a0.const_mul 2))).add (t0.const_mul 2)
  have path := (((c2.const_mul 4).add (c1.const_mul 4)).add c0).const_mul (Real.exp 1)
  have total := ((almost.add ((b1.const_mul 4).add (b0.const_mul 2))).add
    (middle.const_mul 2)).add (path.add (absorber.const_mul 2))
  simp only [mul_zero,add_zero] at total
  apply total.congr
  intro n
  have κ : (zeta n)^3/54=(1/54:ℝ)/(scale n:ℝ)^180000 := by
    dsimp [zeta]
    simp only [div_pow,one_pow,← pow_mul]
    ring
  have pathid : Real.exp (1-(min (auxiliary n).absorber (u n))^3*n/12)=
      Real.exp 1*Real.exp (-((min (auxiliary n).absorber (u n))^3/12)*n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold KotzigCaseAFinishCatalogue.error KotzigFinishingEstimateFinite.error
  rw [κ,pathid]
  unfold KotzigCaseAFinishAmplification.error
  simp only [pow_zero,pow_one,one_mul]
  ring

end KotzigCaseAFinishError
