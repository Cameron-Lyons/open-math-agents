import FerreiraBoundary
import Mathlib.Analysis.Complex.Convex

/-! The double pole rules out a differentiable boundary correction for Ferreira's
prime sum at λ=1/2 and therefore rules out the asserted holomorphic extension. -/
namespace FerreiraObstruction
open FerreiraMellin FerreiraBoundary PrimeLayerFormula Complex Filter Topology Set
open MeasureTheory
noncomputable section

private theorem principal_transform {z : ℂ} (hz : 1 < z.re) :
    HasMellin (E:=ℂ) FerreiraBoundary.principal z (1/(z-1)) := by
  have ha : 0 < z.re + (-1:ℂ).re := by simp; linarith
  simpa only [FerreiraBoundary.principal, Complex.cpow_neg_one, sub_eq_add_neg] using!
    hasMellin_cpow_Ioc (-1) (s:=z) ha

private theorem constant_transform (c : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasMellin (constant c) z (c/z) := by
  have one := hasMellin_one_Ioc hz
  have h := hasMellin_const_smul one.1 c
  rw [one.2] at h
  have eq : (fun t : ℝ => c * (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) t) = constant c := by
    funext t
    by_cases h : t ∈ Ioc (0:ℝ) 1 <;> simp [constant,h]
  simpa only [smul_eq_mul, eq, mul_one_div] using h

private def expr (z : ℂ) := Gamma z * continued ((1+z)/2) / 2

private theorem initial {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0)
    (h : (fun t : ℝ => tau t - (t:ℂ)⁻¹) =ᶠ[𝓝[>] 0] f) {z : ℂ} (hz : 1 < z.re) :
    expr z = mellin (rem (f 0)) z + 1/(z-1) + f 0/z := by
  have a := principal_transform hz
  have b := constant_transform (f 0) (show 0<z.re by linarith)
  have r := mellinConvergent_of_isBigO_rpow_exp (s:=z) (b:= -1) (by norm_num : 0<(1/2:ℝ))
    (local_rem (f 0)) (decay_rem _) (by simpa only [neg_neg] using near_rem hf h) (by linarith)
  have first := hasMellin_add r a.1
  have next := hasMellin_add first.1 b.1
  rw [first.2,a.2,b.2] at next
  have eq : (fun t => rem (f 0) t + principal t + constant (f 0) t) = tau := by
    funext t; simp only [rem,Pi.sub_apply]; abel
  rw [eq] at next
  exact (transform z hz).symm.trans next.2

private def domain := {z : ℂ | -(1/4:ℝ) < z.re}

private theorem mer_expr {z : ℂ} (hz : z ∈ domain) : MeromorphicAt expr z := by
  have lin : AnalyticAt ℂ (fun w : ℂ => (1+w)/2) z := by fun_prop
  have inner : 1/3 < ((1+z)/2).re := by
    change -(1/4:ℝ) < z.re at hz
    rw [Complex.div_ofNat_re]; simp; linarith
  exact ((Meromorphic.Gamma z).mul ((meromorphic inner).comp_analyticAt (g:=fun w : ℂ => (1+w)/2) lin)).div
    (analyticAt_const (v:=(2:ℂ))).meromorphicAt

/-- Even a real-differentiable correction at zero agreeing on the positive axis
is impossible. -/
theorem no_differentiable_correction (f : ℝ → ℂ) (hf : DifferentiableAt ℝ f 0) :
    ¬ ((fun t : ℝ => tau t - (t:ℂ)⁻¹) =ᶠ[𝓝[>] 0] f) := by
  intro h
  let A : ℂ → ℂ := id * expr
  let B (z : ℂ) := z*(mellin (rem (f 0)) z + 1/(z-1)) + f 0
  have zero_mem : (0:ℂ) ∈ domain := by norm_num [domain]
  have two_mem : (2:ℂ) ∈ domain := by norm_num [domain]
  have amer : MeromorphicOn A domain := fun z hz => (analyticAt_id.meromorphicAt).mul (mer_expr hz)
  have reg (z : ℂ) (hz : z ∈ domain) : AnalyticAt ℂ (mellin (rem (f 0))) z :=
    regular hf h (lt_trans (by norm_num : (-1:ℝ) < -(1/4)) hz)
  have bmer : MeromorphicOn B domain := by
    intro z hz
    have rat : MeromorphicAt (fun w : ℂ => 1/(w-1)) z := by fun_prop
    exact (analyticAt_id.meromorphicAt.mul ((reg z hz).meromorphicAt.add rat)).add analyticAt_const.meromorphicAt
  have diff : MeromorphicOn (A-B) domain := fun z hz => (amer z hz).sub (bmer z hz)
  have both : (A-B) =ᶠ[𝓝[≠] (2:ℂ)] 0 := by
    have nh : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds nh] with z hz
    change 1 < z.re at hz
    have nz : z ≠ 0 := by intro e; norm_num [e] at hz
    change z*expr z - (z*(_ + _) + _) = 0
    rw [initial hf h hz]
    field_simp
    ring
  have eq_at_zero : meromorphicOrderAt (A-B) (0:ℂ) = ⊤ := by
    by_contra ne
    have ne' := diff.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt _).isPreconnected zero_mem two_mem ne
    exact ne' (meromorphicOrderAt_eq_top_iff.mpr both)
  have agree : A =ᶠ[𝓝[≠] (0:ℂ)] B := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp eq_at_zero] with z hz
    exact sub_eq_zero.mp hz
  have analyticB : AnalyticAt ℂ B 0 := by
    have rat : AnalyticAt ℂ (fun w : ℂ => 1/(w-1)) 0 :=
      analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
    exact (analyticAt_id.mul ((reg _ zero_mem).add rat)).add analyticAt_const
  have neg : meromorphicOrderAt A 0 = -1 := by
    rw [show A = id * expr from rfl, meromorphicOrderAt_mul analyticAt_id.meromorphicAt (mer_expr zero_mem),
      meromorphicOrderAt_id, show meromorphicOrderAt expr 0 = -2 from PrimeHalfPole.double_pole]
    decide
  have nonneg := analyticB.meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr agree, neg] at nonneg
  exact (by decide : ¬(0 ≤ (-1 : WithTop ℤ))) nonneg

/-- Ferreira v4, Proposition 2.18 at λ=1/2 would give precisely such an
analytic germ after restriction to positive real arguments. -/
theorem no_analytic_correction (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    ¬ ((fun t : ℝ => tau t - (t:ℂ)⁻¹) =ᶠ[𝓝[>] 0] (fun t : ℝ => F t)) := by
  apply no_differentiable_correction
  have hf : DifferentiableAt ℝ F (Complex.ofReal (0:ℝ)) := by simpa only [Complex.ofReal_zero] using hF.differentiableAt.restrictScalars ℝ
  exact hf.comp (f:=Complex.ofReal) 0 Complex.ofRealCLM.differentiableAt

#print axioms no_differentiable_correction
#print axioms no_analytic_correction
end
end FerreiraObstruction
