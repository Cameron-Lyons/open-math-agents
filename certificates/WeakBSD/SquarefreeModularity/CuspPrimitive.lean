import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Tactic

/-! A normalized primitive of a holomorphic cusp expansion, for every positive
real width. Its value tends to zero as the imaginary part tends to infinity. -/
namespace CentralManin34
open Complex Filter Metric Function.Periodic
open scoped Topology Real

theorem cusp_disk_primitive {h : ℝ} (hh : 0<h) (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hz : f 0=0) :
    ∃ A : ℂ → ℂ, (∀ z : ℂ, 0<z.im → HasDerivAt A (f (qParam h z)) z) ∧
      Tendsto A (Filter.comap Complex.im atTop) (𝓝 0) := by
  let c : ℂ := 2*Real.pi*I/h
  have hc : c≠0 := div_ne_zero two_pi_I_ne_zero (by exact_mod_cast hh.ne')
  have hb : ball (0:ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ (by norm_num)
  have hs := (differentiableOn_dslope hb).mpr hd
  obtain ⟨G,hG⟩ := hs.isExactOn_ball
  let A (z : ℂ) := (G (qParam h z)-G 0)/c
  refine ⟨A,?_,?_⟩
  · intro z hz'
    let q := qParam h z
    have hq : q∈ball (0:ℂ) 1 := by simpa [q] using norm_qParam_lt_one hh hz'
    have hq0 : q≠0 := qParam_ne_zero z
    have hqd : HasDerivAt (qParam h) (q*c) z := by
      simpa only [qParam,q,c,id_eq,mul_one] using! (((hasDerivAt_id z).const_mul (2*(Real.pi:ℂ)*I)).div_const (h:ℂ)).cexp
    have H := (((hG _ hq).comp z hqd).sub_const (G 0)).div_const c
    have he : dslope f 0 q*(q*c)/c = f q := by
      rw [dslope_of_ne f hq0,slope_def_field,hz]
      simp only [sub_zero]
      field_simp [hq0,hc]
    rw [he] at H
    exact H
  · have hG0 := (hG 0 (mem_ball_self (by norm_num))).continuousAt
    have hlim := hG0.tendsto.comp ((qParam_tendsto hh).mono_right nhdsWithin_le_nhds)
    simpa [A] using (hlim.sub_const (G 0)).div_const c

/-- The imaginary-height limit normalizes the additive constant of a
primitive for a cusp form, including a translate expanded at another cusp. -/
theorem modular_primitive {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} [Γ.IsArithmetic]
    (F : CuspForm Γ k) {h : ℝ} (hh : 0<h) (hp : h∈Γ.strictPeriods) :
    ∃ A : ℂ → ℂ, (∀ z : ℂ, 0<z.im → HasDerivAt A (F (UpperHalfPlane.ofComplex z)) z) ∧
      Tendsto A (Filter.comap Complex.im atTop) (𝓝 0) := by
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex F hp
  obtain ⟨A,hD,hlim⟩ := cusp_disk_primitive hh (UpperHalfPlane.cuspFunction h F)
    (UpperHalfPlane.differentiableOn_cuspFunction_ball hh hper (ModularFormClass.holo F)
      (ModularFormClass.bdd_at_infty F))
    ((CuspFormClass.zero_at_infty F).cuspFunction_apply_zero hh)
  refine ⟨A,fun z hz => ?_,hlim⟩
  simpa only [UpperHalfPlane.cuspFunction,Function.Periodic.eq_cuspFunction hh.ne' hper,
    Function.comp_apply] using hD z hz

#print axioms modular_primitive
#print axioms cusp_disk_primitive
end CentralManin34
