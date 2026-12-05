import OMAReductions.R_mo_486656_R1

/-!
# Necessity of the zero-set criterion for planar generating functions (`mo-486656.R1.H1`)

Suppose `φ : ℝ × ℝ → ℝ` satisfies `Generates φ`: there exist smooth germs `u, v` at `0` with
`u 0 = 0`, `v 0 = 0`, and near `0`, `jac u v z = 1`, `A φ z = u z * dx v z`, and
`B φ z = u z * dy v z`.

Evaluating at `0` gives `A φ 0 = 0` and `B φ 0 = 0`. Since `jac u v 0 = 1 ≠ 0`, both
`fderiv ℝ u 0 ≠ 0` and `(dx v 0 ≠ 0 ∨ dy v 0 ≠ 0)`.
- If `dx v 0 ≠ 0`, then by the product rule at `0` (where `u 0 = 0`),
  `fderiv ℝ (A φ) 0 = (dx v 0) • fderiv ℝ u 0 ≠ 0`. Moreover `dx v z ≠ 0` on a neighborhood of `0`,
  where `A φ z = 0` implies `u z = 0` and hence `B φ z = 0`. Thus `Tests (A φ) (B φ)`.
- Symmetrically, if `dy v 0 ≠ 0`, then `Tests (B φ) (A φ)`.
-/

namespace OMA_mo_486656_R1_H1

open OMA.S_mo_486656 Filter
open scoped Topology ContDiff

noncomputable section

private lemma differentiableAt_eval_fderiv {v : GermFun} (hv : smooth v) (e : Plane) :
    DifferentiableAt ℝ (fun z => fderiv ℝ v z e) 0 := by
  have hv0 : ContDiffAt ℝ ∞ v 0 := hv.self_of_nhds
  have hfd : ContDiffAt ℝ (1 : ℕ∞) (fderiv ℝ v) 0 :=
    hv0.fderiv_right (m := (1 : ℕ∞)) (by norm_cast)
  have happ : ContDiffAt ℝ (1 : ℕ∞) (fun z => (ContinuousLinearMap.apply ℝ ℝ e) (fderiv ℝ v z)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt.comp 0 hfd
  exact happ.differentiableAt (by simp)

private lemma tests_of_factor {f g u h₁ h₂ : GermFun}
    (hu_diff : DifferentiableAt ℝ u 0) (hu0 : u 0 = 0) (hfu0 : fderiv ℝ u 0 ≠ 0)
    (hh1_diff : DifferentiableAt ℝ h₁ 0) (hh1_0 : h₁ 0 ≠ 0)
    (hf : f =ᶠ[𝓝 (0 : Plane)] fun z => u z * h₁ z)
    (hg : g =ᶠ[𝓝 (0 : Plane)] fun z => u z * h₂ z) :
    Tests f g := by
  refine ⟨?_, ?_⟩
  · have hmul : HasFDerivAt (fun z => u z * h₁ z)
        (u 0 • fderiv ℝ h₁ 0 + h₁ 0 • fderiv ℝ u 0) 0 :=
      hu_diff.hasFDerivAt.mul hh1_diff.hasFDerivAt
    have hfd_eq : fderiv ℝ f 0 = h₁ 0 • fderiv ℝ u 0 := by
      rw [hf.fderiv_eq, hmul.fderiv, hu0, zero_smul, zero_add]
    rw [hfd_eq]
    exact smul_ne_zero hh1_0 hfu0
  · have hne : ∀ᶠ z in 𝓝 (0 : Plane), h₁ z ≠ 0 :=
      hh1_diff.continuousAt.eventually_ne hh1_0
    filter_upwards [hf, hg, hne] with z hfz hgz hnz hzero
    have hprod : u z * h₁ z = 0 := hfz.symm.trans hzero
    have huz : u z = 0 := (mul_eq_zero.mp hprod).resolve_right hnz
    rw [hgz, huz, zero_mul]

end

end OMA_mo_486656_R1_H1

theorem OMA.solution : OMA.R_mo_486656_R1.H1 := by
  intro φ hgen
  open OMA.S_mo_486656 Filter in
  rcases hgen with ⟨u, v, hu, hv, hu0, _, hloc⟩
  have hloc0 := hloc.self_of_nhds
  have hA0 : A φ 0 = 0 := by
    rw [hloc0.2.1, hu0, zero_mul]
  have hB0 : B φ 0 = 0 := by
    rw [hloc0.2.2, hu0, zero_mul]
  have hjac0 : jac u v 0 = 1 := hloc0.1
  have hu_diff : DifferentiableAt ℝ u 0 :=
    hu.self_of_nhds.differentiableAt (by simp)
  have hfu0 : fderiv ℝ u 0 ≠ 0 := by
    intro hzero
    have hdxu : dx u 0 = 0 := by simp [dx, hzero]
    have hdyu : dy u 0 = 0 := by simp [dy, hzero]
    have : jac u v 0 = 0 := by simp [jac, hdxu, hdyu]
    linarith
  have hdxv_diff : DifferentiableAt ℝ (dx v) 0 :=
    OMA_mo_486656_R1_H1.differentiableAt_eval_fderiv hv (1, 0)
  have hdyv_diff : DifferentiableAt ℝ (dy v) 0 :=
    OMA_mo_486656_R1_H1.differentiableAt_eval_fderiv hv (0, 1)
  have hA_eq : A φ =ᶠ[nhds (0 : Plane)] fun z => u z * dx v z :=
    hloc.mono fun _ hz => hz.2.1
  have hB_eq : B φ =ᶠ[nhds (0 : Plane)] fun z => u z * dy v z :=
    hloc.mono fun _ hz => hz.2.2
  refine ⟨hA0, hB0, ?_⟩
  by_cases hdxv0 : dx v 0 ≠ 0
  · exact Or.inl (OMA_mo_486656_R1_H1.tests_of_factor hu_diff hu0 hfu0
      hdxv_diff hdxv0 hA_eq hB_eq)
  · push Not at hdxv0
    have hdyv0 : dy v 0 ≠ 0 := by
      intro h0
      have : jac u v 0 = 0 := by simp [jac, hdxv0, h0]
      linarith
    exact Or.inr (OMA_mo_486656_R1_H1.tests_of_factor hu_diff hu0 hfu0
      hdyv_diff hdyv0 hB_eq hA_eq)
