import OMAReductions.R_mo_486656_R1

/-!
# Exterior derivative identity for planar generating functions (`mo-486656.R1.H4`)

Given smooth germs `φ, u, v : ℝ × ℝ → ℝ` at `0` satisfying `A φ z = u z * dx v z` and
`B φ z = u z * dy v z` on a neighborhood of `0`, we prove `jac u v z = 1` on a neighborhood of `0`.

By `Filter.Eventually.eventually_nhds`, every point `z` in a neighborhood of `0` has `φ, u, v`
smooth at `z` and both identities holding on a neighborhood of `z`. At such a point `z`:
- From `A φ = -dx φ` and `B φ = Prod.fst - dy φ`, taking `dy` and `dx` respectively yields
  `dx (B φ) z - dy (A φ) z = 1 - (dx (dy φ) z - dy (dx φ) z) = 1`, using symmetry of the second
  Fréchet derivative (`ContDiffAt.isSymmSndFDerivAt`).
- From `A φ =ᶠ[𝓝 z] u * dx v` and `B φ =ᶠ[𝓝 z] u * dy v`, the product rule yields
  `dx (B φ) z - dy (A φ) z = jac u v z + u z * (dx (dy v) z - dy (dx v) z) = jac u v z`.
Equating the two expressions gives `jac u v z = 1`.
-/

namespace OMA_mo_486656_R1_H4

open OMA.S_mo_486656 Filter
open scoped Topology ContDiff

noncomputable section

private lemma differentiableAt_eval_fderiv {f : GermFun} {z : Plane}
    (hf : ContDiffAt ℝ ∞ f z) (e : Plane) :
    DifferentiableAt ℝ (fun w => fderiv ℝ f w e) z := by
  have hfd : ContDiffAt ℝ (1 : ℕ∞) (fderiv ℝ f) z :=
    hf.fderiv_right (m := (1 : ℕ∞)) (by norm_cast)
  have happ : ContDiffAt ℝ (1 : ℕ∞) (fun w => (ContinuousLinearMap.apply ℝ ℝ e) (fderiv ℝ f w)) z :=
    (ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt.comp z hfd
  exact happ.differentiableAt (by simp)

private lemma fderiv_eval_fderiv_apply {f : GermFun} {z : Plane}
    (hf : ContDiffAt ℝ ∞ f z) (e₁ e₂ : Plane) :
    fderiv ℝ (fun w => fderiv ℝ f w e₂) z e₁ = fderiv ℝ (fderiv ℝ f) z e₁ e₂ := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := (1 : ℕ∞)) (by norm_cast)).differentiableAt (by simp)
  let L : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e₂
  have hcomp : HasFDerivAt (fun w => L (fderiv ℝ f w)) (L.comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    L.hasFDerivAt.comp z hfd.hasFDerivAt
  have heq : fderiv ℝ (fun w => fderiv ℝ f w e₂) z = L.comp (fderiv ℝ (fderiv ℝ f) z) :=
    hcomp.fderiv
  simpa [L] using congrArg (fun T : Plane →L[ℝ] ℝ => T e₁) heq

private lemma dx_dy_eq_dy_dx {f : GermFun} {z : Plane} (hf : ContDiffAt ℝ ∞ f z) :
    dx (dy f) z = dy (dx f) z := by
  have h1 : dx (dy f) z = fderiv ℝ (fderiv ℝ f) z (1, 0) (0, 1) :=
    fderiv_eval_fderiv_apply hf (1, 0) (0, 1)
  have h2 : dy (dx f) z = fderiv ℝ (fderiv ℝ f) z (0, 1) (1, 0) :=
    fderiv_eval_fderiv_apply hf (0, 1) (1, 0)
  have hsymm : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt (by simp; norm_cast)
  rw [h1, h2]
  exact hsymm (1, 0) (0, 1)

private lemma dx_mul {f g : GermFun} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w * g w) z = f z * dx g z + g z * dx f z := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  have hfd := congrArg (fun T : Plane →L[ℝ] ℝ => T (1, 0)) h.fderiv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hfd
  exact hfd

private lemma dy_mul {f g : GermFun} {z : Plane}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w * g w) z = f z * dy g z + g z * dy f z := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  have hfd := congrArg (fun T : Plane →L[ℝ] ℝ => T (0, 1)) h.fderiv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hfd
  exact hfd

end

end OMA_mo_486656_R1_H4

theorem OMA.solution : OMA.R_mo_486656_R1.H4 := by
  intro φ u v hφ hu hv hloc
  open OMA.S_mo_486656 OMA_mo_486656_R1_H4 Filter in
  filter_upwards [hφ, hu, hv, hloc.eventually_nhds] with z hφz huz hvz hlocz
  have hAeq : A φ =ᶠ[nhds z] fun w => u w * dx v w := hlocz.mono fun _ hw => hw.1
  have hBeq : B φ =ᶠ[nhds z] fun w => u w * dy v w := hlocz.mono fun _ hw => hw.2
  have hdxφ_diff : DifferentiableAt ℝ (dx φ) z := differentiableAt_eval_fderiv hφz (1, 0)
  have hdyφ_diff : DifferentiableAt ℝ (dy φ) z := differentiableAt_eval_fderiv hφz (0, 1)
  have hdxv_diff : DifferentiableAt ℝ (dx v) z := differentiableAt_eval_fderiv hvz (1, 0)
  have hdyv_diff : DifferentiableAt ℝ (dy v) z := differentiableAt_eval_fderiv hvz (0, 1)
  have hu_diff : DifferentiableAt ℝ u z := huz.differentiableAt (by simp)
  have hdyA_lhs : dy (A φ) z = -dy (dx φ) z := by
    have hneg : HasFDerivAt (A φ) (-(fderiv ℝ (dx φ) z)) z := hdxφ_diff.hasFDerivAt.neg
    simpa [dy] using congrArg (fun T : Plane →L[ℝ] ℝ => T (0, 1)) hneg.fderiv
  have hdxB_lhs : dx (B φ) z = 1 - dx (dy φ) z := by
    have hfst : HasFDerivAt (fun w : Plane => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsub : HasFDerivAt (B φ) ((ContinuousLinearMap.fst ℝ ℝ ℝ) - fderiv ℝ (dy φ) z) z :=
      hfst.sub hdyφ_diff.hasFDerivAt
    simpa [dx] using congrArg (fun T : Plane →L[ℝ] ℝ => T (1, 0)) hsub.fderiv
  have hdyA_rhs : dy (A φ) z = u z * dy (dx v) z + dx v z * dy u z := by
    have hfd : fderiv ℝ (A φ) z = fderiv ℝ (fun w => u w * dx v w) z := hAeq.fderiv_eq
    change (fderiv ℝ (A φ) z) (0, 1) = _
    rw [hfd]
    exact dy_mul hu_diff hdxv_diff
  have hdxB_rhs : dx (B φ) z = u z * dx (dy v) z + dy v z * dx u z := by
    have hfd : fderiv ℝ (B φ) z = fderiv ℝ (fun w => u w * dy v w) z := hBeq.fderiv_eq
    change (fderiv ℝ (B φ) z) (1, 0) = _
    rw [hfd]
    exact dx_mul hu_diff hdyv_diff
  have hφ_symm : dx (dy φ) z = dy (dx φ) z := dx_dy_eq_dy_dx hφz
  have hv_symm : dx (dy v) z = dy (dx v) z := dx_dy_eq_dy_dx hvz
  have h1 : 1 - dx (dy φ) z = u z * dx (dy v) z + dy v z * dx u z := hdxB_lhs.symm.trans hdxB_rhs
  have h2 : -dy (dx φ) z = u z * dy (dx v) z + dx v z * dy u z := hdyA_lhs.symm.trans hdyA_rhs
  rw [hφ_symm, hv_symm] at h1
  unfold jac
  linear_combination h2 - h1
