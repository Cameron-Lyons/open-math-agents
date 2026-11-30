import PrimeLayerFormula
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The prime-square term forces a simple pole at one half. The argument
works even without knowing the value of the zeta function at one half:
the order of ζ(2s)/ζ(s)^2 there is an odd integer. -/
namespace PrimeHalfPole
open Complex Filter PrimePowerTail PrimeLayerFormula
open scoped Topology
noncomputable section

private theorem order_from_residue {f : ℂ → ℂ} {a : ℂ} (m : MeromorphicAt f a)
    (res : Tendsto (fun z => (z-a)*f z) (𝓝[≠] a) (𝓝 1)) :
    meromorphicOrderAt f a = -1 := by
  let g := fun z : ℂ => z-a
  have hg : MeromorphicAt g a := by dsimp [g]; fun_prop
  have h := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hg.mul m)).mp ⟨1,one_ne_zero,res⟩
  rw [meromorphicOrderAt_mul hg m,show meromorphicOrderAt g a=1 from meromorphicOrderAt_id_sub_const] at h
  cases q : meromorphicOrderAt f a with
  | top => simp [q] at h
  | coe k =>
    rw [q] at h
    change ((1:ℤ)+k : WithTop ℤ) = 0 at h
    have u : (1:ℤ)+k=0 := by exact_mod_cast h
    rw [show k = -1 by omega]; decide

abbrev half : ℂ := 1/2
private def scale (z : ℂ) := 2*z
private def ratio (s : ℂ) := riemannZeta (scale s) / riemannZeta s ^ 2

theorem pole : meromorphicOrderAt continued half = -1 := by
  have one := order_from_residue (zeta_meromorphic 1) riemannZeta_residue_one
  have nz (z : ℂ) : meromorphicOrderAt riemannZeta z ≠ ⊤ :=
    zeta_meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨1,by rw [one]; decide⟩ z
  have sc : AnalyticAt ℂ scale half := by change AnalyticAt ℂ (fun z : ℂ => 2*z) half; fun_prop
  have scd z : deriv scale z = 2 := by change deriv (fun w : ℂ => 2*w) z=2; simp
  have sc1 : scale half = 1 := by norm_num [scale,half]
  have comp : meromorphicOrderAt (riemannZeta ∘ scale) half = -1 := by
    rw [meromorphicOrderAt_comp_of_deriv_ne_zero sc (by rw [scd]; norm_num),sc1,one]
  have mc := (zeta_meromorphic (scale half)).comp_analyticAt sc
  have mr : MeromorphicAt ratio half := mc.div ((zeta_meromorphic half).pow 2)
  obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (nz half)
  have exactOrder : meromorphicOrderAt ratio half = ((-1-2*k:ℤ):WithTop ℤ) := by
    change meromorphicOrderAt ((riemannZeta ∘ scale) / riemannZeta^2) half = _
    rw [meromorphicOrderAt_div mc ((zeta_meromorphic half).pow 2),comp,
      meromorphicOrderAt_pow (zeta_meromorphic half),← hk]
    norm_cast
  have principal := meromorphicOrderAt_logDeriv_eq_neg_one mr (by rw [exactOrder]; exact_mod_cast (show -1-2*k ≠ 0 by omega))
    (by rw [exactOrder]; exact WithTop.coe_ne_top)
  let main (z : ℂ) := D z - D (2*z)
  have identity : logDeriv ratio =ᶠ[𝓝[≠] half] fun z => 2*main z := by
    have ch := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero mc).mp (by rw [comp]; decide)
    have wh := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (zeta_meromorphic half)).mp (nz half)
    have ne1 : half ∈ ({1}:Set ℂ)ᶜ := by norm_num [half]
    filter_upwards [ch,wh,eventually_mem_nhdsWithin,nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds ne1)] with z hc hw hz h1
    have hs1 : scale z ≠ 1 := by
      intro h; apply hz; change z=1/2; dsimp [scale] at h; linear_combination h/2
    have u := differentiableAt_riemannZeta hs1
    have v := differentiableAt_riemannZeta (s:=z) h1
    have scZ : DifferentiableAt ℂ scale z := by change DifferentiableAt ℂ (fun w : ℂ => 2*w) z; fun_prop
    have h := logDeriv_div (f:=riemannZeta ∘ scale) (g:=fun w => riemannZeta w^2) z hc (pow_ne_zero 2 hw) (u.comp z scZ) (v.pow 2)
    change logDeriv (fun w => (riemannZeta ∘ scale) w / riemannZeta w ^ 2) z = _
    rw [h,logDeriv_comp u scZ,logDeriv_fun_pow v,scd]
    simp only [main,D,logDeriv_apply,scale,Nat.cast_ofNat]
    ring
  have q : meromorphicOrderAt main half = -1 := by
    rw [meromorphicOrderAt_congr identity] at principal
    simpa only [show (fun z => 2*main z) = (fun _ : ℂ => (2:ℂ))*main from rfl,
      meromorphicOrderAt_mul_of_ne_zero (analyticAt_const (v:=(2:ℂ))) (by norm_num)] using principal
  let rem (z : ℂ) := LSeries (tail 1) (2*z) - LSeries (tail 2) z
  have hr : AnalyticAt ℂ rem half := ((holomorphic 1 (scale half) (by rw [sc1]; norm_num)).comp sc).sub
    (holomorphic 2 half (by norm_num [half]))
  have eq : continued = main + rem := by funext z; dsimp [continued,main,rem]; ring
  rw [eq,meromorphicOrderAt_add_eq_left_of_lt hr.meromorphicAt (by rw [q]; exact lt_of_lt_of_le (by decide : (-1:WithTop ℤ)<0) hr.meromorphicOrderAt_nonneg),q]

/-- The analytic expression in the Mellin transform at λ=1/2 has order -2:
one pole from Gamma and one from the prime logarithm series. -/
theorem double_pole : meromorphicOrderAt (fun z : ℂ => Gamma z * continued ((1+z)/2) / 2) 0 = -2 := by
  have g := order_from_residue (Meromorphic.Gamma 0) (by simpa using tendsto_self_mul_Gamma_nhds_zero)
  let h (z : ℂ) := (1+z)/2
  have a : AnalyticAt ℂ h 0 := by dsimp [h]; fun_prop
  have at0 : h 0 = half := by simp [h,half]
  have ord : meromorphicOrderAt (continued ∘ h) 0 = -1 := by
    rw [meromorphicOrderAt_comp_of_deriv_ne_zero a (by simp [h]),at0,pole]
  have m := (meromorphic (s:=h 0) (by rw [at0]; norm_num [half])).comp_analyticAt a
  change meromorphicOrderAt ((Gamma*(continued ∘ h))/(fun _ : ℂ => (2:ℂ))) 0 = _
  rw [meromorphicOrderAt_div ((Meromorphic.Gamma 0).mul m) (by fun_prop),
    meromorphicOrderAt_mul (Meromorphic.Gamma 0) m,g,ord]
  norm_num [meromorphicOrderAt_const]
  decide

#print axioms pole
#print axioms double_pole
end
end PrimeHalfPole
