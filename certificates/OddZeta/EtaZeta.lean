import EtaIntegral

/-! Even/odd separation identifies the cube integral as a nonzero rational
multiple of the ordinary zeta value for every natural exponent at least two. -/
namespace OddZetaEuler
open Filter Finset
open scoped Topology

theorem shifted_sum {s : ℕ} (hs : 1 < s) : ∑' j, term s j = OddZetaTail.series s := by
  have h := (Real.summable_one_div_nat_pow.mpr hs).sum_add_tsum_nat_add 1
  simpa [term,OddZetaTail.series,show s ≠ 0 by omega] using h

set_option maxHeartbeats 1200000 in
theorem eta_eq_zeta_factor {s : ℕ} (hs : 1 < s) :
    eta s = (1-2/(2:ℝ)^s) * OddZetaTail.series s := by
  have E : Function.Injective (fun k : ℕ => 2*k) := fun a b h => by dsimp at h; omega
  have O : Function.Injective (fun k : ℕ => 2*k+1) := fun a b h => by dsimp at h; omega
  have sum := term_summable hs
  have ev := tsum_even_add_odd (f := term s) (sum.comp_injective E) (sum.comp_injective O)
  have alt := tsum_even_add_odd (f := fun k => (-1:ℝ)^k * term s k) (sum.alternating.comp_injective E) (sum.alternating.comp_injective O)
  change _ + _ = eta s at alt
  simp only [even_two,Even.mul_right,Even.neg_pow,one_pow,one_mul,
    pow_add,pow_one,mul_neg,mul_one,neg_mul,tsum_neg] at alt
  have odd : (∑' j : ℕ, term s (2*j+1)) = (1/(2:ℝ)^s) * OddZetaTail.series s := by
    rw [←shifted_sum hs,←tsum_mul_left]
    apply tsum_congr
    intro j
    simp only [term,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    rw [show 2*(j:ℝ)+1+1 = 2*(j+1) by ring,mul_pow]
    ring
  rw [shifted_sum hs] at ev
  rw [odd] at ev alt
  linear_combination ev - alt

theorem integral_eq_zeta {s : ℕ} (hs : 1 < s) :
    (targetIntegral s : ℂ) = (1-2/(2:ℂ)^s) * riemannZeta s := by
  rw [integral_eq_eta hs,eta_eq_zeta_factor hs,OddZetaTail.zeta_eq_series s hs]
  push_cast <;> rfl


#print axioms integral_eq_zeta
end OddZetaEuler
