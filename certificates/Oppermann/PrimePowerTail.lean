import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic

/-! Holomorphy of the prime-power remainder after removing the first J
prime-power layers from the logarithmic derivative of the zeta function. -/
namespace PrimePowerTail
open ArithmeticFunction Filter Complex
open scoped LSeries.notation Classical
noncomputable section

def index (J : ℕ) (pk : Nat.Primes × ℕ) := (pk.1 : ℕ) ^ (pk.2 + J + 1)
def tail (J : ℕ) (n : ℕ) : ℂ := if n ∈ Set.range (index J) then (vonMangoldt n : ℂ) else 0

theorem index_injective (J : ℕ) : Function.Injective (index J) :=
  Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective |>.comp <|
    Function.Injective.prodMap (fun ⦃_ _⦄ h => h) (add_left_injective J)

private theorem log_sum (σ : ℝ) (big : 1 < σ) :
    Summable (fun p : Nat.Primes => Real.log (p:ℝ) * (p:ℝ)^(-σ)) := by
  have h := LSeriesSummable_vonMangoldt (s:=(σ:ℂ)) (by simpa using big)
  have hp := h.norm.comp_injective (i:=fun p : Nat.Primes => p.val) Subtype.val_injective
  apply hp.congr
  intro p
  rw [Function.comp_apply,LSeries.norm_term_eq,if_neg p.prop.ne_zero]
  simp only [vonMangoldt_apply_prime p.prop,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re,Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv,
    abs_of_nonneg (Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast p.prop.one_le))]

theorem summable (J : ℕ) (s : ℂ) (big : 1 < (J+1:ℕ)*s.re) :
    LSeriesSummable (tail J) s := by
  have pos : 0 < s.re := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ (J+1:ℕ) by positivity) h
    linarith
  let r := (2:ℝ)^(-s.re)
  have r0 : 0<r := Real.rpow_pos_of_pos (by norm_num) _
  have r1 : r<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr pos)
  let A (p : Nat.Primes) := Real.log (p:ℝ)*(p:ℝ)^(-((J+1:ℕ)*s.re))
  have a0 p : 0≤A p := mul_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_le)) (by positivity)
  have ma : Summable A := log_sum _ big
  have bound : Summable (fun pk : Nat.Primes × ℕ => A pk.1 * r^pk.2) := by
    apply (summable_prod_of_nonneg (fun pk => mul_nonneg (a0 _) (pow_nonneg r0.le _))).mpr
    refine ⟨fun p => (summable_geometric_of_lt_one r0.le r1).mul_left (A p),?_⟩
    simpa only [tsum_mul_left] using ma.mul_right (∑' k : ℕ,r^k)
  let g (n : ℕ) := ‖LSeries.term (tail J) s n‖
  change Summable (LSeries.term _ s)
  apply summable_norm_iff.mp
  apply ((index_injective J).summable_iff (f:=g) (fun n hn => by
    have h : tail J n = 0 := if_neg hn
    simp only [g,LSeries.norm_term_eq,h,norm_zero,zero_div,ite_self])).mp
  apply bound.of_nonneg_of_le (fun pk => norm_nonneg _) 
  rintro ⟨p,k⟩
  have p0 : (0:ℝ)<p := by exact_mod_cast p.prop.pos
  have p2 : (2:ℝ)≤p := by exact_mod_cast p.prop.two_le
  have lp := Real.log_nonneg (show 1≤(p:ℝ) by linarith)
  have mem : index J (p,k) ∈ Set.range (index J) := Set.mem_range_self _
  dsimp only [g,Function.comp_apply,Prod.fst,Prod.snd]
  have nz : index J (p,k) ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  rw [LSeries.norm_term_eq,if_neg nz,tail,if_pos mem]
  simp only [index,vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    vonMangoldt_apply_prime p.prop,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lp,Nat.cast_pow]
  rw [← Real.rpow_natCast_mul p0.le,div_eq_mul_inv,← Real.rpow_neg p0.le]
  rw [show -((k+J+1:ℕ)*s.re) = -((J+1:ℕ)*s.re) + (-s.re)*(k:ℝ) by push_cast; ring,
    Real.rpow_add p0, Real.rpow_mul_natCast p0.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_nonpos (by norm_num) p2 (by linarith)) _) (a0 p)

theorem holomorphic (J : ℕ) (s : ℂ) (hs : 1/(J+1:ℕ) < s.re) : AnalyticAt ℂ (LSeries (tail J)) s := by
  have c : 0 < ((J+1:ℕ):ℝ) := by positivity
  have ab : LSeries.abscissaOfAbsConv (tail J) ≤ ((1/((J+1:ℕ):ℝ):ℝ):EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    apply summable
    simpa [mul_comm] using (div_lt_iff₀ c).mp hy
  exact LSeries_analyticOnNhd _ _ (ab.trans_lt (by exact_mod_cast hs))

#print axioms summable
#print axioms holomorphic
end
end PrimePowerTail
