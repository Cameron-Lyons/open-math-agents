import research.KotzigShortConnections

/-! # Quantitative short rainbow connections at varying reservoir densities -/
namespace KotzigShortPathRate
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed KotzigShortConnections

/-- Each of the disjoint deterministic paths costs five Bernoulli coordinates.
The estimate remains nonasymptotic, including at a density depending on n. -/
theorem rate {n : ℕ} (hn : 0 < n) (large : 16 ≤ n) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (k : ℕ)
    (budget : (k:ℝ) ≤ p^5*n/128) :
    prob (bitMass p) (fun w => ¬Robust hn (bitSet w) k) ≤
      (2*(n:ℝ)+1)^2*Real.exp (1-p^5*n/64) := by
  have h := robust_tail hn p p0 p1 (n/16) k (by omega)
  apply h.trans (mul_le_mul_of_nonneg_left _ (sq_nonneg _))
  have ppos := pow_nonneg p0 5
  have pup := pow_le_one₀ p0 p1 (n:=5)
  have z : 0 ≤ 1-p^5/2 := by linarith
  have zz : 1-p^5/2 ≤ Real.exp (-(p^5/2)) := by linarith [Real.add_one_le_exp (-(p^5/2))]
  have m : (n:ℝ) ≤ 16*(↑(n/16):ℝ)+15 := by exact_mod_cast (show n ≤ 16*(n/16)+15 by omega)
  calc
    (2:ℝ)^k*(1-p^5/2)^(n/16) ≤ (Real.exp 1)^k*(Real.exp (-(p^5/2)))^(n/16) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _)
        (pow_le_pow_left₀ z zz _) (pow_nonneg z _) (by positivity)
    _ = Real.exp ((k:ℝ)+(↑(n/16):ℝ)*(-(p^5/2))) := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,mul_one]
    _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left m ppos,mul_nonneg ppos (Nat.cast_nonneg (α:=ℝ) n)]

/-- Uniform upon observing both reservoirs, its failure probability tends
to zero at each fixed positive density. The budget can accommodate 7
exclusions per requested path by KotzigShortConnections.connect. -/
theorem whp (p ε : ℝ) (p0 : 0 < p) (p1 : p ≤ 1) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ)
      (w : Ω → Fin n ⊕ Host n → Bool), HasLaw ρ w (rates p p) →
      ∀ k : ℕ, (k:ℝ) ≤ p^5*n/128 → prob ρ (fun ω => ¬Robust hn (bitSet (w ω)) k) < ε := by
  let z := Real.exp (-(p^5/64))
  have z0 : 0 ≤ z := (Real.exp_pos _).le
  have z1 : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 z0 z1).const_mul (9*Real.exp 1)
  simp only [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const ε0,eventually_ge_atTop 16] with n small large
  intro hn Ω _ ρ w law k budget
  rw [law (fun v => ¬Robust hn (bitSet v) k)]
  have eq : mass (rates (K:=Fin n) (V:=Host n) p p) (fun v => ¬Robust hn (bitSet v) k) =
      prob (bitMass p) (fun v => ¬Robust hn (bitSet v) k) := by
    unfold mass prob; apply sum_congr rfl; intro v _
    by_cases h : Robust hn (bitSet v) k
    · simp [h]
    · simp only [h,not_false_eq_true,if_true,weight,bitMass]
      apply prod_congr rfl; intro i _; cases i <;> rfl
  rw [eq]
  apply (rate hn large p p0.le p1 k budget).trans_lt
  have exp : Real.exp (1-p^5*n/64) = Real.exp 1*z^n := by
    rw [show 1-p^5*n/64 = 1+n*(-(p^5/64)) by ring,Real.exp_add,Real.exp_nat_mul]
  rw [exp]
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have quad : (2*(n:ℝ)+1)^2 ≤ 9*(n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr n1) (show 0 ≤ 5*(n:ℝ)+1 by positivity)]
  apply lt_of_le_of_lt _ small
  nlinarith [mul_le_mul_of_nonneg_right quad (mul_nonneg (Real.exp_pos 1).le (pow_nonneg z0 n))]

end KotzigShortPathRate
