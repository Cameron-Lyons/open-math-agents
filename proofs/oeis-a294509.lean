import OMAStatements.S_oeis_a294509

-- Problem: A294509: a(n) is the least value of pi(n*m) - pi(n)*pi(m) for any positive m <= n.
-- Upstream: formal-conjectures statements/oeis-a294509.lean:0 (declaration OMA.S_oeis_a294509.main)
-- Credit: @Cameron-Lyons (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_oeis_a294509

open Real Finset Nat Chebyshev ArithmeticFunction MeasureTheory
open scoped Chebyshev

/-! ### Part 1: Elementary Chebyshev 1852 bounds on psi, theta, and primeCounting -/

/-- Chebyshev's 1852 constant alpha = log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30. -/
private noncomputable def alpha : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private lemma log_30_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  have h : (30 : ℝ) = 2 * 3 * 5 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private lemma log_900_eq : Real.log 900 = 2 * Real.log 30 := by
  have h : (900 : ℝ) = 30 ^ 2 := by norm_num
  rw [h, Real.log_pow]; norm_num

private lemma alpha_gt : (0.92129 : ℝ) < alpha := by
  unfold alpha
  rw [log_30_eq]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private lemma alpha_lt : alpha < (0.92130 : ℝ) := by
  unfold alpha
  rw [log_30_eq]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_900_gt : (6.80 : ℝ) < Real.log 900 := by
  rw [log_900_eq, log_30_eq]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private lemma log_404_gt_six : (6 : ℝ) < Real.log 404 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hexp]
  have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h2 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc (Real.exp 1) ^ 6 < (2.7182818286 : ℝ) ^ 6 := pow_lt_pow_left₀ h1 h2 (by norm_num)
    _ < 404 := by norm_num

private lemma log_55_gt_four : (4 : ℝ) < Real.log 55 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hexp]
  have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h2 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 := pow_lt_pow_left₀ h1 h2 (by norm_num)
    _ < 55 := by norm_num

/-- T(x) = log(floor(x)!). -/
private noncomputable def T (x : ℝ) : ℝ :=
  Real.log ((⌊x⌋₊ ! : ℕ) : ℝ)

private lemma floor_div_nat (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : ⌊x / (k : ℝ)⌋₊ = ⌊x⌋₊ / k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have hkr_pos : (0 : ℝ) < k := by exact_mod_cast hk_pos
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hk_pos]
    have h1 : (⌊x / (k : ℝ)⌋₊ : ℝ) ≤ x / (k : ℝ) := Nat.floor_le (by positivity)
    have h2 : ((⌊x / (k : ℝ)⌋₊ * k : ℕ) : ℝ) ≤ x := by
      push_cast; exact (le_div_iff₀ hkr_pos).mp h1
    exact (Nat.le_floor_iff hx).mpr h2
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hkr_pos]
    have h1 : ((⌊x⌋₊ / k * k : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ k
    push_cast at h1
    exact h1.trans (Nat.floor_le hx)

private lemma log_factorial_eq_sum_log (N : ℕ) :
    Real.log ((N ! : ℕ) : ℝ) = ∑ k ∈ Icc 1 N, Real.log (k : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    rw [ih, Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma log_factorial_eq_sum_psi (N : ℕ) :
    Real.log ((N ! : ℕ) : ℝ) = ∑ k ∈ Icc 1 N, ψ ((N : ℝ) / k) := by
  rw [log_factorial_eq_sum_log]
  have h1 : ∀ n ∈ Icc 1 N, Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, Λ d =
      ∑ k ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / k), Λ d := by
    have hs1 : ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, Λ d =
        ∑ p ∈ (Icc 1 N).sigma (fun n => n.divisors), Λ p.2 :=
      (Finset.sum_sigma (Icc 1 N) (fun n => n.divisors) (fun p => Λ p.2)).symm
    have hs2 : ∑ k ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / k), Λ d =
        ∑ p ∈ (Icc 1 N).sigma (fun k => Icc 1 (N / k)), Λ p.2 :=
      (Finset.sum_sigma (Icc 1 N) (fun k => Icc 1 (N / k)) (fun p => Λ p.2)).symm
    rw [hs1, hs2]
    refine Finset.sum_nbij (fun p => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hn1, hnN⟩, ⟨hdn, _⟩⟩ := hp
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hkpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos
      have hkN : n / d ≤ N := le_trans (Nat.div_le_self n d) hnN
      have hdle : d ≤ N / (n / d) := by
        rw [Nat.le_div_iff_mul_le hkpos]
        rw [Nat.mul_div_cancel' hdn]
        exact hnN
      exact ⟨⟨hkpos, hkN⟩, ⟨hdpos, hdle⟩⟩
    · intro ⟨n1, d1⟩ hp1 ⟨n2, d2⟩ hp2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hdiv, rfl⟩ := heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
      have : n1 = n2 := by
        calc n1 = n1 / d1 * d1 := (Nat.div_mul_cancel hp1.2.1).symm
          _ = n2 / d1 * d1 := by rw [hdiv]
          _ = n2 := Nat.div_mul_cancel hp2.2.1
      subst this; rfl
    · intro ⟨k, d⟩ hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      obtain ⟨⟨hk1, hkN⟩, ⟨hd1, hdle⟩⟩ := hq
      refine ⟨⟨k * d, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        have hkd : k * d ≤ N := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hdle
          linarith
        refine ⟨⟨by nlinarith, hkd⟩, ⟨dvd_mul_left d k, by positivity⟩⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨Nat.mul_div_cancel k (by omega), trivial⟩
    · intro ⟨n, d⟩ _; rfl
  rw [h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Chebyshev.psi_eq_sum_Icc, floor_div_nat (N : ℝ) (by positivity) k, Nat.floor_natCast]
  rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp only [ArithmeticFunction.map_zero, zero_add]
  rfl

private lemma T_eq_sum_psi (x : ℝ) (hx : 0 ≤ x) :
    T x = ∑ k ∈ Icc 1 ⌊x⌋₊, ψ (x / k) := by
  unfold T
  rw [log_factorial_eq_sum_psi]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Chebyshev.psi_eq_psi_coe_floor (x / k), Chebyshev.psi_eq_psi_coe_floor ((⌊x⌋₊ : ℝ) / k)]
  rw [floor_div_nat x hx k, floor_div_nat (⌊x⌋₊ : ℝ) (by positivity) k, Nat.floor_natCast]

/-- Elementary Stirling lower bound for integer n >= 1. -/
private lemma stirling_nat_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ ∑ k ∈ Icc 1 n, Real.log (k : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    have hm1 : 1 ≤ m := by omega
    have ihm := ih hm1
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : Real.log (((m : ℝ) + 1) / m) ≤ ((m : ℝ) + 1) / m - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at hlog
    have hmul : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog hm_pos.le
      have hsimp : (m : ℝ) * (((m : ℝ) + 1) / m - 1) = 1 := by field_simp; ring
      linarith
    push_cast
    linarith

/-- Elementary Stirling upper bound for integer n >= 1. -/
private lemma stirling_nat_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, Real.log (k : ℝ) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    have hm1 : 1 ≤ m := by omega
    have ihm := ih hm1
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hmul : ((m : ℝ) + 1) * (Real.log m - Real.log ((m : ℝ) + 1)) ≤ -1 := by
      have := mul_le_mul_of_nonneg_left hlog hm1_pos.le
      have hsimp : ((m : ℝ) + 1) * ((m : ℝ) / ((m : ℝ) + 1) - 1) = -1 := by field_simp; ring
      linarith
    push_cast
    linarith

/-- Stirling bounds for T(u) = log(floor(u)!) for real u >= 1. -/
private lemma T_bounds {u : ℝ} (hu : 1 ≤ u) :
    u * Real.log u - u - Real.log u + 1 ≤ T u ∧ T u ≤ u * Real.log u - u + Real.log u + 1 := by
  unfold T
  rw [log_factorial_eq_sum_log]
  set n : ℕ := ⌊u⌋₊
  have hn1 : 1 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hnu : (n : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hun : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu_pos : (0 : ℝ) < u := by linarith
  have hlo := stirling_nat_lower n hn1
  have hhi := stirling_nat_upper n hn1
  have hlog_un : Real.log (u / n) ≤ u / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hu_pos.ne' hn_pos.ne'] at hlog_un
  have h1 : (n : ℝ) * (Real.log u - Real.log n) ≤ u - n := by
    have := mul_le_mul_of_nonneg_left hlog_un hn_pos.le
    have hsimp : (n : ℝ) * (u / n - 1) = u - n := by field_simp
    linarith
  have hlog_nu : Real.log ((n : ℝ) / u) ≤ (n : ℝ) / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hn_pos.ne' hu_pos.ne'] at hlog_nu
  have h2 : u * (Real.log n - Real.log u) ≤ n - u := by
    have := mul_le_mul_of_nonneg_left hlog_nu hu_pos.le
    have hsimp : u * ((n : ℝ) / u - 1) = n - u := by field_simp
    linarith
  have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg hu
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log u := Real.log_le_log hn_pos hnu
  have hdiff_le : (u - n) * Real.log u ≤ Real.log u := by nlinarith
  have hdiff_ge : 0 ≤ (u - n) * Real.log n := mul_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast hn1))
  constructor <;> nlinarith

/-- Chebyshev's 1852 auxiliary function A(x). -/
private noncomputable def chebA (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private lemma chebA_bounds {x : ℝ} (hx : 30 ≤ x) :
    alpha * x - 5 * Real.log x + Real.log 900 - 1 ≤ chebA x ∧
    chebA x ≤ alpha * x + 5 * Real.log x - Real.log 900 - 1 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h1 := T_bounds (u := x) (by linarith)
  have h2 := T_bounds (u := x / 2) (by linarith)
  have h3 := T_bounds (u := x / 3) (by linarith)
  have h5 := T_bounds (u := x / 5) (by linarith)
  have h30 := T_bounds (u := x / 30) (by linarith)
  have hl2 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0.ne' (by norm_num)
  have hl3 : Real.log (x / 3) = Real.log x - Real.log 3 := Real.log_div hx0.ne' (by norm_num)
  have hl5 : Real.log (x / 5) = Real.log x - Real.log 5 := Real.log_div hx0.ne' (by norm_num)
  have hl30 : Real.log (x / 30) = Real.log x - Real.log 30 := Real.log_div hx0.ne' (by norm_num)
  rw [hl2] at h2; rw [hl3] at h3; rw [hl5] at h5; rw [hl30] at h30
  have h900 : Real.log 2 + Real.log 3 + Real.log 5 + Real.log 30 = Real.log 900 := by
    rw [log_900_eq, log_30_eq]; ring
  unfold chebA alpha
  constructor <;> linarith

/-- Partial sum S(m) = m - m/2 - m/3 - m/5 + m/30 is always 0 or 1. -/
private def chebS (m : ℕ) : ℤ :=
  (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ)

private lemma chebS_bounds (m : ℕ) : 0 ≤ chebS m ∧ chebS m ≤ 1 := by
  unfold chebS; omega

private lemma chebS_small (m : ℕ) (h1 : 1 ≤ m) (h5 : m ≤ 5) : chebS m = 1 := by
  unfold chebS; omega

private lemma chebS_zero : chebS 0 = 0 := by
  unfold chebS; omega

private lemma div_sub_pred_div (k d : ℕ) (hk : 1 ≤ k) (hd : 0 < d) :
    ((k / d : ℕ) : ℤ) - (((k - 1) / d : ℕ) : ℤ) = if d ∣ k then 1 else 0 := by
  by_cases h : d ∣ k
  · simp only [h, ↓reduceIte]
    have hq : k = d * (k / d) := (Nat.mul_div_cancel' h).symm
    have hpos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) h) hd
    have hpred : (k - 1) / d = k / d - 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k / d ≠ 0) with ⟨q, hq'⟩
      rw [hq'] at hq ⊢
      have h1 : k - 1 = d * q + (d - 1) := by
        rw [Nat.mul_succ] at hq; omega
      rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
      omega
    rw [hpred]; omega
  · simp only [h, ↓reduceIte]
    have hmod : k % d ≠ 0 := mt Nat.dvd_of_mod_eq_zero h
    have hpred : (k - 1) / d = k / d := by
      have h1 : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
      have h2 : k - 1 = d * (k / d) + (k % d - 1) := by omega
      have hlt : k % d - 1 < d := by have := Nat.mod_lt k hd; omega
      rw [h2, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]
    rw [hpred]; omega

private lemma T_div_eq_sum_filter (x : ℝ) (hx : 0 ≤ x) (d : ℕ) (hd : 0 < d) :
    T (x / d) = ∑ k ∈ Icc 1 ⌊x⌋₊, if d ∣ k then ψ (x / k) else 0 := by
  rw [T_eq_sum_psi (x / d) (by positivity)]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun j => d * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢
    have hj_le : (j : ℝ) ≤ x / d := (Nat.le_floor_iff (by positivity)).mp hj.2
    have hdj_le : ((d * j : ℕ) : ℝ) ≤ x := by
      push_cast
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      exact (le_div_iff₀' hd_pos).mp hj_le
    exact ⟨⟨by nlinarith, (Nat.le_floor_iff hx).mpr hdj_le⟩, dvd_mul_right d j⟩
  · intro j1 _ j2 _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkx⟩, ⟨j, rfl⟩⟩ := hk
    refine ⟨j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), rfl⟩
    · by_contra h; have hj0 : j = 0 := by omega
      subst hj0; simp at hk1
    · rw [Nat.le_floor_iff (by positivity)]
      have hle : ((d * j : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hkx
      push_cast at hle
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      exact (le_div_iff₀' hd_pos).mpr hle
  · intro j _
    rw [Nat.cast_mul, div_div]

private lemma chebA_eq_abel_sum (x : ℝ) (hx : 0 ≤ x) :
    chebA x = ∑ k ∈ Icc 1 ⌊x⌋₊, (chebS k : ℝ) * (ψ (x / k) - ψ (x / ((k : ℕ) + 1))) := by
  set N := ⌊x⌋₊
  have h1 : T x = ∑ k ∈ Icc 1 N, ψ (x / k) := T_eq_sum_psi x hx
  have h2 := T_div_eq_sum_filter x hx 2 (by omega)
  have h3 := T_div_eq_sum_filter x hx 3 (by omega)
  have h5 := T_div_eq_sum_filter x hx 5 (by omega)
  have h30 := T_div_eq_sum_filter x hx 30 (by omega)
  norm_num at h2 h3 h5 h30
  unfold chebA
  rw [h1, h2, h3, h5, h30]
  have hcomb : (∑ k ∈ Icc 1 N, ψ (x / k)) -
      (∑ k ∈ Icc 1 N, if 2 ∣ k then ψ (x / k) else 0) -
      (∑ k ∈ Icc 1 N, if 3 ∣ k then ψ (x / k) else 0) -
      (∑ k ∈ Icc 1 N, if 5 ∣ k then ψ (x / k) else 0) +
      (∑ k ∈ Icc 1 N, if 30 ∣ k then ψ (x / k) else 0) =
      ∑ k ∈ Icc 1 N, ((chebS k : ℝ) - (chebS (k - 1) : ℝ)) * ψ (x / k) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hd2 := div_sub_pred_div k 2 hk1 (by omega)
    have hd3 := div_sub_pred_div k 3 hk1 (by omega)
    have hd5 := div_sub_pred_div k 5 hk1 (by omega)
    have hd30 := div_sub_pred_div k 30 hk1 (by omega)
    have hc : chebS k - chebS (k - 1) =
        1 - (if 2 ∣ k then 1 else 0) - (if 3 ∣ k then 1 else 0) -
        (if 5 ∣ k then 1 else 0) + (if 30 ∣ k then 1 else 0) := by
      unfold chebS
      have hkm : (k : ℤ) - ((k - 1 : ℕ) : ℤ) = 1 := by omega
      linarith
    have hcr : (chebS k : ℝ) - (chebS (k - 1) : ℝ) =
        1 - (if 2 ∣ k then (1 : ℝ) else 0) - (if 3 ∣ k then (1 : ℝ) else 0) -
        (if 5 ∣ k then (1 : ℝ) else 0) + (if 30 ∣ k then (1 : ℝ) else 0) := by
      have := congrArg (Int.cast (R := ℝ)) hc
      push_cast at this
      simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using this
    rw [hcr]
    split_ifs <;> ring
  rw [hcomb]
  have hpsi_end : ψ (x / ((N : ℝ) + 1)) = 0 := by
    apply Chebyshev.psi_eq_zero_of_lt_two
    have hlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hdiv : x / ((N : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hlt
    linarith
  have habel : ∀ M : ℕ,
      ∑ k ∈ Icc 1 M, ((chebS k : ℝ) - (chebS (k - 1) : ℝ)) * ψ (x / k) =
      (∑ k ∈ Icc 1 M, (chebS k : ℝ) * (ψ (x / k) - ψ (x / ((k : ℕ) + 1)))) +
      (chebS M : ℝ) * ψ (x / ((M : ℕ) + 1)) := by
    intro M
    induction M with
    | zero => simp [chebS_zero]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
  rw [habel N]
  have hcast : ((N : ℕ) + 1 : ℝ) = (N : ℝ) + 1 := rfl
  rw [hcast, hpsi_end, mul_zero, add_zero]

private lemma sum_Icc_telescope (g : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Icc 1 M, (g k - g (k + 1)) = g 1 - g (M + 1) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      ring

private lemma chebA_le_psi {x : ℝ} (hx : 0 ≤ x) : chebA x ≤ ψ x := by
  rw [chebA_eq_abel_sum x hx]
  set N := ⌊x⌋₊
  rcases eq_or_ne N 0 with hN0 | hN0
  · rw [hN0]
    simp [Chebyshev.psi_nonneg]
  have hterm : ∀ k ∈ Icc 1 N,
      (chebS k : ℝ) * (ψ (x / k) - ψ (x / ((k : ℕ) + 1))) ≤
      ψ (x / k) - ψ (x / ((k : ℕ) + 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hS : (chebS k : ℝ) ≤ 1 := by exact_mod_cast (chebS_bounds k).2
    have hdiff : 0 ≤ ψ (x / k) - ψ (x / ((k : ℕ) + 1)) := by
      have hle : x / ((k : ℝ) + 1) ≤ x / (k : ℝ) :=
        div_le_div_of_nonneg_left hx (by positivity) (by linarith)
      linarith [Chebyshev.psi_mono hle]
    nlinarith
  calc ∑ k ∈ Icc 1 N, (chebS k : ℝ) * (ψ (x / k) - ψ (x / ((k : ℕ) + 1)))
      ≤ ∑ k ∈ Icc 1 N, (ψ (x / k) - ψ (x / ((k : ℕ) + 1))) := Finset.sum_le_sum hterm
    _ = ψ (x / 1) - ψ (x / ((N : ℕ) + 1)) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          sum_Icc_telescope (fun k => ψ (x / (k : ℝ))) N (by omega)
    _ ≤ ψ x := by
        rw [div_one]
        linarith [Chebyshev.psi_nonneg (x / ((N : ℕ) + 1))]

private lemma psi_sub_psi_div_six_le_chebA {x : ℝ} (hx : 6 ≤ x) :
    ψ x - ψ (x / 6) ≤ chebA x := by
  rw [chebA_eq_abel_sum x (by linarith)]
  set N := ⌊x⌋₊
  have h5N : 5 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hsub : Icc (1 : ℕ) 5 ⊆ Icc 1 N := Finset.Icc_subset_Icc_right h5N
  have hnn : ∀ k ∈ Icc 1 N, 0 ≤ (chebS k : ℝ) * (ψ (x / k) - ψ (x / ((k : ℕ) + 1))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hS : (0 : ℝ) ≤ chebS k := by exact_mod_cast (chebS_bounds k).1
    have hdiff : 0 ≤ ψ (x / k) - ψ (x / ((k : ℕ) + 1)) := by
      have hle : x / ((k : ℝ) + 1) ≤ x / (k : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
      linarith [Chebyshev.psi_mono hle]
    exact mul_nonneg hS hdiff
  calc ψ x - ψ (x / 6)
      = ∑ k ∈ Icc (1 : ℕ) 5, (ψ (x / k) - ψ (x / ((k : ℕ) + 1))) := by
        have ht := sum_Icc_telescope (fun k => ψ (x / (k : ℝ))) 5 (by omega)
        norm_num at ht
        simpa [Nat.cast_add, Nat.cast_one] using ht.symm
    _ = ∑ k ∈ Icc (1 : ℕ) 5, (chebS k : ℝ) * (ψ (x / k) - ψ (x / ((k : ℕ) + 1))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hSk : chebS k = 1 := chebS_small k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
        rw [hSk]; norm_num
    _ ≤ ∑ k ∈ Icc 1 N, (chebS k : ℝ) * (ψ (x / k) - ψ (x / ((k : ℕ) + 1))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)

/-- Explicit Chebyshev 1852 lower bound on psi(x) for x >= 30. -/
private lemma psi_lower_cheb {x : ℝ} (hx : 30 ≤ x) :
    alpha * x - 5 * Real.log x + 5 ≤ ψ x := by
  have h1 := (chebA_bounds hx).1
  have h2 := chebA_le_psi (by linarith : 0 ≤ x)
  have h900 := log_900_gt
  linarith

/-- Explicit Chebyshev 1852 lower bound on pi(N) for N >= 30. -/
private lemma pi_lower_cheb {N : ℕ} (hN : 30 ≤ N) :
    alpha * (N : ℝ) / Real.log N - 5 ≤ (Nat.primeCounting N : ℝ) := by
  have hNr : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hpsi := psi_lower_cheb hNr
  have hle := Chebyshev.psi_le_primeCounting_mul_log N
  have hdiv : (alpha * (N : ℝ) - 5 * Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
      (Nat.primeCounting N : ℝ) := by
    rw [div_le_iff₀ hlog_pos]
    linarith
  have hring : (alpha * (N : ℝ) - 5 * Real.log (N : ℝ)) / Real.log (N : ℝ) =
      alpha * (N : ℝ) / Real.log (N : ℝ) - 5 := by
    field_simp
  linarith

/-! ### Part 1b: Linear upper bound psi(x) <= 1.13 * x and upper bounds on pi(N) -/

private lemma lcmUpto_mono {a b : ℕ} (h : a ≤ b) : Nat.lcmUpto a ≤ Nat.lcmUpto b := by
  apply Nat.le_of_dvd (Nat.lcmUpto_pos b)
  unfold Nat.lcmUpto
  exact Finset.lcm_dvd fun k hk => Finset.dvd_lcm (Finset.Icc_subset_Icc_right h hk)

/-- Divide-and-conquer lcm of Icc lo hi with O(log(hi-lo)) recursion depth. -/
private def lcmRange : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi) / 2
      Nat.lcm (lcmRange fuel lo mid) (lcmRange fuel (mid + 1) hi)

private lemma lcmRange_eq (fuel lo hi : ℕ) (hle : lo ≤ hi) (hfuel : hi - lo < 2 ^ fuel) :
    lcmRange fuel lo hi = (Icc lo hi).lcm id := by
  induction fuel generalizing lo hi with
  | zero =>
    have heq : lo = hi := by simp at hfuel; omega
    subst heq; simp [lcmRange]
  | succ f ih =>
    unfold lcmRange
    by_cases h : hi ≤ lo
    · have heq : lo = hi := by omega
      subst heq; simp
    · simp only [h, ↓reduceIte]
      set mid := (lo + hi) / 2
      have h1 : lcmRange f lo mid = (Icc lo mid).lcm id :=
        ih lo mid (by omega) (by rw [pow_succ] at hfuel; omega)
      have h2 : lcmRange f (mid + 1) hi = (Icc (mid + 1) hi).lcm id :=
        ih (mid + 1) hi (by omega) (by rw [pow_succ] at hfuel; omega)
      rw [h1, h2]
      have hunion : Icc lo mid ∪ Icc (mid + 1) hi = Icc lo hi := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← hunion, Finset.lcm_union]
      rfl

/-- Fast binary exponentiation for 3^k (depth <= 12, stays below exponent threshold). -/
private def pow3Bin : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, k =>
    if k == 0 then 1
    else
      let half := pow3Bin fuel (k / 2)
      if k % 2 == 0 then half * half else 3 * half * half

private lemma pow3Bin_eq (fuel k : ℕ) (hfuel : k < 2 ^ fuel) : pow3Bin fuel k = 3 ^ k := by
  induction fuel generalizing k with
  | zero =>
    have hk : k = 0 := by simp at hfuel; omega
    subst hk; simp [pow3Bin]
  | succ f ih =>
    unfold pow3Bin
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [beq_iff_eq, hk0, ↓reduceIte]
      have hhalf : pow3Bin f (k / 2) = 3 ^ (k / 2) :=
        ih (k / 2) (by rw [pow_succ] at hfuel; omega)
      rw [hhalf]
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [← pow_add, show k / 2 + k / 2 = k by omega]
      · simp only [hev, ↓reduceIte]
        rw [mul_assoc, ← pow_add, ← pow_succ']
        congr 1; omega

/-- 49 checkpoints covering [1, 1450] with lcmUpto(hi) <= 3^lo. -/
private def lcmCheckpoints : List (ℕ × ℕ) :=
  [(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,16),(17,18),(19,22),(23,28),
   (29,30),(31,36),(37,42),(43,46),(47,52),(53,60),(61,70),(71,78),(79,88),
   (89,100),(101,108),(109,120),(121,136),(137,150),(151,166),(167,180),
   (181,196),(197,222),(223,242),(243,268),(269,292),(293,316),(317,352),
   (353,388),(389,430),(431,466),(467,508),(509,568),(569,618),(619,676),
   (677,742),(743,822),(823,910),(911,1008),(1009,1096),(1097,1212),
   (1213,1320),(1321,1394),(1395,1450)]

private def checkLcmList : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (lo, hi) :: rest, cur, acc =>
    if cur + 1 == lo && lo ≤ hi && hi - lo < 256 && lo < 2048 then
      let acc' := Nat.lcm acc (lcmRange 8 lo hi)
      decide (acc' ≤ pow3Bin 11 lo) && checkLcmList rest hi acc'
    else false

private lemma checkLcmList_sound (ps : List (ℕ × ℕ)) (cur acc : ℕ)
    (hacc : acc = Nat.lcmUpto cur)
    (hok : checkLcmList ps cur acc = true) :
    ∀ n, cur < n →
      (match ps.getLast? with | none => False | some (_, hi) => n ≤ hi) →
      Nat.lcmUpto n ≤ 3 ^ n := by
  induction ps generalizing cur acc with
  | nil => intro n _ h; simp at h
  | cons p rest ih =>
    rcases p with ⟨lo, hi⟩
    simp only [checkLcmList] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond hok
      obtain ⟨⟨⟨hlo_eq, hlo_le⟩, hspan⟩, hlo_lt⟩ := hcond
      obtain ⟨hle_pow, hrest⟩ := hok
      have hacc' : Nat.lcm acc (lcmRange 8 lo hi) = Nat.lcmUpto hi := by
        rw [lcmRange_eq 8 lo hi hlo_le (by norm_num; omega), hacc]
        unfold Nat.lcmUpto
        have hunion : Icc 1 cur ∪ Icc lo hi = Icc 1 hi := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [← hunion, Finset.lcm_union]
        rfl
      have hp3 : pow3Bin 11 lo = 3 ^ lo := pow3Bin_eq 11 lo (by norm_num; omega)
      intro n hcn hlast
      by_cases hnhi : n ≤ hi
      · calc Nat.lcmUpto n ≤ Nat.lcmUpto hi := lcmUpto_mono hnhi
          _ = Nat.lcm acc (lcmRange 8 lo hi) := hacc'.symm
          _ ≤ pow3Bin 11 lo := hle_pow
          _ = 3 ^ lo := hp3
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      · cases rest with
        | nil => simp at hlast; omega
        | cons q rest' =>
          have hlast' : match (q :: rest').getLast? with | none => False | some (_, hi') => n ≤ hi' := by
            simpa [List.getLast?_cons_cons] using hlast
          exact ih hi (Nat.lcm acc (lcmRange 8 lo hi)) hacc' hrest n (by omega) hlast'
    · simp at hok

private lemma lcmCheckpoints_ok : checkLcmList lcmCheckpoints 0 1 = true := by rfl

private lemma lcmUpto_le_three_pow (n : ℕ) (hn : n ≤ 1450) : Nat.lcmUpto n ≤ 3 ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.lcmUpto]
  exact checkLcmList_sound lcmCheckpoints 0 1 (by simp [Nat.lcmUpto]) lcmCheckpoints_ok
    n (by omega) (by simp [lcmCheckpoints]; omega)

/-- Linear upper bound psi(x) <= 1.13 * x for ALL x >= 0. -/
private lemma psi_le_linear (x : ℝ) (hx : 0 ≤ x) : ψ x ≤ (1.13 : ℝ) * x := by
  suffices hnat : ∀ N : ℕ, ψ (N : ℝ) ≤ (1.13 : ℝ) * (N : ℝ) by
    rw [Chebyshev.psi_eq_psi_coe_floor]
    exact (hnat ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsmall : N ≤ 1450
    · rw [Chebyshev.psi_eq_log_lcmUpto]
      have hlcm : (Nat.lcmUpto N : ℝ) ≤ (3 : ℝ) ^ N := by exact_mod_cast lcmUpto_le_three_pow N hsmall
      have hpos : (0 : ℝ) < Nat.lcmUpto N := by exact_mod_cast Nat.lcmUpto_pos N
      calc Real.log (Nat.lcmUpto N : ℝ)
          ≤ Real.log ((3 : ℝ) ^ N) := Real.log_le_log hpos hlcm
        _ = (N : ℝ) * Real.log 3 := Real.log_pow 3 N
        _ ≤ (1.13 : ℝ) * (N : ℝ) := by
            have h3 := Real.log_three_lt_d9
            nlinarith
    · have hN30 : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 30 ≤ N)
      have hN6 : (6 : ℝ) ≤ (N : ℝ) := by linarith
      have hsub := psi_sub_psi_div_six_le_chebA hN6
      have hA := (chebA_bounds hN30).2
      have hfl_lt : ⌊(N : ℝ) / 6⌋₊ < N := by
        have hf := floor_div_nat (N : ℝ) (by positivity) 6
        norm_num at hf
        rw [hf]
        omega
      have hih : ψ ((N : ℝ) / 6) ≤ (1.13 : ℝ) * ((N : ℝ) / 6) := by
        rw [Chebyshev.psi_eq_psi_coe_floor]
        exact (ih _ hfl_lt).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
      have hN_pos : (0 : ℝ) < N := by positivity
      have hlog_step : Real.log ((N : ℝ) / 1450) ≤ (N : ℝ) / 1450 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hN_pos.ne' (by norm_num)] at hlog_step
      have hlog1450 : Real.log (1450 : ℝ) ≤ (7.314 : ℝ) := by
        have hle : (1450 : ℝ) ≤ 2 ^ 2 * 3 * 5 ^ 3 := by norm_num
        calc Real.log (1450 : ℝ) ≤ Real.log (2 ^ 2 * 3 * 5 ^ 3 : ℝ) := Real.log_le_log (by norm_num) hle
          _ = 2 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
              rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
                Real.log_pow, Real.log_pow]; ring
          _ ≤ 7.314 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
      have hN_ge : (1451 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1451 ≤ N)
      have ha : alpha * (N : ℝ) ≤ (0.92130 : ℝ) * (N : ℝ) := by nlinarith [alpha_lt]
      have h900 := log_900_gt
      linarith

private lemma intervalIntegrable_inv_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (1 : ℝ) / (Real.log t) ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  intro t ht
  have hlt : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le ha ht.1)
  exact (continuousAt_const.div ((Real.continuousAt_log (by linarith [ht.1])).pow 2)
    (pow_ne_zero 2 hlt.ne')).continuousWithinAt

/-- Helper: Riemann upper bound on ∫_a^b dt / (log t)^2. -/
private lemma int_inv_log_sq_le {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (1 : ℝ) / (Real.log t) ^ 2 ≤ (b - a) / (Real.log a) ^ 2 := by
  have hmono := intervalIntegral.integral_mono_on hab (intervalIntegrable_inv_log_sq ha hab)
    intervalIntegrable_const
    (fun t ht => by
      have hlt : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      have hla : 0 < Real.log a := Real.log_pos ha
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hla.le hlt 2))
  simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hmono

private lemma int_inv_log_sq_step {a b c u v : ℝ} (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∫ t in a..b, (1 : ℝ) / (Real.log t) ^ 2 ≤ u)
    (h2 : (c - b) / (Real.log b) ^ 2 ≤ v) :
    ∫ t in a..c, (1 : ℝ) / (Real.log t) ^ 2 ≤ u + v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log_sq ha hab) (intervalIntegrable_inv_log_sq (by linarith) hbc)]
  linarith [int_inv_log_sq_le (by linarith : 1 < b) hbc]

private lemma riemann_term_le {d l c v : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hl : c ≤ l)
    (hv : d / c ^ 2 ≤ v) : d / l ^ 2 ≤ v := by
  have h1 : d / l ^ 2 ≤ d / c ^ 2 :=
    div_le_div_of_nonneg_left hd (by positivity) (pow_le_pow_left₀ hc.le hl 2)
  linarith

private lemma int_inv_log_sq_2_55 :
    ∫ t in (2 : ℝ)..55, (1 : ℝ) / (Real.log t) ^ 2 ≤ (10.1 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  have l4 : (1.386 : ℝ) ≤ Real.log 4 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num; linarith
  have l6 : (1.791 : ℝ) ≤ Real.log 6 := by
    have : (6 : ℝ) = 2 * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have l10 : (2.302 : ℝ) ≤ Real.log 10 := by
    have : (10 : ℝ) = 2 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have l15 : (2.708 : ℝ) ≤ Real.log 15 := by
    have : (15 : ℝ) = 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]; linarith
  have l25 : (3.218 : ℝ) ≤ Real.log 25 := by
    have : (25 : ℝ) = 5 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num; linarith
  have l40 : (3.688 : ℝ) ≤ Real.log 40 := by
    have : (40 : ℝ) = 2 ^ 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num; linarith
  have s1 : ∫ t in (2 : ℝ)..3, (1 : ℝ) / (Real.log t) ^ 2 ≤ (2.082 : ℝ) :=
    (int_inv_log_sq_le (by norm_num) (by norm_num)).trans
      (riemann_term_le (c := 0.6931) (by norm_num) (by norm_num) (by linarith) (by norm_num))
  have s2 : ∫ t in (2 : ℝ)..4, (1 : ℝ) / (Real.log t) ^ 2 ≤ 2.082 + 0.83 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s1
      (riemann_term_le (c := 1.098) (by norm_num) (by norm_num) (by linarith) (by norm_num))
  have s3 : ∫ t in (2 : ℝ)..6, (1 : ℝ) / (Real.log t) ^ 2 ≤ 2.082 + 0.83 + 1.042 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s2
      (riemann_term_le (c := 1.386) (by norm_num) (by norm_num) l4 (by norm_num))
  have s4 : ∫ t in (2 : ℝ)..10, (1 : ℝ) / (Real.log t) ^ 2 ≤ 2.082 + 0.83 + 1.042 + 1.248 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s3
      (riemann_term_le (c := 1.791) (by norm_num) (by norm_num) l6 (by norm_num))
  have s5 : ∫ t in (2 : ℝ)..15, (1 : ℝ) / (Real.log t) ^ 2 ≤ 2.082 + 0.83 + 1.042 + 1.248 + 0.944 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s4
      (riemann_term_le (c := 2.302) (by norm_num) (by norm_num) l10 (by norm_num))
  have s6 : ∫ t in (2 : ℝ)..25, (1 : ℝ) / (Real.log t) ^ 2 ≤ 2.082 + 0.83 + 1.042 + 1.248 + 0.944 + 1.364 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s5
      (riemann_term_le (c := 2.708) (by norm_num) (by norm_num) l15 (by norm_num))
  have s7 : ∫ t in (2 : ℝ)..40, (1 : ℝ) / (Real.log t) ^ 2 ≤ 2.082 + 0.83 + 1.042 + 1.248 + 0.944 + 1.364 + 1.449 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s6
      (riemann_term_le (c := 3.218) (by norm_num) (by norm_num) l25 (by norm_num))
  have s8 : ∫ t in (2 : ℝ)..55, (1 : ℝ) / (Real.log t) ^ 2 ≤ 2.082 + 0.83 + 1.042 + 1.248 + 0.944 + 1.364 + 1.449 + 1.103 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s7
      (riemann_term_le (c := 3.688) (by norm_num) (by norm_num) l40 (by norm_num))
  linarith

private lemma int_inv_log_sq_2_404 :
    ∫ t in (2 : ℝ)..404, (1 : ℝ) / (Real.log t) ^ 2 ≤ (24.0 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have h5 := Real.log_five_gt_d9
  have s0 := int_inv_log_sq_2_55
  have l55 : (4 : ℝ) ≤ Real.log 55 := log_55_gt_four.le
  have l80 : (4.382 : ℝ) ≤ Real.log 80 := by
    have : (80 : ℝ) = 2 ^ 4 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num; linarith
  have l120 : (4.787 : ℝ) ≤ Real.log 120 := by
    have : (120 : ℝ) = 2 ^ 3 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num; linarith
  have l200 : (5.298 : ℝ) ≤ Real.log 200 := by
    have : (200 : ℝ) = 2 ^ 3 * 5 ^ 2 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num; linarith
  have l300 : (5.703 : ℝ) ≤ Real.log 300 := by
    have : (300 : ℝ) = 2 ^ 2 * 3 * 5 ^ 2 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num; linarith
  have s1 : ∫ t in (2 : ℝ)..80, (1 : ℝ) / (Real.log t) ^ 2 ≤ 10.1 + 1.563 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s0
      (riemann_term_le (c := 4) (by norm_num) (by norm_num) l55 (by norm_num))
  have s2 : ∫ t in (2 : ℝ)..120, (1 : ℝ) / (Real.log t) ^ 2 ≤ 10.1 + 1.563 + 2.084 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s1
      (riemann_term_le (c := 4.382) (by norm_num) (by norm_num) l80 (by norm_num))
  have s3 : ∫ t in (2 : ℝ)..200, (1 : ℝ) / (Real.log t) ^ 2 ≤ 10.1 + 1.563 + 2.084 + 3.492 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s2
      (riemann_term_le (c := 4.787) (by norm_num) (by norm_num) l120 (by norm_num))
  have s4 : ∫ t in (2 : ℝ)..300, (1 : ℝ) / (Real.log t) ^ 2 ≤ 10.1 + 1.563 + 2.084 + 3.492 + 3.563 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s3
      (riemann_term_le (c := 5.298) (by norm_num) (by norm_num) l200 (by norm_num))
  have s5 : ∫ t in (2 : ℝ)..404, (1 : ℝ) / (Real.log t) ^ 2 ≤ 10.1 + 1.563 + 2.084 + 3.492 + 3.563 + 3.198 :=
    int_inv_log_sq_step (by norm_num) (by norm_num) (by norm_num) s4
      (riemann_term_le (c := 5.703) (by norm_num) (by norm_num) l300 (by norm_num))
  linarith

private lemma int_inv_log_sq_55_x {x : ℝ} (hx : 55 ≤ x) :
    ∫ t in (55 : ℝ)..x, (1 : ℝ) / (Real.log t) ^ 2 ≤
      2 * x / (Real.log x) ^ 2 - 2 * 55 / (Real.log 55) ^ 2 := by
  let G : ℝ → ℝ := fun t => 2 * t / (Real.log t) ^ 2
  let G' : ℝ → ℝ := fun t => 2 / (Real.log t) ^ 2 - 4 / (Real.log t) ^ 3
  have hderiv : ∀ t ∈ Set.uIcc (55 : ℝ) x, HasDerivAt G (G' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ => (Real.log s) ^ 2) (2 * Real.log t * t⁻¹) t := by
      have h := (Real.hasDerivAt_log ht0).pow 2
      have h2 : (2 : ℕ) * Real.log t ^ (2 - 1) * t⁻¹ = 2 * Real.log t * t⁻¹ := by norm_num
      rw [h2] at h
      exact h
    have hq := hd1.div hd2 (pow_ne_zero 2 hlt)
    have hderiv_eq : (2 * Real.log t ^ 2 - 2 * t * (2 * Real.log t * t⁻¹)) / (Real.log t ^ 2) ^ 2 = G' t := by
      simp only [G']; field_simp; ring
    rw [hderiv_eq] at hq
    exact hq
  have hintG' : IntervalIntegrable G' volume 55 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ((continuousAt_const.div ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hlt)).sub
      (continuousAt_const.div ((Real.continuousAt_log ht0).pow 3) (pow_ne_zero 3 hlt))).continuousWithinAt
  have hftc : ∫ t in (55 : ℝ)..x, G' t = G x - G 55 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintG'
  have hmono : ∫ t in (55 : ℝ)..x, (1 : ℝ) / (Real.log t) ^ 2 ≤ ∫ t in (55 : ℝ)..x, G' t := by
    apply intervalIntegral.integral_mono_on hx (intervalIntegrable_inv_log_sq (by norm_num) hx) hintG'
    intro t ht
    have hlog4 : (4 : ℝ) ≤ Real.log t :=
      log_55_gt_four.le.trans (Real.log_le_log (by norm_num) ht.1)
    have hlt_pos : 0 < Real.log t := by linarith
    simp only [G']
    have h4 : 4 / (Real.log t) ^ 3 ≤ 1 / (Real.log t) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hring : 2 / (Real.log t) ^ 2 - 1 / (Real.log t) ^ 2 = 1 / (Real.log t) ^ 2 := by ring
    linarith
  simp only [G] at hftc
  linarith

private lemma int_inv_log_sq_404_x {x : ℝ} (hx : 404 ≤ x) :
    ∫ t in (404 : ℝ)..x, (1 : ℝ) / (Real.log t) ^ 2 ≤
      (x / (Real.log x) ^ 2 + 4 * x / (Real.log x) ^ 3) -
      (404 / (Real.log 404) ^ 2 + 4 * 404 / (Real.log 404) ^ 3) := by
  let F : ℝ → ℝ := fun t => t / (Real.log t) ^ 2 + 4 * t / (Real.log t) ^ 3
  let F' : ℝ → ℝ := fun t => 1 / (Real.log t) ^ 2 + 2 / (Real.log t) ^ 3 - 12 / (Real.log t) ^ 4
  have hderiv : ∀ t ∈ Set.uIcc (404 : ℝ) x, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd_l2 : HasDerivAt (fun s : ℝ => (Real.log s) ^ 2) (2 * Real.log t * t⁻¹) t := by
      have h := (Real.hasDerivAt_log ht0).pow 2
      have h2 : (2 : ℕ) * Real.log t ^ (2 - 1) * t⁻¹ = 2 * Real.log t * t⁻¹ := by norm_num
      rw [h2] at h
      exact h
    have hd_l3 : HasDerivAt (fun s : ℝ => (Real.log s) ^ 3) (3 * (Real.log t) ^ 2 * t⁻¹) t := by
      have h := (Real.hasDerivAt_log ht0).pow 3
      have h3 : (3 : ℕ) * Real.log t ^ (3 - 1) * t⁻¹ = 3 * (Real.log t) ^ 2 * t⁻¹ := by norm_num
      rw [h3] at h
      exact h
    have hq1 := (hasDerivAt_id t).div hd_l2 (pow_ne_zero 2 hlt)
    have hq2 := ((hasDerivAt_id t).const_mul (4 : ℝ)).div hd_l3 (pow_ne_zero 3 hlt)
    have hsum := hq1.add hq2
    simp only [id_eq] at hsum
    have hderiv_eq : (1 * Real.log t ^ 2 - t * (2 * Real.log t * t⁻¹)) / (Real.log t ^ 2) ^ 2 +
        (4 * 1 * Real.log t ^ 3 - 4 * t * (3 * Real.log t ^ 2 * t⁻¹)) / (Real.log t ^ 3) ^ 2 = F' t := by
      simp only [F']; field_simp; ring
    rw [hderiv_eq] at hsum
    exact hsum
  have hintF' : IntervalIntegrable F' volume 404 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (((continuousAt_const.div ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hlt)).add
      (continuousAt_const.div ((Real.continuousAt_log ht0).pow 3) (pow_ne_zero 3 hlt))).sub
      (continuousAt_const.div ((Real.continuousAt_log ht0).pow 4) (pow_ne_zero 4 hlt))).continuousWithinAt
  have hftc : ∫ t in (404 : ℝ)..x, F' t = F x - F 404 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintF'
  have hmono : ∫ t in (404 : ℝ)..x, (1 : ℝ) / (Real.log t) ^ 2 ≤ ∫ t in (404 : ℝ)..x, F' t := by
    apply intervalIntegral.integral_mono_on hx (intervalIntegrable_inv_log_sq (by norm_num) hx) hintF'
    intro t ht
    have hlog6 : (6 : ℝ) ≤ Real.log t :=
      log_404_gt_six.le.trans (Real.log_le_log (by norm_num) ht.1)
    have hlt_pos : 0 < Real.log t := by linarith
    simp only [F']
    have h12 : 12 / (Real.log t) ^ 4 ≤ 2 / (Real.log t) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hlt_pos 3]
    linarith
  simp only [F] at hftc
  linarith

private lemma pi_upper_from_int {N : ℕ} (hN : 2 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤
      (1.13 : ℝ) * ((N : ℝ) / Real.log N + ∫ t in (2 : ℝ)..(N : ℝ), (1 : ℝ) / (Real.log t) ^ 2) := by
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hNr
  rw [Nat.floor_natCast] at hpi
  have htheta : θ (N : ℝ) ≤ (1.13 : ℝ) * (N : ℝ) :=
    (Chebyshev.theta_le_psi _).trans (psi_le_linear _ (by positivity))
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hdiv : θ (N : ℝ) / Real.log N ≤ (1.13 : ℝ) * ((N : ℝ) / Real.log N) := by
    have := div_le_div_of_nonneg_right htheta hlog_pos.le
    have hring : (1.13 : ℝ) * (N : ℝ) / Real.log N = 1.13 * ((N : ℝ) / Real.log N) := by ring
    linarith
  have hint_theta : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) volume 2 (N : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hNr]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq (N : ℝ)
  have hint_ub : IntervalIntegrable (fun t => (1.13 : ℝ) * (1 / Real.log t ^ 2)) volume 2 (N : ℝ) :=
    (intervalIntegrable_inv_log_sq (by norm_num) hNr).const_mul (1.13 : ℝ)
  have hint_le : ∫ t in (2 : ℝ)..(N : ℝ), θ t / (t * Real.log t ^ 2) ≤
      ∫ t in (2 : ℝ)..(N : ℝ), (1.13 : ℝ) * (1 / Real.log t ^ 2) := by
    apply intervalIntegral.integral_mono_on hNr hint_theta hint_ub
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have ht_th : θ t ≤ (1.13 : ℝ) * t :=
      (Chebyshev.theta_le_psi t).trans (psi_le_linear t ht_pos.le)
    rw [div_le_iff₀ (by positivity)]
    have hsimp : (1.13 : ℝ) * (1 / Real.log t ^ 2) * (t * Real.log t ^ 2) = (1.13 : ℝ) * t := by
      field_simp
    linarith
  rw [intervalIntegral.integral_const_mul] at hint_le
  linarith

/-- Explicit upper bound on pi(N) for N >= 55. -/
private lemma pi_upper_55 {N : ℕ} (hN : 55 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤
      (1.13 : ℝ) * ((N : ℝ) / Real.log N + 2 * (N : ℝ) / (Real.log N) ^ 2 + 4) := by
  have hNr : (55 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbase := pi_upper_from_int (by omega : 2 ≤ N)
  have hsplit : ∫ t in (2 : ℝ)..(N : ℝ), (1 : ℝ) / (Real.log t) ^ 2 =
      (∫ t in (2 : ℝ)..55, (1 : ℝ) / (Real.log t) ^ 2) +
      (∫ t in (55 : ℝ)..(N : ℝ), (1 : ℝ) / (Real.log t) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log_sq (by norm_num) (by norm_num))
      (intervalIntegrable_inv_log_sq (by norm_num) hNr)).symm
  have h1 := int_inv_log_sq_2_55
  have h2 := int_inv_log_sq_55_x hNr
  have hlog55_ub : Real.log 55 ≤ (4.095 : ℝ) := by
    have hle : (55 : ℝ) ≤ 2 ^ 2 * 3 * 5 := by norm_num
    calc Real.log 55 ≤ Real.log (2 ^ 2 * 3 * 5 : ℝ) := Real.log_le_log (by norm_num) hle
      _ = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]; ring
      _ ≤ 4.095 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hG55 : (6.5 : ℝ) ≤ 2 * 55 / (Real.log 55) ^ 2 := by
    have hpos : 0 < Real.log 55 := by linarith [log_55_gt_four]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Explicit upper bound on pi(N) for N >= 404. -/
private lemma pi_upper_404 {N : ℕ} (hN : 404 ≤ N) :
    (Nat.primeCounting N : ℝ) ≤
      (1.13 : ℝ) * ((N : ℝ) / Real.log N + (N : ℝ) / (Real.log N) ^ 2 +
        4 * (N : ℝ) / (Real.log N) ^ 3 + 6) := by
  have hNr : (404 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hbase := pi_upper_from_int (by omega : 2 ≤ N)
  have hsplit : ∫ t in (2 : ℝ)..(N : ℝ), (1 : ℝ) / (Real.log t) ^ 2 =
      (∫ t in (2 : ℝ)..404, (1 : ℝ) / (Real.log t) ^ 2) +
      (∫ t in (404 : ℝ)..(N : ℝ), (1 : ℝ) / (Real.log t) ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log_sq (by norm_num) (by norm_num))
      (intervalIntegrable_inv_log_sq (by norm_num) hNr)).symm
  have h1 := int_inv_log_sq_2_404
  have h2 := int_inv_log_sq_404_x hNr
  have hlog404_ub : Real.log 404 ≤ (6.004 : ℝ) := by
    have hle : (404 : ℝ) ≤ 3 ^ 4 * 5 := by norm_num
    calc Real.log 404 ≤ Real.log (3 ^ 4 * 5 : ℝ) := Real.log_le_log (by norm_num) hle
      _ = 4 * Real.log 3 + Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
      _ ≤ 6.004 := by linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hF404 : (18.6 : ℝ) ≤ 404 / (Real.log 404) ^ 2 + 4 * 404 / (Real.log 404) ^ 3 := by
    have hpos : 0 < Real.log 404 := by linarith [log_404_gt_six]
    have hsq : (11.2 : ℝ) ≤ 404 / (Real.log 404) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hcu : (7.4 : ℝ) ≤ 4 * 404 / (Real.log 404) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : (Real.log 404) ^ 3 ≤ (6.004 : ℝ) ^ 3 := pow_le_pow_left₀ hpos.le hlog404_ub 3
      nlinarith
    linarith
  linarith

/-- Sharp lower bound on theta(x) for x >= 30 via Mathlib's Costa Pereira theorem. -/
private lemma theta_lower_sharp {x : ℝ} (hx : 30 ≤ x) :
    alpha * x - 5 * Real.log x + 5 - 3.39 * Real.sqrt x ≤ θ x := by
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h1 : 1 ≤ x := by linarith
  have hsq : Real.sqrt x = x ^ (2 : ℝ)⁻¹ := by rw [Real.sqrt_eq_rpow, one_div]
  have h2 : ψ (x ^ (2 : ℝ)⁻¹) ≤ (1.13 : ℝ) * Real.sqrt x := by
    rw [hsq]; exact psi_le_linear (x ^ (2 : ℝ)⁻¹) (by positivity)
  have h3 : ψ (x ^ (3 : ℝ)⁻¹) ≤ (1.13 : ℝ) * Real.sqrt x := by
    have hr : x ^ (3 : ℝ)⁻¹ ≤ x ^ (2 : ℝ)⁻¹ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [hsq]
    exact (psi_le_linear _ (by positivity)).trans (by linarith)
  have h5 : ψ (x ^ (5 : ℝ)⁻¹) ≤ (1.13 : ℝ) * Real.sqrt x := by
    have hr : x ^ (5 : ℝ)⁻¹ ≤ x ^ (2 : ℝ)⁻¹ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    rw [hsq]
    exact (psi_le_linear _ (by positivity)).trans (by linarith)
  linarith [psi_lower_cheb hx]

/-- For x >= 1000, theta(x) >= 0.78 * x. -/
private lemma theta_ge_078 {x : ℝ} (hx : 1000 ≤ x) : (0.78 : ℝ) * x ≤ θ x := by
  have hth := theta_lower_sharp (by linarith : 30 ≤ x)
  have ha : (0.92129 : ℝ) * x ≤ alpha * x := by nlinarith [alpha_gt]
  have hlog : Real.log (x / 1000) ≤ x / 1000 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  have hlog1000 : Real.log (1000 : ℝ) ≤ (6.91 : ℝ) := by
    have : (1000 : ℝ) = 2 ^ 3 * 5 ^ 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hsqrt : Real.sqrt x ≤ x / 31 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hx2 : 1000 * x ≤ x * x := by nlinarith
    have hsq : (x / 31) ^ 2 = x * x / 961 := by ring
    linarith
  have h339 : (3.39 : ℝ) * Real.sqrt x ≤ (0.11 : ℝ) * x := by
    have h1 : (3.39 : ℝ) * Real.sqrt x ≤ (3.39 : ℝ) * (x / 31) := by linarith
    have h2 : (3.39 : ℝ) * (x / 31) ≤ (0.11 : ℝ) * x := by linarith
    linarith
  linarith

/-- Sharp lower bound on pi(N) for N >= 1000 (used for n = 3 and n = 7). -/
private lemma pi_lower_sharp {N : ℕ} (hN : 1000 ≤ N) :
    (alpha * (N : ℝ) - 5 * Real.log N + 5 - 3.39 * Real.sqrt N) / Real.log N +
      0.78 * ((N : ℝ) - 1000) / (Real.log N) ^ 2 ≤ (Nat.primeCounting N : ℝ) := by
  have hNr : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by linarith
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral h2N
  rw [Nat.floor_natCast] at hpi
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hth_div : (alpha * (N : ℝ) - 5 * Real.log N + 5 - 3.39 * Real.sqrt N) / Real.log N ≤
      θ (N : ℝ) / Real.log N :=
    div_le_div_of_nonneg_right (theta_lower_sharp (by linarith)) hlog_pos.le
  have hint_2_1000 : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) volume 2 1000 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq 1000
  have hint_1000_N : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) volume 1000 (N : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hNr]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq (N : ℝ)).mono_set
      (Set.Icc_subset_Icc_left (by norm_num))
  have hsplit : ∫ t in (2 : ℝ)..(N : ℝ), θ t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..1000, θ t / (t * Real.log t ^ 2)) +
      (∫ t in (1000 : ℝ)..(N : ℝ), θ t / (t * Real.log t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_2_1000 hint_1000_N).symm
  have hnn_first : 0 ≤ ∫ t in (2 : ℝ)..1000, θ t / (t * Real.log t ^ 2) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    exact div_nonneg (Chebyshev.theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have htail : 0.78 * ((N : ℝ) - 1000) / (Real.log N) ^ 2 ≤
      ∫ t in (1000 : ℝ)..(N : ℝ), θ t / (t * Real.log t ^ 2) := by
    have hconst : ∫ _ in (1000 : ℝ)..(N : ℝ), (0.78 : ℝ) / (Real.log N) ^ 2 ≤
        ∫ t in (1000 : ℝ)..(N : ℝ), θ t / (t * Real.log t ^ 2) := by
      apply intervalIntegral.integral_mono_on hNr intervalIntegrable_const hint_1000_N
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hlt_le : Real.log t ≤ Real.log (N : ℝ) := Real.log_le_log ht_pos ht.2
      have hsq : Real.log t ^ 2 ≤ Real.log (N : ℝ) ^ 2 := pow_le_pow_left₀ hlt_pos.le hlt_le 2
      have hth := theta_ge_078 ht.1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (0.78 : ℝ) * t * Real.log t ^ 2 ≤ θ t * Real.log t ^ 2 :=
        mul_le_mul_of_nonneg_right hth (sq_nonneg _)
      have h2 : θ t * Real.log t ^ 2 ≤ θ t * Real.log (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Chebyshev.theta_nonneg t)
      linarith
    have heval : ∫ _ in (1000 : ℝ)..(N : ℝ), (0.78 : ℝ) / (Real.log N) ^ 2 =
        0.78 * ((N : ℝ) - 1000) / (Real.log N) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  linarith

/-! ### Part 2: Asymptotic regimes for OEIS A294509 -/

/-- Witness reduction: to show a n <= f n m, it suffices to exhibit one m0 in [1, n] with f n m0 <= f n m. -/
private lemma a_le_of_witness {n m m0 : ℕ} (hm0_1 : 1 ≤ m0) (hm0_n : m0 ≤ n)
    (h : OMA.S_oeis_a294509.f n m0 ≤ OMA.S_oeis_a294509.f n m) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  unfold OMA.S_oeis_a294509.a
  have hmem : OMA.S_oeis_a294509.f n m0 ∈ (Finset.Icc 1 n).image (OMA.S_oeis_a294509.f n) :=
    Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hm0_1, hm0_n⟩)
  exact (Finset.min_le hmem).trans (WithTop.coe_le_coe.mpr h)

/-- Witness m0 = 1 gives f n 1 = pi(n), so pi(n*m) >= pi(n)*(pi(m)+1) suffices. -/
private lemma a_le_of_pi_mul_succ {n m : ℕ} (hn : 1 ≤ n)
    (h : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤ (Nat.primeCounting (n * m) : ℝ)) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  apply a_le_of_witness (m0 := 1) le_rfl hn
  unfold OMA.S_oeis_a294509.f
  have hpi1 : Nat.primeCounting 1 = 0 := by decide
  rw [mul_one, hpi1]
  have hnat : Nat.primeCounting n * (Nat.primeCounting m + 1) ≤ Nat.primeCounting (n * m) := by
    exact_mod_cast h
  have hint : (Nat.primeCounting n : ℤ) * ((Nat.primeCounting m : ℤ) + 1) ≤ (Nat.primeCounting (n * m) : ℤ) := by
    exact_mod_cast hnat
  norm_num
  linarith

/-- Regime 0: n = 1. -/
private lemma case_n_eq_1 {m : ℕ} :
    OMA.S_oeis_a294509.a 1 ≤ (OMA.S_oeis_a294509.f 1 m : WithTop ℤ) := by
  apply a_le_of_witness (m0 := 1) le_rfl le_rfl
  unfold OMA.S_oeis_a294509.f
  have hpi1 : Nat.primeCounting 1 = 0 := by decide
  simp [hpi1]

/-- Regime 1: n = 2 (via Bertrand's postulate in Mathlib). -/
private lemma case_n_eq_2 {m : ℕ} (hm : 2 < m) :
    OMA.S_oeis_a294509.a 2 ≤ (OMA.S_oeis_a294509.f 2 m : WithTop ℤ) := by
  apply a_le_of_witness (m0 := 1) (by omega) (by omega)
  unfold OMA.S_oeis_a294509.f
  have hpi1 : Nat.primeCounting 1 = 0 := by decide
  have hpi2 : Nat.primeCounting 2 = 1 := by decide
  rw [mul_one, hpi1, hpi2]
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hmono : Nat.primeCounting m + 1 ≤ Nat.primeCounting (2 * m) := by
    have h1 : Nat.primeCounting m < Nat.primeCounting p := by
      unfold Nat.primeCounting Nat.primeCounting'
      have hcount_le : Nat.count Nat.Prime (m + 1) ≤ Nat.count Nat.Prime p :=
        Nat.count_monotone Nat.Prime hmp
      have hsucc : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
        rw [Nat.count_succ, if_pos hp]
      omega
    have h2 : Nat.primeCounting p ≤ Nat.primeCounting (2 * m) := Nat.monotone_primeCounting hp2m
    omega
  have hint : (Nat.primeCounting m : ℤ) + 1 ≤ (Nat.primeCounting (2 * m) : ℤ) := by exact_mod_cast hmono
  norm_num
  linarith

/-- Helper: log x / x is antitone on [3, infinity). -/
private lemma log_div_self_le {a x : ℝ} (ha : 3 ≤ a) (hax : a ≤ x) :
    Real.log x / x ≤ Real.log a / a := by
  have ha_pos : 0 < a := by linarith
  have hx_pos : 0 < x := by linarith
  rw [div_le_div_iff₀ hx_pos ha_pos]
  have hlog : Real.log (x / a) ≤ x / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx_pos.ne' ha_pos.ne'] at hlog
  have h1 : a * Real.log x ≤ a * Real.log a + x - a := by
    have := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have hsimp : a * (x / a - 1) = x - a := by field_simp
    linarith
  have hla : (1 : ℝ) ≤ Real.log a := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    exact h3.trans (Real.log_le_log (by norm_num) ha)
  nlinarith

private lemma ratio_div_add_ge {x y x0 y0 : ℝ} (hx0 : 0 < x0) (hy0 : 0 < y0)
    (hx : x0 ≤ x) (hy : y ≤ y0) (hy_pos : 0 < y) :
    x0 / (y0 + x0) ≤ x / (y + x) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Uniform pi_hi_404 coefficient bound: for m >= M >= 404 with lM_lo <= log M <= lM_hi. -/
private lemma pi_upper_404_coef {m M : ℕ} {lM_lo lM_hi c : ℝ}
    (hM404 : 404 ≤ M) (hMm : M ≤ m) (hlo : 0 < lM_lo)
    (hlog_lo : lM_lo ≤ Real.log (M : ℝ)) (hlog_hi : Real.log (M : ℝ) ≤ lM_hi)
    (hc : (1.13 : ℝ) * (1 + 1 / lM_lo + 4 / lM_lo ^ 2 + 6 * lM_hi / (M : ℝ)) ≤ c) :
    (Nat.primeCounting m : ℝ) ≤ c * ((m : ℝ) / Real.log m) := by
  have hm404 : 404 ≤ m := hM404.trans hMm
  have hpi := pi_upper_404 hm404
  have hMr : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
  have hMm_r : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  have hlm_ge : lM_lo ≤ Real.log (m : ℝ) := hlog_lo.trans (Real.log_le_log hM_pos hMm_r)
  have hlm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlo hlm_ge
  have hinv1 : 1 / Real.log (m : ℝ) ≤ 1 / lM_lo := one_div_le_one_div_of_le hlo hlm_ge
  have hinv2 : 4 / (Real.log (m : ℝ)) ^ 2 ≤ 4 / lM_lo ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hlo.le hlm_ge 2)
  have hdiv : Real.log (m : ℝ) / (m : ℝ) ≤ lM_hi / (M : ℝ) :=
    (log_div_self_le hMr hMm_r).trans (div_le_div_of_nonneg_right hlog_hi hM_pos.le)
  have hfac : (m : ℝ) / Real.log m + (m : ℝ) / (Real.log m) ^ 2 +
      4 * (m : ℝ) / (Real.log m) ^ 3 + 6 =
      ((m : ℝ) / Real.log m) * (1 + 1 / Real.log m + 4 / (Real.log m) ^ 2 + 6 * (Real.log m / m)) := by
    field_simp
  rw [hfac] at hpi
  have hml_pos : 0 ≤ (m : ℝ) / Real.log m := by positivity
  have hinner : (1.13 : ℝ) * (1 + 1 / Real.log (m : ℝ) + 4 / (Real.log (m : ℝ)) ^ 2 +
      6 * (Real.log (m : ℝ) / (m : ℝ))) ≤ c := by
    have h6 : 6 * (Real.log (m : ℝ) / (m : ℝ)) ≤ 6 * lM_hi / (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 6)
      linarith [show (6 : ℝ) * (lM_hi / (M : ℝ)) = 6 * lM_hi / (M : ℝ) by ring]
    linarith
  calc (Nat.primeCounting m : ℝ)
      ≤ (1.13 : ℝ) * (((m : ℝ) / Real.log m) * (1 + 1 / Real.log m + 4 / (Real.log m) ^ 2 +
          6 * (Real.log m / m))) := hpi
    _ = ((1.13 : ℝ) * (1 + 1 / Real.log m + 4 / (Real.log m) ^ 2 +
          6 * (Real.log m / m))) * ((m : ℝ) / Real.log m) := by ring
    _ ≤ c * ((m : ℝ) / Real.log m) := mul_le_mul_of_nonneg_right hinner hml_pos

/-- Uniform pi_hi_404 + 1 coefficient bound. -/
private lemma pi_upper_404_succ_coef {m M : ℕ} {lM_lo lM_hi c : ℝ}
    (hM404 : 404 ≤ M) (hMm : M ≤ m) (hlo : 0 < lM_lo)
    (hlog_lo : lM_lo ≤ Real.log (M : ℝ)) (hlog_hi : Real.log (M : ℝ) ≤ lM_hi)
    (hc : (1.13 : ℝ) * (1 + 1 / lM_lo + 4 / lM_lo ^ 2 + 6 * lM_hi / (M : ℝ)) + lM_hi / (M : ℝ) ≤ c) :
    (Nat.primeCounting m : ℝ) + 1 ≤ c * ((m : ℝ) / Real.log m) := by
  have hbase := pi_upper_404_coef hM404 hMm hlo hlog_lo hlog_hi le_rfl
  have hMr : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
  have hMm_r : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  have hlm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlo (hlog_lo.trans (Real.log_le_log hM_pos hMm_r))
  have h1 : (1 : ℝ) ≤ (lM_hi / (M : ℝ)) * ((m : ℝ) / Real.log m) := by
    have hdiv : Real.log (m : ℝ) / (m : ℝ) ≤ lM_hi / (M : ℝ) :=
      (log_div_self_le hMr hMm_r).trans (div_le_div_of_nonneg_right hlog_hi hM_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ (m : ℝ) / Real.log m)
    have hsimp : (Real.log (m : ℝ) / (m : ℝ)) * ((m : ℝ) / Real.log m) = 1 := by field_simp
    linarith
  have hml_pos : 0 ≤ (m : ℝ) / Real.log m := by positivity
  nlinarith

/-- Uniform pi_hi_55 + 1 coefficient bound. -/
private lemma pi_upper_55_succ_coef {m M : ℕ} {lM_lo lM_hi c : ℝ}
    (hM55 : 55 ≤ M) (hMm : M ≤ m) (hlo : 0 < lM_lo)
    (hlog_lo : lM_lo ≤ Real.log (M : ℝ)) (hlog_hi : Real.log (M : ℝ) ≤ lM_hi)
    (hc : (1.13 : ℝ) * (1 + 2 / lM_lo + 4 * lM_hi / (M : ℝ)) + lM_hi / (M : ℝ) ≤ c) :
    (Nat.primeCounting m : ℝ) + 1 ≤ c * ((m : ℝ) / Real.log m) := by
  have hm55 : 55 ≤ m := hM55.trans hMm
  have hpi := pi_upper_55 hm55
  have hMr : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
  have hMm_r : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hMm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  have hlm_ge : lM_lo ≤ Real.log (m : ℝ) := hlog_lo.trans (Real.log_le_log hM_pos hMm_r)
  have hlm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlo hlm_ge
  have hinv1 : 2 / Real.log (m : ℝ) ≤ 2 / lM_lo :=
    div_le_div_of_nonneg_left (by norm_num) hlo hlm_ge
  have hdiv : Real.log (m : ℝ) / (m : ℝ) ≤ lM_hi / (M : ℝ) :=
    (log_div_self_le hMr hMm_r).trans (div_le_div_of_nonneg_right hlog_hi hM_pos.le)
  have hfac : (m : ℝ) / Real.log m + 2 * (m : ℝ) / (Real.log m) ^ 2 + 4 =
      ((m : ℝ) / Real.log m) * (1 + 2 / Real.log m + 4 * (Real.log m / m)) := by
    field_simp
  rw [hfac] at hpi
  have hml_pos : 0 ≤ (m : ℝ) / Real.log m := by positivity
  have h1 : (1 : ℝ) ≤ (lM_hi / (M : ℝ)) * ((m : ℝ) / Real.log m) := by
    have hmul := mul_le_mul_of_nonneg_right hdiv hml_pos
    have hsimp : (Real.log (m : ℝ) / (m : ℝ)) * ((m : ℝ) / Real.log m) = 1 := by field_simp
    linarith
  have hinner : (1.13 : ℝ) * (1 + 2 / Real.log (m : ℝ) + 4 * (Real.log (m : ℝ) / (m : ℝ))) +
      lM_hi / (M : ℝ) ≤ c := by
    have h4 : 4 * (Real.log (m : ℝ) / (m : ℝ)) ≤ 4 * lM_hi / (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show (4 : ℝ) * (lM_hi / (M : ℝ)) = 4 * lM_hi / (M : ℝ) by ring]
    linarith
  have hpi' : (Nat.primeCounting m : ℝ) ≤
      ((1.13 : ℝ) * (1 + 2 / Real.log m + 4 * (Real.log m / m))) * ((m : ℝ) / Real.log m) := by
    linarith
  nlinarith

/-- Uniform pi_lo coefficient bound: for N >= K >= 30 with log K <= lK_hi. -/
private lemma pi_lower_coef {N K : ℕ} {lK_hi c : ℝ}
    (hK30 : 30 ≤ K) (hKN : K ≤ N) (hlog_hi : Real.log (K : ℝ) ≤ lK_hi)
    (hc : c ≤ (0.92129 : ℝ) - 5 * lK_hi / (K : ℝ)) :
    c * ((N : ℝ) / Real.log N) ≤ (Nat.primeCounting N : ℝ) := by
  have hN30 : 30 ≤ N := hK30.trans hKN
  have hpi := pi_lower_cheb hN30
  have hKr : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 3 ≤ K)
  have hKN_r : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hK_pos : (0 : ℝ) < K := by linarith
  have hlN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hdiv : Real.log (N : ℝ) / (N : ℝ) ≤ lK_hi / (K : ℝ) :=
    (log_div_self_le hKr hKN_r).trans (div_le_div_of_nonneg_right hlog_hi hK_pos.le)
  have h5 : (5 : ℝ) ≤ (5 * lK_hi / (K : ℝ)) * ((N : ℝ) / Real.log N) := by
    have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ (N : ℝ) / Real.log N)
    have hsimp : (Real.log (N : ℝ) / (N : ℝ)) * ((N : ℝ) / Real.log N) = 1 := by field_simp
    have h1 : (1 : ℝ) ≤ (lK_hi / (K : ℝ)) * ((N : ℝ) / Real.log N) := by linarith
    have h2 : (5 : ℝ) ≤ 5 * ((lK_hi / (K : ℝ)) * ((N : ℝ) / Real.log N)) := by linarith
    have hring : (5 : ℝ) * ((lK_hi / (K : ℝ)) * ((N : ℝ) / Real.log N)) =
        (5 * lK_hi / (K : ℝ)) * ((N : ℝ) / Real.log N) := by ring
    linarith
  have ha : (0.92129 : ℝ) * ((N : ℝ) / Real.log N) ≤ alpha * (N : ℝ) / Real.log N := by
    have ha' := alpha_gt
    have hml : 0 ≤ (N : ℝ) / Real.log N := by positivity
    have hring : alpha * (N : ℝ) / Real.log N = alpha * ((N : ℝ) / Real.log N) := by ring
    nlinarith
  have hml : 0 ≤ (N : ℝ) / Real.log N := by positivity
  nlinarith

/-- Regime A: n >= 404 and m > n. -/
private lemma case_n_ge_404 {n m : ℕ} (hn : 404 ≤ n) (hnm : n < m) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  apply a_le_of_pi_mul_succ (by omega)
  have hlog404_lo : (6 : ℝ) ≤ Real.log (404 : ℝ) := log_404_gt_six.le
  have hlog404_hi : Real.log (404 : ℝ) ≤ (6.004 : ℝ) := by
    have hle : (404 : ℝ) ≤ 3 ^ 4 * 5 := by norm_num
    calc Real.log (404 : ℝ) ≤ Real.log (3 ^ 4 * 5 : ℝ) := Real.log_le_log (by norm_num) hle
      _ = 4 * Real.log 3 + Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
      _ ≤ 6.004 := by linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hpin : (Nat.primeCounting n : ℝ) ≤ (1.55 : ℝ) * ((n : ℝ) / Real.log n) :=
    pi_upper_404_coef le_rfl hn (by norm_num) hlog404_lo hlog404_hi (by norm_num)
  have hpim : (Nat.primeCounting m : ℝ) + 1 ≤ (1.57 : ℝ) * ((m : ℝ) / Real.log m) :=
    pi_upper_404_succ_coef le_rfl (by omega) (by norm_num) hlog404_lo hlog404_hi (by norm_num)
  have hlogK : Real.log ((404 * 404 : ℕ) : ℝ) ≤ (12.01 : ℝ) := by
    rw [show ((404 * 404 : ℕ) : ℝ) = 404 * 404 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hpinm : (0.920 : ℝ) * (((n * m : ℕ) : ℝ) / Real.log ((n * m : ℕ) : ℝ)) ≤
      (Nat.primeCounting (n * m) : ℝ) :=
    pi_lower_coef (K := 404 * 404) (by omega) (by nlinarith) hlogK (by norm_num)
  have hln_ge : (6 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog404_lo.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlm_ge : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hnm.le)
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hlog_nm : Real.log ((n * m : ℕ) : ℝ) = Real.log (n : ℝ) + Real.log (m : ℝ) := by
    rw [Nat.cast_mul]
    exact Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [hlog_nm] at hpinm
  have hprod : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤
      (1.55 : ℝ) * (1.57 : ℝ) * ((n : ℝ) * (m : ℝ) / (Real.log n * Real.log m)) := by
    have hmul := mul_le_mul hpin hpim (by positivity) (by positivity)
    have hring : (1.55 : ℝ) * ((n : ℝ) / Real.log n) * ((1.57 : ℝ) * ((m : ℝ) / Real.log m)) =
        (1.55 : ℝ) * (1.57 : ℝ) * ((n : ℝ) * (m : ℝ) / (Real.log n * Real.log m)) := by ring
    linarith
  have hratio : (3 : ℝ) * (Real.log (n : ℝ) + Real.log (m : ℝ)) ≤ Real.log (n : ℝ) * Real.log (m : ℝ) := by
    nlinarith
  have hcmp : (1.55 : ℝ) * (1.57 : ℝ) * ((n : ℝ) * (m : ℝ) / (Real.log n * Real.log m)) ≤
      (0.920 : ℝ) * (((n * m : ℕ) : ℝ) / (Real.log n + Real.log m)) := by
    push_cast
    rw [show (1.55 : ℝ) * (1.57 : ℝ) * ((n : ℝ) * (m : ℝ) / (Real.log n * Real.log m)) =
        ((1.55 : ℝ) * (1.57 : ℝ) / (Real.log n * Real.log m)) * ((n : ℝ) * (m : ℝ)) by ring,
      show (0.920 : ℝ) * ((n : ℝ) * (m : ℝ) / (Real.log n + Real.log m)) =
        ((0.920 : ℝ) / (Real.log n + Real.log m)) * ((n : ℝ) * (m : ℝ)) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- Master ratio lemma for Regimes B..G: given pi(n) <= (pNum/pDen)*n and uniform pi_hi/pi_lo bounds. -/
private lemma regime_from_ratio {n m : ℕ} {pNum pDen lN_hi lM_lo cHi cLo : ℝ}
    (hn : 2 ≤ n) (hnm_pos : 0 < m)
    (hden : 0 < pDen) (hlM_pos : 0 < lM_lo)
    (hpi_n : pDen * (Nat.primeCounting n : ℝ) ≤ pNum * (n : ℝ))
    (hlN : Real.log (n : ℝ) ≤ lN_hi) (hlM : lM_lo ≤ Real.log (m : ℝ))
    (hpim : (Nat.primeCounting m : ℝ) + 1 ≤ cHi * ((m : ℝ) / Real.log m))
    (hpinm : cLo * (((n * m : ℕ) : ℝ) / Real.log ((n * m : ℕ) : ℝ)) ≤ (Nat.primeCounting (n * m) : ℝ))
    (hmain : (pNum / pDen) * cHi ≤ cLo * (lM_lo / (lN_hi + lM_lo))) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  apply a_le_of_pi_mul_succ (by omega)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlM_pos hlM
  have hlN_pos : 0 < lN_hi := lt_of_lt_of_le hln_pos hlN
  have hlog_nm : Real.log ((n * m : ℕ) : ℝ) = Real.log (n : ℝ) + Real.log (m : ℝ) := by
    rw [Nat.cast_mul]
    exact Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [hlog_nm] at hpinm
  have hpin_div : (Nat.primeCounting n : ℝ) ≤ (pNum / pDen) * (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
  have hprod : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤
      ((pNum / pDen) * cHi) * ((n : ℝ) * ((m : ℝ) / Real.log m)) := by
    have hmul := mul_le_mul hpin_div hpim (by positivity) (le_trans (Nat.cast_nonneg _) hpin_div)
    linarith [show (pNum / pDen) * (n : ℝ) * (cHi * ((m : ℝ) / Real.log m)) =
      ((pNum / pDen) * cHi) * ((n : ℝ) * ((m : ℝ) / Real.log m)) by ring]
  have hrat : lM_lo / (lN_hi + lM_lo) ≤ Real.log (m : ℝ) / (Real.log (n : ℝ) + Real.log (m : ℝ)) :=
    ratio_div_add_ge hlM_pos hlN_pos hlM hlN hln_pos
  have hcLo_nn : 0 ≤ cLo := by
    have hp : 0 ≤ (pNum / pDen) * cHi := by
      have hp1 : 0 ≤ (pNum / pDen) := by
        have h0 : (0 : ℝ) ≤ pNum * (n : ℝ) := le_trans (by positivity) hpi_n
        have hn_pos : (0 : ℝ) < n := by positivity
        have hpNum : 0 ≤ pNum := nonneg_of_mul_nonneg_left h0 hn_pos
        positivity
      have hcHi : 0 ≤ cHi := by
        have h0 : (0 : ℝ) ≤ cHi * ((m : ℝ) / Real.log m) := le_trans (by positivity) hpim
        exact nonneg_of_mul_nonneg_left h0 (by positivity)
      positivity
    have hr_pos : 0 < lM_lo / (lN_hi + lM_lo) := by positivity
    exact nonneg_of_mul_nonneg_left (le_trans hp hmain) hr_pos
  have hstep : ((pNum / pDen) * cHi) * ((n : ℝ) * ((m : ℝ) / Real.log m)) ≤
      cLo * (((n * m : ℕ) : ℝ) / (Real.log n + Real.log m)) := by
    have h1 : (pNum / pDen) * cHi ≤ cLo * (Real.log (m : ℝ) / (Real.log (n : ℝ) + Real.log (m : ℝ))) :=
      hmain.trans (mul_le_mul_of_nonneg_left hrat hcLo_nn)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (n : ℝ) * ((m : ℝ) / Real.log m))
    have hsimp : cLo * (Real.log (m : ℝ) / (Real.log (n : ℝ) + Real.log (m : ℝ))) *
        ((n : ℝ) * ((m : ℝ) / Real.log m)) = cLo * (((n * m : ℕ) : ℝ) / (Real.log n + Real.log m)) := by
      push_cast; field_simp
    linarith
  linarith

/-- Regime B: 180 <= n <= 403 and m > n (given 4 * pi(n) <= n). -/
private lemma case_regime_B {n m : ℕ} (hn1 : 180 ≤ n) (hn2 : n ≤ 403) (hnm : n < m)
    (hpi : 4 * Nat.primeCounting n ≤ n) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  apply a_le_of_pi_mul_succ (by omega)
  have hlog181_lo : (5.192 : ℝ) ≤ Real.log (181 : ℝ) := by
    have hle : (2 ^ 2 * 3 ^ 2 * 5 : ℝ) ≤ 181 := by norm_num
    calc (5.192 : ℝ) ≤ 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
          linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
      _ = Real.log (2 ^ 2 * 3 ^ 2 * 5 : ℝ) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]; ring
      _ ≤ Real.log (181 : ℝ) := Real.log_le_log (by norm_num) hle
  have hlog181_hi : Real.log (181 : ℝ) ≤ (5.299 : ℝ) := by
    have hle : (181 : ℝ) ≤ 2 ^ 3 * 5 ^ 2 := by norm_num
    calc Real.log (181 : ℝ) ≤ Real.log (2 ^ 3 * 5 ^ 2 : ℝ) := Real.log_le_log (by norm_num) hle
      _ = 3 * Real.log 2 + 2 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
      _ ≤ 5.299 := by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hpim : (Nat.primeCounting m : ℝ) + 1 ≤ (1.73 : ℝ) * ((m : ℝ) / Real.log m) :=
    pi_upper_55_succ_coef (M := 181) (by omega) (by omega) (by norm_num) hlog181_lo hlog181_hi (by norm_num)
  have hlogK : Real.log ((180 * 181 : ℕ) : ℝ) ≤ (10.50 : ℝ) := by
    have hle : ((180 * 181 : ℕ) : ℝ) ≤ 2 ^ 4 * 3 ^ 2 * 5 ^ 3 * 2 := by norm_num
    calc Real.log ((180 * 181 : ℕ) : ℝ) ≤ Real.log (2 ^ 4 * 3 ^ 2 * 5 ^ 3 * 2 : ℝ) :=
          Real.log_le_log (by positivity) hle
      _ = 5 * Real.log 2 + 2 * Real.log 3 + 3 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]; ring
      _ ≤ 10.50 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hpinm : (0.919 : ℝ) * (((n * m : ℕ) : ℝ) / Real.log ((n * m : ℕ) : ℝ)) ≤
      (Nat.primeCounting (n * m) : ℝ) :=
    pi_lower_coef (K := 180 * 181) (by omega) (by nlinarith) hlogK (by norm_num)
  have hlog_nm : Real.log ((n * m : ℕ) : ℝ) = Real.log (n : ℝ) + Real.log (m : ℝ) := by
    rw [Nat.cast_mul]
    exact Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [hlog_nm] at hpinm
  have hln_le : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hnm.le)
  have hlm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hpin_r : (Nat.primeCounting n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
    have : (4 : ℝ) * (Nat.primeCounting n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpi
    linarith
  have hprod : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤
      (1.73 / 4 : ℝ) * ((n : ℝ) * (m : ℝ) / Real.log m) := by
    have hmul := mul_le_mul hpin_r hpim (by positivity) (by positivity)
    linarith [show (1 / 4 : ℝ) * (n : ℝ) * ((1.73 : ℝ) * ((m : ℝ) / Real.log m)) =
      (1.73 / 4 : ℝ) * ((n : ℝ) * (m : ℝ) / Real.log m) by ring]
  have hhalf : (0.919 / 2 : ℝ) * ((n : ℝ) * (m : ℝ) / Real.log m) ≤
      (0.919 : ℝ) * (((n * m : ℕ) : ℝ) / (Real.log n + Real.log m)) := by
    push_cast
    have hdiv : (1 : ℝ) / (2 * Real.log (m : ℝ)) ≤ 1 / (Real.log (n : ℝ) + Real.log (m : ℝ)) :=
      one_div_le_one_div_of_le (by linarith [Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)]) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (0.919 : ℝ) * ((n : ℝ) * (m : ℝ)))
    have h1 : (0.919 : ℝ) * ((n : ℝ) * (m : ℝ)) * (1 / (2 * Real.log (m : ℝ))) =
        (0.919 / 2 : ℝ) * ((n : ℝ) * (m : ℝ) / Real.log m) := by ring
    have h2 : (0.919 : ℝ) * ((n : ℝ) * (m : ℝ)) * (1 / (Real.log (n : ℝ) + Real.log (m : ℝ))) =
        (0.919 : ℝ) * ((n : ℝ) * (m : ℝ) / (Real.log n + Real.log m)) := by ring
    linarith
  have hnm_pos : 0 ≤ (n : ℝ) * (m : ℝ) / Real.log m := by positivity
  nlinarith

/-- Helper: log bounds from 2-3-5 products. -/
private lemma log_10_le : Real.log (10 : ℝ) ≤ (2.303 : ℝ) := by
  have : (10 : ℝ) = 2 * 5 := by norm_num
  rw [this, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma log_19_le : Real.log (19 : ℝ) ≤ (2.996 : ℝ) := by
  have hle : (19 : ℝ) ≤ 2 ^ 2 * 5 := by norm_num
  calc Real.log (19 : ℝ) ≤ Real.log (2 ^ 2 * 5 : ℝ) := Real.log_le_log (by norm_num) hle
    _ = 2 * Real.log 2 + Real.log 5 := by rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; ring
    _ ≤ 2.996 := by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma log_32_le : Real.log (32 : ℝ) ≤ (3.466 : ℝ) := by
  have : (32 : ℝ) = 2 ^ 5 := by norm_num
  rw [this, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]

private lemma log_99_le : Real.log (99 : ℝ) ≤ (4.606 : ℝ) := by
  have hle : (99 : ℝ) ≤ 2 ^ 2 * 5 ^ 2 := by norm_num
  calc Real.log (99 : ℝ) ≤ Real.log (2 ^ 2 * 5 ^ 2 : ℝ) := Real.log_le_log (by norm_num) hle
    _ = 2 * Real.log 2 + 2 * Real.log 5 := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
    _ ≤ 4.606 := by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma log_179_le : Real.log (179 : ℝ) ≤ (5.193 : ℝ) := by
  have hle : (179 : ℝ) ≤ 2 ^ 2 * 3 ^ 2 * 5 := by norm_num
  calc Real.log (179 : ℝ) ≤ Real.log (2 ^ 2 * 3 ^ 2 * 5 : ℝ) := Real.log_le_log (by norm_num) hle
    _ = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow]; ring
    _ ≤ 5.193 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_350_bounds : (5.780 : ℝ) ≤ Real.log (350 : ℝ) ∧ Real.log (350 : ℝ) ≤ (5.890 : ℝ) := by
  constructor
  · have hle : (2 ^ 2 * 3 ^ 4 : ℝ) ≤ 350 := by norm_num
    calc (5.780 : ℝ) ≤ 2 * Real.log 2 + 4 * Real.log 3 := by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      _ = Real.log (2 ^ 2 * 3 ^ 4 : ℝ) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
      _ ≤ Real.log (350 : ℝ) := Real.log_le_log (by norm_num) hle
  · have hle : (350 : ℝ) ≤ 2 ^ 3 * 3 ^ 2 * 5 := by norm_num
    calc Real.log (350 : ℝ) ≤ Real.log (2 ^ 3 * 3 ^ 2 * 5 : ℝ) := Real.log_le_log (by norm_num) hle
      _ = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]; ring
      _ ≤ 5.890 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_550_bounds : (6.291 : ℝ) ≤ Real.log (550 : ℝ) ∧ Real.log (550 : ℝ) ≤ (6.400 : ℝ) := by
  constructor
  · have hle : (2 ^ 2 * 3 ^ 3 * 5 : ℝ) ≤ 550 := by norm_num
    calc (6.291 : ℝ) ≤ 2 * Real.log 2 + 3 * Real.log 3 + Real.log 5 := by
          linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
      _ = Real.log (2 ^ 2 * 3 ^ 3 * 5 : ℝ) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]; ring
      _ ≤ Real.log (550 : ℝ) := Real.log_le_log (by norm_num) hle
  · have hle : (550 : ℝ) ≤ 2 ^ 3 * 3 * 5 ^ 2 := by norm_num
    calc Real.log (550 : ℝ) ≤ Real.log (2 ^ 3 * 3 * 5 ^ 2 : ℝ) := Real.log_le_log (by norm_num) hle
      _ = 3 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]; ring
      _ ≤ 6.400 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_1200_bounds : (7.090 : ℝ) ≤ Real.log (1200 : ℝ) ∧ Real.log (1200 : ℝ) ≤ (7.091 : ℝ) := by
  have heq : (1200 : ℝ) = 2 ^ 4 * 3 * 5 ^ 2 := by norm_num
  rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9,
    Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_2000_bounds : (7.600 : ℝ) ≤ Real.log (2000 : ℝ) ∧ Real.log (2000 : ℝ) ≤ (7.602 : ℝ) := by
  have heq : (2000 : ℝ) = 2 ^ 4 * 5 ^ 3 := by norm_num
  rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_five_gt_d9, Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma log_2200_bounds : (7.677 : ℝ) ≤ Real.log (2200 : ℝ) ∧ Real.log (2200 : ℝ) ≤ (7.720 : ℝ) := by
  constructor
  · have hle : (2 ^ 4 * 3 ^ 3 * 5 : ℝ) ≤ 2200 := by norm_num
    calc (7.677 : ℝ) ≤ 4 * Real.log 2 + 3 * Real.log 3 + Real.log 5 := by
          linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
      _ = Real.log (2 ^ 4 * 3 ^ 3 * 5 : ℝ) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]; ring
      _ ≤ Real.log (2200 : ℝ) := Real.log_le_log (by norm_num) hle
  · have hle : (2200 : ℝ) ≤ 2 ^ 3 * 3 ^ 2 * 5 ^ 2 * 5 / 4 := by norm_num
    have hle2 : (2200 : ℝ) ≤ 3 ^ 2 * 5 ^ 3 * 2 := by norm_num
    calc Real.log (2200 : ℝ) ≤ Real.log (3 ^ 2 * 5 ^ 3 * 2 : ℝ) := Real.log_le_log (by norm_num) hle2
      _ = 2 * Real.log 3 + 3 * Real.log 5 + Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]; ring
      _ ≤ 7.720 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_3500_bounds : (8.147 : ℝ) ≤ Real.log (3500 : ℝ) ∧ Real.log (3500 : ℝ) ≤ (8.190 : ℝ) := by
  constructor
  · have hle : (2 ^ 7 * 3 ^ 3 : ℝ) ≤ 3500 := by norm_num
    calc (8.147 : ℝ) ≤ 7 * Real.log 2 + 3 * Real.log 3 := by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      _ = Real.log (2 ^ 7 * 3 ^ 3 : ℝ) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
      _ ≤ Real.log (3500 : ℝ) := Real.log_le_log (by norm_num) hle
  · have hle : (3500 : ℝ) ≤ 2 ^ 4 * 3 ^ 2 * 5 ^ 2 := by norm_num
    calc Real.log (3500 : ℝ) ≤ Real.log (2 ^ 4 * 3 ^ 2 * 5 ^ 2 : ℝ) := Real.log_le_log (by norm_num) hle
      _ = 4 * Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow, Real.log_pow]; ring
      _ ≤ 8.190 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_13000_bounds : (9.469 : ℝ) ≤ Real.log (13000 : ℝ) ∧ Real.log (13000 : ℝ) ≤ (9.520 : ℝ) := by
  constructor
  · have hle : (2 ^ 5 * 3 ^ 4 * 5 : ℝ) ≤ 13000 := by norm_num
    calc (9.469 : ℝ) ≤ 5 * Real.log 2 + 4 * Real.log 3 + Real.log 5 := by
          linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
      _ = Real.log (2 ^ 5 * 3 ^ 4 * 5 : ℝ) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]; ring
      _ ≤ Real.log (13000 : ℝ) := Real.log_le_log (by norm_num) hle
  · have hle : (13000 : ℝ) ≤ 2 ^ 3 * 3 ^ 3 * 5 ^ 3 * 2 / 4 := by norm_num
    have hle2 : (13000 : ℝ) ≤ 2 ^ 2 * 3 ^ 3 * 5 ^ 3 := by norm_num
    calc Real.log (13000 : ℝ) ≤ Real.log (2 ^ 2 * 3 ^ 3 * 5 ^ 3 : ℝ) := Real.log_le_log (by norm_num) hle2
      _ = 2 * Real.log 2 + 3 * Real.log 3 + 3 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow, Real.log_pow]; ring
      _ ≤ 9.520 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_7_le : Real.log (7 : ℝ) ≤ (1.975 : ℝ) := by
  have hle : (7 : ℝ) ≤ (2 ^ 2 * 3 ^ 2 : ℝ) / 5 := by norm_num
  calc Real.log (7 : ℝ) ≤ Real.log ((2 ^ 2 * 3 ^ 2 : ℝ) / 5) := Real.log_le_log (by norm_num) hle
    _ = 2 * Real.log 2 + 2 * Real.log 3 - Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow]; ring
    _ ≤ 1.975 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

/-- Regime C: 100 <= n <= 179, m >= 350. -/
private lemma case_regime_C {n m : ℕ} (hn1 : 100 ≤ n) (hn2 : n ≤ 179) (hm : 350 ≤ m)
    (hpi : 11 * Nat.primeCounting n ≤ 3 * n) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  have hlogK : Real.log ((100 * 350 : ℕ) : ℝ) ≤ (10.50 : ℝ) := by
    have hle : ((100 * 350 : ℕ) : ℝ) ≤ 2 ^ 5 * 3 ^ 2 * 5 ^ 3 := by norm_num
    calc Real.log ((100 * 350 : ℕ) : ℝ) ≤ Real.log (2 ^ 5 * 3 ^ 2 * 5 ^ 3 : ℝ) :=
          Real.log_le_log (by positivity) hle
      _ = 5 * Real.log 2 + 2 * Real.log 3 + 3 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow, Real.log_pow]; ring
      _ ≤ 10.50 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  exact regime_from_ratio (pNum := 3) (pDen := 11) (lN_hi := 5.193) (lM_lo := 5.780)
    (cHi := 1.62) (cLo := 0.919) (by omega) (by omega) (by norm_num) (by norm_num)
    (by exact_mod_cast hpi)
    ((Real.log_le_log (by positivity) (by exact_mod_cast hn2)).trans log_179_le)
    (log_350_bounds.1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm)))
    (pi_upper_55_succ_coef (M := 350) (by omega) hm (by norm_num) log_350_bounds.1 log_350_bounds.2 (by norm_num))
    (pi_lower_coef (K := 100 * 350) (by omega) (by nlinarith) hlogK (by norm_num))
    (by norm_num)

/-- Regime D: 33 <= n <= 99, m >= 550. -/
private lemma case_regime_D {n m : ℕ} (hn1 : 33 ≤ n) (hn2 : n ≤ 99) (hm : 550 ≤ m)
    (hpi : 3 * Nat.primeCounting n ≤ n) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  have hlogK : Real.log ((33 * 550 : ℕ) : ℝ) ≤ (10.0 : ℝ) := by
    have hle : ((33 * 550 : ℕ) : ℝ) ≤ 2 ^ 4 * 5 ^ 4 * 2 := by norm_num
    calc Real.log ((33 * 550 : ℕ) : ℝ) ≤ Real.log (2 ^ 4 * 5 ^ 4 * 2 : ℝ) :=
          Real.log_le_log (by positivity) hle
      _ = 5 * Real.log 2 + 4 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]; ring
      _ ≤ 10.0 := by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  exact regime_from_ratio (pNum := 1) (pDen := 3) (lN_hi := 4.606) (lM_lo := 6.291)
    (cHi := 1.52) (cLo := 0.918) (by omega) (by omega) (by norm_num) (by norm_num)
    (by have h : (3 : ℝ) * (Nat.primeCounting n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpi
        rw [one_mul]; exact h)
    ((Real.log_le_log (by positivity) (by exact_mod_cast hn2)).trans log_99_le)
    (log_550_bounds.1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm)))
    (pi_upper_404_succ_coef (M := 550) (by omega) hm (by norm_num) log_550_bounds.1 log_550_bounds.2 (by norm_num))
    (pi_lower_coef (K := 33 * 550) (by omega) (by nlinarith) hlogK (by norm_num))
    (by norm_num)

/-- Regime E: 20 <= n <= 32, m >= 1200. -/
private lemma case_regime_E {n m : ℕ} (hn1 : 20 ≤ n) (hn2 : n ≤ 32) (hm : 1200 ≤ m)
    (hpi : 5 * Nat.primeCounting n ≤ 2 * n) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  have hlogK : Real.log ((20 * 1200 : ℕ) : ℝ) ≤ (10.1 : ℝ) := by
    have hle : ((20 * 1200 : ℕ) : ℝ) ≤ 2 ^ 6 * 3 * 5 ^ 3 := by norm_num
    calc Real.log ((20 * 1200 : ℕ) : ℝ) ≤ Real.log (2 ^ 6 * 3 * 5 ^ 3 : ℝ) :=
          Real.log_le_log (by positivity) hle
      _ = 6 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow]; ring
      _ ≤ 10.1 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  exact regime_from_ratio (pNum := 2) (pDen := 5) (lN_hi := 3.466) (lM_lo := 7.090)
    (cHi := 1.43) (cLo := 0.919) (by omega) (by omega) (by norm_num) (by norm_num)
    (by exact_mod_cast hpi)
    ((Real.log_le_log (by positivity) (by exact_mod_cast hn2)).trans log_32_le)
    (log_1200_bounds.1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm)))
    (pi_upper_404_succ_coef (M := 1200) (by omega) hm (by norm_num) log_1200_bounds.1 log_1200_bounds.2 (by norm_num))
    (pi_lower_coef (K := 20 * 1200) (by omega) (by nlinarith) hlogK (by norm_num))
    (by norm_num)

/-- Regime F: 11 <= n <= 19, m >= 2200. -/
private lemma case_regime_F {n m : ℕ} (hn1 : 11 ≤ n) (hn2 : n ≤ 19) (hm : 2200 ≤ m)
    (hpi : 13 * Nat.primeCounting n ≤ 6 * n) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  have hlogK : Real.log ((11 * 2200 : ℕ) : ℝ) ≤ (10.15 : ℝ) := by
    have hle : ((11 * 2200 : ℕ) : ℝ) ≤ 2 ^ 3 * 5 ^ 5 := by norm_num
    calc Real.log ((11 * 2200 : ℕ) : ℝ) ≤ Real.log (2 ^ 3 * 5 ^ 5 : ℝ) :=
          Real.log_le_log (by positivity) hle
      _ = 3 * Real.log 2 + 5 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
      _ ≤ 10.15 := by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  exact regime_from_ratio (pNum := 6) (pDen := 13) (lN_hi := 2.996) (lM_lo := 7.677)
    (cHi := 1.385) (cLo := 0.919) (by omega) (by omega) (by norm_num) (by norm_num)
    (by exact_mod_cast hpi)
    ((Real.log_le_log (by positivity) (by exact_mod_cast hn2)).trans log_19_le)
    (log_2200_bounds.1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm)))
    (pi_upper_404_succ_coef (M := 2200) (by omega) hm (by norm_num) log_2200_bounds.1 log_2200_bounds.2 (by norm_num))
    (pi_lower_coef (K := 11 * 2200) (by omega) (by nlinarith) hlogK (by norm_num))
    (by norm_num)

/-- Regime G: 4 <= n <= 10 (n not in {5, 7}), m >= 2000. -/
private lemma case_regime_G {n m : ℕ} (hn1 : 4 ≤ n) (hn2 : n ≤ 10) (hm : 2000 ≤ m)
    (hpi : 2 * Nat.primeCounting n ≤ n) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  have hlogK : Real.log ((4 * 2000 : ℕ) : ℝ) ≤ (9.0 : ℝ) := by
    have hle : ((4 * 2000 : ℕ) : ℝ) ≤ 2 ^ 6 * 5 ^ 3 := by norm_num
    calc Real.log ((4 * 2000 : ℕ) : ℝ) ≤ Real.log (2 ^ 6 * 5 ^ 3 : ℝ) :=
          Real.log_le_log (by positivity) hle
      _ = 6 * Real.log 2 + 3 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
      _ ≤ 9.0 := by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  exact regime_from_ratio (pNum := 1) (pDen := 2) (lN_hi := 2.303) (lM_lo := 7.600)
    (cHi := 1.387) (cLo := 0.915) (by omega) (by omega) (by norm_num) (by norm_num)
    (by have h : (2 : ℝ) * (Nat.primeCounting n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpi
        rw [one_mul]; exact h)
    ((Real.log_le_log (by positivity) (by exact_mod_cast hn2)).trans log_10_le)
    (log_2000_bounds.1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm)))
    (pi_upper_404_succ_coef (M := 2000) (by omega) hm (by norm_num) log_2000_bounds.1 log_2000_bounds.2 (by norm_num))
    (pi_lower_coef (K := 4 * 2000) (by omega) (by nlinarith) hlogK (by norm_num))
    (by norm_num)

/-- Helper for sharp regimes (n = 3 and n = 7): proves P * pi(m) <= pi(n*m) + slack. -/
private lemma sharp_regime_core {n m M : ℕ} {P : ℝ} {lM_lo lM_hi ln_hi lK_hi sqrt_ub c1 c2 : ℝ}
    (hn : 2 ≤ n) (hM404 : 404 ≤ M) (hMm : M ≤ m) (hK1000 : 1000 ≤ n * M)
    (hP : 0 < P) (hlM_pos : 0 < lM_lo)
    (hlogM_lo : lM_lo ≤ Real.log (M : ℝ)) (hlogM_hi : Real.log (M : ℝ) ≤ lM_hi)
    (hlogn_hi : Real.log (n : ℝ) ≤ ln_hi)
    (hlogK_hi : Real.log ((n * M : ℕ) : ℝ) ≤ lK_hi)
    (hsqrt : (n * M : ℝ) ≥ 1 / sqrt_ub ^ 2) (hsqrt_pos : 0 < sqrt_ub)
    (hc1 : c1 ≤ lM_lo / (ln_hi + lM_lo)) (hc1_pos : 0 < c1)
    (hc2 : c2 ≤ (n : ℝ) * (0.78 : ℝ) * (1 - 1000 / ((n * M : ℕ) : ℝ)) * c1 ^ 2)
    (hc2_le : c2 ≤ P * (1.13 : ℝ))
    (hgap : P * (1.13 : ℝ) + (P * (1.13 : ℝ) - c2) / lM_lo +
        P * (1.13 : ℝ) * (4 / lM_lo ^ 2 + 6 * lM_hi / (M : ℝ)) ≤
        (n : ℝ) * c1 * ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub)) :
    P * (Nat.primeCounting m : ℝ) ≤ (Nat.primeCounting (n * m) : ℝ) := by
  have hm404 : 404 ≤ m := hM404.trans hMm
  have hnm1000 : 1000 ≤ n * m := hK1000.trans (Nat.mul_le_mul_left n hMm)
  have hpi_lo := pi_lower_sharp hnm1000
  have hpi_hi := pi_upper_404 hm404
  have hm_pos : (0 : ℝ) < m := by positivity
  have hM_pos : (0 : ℝ) < M := by positivity
  have hlm_ge : lM_lo ≤ Real.log (m : ℝ) := hlogM_lo.trans (Real.log_le_log hM_pos (by exact_mod_cast hMm))
  have hlm_pos : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hlM_pos hlm_ge
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hln_hi_pos : 0 < ln_hi := lt_of_lt_of_le hln_pos hlogn_hi
  have hlog_nm : Real.log ((n * m : ℕ) : ℝ) = Real.log (n : ℝ) + Real.log (m : ℝ) := by
    rw [Nat.cast_mul]
    exact Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hlnm_pos : 0 < Real.log ((n * m : ℕ) : ℝ) := by rw [hlog_nm]; linarith
  have hrat : c1 ≤ Real.log (m : ℝ) / Real.log ((n * m : ℕ) : ℝ) := by
    rw [hlog_nm]
    exact hc1.trans (ratio_div_add_ge hlM_pos hln_hi_pos hlm_ge hlogn_hi hln_pos)
  have hnm_ge_r : ((n * M : ℕ) : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left n hMm
  have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < ((n * M : ℕ) : ℝ) := by positivity
  have hlog_div : Real.log ((n * m : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) ≤ lK_hi / ((n * M : ℕ) : ℝ) :=
    (log_div_self_le (by exact_mod_cast (by omega : 3 ≤ n * M)) hnm_ge_r).trans
      (div_le_div_of_nonneg_right hlogK_hi hK_pos.le)
  have hsqrt_div : Real.sqrt ((n * m : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) ≤ sqrt_ub := by
    rw [div_le_iff₀ hnm_pos]
    have hsq_le : Real.sqrt ((n * m : ℕ) : ℝ) ≤ sqrt_ub * ((n * m : ℕ) : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : 1 ≤ sqrt_ub ^ 2 * ((n * M : ℕ) : ℝ) := by
        have hcast : ((n * M : ℕ) : ℝ) = (n : ℝ) * (M : ℝ) := by push_cast; rfl
        rw [hcast]
        have := mul_le_mul_of_nonneg_left hsqrt (sq_nonneg sqrt_ub)
        have hsimp : sqrt_ub ^ 2 * (1 / sqrt_ub ^ 2) = 1 := by field_simp
        linarith
      have h2 : 1 ≤ sqrt_ub ^ 2 * ((n * m : ℕ) : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_left hnm_ge_r (sq_nonneg sqrt_ub))
      have h3 : (sqrt_ub * ((n * m : ℕ) : ℝ)) ^ 2 = (sqrt_ub ^ 2 * ((n * m : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ) := by ring
      rw [h3]
      calc ((n * m : ℕ) : ℝ) = 1 * ((n * m : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ (sqrt_ub ^ 2 * ((n * m : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h2 hnm_pos.le
    linarith
  -- Lower bound first term of pi_lower_sharp divided by (m / log m)
  have hterm1 : (n : ℝ) * c1 * ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) *
      ((m : ℝ) / Real.log m) ≤
      (alpha * ((n * m : ℕ) : ℝ) - 5 * Real.log ((n * m : ℕ) : ℝ) + 5 -
        3.39 * Real.sqrt ((n * m : ℕ) : ℝ)) / Real.log ((n * m : ℕ) : ℝ) := by
    have hnum_ge : ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) *
        ((n * m : ℕ) : ℝ) ≤
        alpha * ((n * m : ℕ) : ℝ) - 5 * Real.log ((n * m : ℕ) : ℝ) + 5 -
          3.39 * Real.sqrt ((n * m : ℕ) : ℝ) := by
      have ha : (0.92129 : ℝ) * ((n * m : ℕ) : ℝ) ≤ alpha * ((n * m : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right alpha_gt.le hnm_pos.le
      have h5 : 5 * Real.log ((n * m : ℕ) : ℝ) ≤ (5 * lK_hi / ((n * M : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ) := by
        have h1 := (div_le_iff₀ hnm_pos).mp hlog_div
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5)
        have hring : (5 : ℝ) * (lK_hi / ((n * M : ℕ) : ℝ) * ((n * m : ℕ) : ℝ)) =
            (5 * lK_hi / ((n * M : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ) := by ring
        linarith
      have hs : 3.39 * Real.sqrt ((n * m : ℕ) : ℝ) ≤ (3.39 * sqrt_ub) * ((n * m : ℕ) : ℝ) := by
        have h1 := (div_le_iff₀ hnm_pos).mp hsqrt_div
        have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3.39)
        have hring : (3.39 : ℝ) * (sqrt_ub * ((n * m : ℕ) : ℝ)) =
            (3.39 * sqrt_ub) * ((n * m : ℕ) : ℝ) := by ring
        linarith
      linarith
    have hcoef_nn : 0 ≤ (0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub := by
      have hlM_hi_pos : 0 < lM_hi := lt_of_lt_of_le hlM_pos (hlogM_lo.trans hlogM_hi)
      have h1 : 0 ≤ P * (1.13 : ℝ) + (P * (1.13 : ℝ) - c2) / lM_lo +
          P * (1.13 : ℝ) * (4 / lM_lo ^ 2 + 6 * lM_hi / (M : ℝ)) := by
        have : 0 ≤ (P * (1.13 : ℝ) - c2) / lM_lo := div_nonneg (by linarith) hlM_pos.le
        positivity
      have h2 : 0 ≤ (n : ℝ) * c1 * ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) :=
        h1.trans hgap
      exact nonneg_of_mul_nonneg_right h2 (by positivity)
    have hrat_mul : (n : ℝ) * c1 * ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) *
        ((m : ℝ) / Real.log m) ≤
        ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) *
          (((n * m : ℕ) : ℝ) / Real.log ((n * m : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ (n : ℝ) * ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) * ((m : ℝ) / Real.log m))
      have hsimp1 : (n : ℝ) * ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) *
          ((m : ℝ) / Real.log m) * c1 =
          (n : ℝ) * c1 * ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) * ((m : ℝ) / Real.log m) := by ring
      have hsimp2 : (n : ℝ) * ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) *
          ((m : ℝ) / Real.log m) * (Real.log (m : ℝ) / Real.log ((n * m : ℕ) : ℝ)) =
          ((0.92129 : ℝ) - 5 * lK_hi / ((n * M : ℕ) : ℝ) - 3.39 * sqrt_ub) *
            (((n * m : ℕ) : ℝ) / Real.log ((n * m : ℕ) : ℝ)) := by
        push_cast; field_simp
      linarith
    have hdiv_ge := div_le_div_of_nonneg_right hnum_ge hlnm_pos.le
    rw [mul_div_assoc] at hdiv_ge
    linarith
  -- Lower bound second term of pi_lower_sharp
  have hterm2 : (c2 / Real.log m) * ((m : ℝ) / Real.log m) ≤
      0.78 * (((n * m : ℕ) : ℝ) - 1000) / (Real.log ((n * m : ℕ) : ℝ)) ^ 2 := by
    have hsub_ge : (1 - 1000 / ((n * M : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ) ≤ ((n * m : ℕ) : ℝ) - 1000 := by
      have hinv : 1000 / ((n * m : ℕ) : ℝ) ≤ 1000 / ((n * M : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hK_pos hnm_ge_r
      have hmul := mul_le_mul_of_nonneg_right hinv hnm_pos.le
      have hsimp : (1000 / ((n * m : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ) = 1000 := by field_simp
      linarith
    have h1 : (0 : ℝ) ≤ 1 - 1000 / ((n * M : ℕ) : ℝ) := by
      have hle : (1000 : ℝ) ≤ ((n * M : ℕ) : ℝ) := by exact_mod_cast hK1000
      have : 1000 / ((n * M : ℕ) : ℝ) ≤ 1 := (div_le_one hK_pos).mpr hle
      linarith
    have hrat2 : c1 ^ 2 ≤ (Real.log (m : ℝ) / Real.log ((n * m : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hc1_pos.le hrat 2
    have hstep1 : c2 * ((m : ℝ) / (Real.log m) ^ 2) ≤
        (n : ℝ) * 0.78 * (1 - 1000 / ((n * M : ℕ) : ℝ)) *
          (Real.log (m : ℝ) / Real.log ((n * m : ℕ) : ℝ)) ^ 2 * ((m : ℝ) / (Real.log m) ^ 2) := by
      have h2 : c2 ≤ (n : ℝ) * 0.78 * (1 - 1000 / ((n * M : ℕ) : ℝ)) *
          (Real.log (m : ℝ) / Real.log ((n * m : ℕ) : ℝ)) ^ 2 :=
        hc2.trans (mul_le_mul_of_nonneg_left hrat2 (by positivity))
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hsimp_l : (c2 / Real.log m) * ((m : ℝ) / Real.log m) = c2 * ((m : ℝ) / (Real.log m) ^ 2) := by ring
    have hsimp_r : (n : ℝ) * 0.78 * (1 - 1000 / ((n * M : ℕ) : ℝ)) *
        (Real.log (m : ℝ) / Real.log ((n * m : ℕ) : ℝ)) ^ 2 * ((m : ℝ) / (Real.log m) ^ 2) =
        0.78 * ((1 - 1000 / ((n * M : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ)) / (Real.log ((n * m : ℕ) : ℝ)) ^ 2 := by
      push_cast; field_simp
    have hdiv_ge : 0.78 * ((1 - 1000 / ((n * M : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ)) / (Real.log ((n * m : ℕ) : ℝ)) ^ 2 ≤
        0.78 * (((n * m : ℕ) : ℝ) - 1000) / (Real.log ((n * m : ℕ) : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_ge (by norm_num)) (by positivity)
    linarith
  -- Upper bound P * pi(m) - (c2 / log m) * (m / log m)
  have hinv1 : 1 / Real.log (m : ℝ) ≤ 1 / lM_lo := one_div_le_one_div_of_le hlM_pos hlm_ge
  have hinv2 : 4 / (Real.log (m : ℝ)) ^ 2 ≤ 4 / lM_lo ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hlM_pos.le hlm_ge 2)
  have hdivM : Real.log (m : ℝ) / (m : ℝ) ≤ lM_hi / (M : ℝ) :=
    (log_div_self_le (by exact_mod_cast (by omega : 3 ≤ M)) (by exact_mod_cast hMm)).trans
      (div_le_div_of_nonneg_right hlogM_hi hM_pos.le)
  have hPpi : P * (Nat.primeCounting m : ℝ) - (c2 / Real.log m) * ((m : ℝ) / Real.log m) ≤
      (P * (1.13 : ℝ) + (P * (1.13 : ℝ) - c2) / lM_lo +
        P * (1.13 : ℝ) * (4 / lM_lo ^ 2 + 6 * lM_hi / (M : ℝ))) * ((m : ℝ) / Real.log m) := by
    have h1 := mul_le_mul_of_nonneg_left hpi_hi hP.le
    have hfac : P * ((1.13 : ℝ) * ((m : ℝ) / Real.log m + (m : ℝ) / (Real.log m) ^ 2 +
        4 * (m : ℝ) / (Real.log m) ^ 3 + 6)) - (c2 / Real.log m) * ((m : ℝ) / Real.log m) =
        (P * (1.13 : ℝ) + (P * (1.13 : ℝ) - c2) * (1 / Real.log m) +
          P * (1.13 : ℝ) * (4 / (Real.log m) ^ 2 + 6 * (Real.log m / m))) * ((m : ℝ) / Real.log m) := by
      field_simp; ring
    have hbound : P * (1.13 : ℝ) + (P * (1.13 : ℝ) - c2) * (1 / Real.log m) +
        P * (1.13 : ℝ) * (4 / (Real.log m) ^ 2 + 6 * (Real.log m / m)) ≤
        P * (1.13 : ℝ) + (P * (1.13 : ℝ) - c2) / lM_lo +
          P * (1.13 : ℝ) * (4 / lM_lo ^ 2 + 6 * lM_hi / (M : ℝ)) := by
      have ha : (P * (1.13 : ℝ) - c2) * (1 / Real.log m) ≤ (P * (1.13 : ℝ) - c2) / lM_lo := by
        calc (P * (1.13 : ℝ) - c2) * (1 / Real.log m)
            ≤ (P * (1.13 : ℝ) - c2) * (1 / lM_lo) := mul_le_mul_of_nonneg_left hinv1 (by linarith)
          _ = (P * (1.13 : ℝ) - c2) / lM_lo := by ring
      have hb : 4 / (Real.log (m : ℝ)) ^ 2 + 6 * (Real.log (m : ℝ) / (m : ℝ)) ≤
          4 / lM_lo ^ 2 + 6 * lM_hi / (M : ℝ) := by
        have h6 : 6 * (Real.log (m : ℝ) / (m : ℝ)) ≤ 6 * lM_hi / (M : ℝ) := by
          have := mul_le_mul_of_nonneg_left hdivM (by norm_num : (0 : ℝ) ≤ 6)
          linarith [show (6 : ℝ) * (lM_hi / (M : ℝ)) = 6 * lM_hi / (M : ℝ) by ring]
        linarith
      have hc : P * (1.13 : ℝ) * (4 / (Real.log m) ^ 2 + 6 * (Real.log m / m)) ≤
          P * (1.13 : ℝ) * (4 / lM_lo ^ 2 + 6 * lM_hi / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ (m : ℝ) / Real.log m)
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hgap (by positivity : 0 ≤ (m : ℝ) / Real.log m)
  linarith

/-- Regime H: n = 7, m >= 3500. -/
private lemma case_n_eq_7_ge {m : ℕ} (hm : 3500 ≤ m) :
    OMA.S_oeis_a294509.a 7 ≤ (OMA.S_oeis_a294509.f 7 m : WithTop ℤ) := by
  apply a_le_of_witness (m0 := 5) (by omega) (by omega)
  unfold OMA.S_oeis_a294509.f
  have hpi7 : Nat.primeCounting 7 = 4 := by decide
  have hpi5 : Nat.primeCounting 5 = 3 := by decide
  have hpi35 : Nat.primeCounting 35 = 11 := by decide
  rw [show 7 * 5 = 35 by norm_num, hpi7, hpi5, hpi35]
  have hlogK : Real.log ((7 * 3500 : ℕ) : ℝ) ≤ (10.17 : ℝ) := by
    have hle : ((7 * 3500 : ℕ) : ℝ) ≤ 2 ^ 3 * 5 ^ 5 := by norm_num
    calc Real.log ((7 * 3500 : ℕ) : ℝ) ≤ Real.log (2 ^ 3 * 5 ^ 5 : ℝ) :=
          Real.log_le_log (by positivity) hle
      _ = 3 * Real.log 2 + 5 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
      _ ≤ 10.17 := by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hreal : (4 : ℝ) * (Nat.primeCounting m : ℝ) ≤ (Nat.primeCounting (7 * m) : ℝ) :=
    sharp_regime_core (n := 7) (m := m) (M := 3500) (P := 4)
      (lM_lo := 8.147) (lM_hi := 8.190) (ln_hi := 1.975) (lK_hi := 10.17)
      (sqrt_ub := 0.00640) (c1 := 0.8048) (c2 := 3.39)
      (by omega) (by omega) hm (by omega) (by norm_num) (by norm_num)
      log_3500_bounds.1 log_3500_bounds.2 log_7_le hlogK (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnat : 4 * Nat.primeCounting m ≤ Nat.primeCounting (7 * m) := by exact_mod_cast hreal
  have hint : (4 : ℤ) * (Nat.primeCounting m : ℤ) ≤ (Nat.primeCounting (7 * m) : ℤ) := by exact_mod_cast hnat
  norm_num
  linarith

/-- Regime I: n = 3, m >= 13000. -/
private lemma case_n_eq_3_ge {m : ℕ} (hm : 13000 ≤ m) :
    OMA.S_oeis_a294509.a 3 ≤ (OMA.S_oeis_a294509.f 3 m : WithTop ℤ) := by
  apply a_le_of_witness (m0 := 3) (by omega) (by omega)
  unfold OMA.S_oeis_a294509.f
  have hpi3 : Nat.primeCounting 3 = 2 := by decide
  have hpi9 : Nat.primeCounting 9 = 4 := by decide
  rw [show 3 * 3 = 9 by norm_num, hpi3, hpi9]
  have hlogK : Real.log ((3 * 13000 : ℕ) : ℝ) ≤ (10.62 : ℝ) := by
    have hle : ((3 * 13000 : ℕ) : ℝ) ≤ 2 ^ 3 * 3 ^ 4 * 5 ^ 3 / 2 := by norm_num
    have hle2 : ((3 * 13000 : ℕ) : ℝ) ≤ 2 ^ 2 * 3 ^ 4 * 5 ^ 3 := by norm_num
    calc Real.log ((3 * 13000 : ℕ) : ℝ) ≤ Real.log (2 ^ 2 * 3 ^ 4 * 5 ^ 3 : ℝ) :=
          Real.log_le_log (by positivity) hle2
      _ = 2 * Real.log 2 + 4 * Real.log 3 + 3 * Real.log 5 := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow, Real.log_pow, Real.log_pow]; ring
      _ ≤ 10.62 := by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hreal : (2 : ℝ) * (Nat.primeCounting m : ℝ) ≤ (Nat.primeCounting (3 * m) : ℝ) :=
    sharp_regime_core (n := 3) (m := m) (M := 13000) (P := 2)
      (lM_lo := 9.469) (lM_hi := 9.520) (ln_hi := 1.099) (lK_hi := 10.62)
      (sqrt_ub := 0.00507) (c1 := 0.8960) (c2 := 1.83)
      (by omega) (by omega) hm (by omega) (by norm_num) (by norm_num)
      log_13000_bounds.1 log_13000_bounds.2 (by linarith [Real.log_three_lt_d9]) hlogK
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnat : 2 * Nat.primeCounting m ≤ Nat.primeCounting (3 * m) := by exact_mod_cast hreal
  have hint : (2 : ℤ) * (Nat.primeCounting m : ℤ) ≤ (Nat.primeCounting (3 * m) : ℤ) := by exact_mod_cast hnat
  norm_num
  linarith

/-! ### Part 3: Verified GMP bitmask prime sieve, SWAR popcount, and finite checkpoints -/

private def repMask (step count : ℕ) : ℕ :=
  ((1 <<< (step * count)) - 1) / ((1 <<< step) - 1)

private def swarMask (w m : ℕ) : ℕ :=
  ((1 <<< w) - 1) * repMask (2 * w) m

private def m1 : ℕ := swarMask 1 512
private def m2 : ℕ := swarMask 2 256
private def m4 : ℕ := swarMask 4 128
private def m8 : ℕ := swarMask 8 64
private def m16 : ℕ := swarMask 16 32
private def m32 : ℕ := swarMask 32 16
private def m64 : ℕ := swarMask 64 8
private def m128 : ℕ := swarMask 128 4
private def m256 : ℕ := swarMask 256 2
private def m512 : ℕ := swarMask 512 1

private def swarStep (w m x : ℕ) : ℕ :=
  let mask := swarMask w m
  (x &&& mask) + ((x >>> w) &&& mask)

private def popcount1024 (x : ℕ) : ℕ :=
  let x := (x &&& m1) + ((x >>> 1) &&& m1)
  let x := (x &&& m2) + ((x >>> 2) &&& m2)
  let x := (x &&& m4) + ((x >>> 4) &&& m4)
  let x := (x &&& m8) + ((x >>> 8) &&& m8)
  let x := (x &&& m16) + ((x >>> 16) &&& m16)
  let x := (x &&& m32) + ((x >>> 32) &&& m32)
  let x := (x &&& m64) + ((x >>> 64) &&& m64)
  let x := (x &&& m128) + ((x >>> 128) &&& m128)
  let x := (x &&& m256) + ((x >>> 256) &&& m256)
  (x &&& m512) + ((x >>> 512) &&& m512)

private lemma testBit_add_mul_two_pow {a y M k : ℕ} (ha : a < 2 ^ M) :
    (a + y * 2 ^ M).testBit k = if k < M then a.testBit k else y.testBit (k - M) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hk : k < M
  · simp only [hk, ↓reduceIte]
    have hM : 2 ^ M = 2 ^ k * (2 * 2 ^ (M - k - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hM, show y * (2 ^ k * (2 * 2 ^ (M - k - 1))) = 2 ^ k * (2 * (y * 2 ^ (M - k - 1))) by ring]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    simp [Nat.add_mod]
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ M * 2 ^ (k - M) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt ha, zero_add]

private lemma repMask_eq_sum (step count : ℕ) (hs : 0 < step) :
    repMask step count = ∑ j ∈ Finset.range count, 2 ^ (step * j) := by
  unfold repMask
  simp only [Nat.shiftLeft_eq, one_mul]
  have hden : 0 < 2 ^ step - 1 := by
    have : 2 ≤ 2 ^ step := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ step := Nat.pow_le_pow_right (by omega) hs
    omega
  have hmul : (2 ^ step - 1) * (∑ j ∈ Finset.range count, 2 ^ (step * j)) = 2 ^ (step * count) - 1 := by
    induction count with
    | zero => simp
    | succ c ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hterm : (2 ^ step - 1) * 2 ^ (step * c) = 2 ^ (step * (c + 1)) - 2 ^ (step * c) := by
        rw [Nat.sub_mul, one_mul, ← pow_add, show step + step * c = step * (c + 1) by ring]
      rw [hterm]
      have h1 : 1 ≤ 2 ^ (step * c) := Nat.one_le_two_pow
      have h2 : 2 ^ (step * c) ≤ 2 ^ (step * (c + 1)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      omega
  rw [← hmul, Nat.mul_div_cancel_left _ hden]

private lemma sum_pow_lt (step count : ℕ) (hs : 0 < step) :
    ∑ j ∈ Finset.range count, 2 ^ (step * j) < 2 ^ (step * count) := by
  induction count with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    have hle : 2 ^ (step * c) + 2 ^ (step * c) ≤ 2 ^ (step * (c + 1)) := by
      have : 2 ^ (step * c) + 2 ^ (step * c) = 2 ^ (step * c + 1) := by rw [pow_succ]; ring
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

private lemma testBit_repMask (step count k : ℕ) (hs : 0 < step) :
    (repMask step count).testBit k = decide (k < step * count ∧ step ∣ k) := by
  rw [repMask_eq_sum step count hs]
  induction count with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    have hlt := sum_pow_lt step c hs
    have htb := testBit_add_mul_two_pow (a := ∑ j ∈ Finset.range c, 2 ^ (step * j)) (y := 1)
      (M := step * c) (k := k) hlt
    rw [one_mul] at htb
    rw [htb, ih]
    by_cases hkc : k < step * c
    · simp only [hkc, ↓reduceIte, decide_eq_decide]
      constructor
      · rintro ⟨_, hd⟩; exact ⟨by nlinarith, hd⟩
      · rintro ⟨_, hd⟩; exact ⟨trivial, hd⟩
    · simp only [hkc, ↓reduceIte]
      have h1bit : (1 : ℕ).testBit (k - step * c) = decide (k - step * c = 0) := by
        cases h : k - step * c with
        | zero => rfl
        | succ d =>
          have hlt2 : 1 < 2 ^ (d + 1) := by
            have : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt2]
      rw [h1bit]
      simp only [decide_eq_decide]
      constructor
      · intro h0
        have heq : k = step * c := by omega
        subst heq
        exact ⟨by nlinarith, dvd_mul_right step c⟩
      · rintro ⟨hlt2, ⟨q, rfl⟩⟩
        have hq : q = c := by nlinarith
        subst hq; omega

private lemma swarMask_succ (w m : ℕ) (hw : 0 < w) :
    swarMask w (m + 1) = ((1 <<< w) - 1) + swarMask w m * 2 ^ (2 * w) := by
  unfold swarMask
  rw [repMask_eq_sum (2 * w) (m + 1) (by omega), repMask_eq_sum (2 * w) m (by omega)]
  have hsum : ∑ j ∈ Finset.range (m + 1), 2 ^ (2 * w * j) =
      1 + (∑ j ∈ Finset.range m, 2 ^ (2 * w * j)) * 2 ^ (2 * w) := by
    rw [Finset.sum_range_succ', mul_zero, pow_zero, add_comm, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_add, mul_add, mul_one]
  rw [hsum]; ring

private lemma nat_shiftRight_add (x a b : ℕ) : (x >>> a) >>> b = x >>> (a + b) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

private lemma and_add_mul_two_pow {a b c d M : ℕ} (ha : a < 2 ^ M) (hc : c < 2 ^ M) :
    (a + b * 2 ^ M) &&& (c + d * 2 ^ M) = (a &&& c) + (b &&& d) * 2 ^ M := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hac : (a &&& c) < 2 ^ M := by rw [Nat.and_comm]; exact Nat.and_lt_two_pow c ha
  rw [Nat.testBit_and, testBit_add_mul_two_pow ha, testBit_add_mul_two_pow hc, testBit_add_mul_two_pow hac]
  by_cases hk : k < M
  · simp [hk, Nat.testBit_and]
  · simp [hk, Nat.testBit_and]

private lemma and_low_mask {a w : ℕ} : a &&& ((1 <<< w) - 1) = a % 2 ^ w := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma swarStep_succ (w m x : ℕ) (hw : 0 < w) :
    swarStep w (m + 1) x =
      ((x % 2 ^ w) + ((x >>> w) % 2 ^ w)) +
      swarStep w m (x >>> (2 * w)) * 2 ^ (2 * w) := by
  set B := 2 ^ (2 * w)
  set H := 2 ^ w
  have hB : B = H * H := by dsimp [B, H]; rw [← pow_add]; congr 1; omega
  have hx : x = x % B + (x >>> (2 * w)) * B := by
    rw [Nat.shiftRight_eq_div_pow, mul_comm, Nat.mod_add_div]
  have hlow_lt : x % B < B := Nat.mod_lt x (Nat.two_pow_pos (2 * w))
  have hm_lt : (1 <<< w) - 1 < B := by
    rw [Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ w ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  unfold swarStep
  dsimp only
  rw [swarMask_succ w m hw]
  have hpart1 : x &&& (((1 <<< w) - 1) + swarMask w m * B) =
      (x % H) + ((x >>> (2 * w)) &&& swarMask w m) * B := by
    conv_lhs => rw [hx]
    rw [and_add_mul_two_pow hlow_lt hm_lt, and_low_mask]
    have hmod : (x % B) % H = x % H := Nat.mod_mod_of_dvd x (by rw [hB]; exact dvd_mul_right H H)
    rw [hmod]
  have hpart2 : (x >>> w) &&& (((1 <<< w) - 1) + swarMask w m * B) =
      ((x >>> w) % H) + (((x >>> (2 * w)) >>> w) &&& swarMask w m) * B := by
    have hxs : x >>> w = ((x >>> w) % B) + ((x >>> (2 * w)) >>> w) * B := by
      have hsr : (x >>> (2 * w)) >>> w = (x >>> w) >>> (2 * w) := by
        rw [nat_shiftRight_add, nat_shiftRight_add, add_comm]
      rw [hsr, Nat.shiftRight_eq_div_pow (x >>> w) (2 * w), mul_comm, Nat.mod_add_div]
    conv_lhs => rw [hxs]
    rw [and_add_mul_two_pow (Nat.mod_lt _ (Nat.two_pow_pos (2 * w))) hm_lt, and_low_mask]
    have hmod : ((x >>> w) % B) % H = (x >>> w) % H :=
      Nat.mod_mod_of_dvd _ (by rw [hB]; exact dvd_mul_right H H)
    rw [hmod]
  change (x &&& (((1 <<< w) - 1) + swarMask w m * B)) +
      ((x >>> w) &&& (((1 <<< w) - 1) + swarMask w m * B)) = _
  rw [hpart1, hpart2]
  ring

private def swarBlockSum (w n x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (x >>> (i * w)) % 2 ^ w

private def swarLaneBound (w n x : ℕ) : Prop :=
  x < 2 ^ (n * w) ∧ ∀ i < n, (x >>> (i * w)) % 2 ^ w ≤ w

private lemma two_mul_lt_two_pow_two_mul (w : ℕ) (hw : 1 ≤ w) : 2 * w < 2 ^ (2 * w) := by
  induction w with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have ihk := ih (by omega)
      have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
      omega

private lemma swarStep_sound (w m x : ℕ) (hw : 1 ≤ w) (hb : swarLaneBound w (2 * m) x) :
    swarLaneBound (2 * w) m (swarStep w m x) ∧
    swarBlockSum (2 * w) m (swarStep w m x) = swarBlockSum w (2 * m) x := by
  induction m generalizing x with
  | zero =>
    have hx0 : x = 0 := by have := hb.1; simp at this; omega
    subst hx0
    refine ⟨⟨by simp [swarStep, swarMask, repMask], fun i hi => by omega⟩, by simp [swarBlockSum]⟩
  | succ k ih =>
    set B := 2 ^ (2 * w)
    set H := 2 ^ w
    set lo0 := x % H
    set lo1 := (x >>> w) % H
    set hi := x >>> (2 * w)
    have hlo0_le : lo0 ≤ w := by simpa [lo0, H] using hb.2 0 (by omega)
    have hlo1_le : lo1 ≤ w := by simpa [lo1, H] using hb.2 1 (by omega)
    have hlo_sum_le : lo0 + lo1 ≤ 2 * w := by omega
    have hlo_sum_lt : lo0 + lo1 < B := lt_of_le_of_lt hlo_sum_le (two_mul_lt_two_pow_two_mul w hw)
    have hhi_bound : swarLaneBound w (2 * k) hi := by
      refine ⟨?_, ?_⟩
      · dsimp only [hi]
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (2 * w))]
        rw [← pow_add, show 2 * k * w + 2 * w = 2 * (k + 1) * w by ring]
        exact hb.1
      · intro i hi_lt
        dsimp only [hi]
        rw [nat_shiftRight_add, show 2 * w + i * w = (i + 2) * w by ring]
        exact hb.2 (i + 2) (by omega)
    obtain ⟨hih_b, hih_s⟩ := ih hi hhi_bound
    have hstep := swarStep_succ w k x hw
    change swarStep w (k + 1) x = (lo0 + lo1) + swarStep w k hi * B at hstep
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hstep]
      have h1 : swarStep w k hi * B + B ≤ 2 ^ ((k + 1) * (2 * w)) := by
        have hlt : swarStep w k hi + 1 ≤ 2 ^ (k * (2 * w)) := hih_b.1
        have hmul := Nat.mul_le_mul_right B hlt
        rw [add_mul, one_mul, ← pow_add, show k * (2 * w) + 2 * w = (k + 1) * (2 * w) by ring] at hmul
        exact hmul
      omega
    · intro i hi_lt
      rw [hstep]
      cases i with
      | zero =>
        rw [zero_mul, Nat.shiftRight_zero]
        change ((lo0 + lo1) + swarStep w k hi * B) % B ≤ 2 * w
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_sum_lt]
        exact hlo_sum_le
      | succ j =>
        have hsr : ((lo0 + lo1) + swarStep w k hi * B) >>> ((j + 1) * (2 * w)) =
            swarStep w k hi >>> (j * (2 * w)) := by
          rw [show (j + 1) * (2 * w) = 2 * w + j * (2 * w) by ring, ← nat_shiftRight_add]
          rw [Nat.shiftRight_eq_div_pow _ (2 * w), Nat.add_mul_div_right _ _ (Nat.two_pow_pos (2 * w)),
            Nat.div_eq_of_lt hlo_sum_lt, zero_add]
        rw [hsr]
        exact hih_b.2 j (by omega)
    · unfold swarBlockSum
      rw [Finset.sum_range_succ']
      have h0 : (swarStep w (k + 1) x >>> (0 * (2 * w))) % B = lo0 + lo1 := by
        rw [hstep, zero_mul, Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_sum_lt]
      have hrest : ∑ i ∈ Finset.range k, (swarStep w (k + 1) x >>> ((i + 1) * (2 * w))) % B =
          ∑ i ∈ Finset.range k, (swarStep w k hi >>> (i * (2 * w))) % B := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hstep, show (j + 1) * (2 * w) = 2 * w + j * (2 * w) by ring, ← nat_shiftRight_add,
          Nat.shiftRight_eq_div_pow _ (2 * w), Nat.add_mul_div_right _ _ (Nat.two_pow_pos (2 * w)),
          Nat.div_eq_of_lt hlo_sum_lt, zero_add]
      rw [h0, hrest]
      change swarBlockSum (2 * w) k (swarStep w k hi) + (lo0 + lo1) = _
      rw [hih_s]
      unfold swarBlockSum
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hshift : ∑ i ∈ Finset.range (2 * k), (hi >>> (i * w)) % H =
          ∑ i ∈ Finset.range (2 * k), (x >>> ((i + 1 + 1) * w)) % H := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [hi]
        rw [nat_shiftRight_add, show 2 * w + i * w = (i + 1 + 1) * w by ring]
      rw [hshift]
      simp only [zero_mul, zero_add, one_mul, Nat.shiftRight_zero, lo0, lo1, H]
      omega

private lemma popcount1024_eq (x : ℕ) (hx : x < 2 ^ 1024) :
    popcount1024 x = ((Finset.range 1024).filter (fun i => x.testBit i)).card := by
  have h0 : swarLaneBound 1 1024 x := ⟨by rw [mul_one]; exact hx, fun i _ => by
    have := Nat.mod_lt (x >>> (i * 1)) (by norm_num : 0 < 2 ^ 1); omega⟩
  have h1 := swarStep_sound 1 512 x (by omega) h0
  have h2 := swarStep_sound 2 256 _ (by omega) h1.1
  have h3 := swarStep_sound 4 128 _ (by omega) h2.1
  have h4 := swarStep_sound 8 64 _ (by omega) h3.1
  have h5 := swarStep_sound 16 32 _ (by omega) h4.1
  have h6 := swarStep_sound 32 16 _ (by omega) h5.1
  have h7 := swarStep_sound 64 8 _ (by omega) h6.1
  have h8 := swarStep_sound 128 4 _ (by omega) h7.1
  have h9 := swarStep_sound 256 2 _ (by omega) h8.1
  have h10 := swarStep_sound 512 1 _ (by omega) h9.1
  have hpop : popcount1024 x = swarStep 512 1 (swarStep 256 2 (swarStep 128 4 (swarStep 64 8
      (swarStep 32 16 (swarStep 16 32 (swarStep 8 64 (swarStep 4 128 (swarStep 2 256 (swarStep 1 512 x))))))))) := rfl
  have hfin : swarBlockSum 1024 1 (popcount1024 x) = popcount1024 x := by
    rw [hpop]
    unfold swarBlockSum
    simp only [Finset.range_one, Finset.sum_singleton, zero_mul, Nat.shiftRight_zero]
    exact Nat.mod_eq_of_lt (by simpa using h10.1.1)
  have hchain : popcount1024 x = swarBlockSum 1 1024 x := by
    rw [← hfin, hpop, h10.2, h9.2, h8.2, h7.2, h6.2, h5.2, h4.2, h3.2, h2.2, h1.2]
  rw [hchain]
  unfold swarBlockSum
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_one, pow_one, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  cases h : (x >>> i) % 2 with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by have := Nat.mod_lt (x >>> i) (by norm_num : 0 < 2); omega
    subst hr; simp

private def smallPrimes233 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

private def isPrime233 (p : ℕ) : Bool :=
  decide (2 ≤ p) && (p == 2 || p % 2 != 0) && (p == 3 || p % 3 != 0) &&
    (p == 5 || p % 5 != 0) && (p == 7 || p % 7 != 0) &&
    (p == 11 || p % 11 != 0) && (p == 13 || p % 13 != 0)

private lemma isPrime233_iff (p : ℕ) (hp : p ≤ 233) :
    isPrime233 p = true ↔ Nat.Prime p := by
  unfold isPrime233
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hp2, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩
    by_contra hnp
    have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hmd : Nat.minFac p ∣ p := Nat.minFac_dvd p
    have hmsq : Nat.minFac p ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hmle : Nat.minFac p ≤ 15 := by nlinarith
    have hmlt : Nat.minFac p < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hmp))
    have h2ge : 2 ≤ Nat.minFac p := hmp.two_le
    have hq : Nat.minFac p = 2 ∨ Nat.minFac p = 3 ∨ Nat.minFac p = 5 ∨
        Nat.minFac p = 7 ∨ Nat.minFac p = 11 ∨ Nat.minFac p = 13 := by
      have hne4 : Nat.minFac p ≠ 4 := fun h => by have := (h ▸ hmp).eq_one_or_self_of_dvd 2 (by omega); omega
      have hne6 : Nat.minFac p ≠ 6 := fun h => by have := (h ▸ hmp).eq_one_or_self_of_dvd 2 (by omega); omega
      have hne8 : Nat.minFac p ≠ 8 := fun h => by have := (h ▸ hmp).eq_one_or_self_of_dvd 2 (by omega); omega
      have hne9 : Nat.minFac p ≠ 9 := fun h => by have := (h ▸ hmp).eq_one_or_self_of_dvd 3 (by omega); omega
      have hne10 : Nat.minFac p ≠ 10 := fun h => by have := (h ▸ hmp).eq_one_or_self_of_dvd 2 (by omega); omega
      have hne12 : Nat.minFac p ≠ 12 := fun h => by have := (h ▸ hmp).eq_one_or_self_of_dvd 2 (by omega); omega
      have hne14 : Nat.minFac p ≠ 14 := fun h => by have := (h ▸ hmp).eq_one_or_self_of_dvd 2 (by omega); omega
      have hne15 : Nat.minFac p ≠ 15 := fun h => by have := (h ▸ hmp).eq_one_or_self_of_dvd 3 (by omega); omega
      omega
    have hmod : p % Nat.minFac p = 0 := Nat.mod_eq_zero_of_dvd hmd
    rcases hq with hq | hq | hq | hq | hq | hq <;> rw [hq] at hmod hmlt <;> omega
  · intro hpr
    have hchk : ∀ q, 2 ≤ q → p = q ∨ p % q ≠ 0 := fun q hq => by
      by_cases h0 : p % q = 0
      · left
        have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
        have := hpr.eq_one_or_self_of_dvd q hdvd
        omega
      · right; exact h0
    exact ⟨⟨⟨⟨⟨⟨hpr.two_le, hchk 2 (by omega)⟩, hchk 3 (by omega)⟩, hchk 5 (by omega)⟩,
      hchk 7 (by omega)⟩, hchk 11 (by omega)⟩, hchk 13 (by omega)⟩

private def checkPrimeListRange : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => isPrime233 lo == smallPrimes233.contains lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then isPrime233 lo == smallPrimes233.contains lo
    else
      let mid := (lo + hi) / 2
      checkPrimeListRange fuel lo mid && checkPrimeListRange fuel (mid + 1) hi

private lemma checkPrimeListRange_ok : checkPrimeListRange 8 0 233 = true := by rfl

private lemma checkPrimeListRange_sound (fuel lo hi : ℕ)
    (hok : checkPrimeListRange fuel lo hi = true) (hfuel : hi - lo < 2 ^ fuel) :
    ∀ p, lo ≤ p → p ≤ hi → (isPrime233 p = true ↔ p ∈ smallPrimes233) := by
  induction fuel generalizing lo hi with
  | zero =>
    intro p h1 h2
    have heq : p = lo := by simp at hfuel; omega
    subst heq
    simp only [checkPrimeListRange, beq_iff_eq] at hok
    rw [hok, List.contains_iff_mem]
  | succ f ih =>
    unfold checkPrimeListRange at hok
    by_cases h : hi ≤ lo
    · simp only [h, ↓reduceIte, beq_iff_eq] at hok
      intro p h1 h2
      have heq : p = lo := by omega
      subst heq
      rw [hok, List.contains_iff_mem]
    · simp only [h, ↓reduceIte, Bool.and_eq_true] at hok
      intro p h1 h2
      set mid := (lo + hi) / 2
      by_cases hpm : p ≤ mid
      · exact ih lo mid hok.1 (by rw [pow_succ] at hfuel; omega) p h1 hpm
      · exact ih (mid + 1) hi hok.2 (by rw [pow_succ] at hfuel; omega) p (by omega) h2

private lemma smallPrimes233_spec (p : ℕ) (hp : p ≤ 233) :
    Nat.Prime p ↔ p ∈ smallPrimes233 := by
  rw [← isPrime233_iff p hp]
  exact checkPrimeListRange_sound 8 0 233 checkPrimeListRange_ok (by norm_num) p (Nat.zero_le p) hp

private def compMask55k : ℕ :=
  (smallPrimes233.foldl (fun acc p =>
    acc ||| (repMask p (55000 / p + 1) <<< (2 * p))) 3) &&& ((1 <<< 55001) - 1)

private def primeMask55k : ℕ :=
  ((1 <<< 55001) - 1) ^^^ compMask55k

private lemma foldl_or_testBit (l : List ℕ) (f : ℕ → ℕ) (init k : ℕ) :
    (l.foldl (fun acc p => acc ||| f p) init).testBit k =
      (init.testBit k || l.any (fun p => (f p).testBit k)) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

private lemma testBit_primeMask55k (k : ℕ) (hk : k ≤ 55000) :
    primeMask55k.testBit k = true ↔ Nat.Prime k := by
  unfold primeMask55k compMask55k
  rw [Nat.testBit_xor, Nat.testBit_and]
  have hmask : (((1 <<< 55001) - 1 : ℕ)).testBit k = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  rw [hmask, Bool.and_true, Bool.true_xor, Bool.not_eq_true', foldl_or_testBit]
  simp only [Bool.or_eq_false_iff, List.any_eq_false]
  have h3 : (3 : ℕ).testBit k = false ↔ 2 ≤ k := by
    have : (3 : ℕ) = 2 ^ 2 - 1 := by norm_num
    rw [this, Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_false_iff_not, not_lt]
  rw [h3]
  constructor
  · rintro ⟨hk2, hno⟩
    by_contra hnp
    have hp_prime : (Nat.minFac k).Prime := Nat.minFac_prime (by omega)
    have hp_dvd : Nat.minFac k ∣ k := Nat.minFac_dvd k
    have hp_sq : Nat.minFac k ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hp_le234 : Nat.minFac k ≤ 234 := by nlinarith
    have hp_ne234 : Nat.minFac k ≠ 234 := by
      intro heq
      rw [heq] at hp_prime
      have := hp_prime.eq_one_or_self_of_dvd 2 (by omega)
      omega
    have hp_le : Nat.minFac k ≤ 233 := by omega
    have hp_mem : Nat.minFac k ∈ smallPrimes233 := (smallPrimes233_spec _ hp_le).mp hp_prime
    have hbit := hno (Nat.minFac k) hp_mem
    have h2p : 2 * Nat.minFac k ≤ k := by
      have := hp_prime.two_le; nlinarith
    rw [Nat.testBit_shiftLeft, show decide (2 * Nat.minFac k ≤ k) = true from decide_eq_true h2p,
      Bool.true_and, testBit_repMask _ _ _ hp_prime.pos] at hbit
    have hlt : k - 2 * Nat.minFac k < Nat.minFac k * (55000 / Nat.minFac k + 1) := by
      have hdiv := Nat.lt_mul_div_succ 55000 hp_prime.pos
      omega
    have hdvd : Nat.minFac k ∣ k - 2 * Nat.minFac k := by
      have h2d : Nat.minFac k ∣ 2 * Nat.minFac k := dvd_mul_left _ 2
      exact Nat.dvd_sub hp_dvd h2d
    exact hbit (decide_eq_true ⟨hlt, hdvd⟩)
  · intro hk_prime
    refine ⟨hk_prime.two_le, fun p hp_mem => ?_⟩
    have hp_le : p ≤ 233 := by
      have : ∀ q ∈ smallPrimes233, q ≤ 233 := by decide
      exact this p hp_mem
    have hp_prime : p.Prime := (smallPrimes233_spec p hp_le).mpr hp_mem
    rw [Nat.testBit_shiftLeft, testBit_repMask _ _ _ hp_prime.pos]
    intro htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
    obtain ⟨h2p, _, hdvd⟩ := htrue
    have hp_dvd_k : p ∣ k := by
      have hadd : k - 2 * p + 2 * p = k := Nat.sub_add_cancel h2p
      rw [← hadd]
      exact dvd_add hdvd (dvd_mul_left p 2)
    have heq := (hk_prime.dvd_iff_eq hp_prime.ne_one).mp hp_dvd_k
    have := hp_prime.pos
    omega

private inductive PiTree where
  | L : PiTree
  | N : ℕ → ℕ → PiTree → PiTree → PiTree

private inductive FinTree where
  | FL : FinTree
  | FN : ℕ → ℕ → ℕ → List (ℕ × ℕ) → FinTree → FinTree → FinTree

open PiTree FinTree

private def verifyPiTree : PiTree → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | L, cur, acc, pm => some (cur, acc, pm)
  | N k v l r, cur, acc, pm =>
    match verifyPiTree l cur acc pm with
    | none => none
    | some (cur1, acc1, pm1) =>
      if cur1 < k && k ≤ 55000 && k - cur1 ≤ 1024 then
        let d := k - cur1
        let chunk := pm1 &&& ((1 <<< d) - 1)
        let acc2 := acc1 + popcount1024 chunk
        if acc2 == v then verifyPiTree r k v (pm1 >>> d) else none
      else none

private def lookupPi : PiTree → ℕ → Option ℕ
  | L, _ => none
  | N k v l r, x =>
    if x == k then some v
    else if x < k then lookupPi l x
    else lookupPi r x

private lemma primeCounting_sub_eq_card (a b : ℕ) (hab : a ≤ b) :
    Nat.primeCounting b = Nat.primeCounting a +
      ((Finset.range (b - a)).filter (fun i => Nat.Prime (a + 1 + i))).card := by
  have hpc : ∀ n, Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
    intro n
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_eq_card_filter_range]
  rw [hpc b, hpc a]
  have hsplit : Finset.range (b + 1) = Finset.range (a + 1) ∪
      (Finset.range (b - a)).image (fun i => a + 1 + i) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases hxa : x < a + 1
      · left; exact hxa
      · right; exact ⟨x - (a + 1), by omega, by omega⟩
    · rintro (hx | ⟨i, hi, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range (a + 1)).filter Nat.Prime)
      (((Finset.range (b - a)).image (fun i => a + 1 + i)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx1 hx2
    obtain ⟨⟨i, _, rfl⟩, _⟩ := hx2
    omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  congr 1
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ (fun i j hij => by omega)

private lemma verifyPiTree_sound (t : PiTree) (cur acc pm cur' acc' pm' : ℕ)
    (hcur : cur ≤ 55000) (hacc : acc = Nat.primeCounting cur)
    (hpm : pm = primeMask55k >>> (cur + 1))
    (hv : verifyPiTree t cur acc pm = some (cur', acc', pm')) :
    cur' ≤ 55000 ∧ acc' = Nat.primeCounting cur' ∧ pm' = primeMask55k >>> (cur' + 1) ∧
    (∀ x val, lookupPi t x = some val → Nat.primeCounting x = val) := by
  induction t generalizing cur acc pm cur' acc' pm' with
  | L =>
    simp only [verifyPiTree, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    exact ⟨hcur, hacc, hpm, fun _ _ h => by simp [lookupPi] at h⟩
  | N k v l r ihl ihr =>
    simp only [verifyPiTree] at hv
    cases hl : verifyPiTree l cur acc pm with
    | none => simp [hl] at hv
    | some st =>
      rcases st with ⟨cur1, acc1, pm1⟩
      simp only [hl] at hv
      obtain ⟨hcur1, hacc1, hpm1, hlook_l⟩ := ihl cur acc pm cur1 acc1 pm1 hcur hacc hpm hl
      split at hv
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨hcur1_lt, hk_le⟩, hd_le⟩ := hcond
        set d := k - cur1
        set chunk := pm1 &&& ((1 <<< d) - 1)
        split at hv
        · rename_i hacc_eq
          simp only [beq_iff_eq] at hacc_eq
          have hchunk_lt : chunk < 2 ^ 1024 := by
            have h1 : chunk < 2 ^ d := by
              dsimp [chunk]
              rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
              exact Nat.mod_lt _ (Nat.two_pow_pos d)
            exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hd_le)
          have hpop : popcount1024 chunk =
              ((Finset.range d).filter (fun i => Nat.Prime (cur1 + 1 + i))).card := by
            rw [popcount1024_eq chunk hchunk_lt]
            apply congrArg Finset.card
            ext i
            simp only [Finset.mem_filter, Finset.mem_range]
            dsimp [chunk]
            rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
              hpm1, Nat.testBit_shiftRight]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨_, hpm_bit, hid⟩
              exact ⟨hid, (testBit_primeMask55k (cur1 + 1 + i) (by omega)).mp hpm_bit⟩
            · rintro ⟨hid, hpr⟩
              exact ⟨by omega, (testBit_primeMask55k (cur1 + 1 + i) (by omega)).mpr hpr, hid⟩
          have hv_eq : v = Nat.primeCounting k := by
            rw [← hacc_eq, hacc1, hpop, primeCounting_sub_eq_card cur1 k (by omega)]
          have hpm2 : pm1 >>> d = primeMask55k >>> (k + 1) := by
            rw [hpm1, nat_shiftRight_add, show cur1 + 1 + d = k + 1 by omega]
          obtain ⟨hcur', hacc', hpm', hlook_r⟩ := ihr k v (pm1 >>> d) cur' acc' pm' hk_le hv_eq hpm2 hv
          refine ⟨hcur', hacc', hpm', fun x val hlook => ?_⟩
          simp only [lookupPi] at hlook
          by_cases hxk : x = k
          · subst hxk
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
            rw [← hlook, hv_eq]
          · simp only [beq_iff_eq, hxk, ↓reduceIte] at hlook
            split at hlook
            · exact hlook_l x val hlook
            · exact hlook_r x val hlook
        · simp at hv
      · simp at hv

private def piTree : PiTree :=
  N 1230 201 (N 278 59 (N 139 34 (N 70 19 (N 35 11 (N 18 7 (N 9 4 (N 5 3 (N 3 2 (N 2 1 (N 1 0 L L) (L)) (N 4 2 L L)) (N 7 4 (N 6 3 L L) (N 8 4 L L))) (N 14 6 (N 12 5 (N 11 5 (N 10 4 L L) (L)) (N 13 6 L L)) (N 16 6 (N 15 6 L L) (N 17 7 L L)))) (N 27 9 (N 23 9 (N 21 8 (N 20 8 (N 19 8 L L) (L)) (N 22 8 L L)) (N 25 9 (N 24 9 L L) (N 26 9 L L))) (N 31 11 (N 29 10 (N 28 9 L L) (N 30 10 L L)) (N 33 11 (N 32 11 L L) (N 34 11 L L))))) (N 53 16 (N 44 14 (N 40 12 (N 38 12 (N 37 12 (N 36 11 L L) (L)) (N 39 12 L L)) (N 42 13 (N 41 13 L L) (N 43 14 L L))) (N 49 15 (N 47 15 (N 46 14 (N 45 14 L L) (L)) (N 48 15 L L)) (N 51 15 (N 50 15 L L) (N 52 15 L L)))) (N 62 18 (N 58 16 (N 56 16 (N 55 16 (N 54 16 L L) (L)) (N 57 16 L L)) (N 60 17 (N 59 17 L L) (N 61 18 L L))) (N 66 18 (N 64 18 (N 63 18 L L) (N 65 18 L L)) (N 68 19 (N 67 19 L L) (N 69 19 L L)))))) (N 105 27 (N 88 23 (N 79 22 (N 75 21 (N 73 21 (N 72 20 (N 71 20 L L) (L)) (N 74 21 L L)) (N 77 21 (N 76 21 L L) (N 78 21 L L))) (N 84 23 (N 82 22 (N 81 22 (N 80 22 L L) (L)) (N 83 23 L L)) (N 86 23 (N 85 23 L L) (N 87 23 L L)))) (N 97 25 (N 93 24 (N 91 24 (N 90 24 (N 89 24 L L) (L)) (N 92 24 L L)) (N 95 24 (N 94 24 L L) (N 96 24 L L))) (N 101 26 (N 99 25 (N 98 25 L L) (N 100 25 L L)) (N 103 27 (N 102 26 L L) (N 104 27 L L))))) (N 122 30 (N 114 30 (N 110 29 (N 108 28 (N 107 28 (N 106 27 L L) (L)) (N 109 29 L L)) (N 112 29 (N 111 29 L L) (N 113 30 L L))) (N 118 30 (N 116 30 (N 115 30 L L) (N 117 30 L L)) (N 120 30 (N 119 30 L L) (N 121 30 L L)))) (N 131 32 (N 127 31 (N 125 30 (N 124 30 (N 123 30 L L) (L)) (N 126 30 L L)) (N 129 31 (N 128 31 L L) (N 130 31 L L))) (N 135 32 (N 133 32 (N 132 32 L L) (N 134 32 L L)) (N 137 33 (N 136 32 L L) (N 138 33 L L))))))) (N 209 46 (N 174 40 (N 157 37 (N 148 34 (N 144 34 (N 142 34 (N 141 34 (N 140 34 L L) (L)) (N 143 34 L L)) (N 146 34 (N 145 34 L L) (N 147 34 L L))) (N 153 36 (N 151 36 (N 150 35 (N 149 35 L L) (L)) (N 152 36 L L)) (N 155 36 (N 154 36 L L) (N 156 36 L L)))) (N 166 38 (N 162 37 (N 160 37 (N 159 37 (N 158 37 L L) (L)) (N 161 37 L L)) (N 164 38 (N 163 38 L L) (N 165 38 L L))) (N 170 39 (N 168 39 (N 167 39 L L) (N 169 39 L L)) (N 172 39 (N 171 39 L L) (N 173 40 L L))))) (N 192 43 (N 183 42 (N 179 41 (N 177 40 (N 176 40 (N 175 40 L L) (L)) (N 178 40 L L)) (N 181 42 (N 180 41 L L) (N 182 42 L L))) (N 188 42 (N 186 42 (N 185 42 (N 184 42 L L) (L)) (N 187 42 L L)) (N 190 42 (N 189 42 L L) (N 191 43 L L)))) (N 201 46 (N 197 45 (N 195 44 (N 194 44 (N 193 44 L L) (L)) (N 196 44 L L)) (N 199 46 (N 198 45 L L) (N 200 46 L L))) (N 205 46 (N 203 46 (N 202 46 L L) (N 204 46 L L)) (N 207 46 (N 206 46 L L) (N 208 46 L L)))))) (N 244 53 (N 227 49 (N 218 47 (N 214 47 (N 212 47 (N 211 47 (N 210 46 L L) (L)) (N 213 47 L L)) (N 216 47 (N 215 47 L L) (N 217 47 L L))) (N 223 48 (N 221 47 (N 220 47 (N 219 47 L L) (L)) (N 222 47 L L)) (N 225 48 (N 224 48 L L) (N 226 48 L L)))) (N 236 51 (N 232 50 (N 230 50 (N 229 50 (N 228 49 L L) (L)) (N 231 50 L L)) (N 234 51 (N 233 51 L L) (N 235 51 L L))) (N 240 52 (N 238 51 (N 237 51 L L) (N 239 52 L L)) (N 242 53 (N 241 53 L L) (N 243 53 L L))))) (N 261 55 (N 253 54 (N 249 53 (N 247 53 (N 246 53 (N 245 53 L L) (L)) (N 248 53 L L)) (N 251 54 (N 250 53 L L) (N 252 54 L L))) (N 257 55 (N 255 54 (N 254 54 L L) (N 256 54 L L)) (N 259 55 (N 258 55 L L) (N 260 55 L L)))) (N 270 57 (N 266 56 (N 264 56 (N 263 56 (N 262 55 L L) (L)) (N 265 56 L L)) (N 268 56 (N 267 56 L L) (N 269 57 L L))) (N 274 58 (N 272 58 (N 271 58 L L) (N 273 58 L L)) (N 276 58 (N 275 58 L L) (N 277 59 L L)))))))) (N 432 83 (N 348 69 (N 313 65 (N 296 62 (N 287 61 (N 283 61 (N 281 60 (N 280 59 (N 279 59 L L) (L)) (N 282 60 L L)) (N 285 61 (N 284 61 L L) (N 286 61 L L))) (N 292 61 (N 290 61 (N 289 61 (N 288 61 L L) (L)) (N 291 61 L L)) (N 294 62 (N 293 62 L L) (N 295 62 L L)))) (N 305 62 (N 301 62 (N 299 62 (N 298 62 (N 297 62 L L) (L)) (N 300 62 L L)) (N 303 62 (N 302 62 L L) (N 304 62 L L))) (N 309 63 (N 307 63 (N 306 62 L L) (N 308 63 L L)) (N 311 64 (N 310 63 L L) (N 312 64 L L))))) (N 331 67 (N 322 66 (N 318 66 (N 316 65 (N 315 65 (N 314 65 L L) (L)) (N 317 66 L L)) (N 320 66 (N 319 66 L L) (N 321 66 L L))) (N 327 66 (N 325 66 (N 324 66 (N 323 66 L L) (L)) (N 326 66 L L)) (N 329 66 (N 328 66 L L) (N 330 66 L L)))) (N 340 68 (N 336 67 (N 334 67 (N 333 67 (N 332 67 L L) (L)) (N 335 67 L L)) (N 338 68 (N 337 68 L L) (N 339 68 L L))) (N 344 68 (N 342 68 (N 341 68 L L) (N 343 68 L L)) (N 346 68 (N 345 68 L L) (N 347 69 L L)))))) (N 383 76 (N 366 72 (N 357 71 (N 353 71 (N 351 70 (N 350 70 (N 349 70 L L) (L)) (N 352 70 L L)) (N 355 71 (N 354 71 L L) (N 356 71 L L))) (N 362 72 (N 360 72 (N 359 72 (N 358 71 L L) (L)) (N 361 72 L L)) (N 364 72 (N 363 72 L L) (N 365 72 L L)))) (N 375 74 (N 371 73 (N 369 73 (N 368 73 (N 367 73 L L) (L)) (N 370 73 L L)) (N 373 74 (N 372 73 L L) (N 374 74 L L))) (N 379 75 (N 377 74 (N 376 74 L L) (N 378 74 L L)) (N 381 75 (N 380 75 L L) (N 382 75 L L))))) (N 400 78 (N 392 77 (N 388 76 (N 386 76 (N 385 76 (N 384 76 L L) (L)) (N 387 76 L L)) (N 390 77 (N 389 77 L L) (N 391 77 L L))) (N 396 77 (N 394 77 (N 393 77 L L) (N 395 77 L L)) (N 398 78 (N 397 78 L L) (N 399 78 L L)))) (N 414 80 (N 406 79 (N 403 79 (N 402 79 (N 401 79 L L) (L)) (N 405 79 L L)) (N 411 80 (N 408 79 L L) (N 413 80 L L))) (N 423 82 (N 418 80 (N 417 80 L L) (N 420 81 L L)) (N 429 82 (N 426 82 L L) (N 430 82 L L))))))) (N 651 118 (N 507 96 (N 471 91 (N 456 87 (N 447 86 (N 441 85 (N 438 84 (N 435 84 L L) (L)) (N 444 86 L L)) (N 450 87 (N 448 86 L L) (N 453 87 L L))) (N 465 90 (N 462 89 (N 460 88 (N 459 88 L L) (L)) (N 464 90 L L)) (N 468 91 (N 466 90 L L) (N 470 91 L L)))) (N 489 93 (N 480 92 (N 477 91 (N 474 91 (N 473 91 L L) (L)) (N 478 91 L L)) (N 486 92 (N 483 92 L L) (N 488 93 L L))) (N 498 94 (N 492 94 (N 490 93 L L) (N 495 94 L L)) (N 504 96 (N 501 95 L L) (N 506 96 L L))))) (N 551 101 (N 525 99 (N 516 97 (N 511 97 (N 510 97 (N 508 96 L L) (L)) (N 513 97 L L)) (N 520 97 (N 519 97 L L) (N 522 98 L L))) (N 537 99 (N 531 99 (N 528 99 (N 527 99 L L) (L)) (N 534 99 L L)) (N 546 100 (N 540 99 L L) (N 549 101 L L)))) (N 603 110 (N 568 103 (N 556 101 (N 555 101 (N 552 101 L L) (L)) (N 559 102 L L)) (N 600 109 (N 586 106 L L) (N 602 110 L L))) (N 630 114 (N 618 113 (N 616 112 L L) (N 620 114 L L)) (N 646 117 (N 642 116 L L) (N 650 118 L L)))))) (N 936 158 (N 796 138 (N 726 128 (N 679 123 (N 672 121 (N 669 121 (N 660 120 L L) (L)) (N 676 122 L L)) (N 702 126 (N 682 123 L L) (N 712 127 L L))) (N 768 135 (N 752 133 (N 738 130 (N 737 130 L L) (L)) (N 756 133 L L)) (N 779 137 (N 774 137 L L) (N 793 138 L L)))) (N 852 146 (N 822 142 (N 814 141 (N 812 141 (N 799 139 L L) (L)) (N 820 141 L L)) (N 849 146 (N 830 145 L L) (N 851 146 L L))) (N 892 154 (N 885 153 (N 870 150 L L) (N 888 154 L L)) (N 918 156 (N 917 156 L L) (N 930 158 L L))))) (N 1060 177 (N 996 167 (N 976 164 (N 952 161 (N 940 159 (N 938 159 L L) (L)) (N 963 162 L L)) (N 987 166 (N 978 165 L L) (N 992 167 L L))) (N 1032 173 (N 1025 172 (N 1020 171 L L) (N 1030 172 L L)) (N 1050 176 (N 1048 175 L L) (N 1056 177 L L)))) (N 1159 191 (N 1119 187 (N 1116 186 (N 1111 186 (N 1096 183 L L) (L)) (N 1118 187 L L)) (N 1150 189 (N 1122 187 L L) (N 1157 191 L L))) (N 1200 196 (N 1190 195 (N 1162 191 L L) (N 1199 196 L L)) (N 1211 197 (N 1207 197 L L) (N 1216 198 L L))))))))) (N 10770 1311 (N 4237 580 (N 2292 340 (N 1696 264 (N 1484 235 (N 1357 217 (N 1278 206 (N 1264 205 (N 1260 205 (N 1258 204 L L) (L)) (N 1269 205 L L)) (N 1342 217 (N 1332 217 L L) (N 1356 217 L L))) (N 1426 224 (N 1416 223 (N 1406 222 (N 1363 218 L L) (L)) (N 1420 223 L L)) (N 1473 233 (N 1442 228 L L) (N 1482 234 L L)))) (N 1590 250 (N 1542 242 (N 1515 240 (N 1510 239 (N 1492 237 L L) (L)) (N 1533 242 L L)) (N 1556 245 (N 1544 243 L L) (N 1560 246 L L))) (N 1640 259 (N 1608 253 (N 1603 252 L L) (N 1611 254 L L)) (N 1675 263 (N 1643 259 L L) (N 1691 263 L L))))) (N 2034 308 (N 1876 287 (N 1800 278 (N 1722 268 (N 1703 266 (N 1698 265 L L) (L)) (N 1793 278 L L)) (N 1830 281 (N 1806 279 L L) (N 1853 283 L L))) (N 1980 299 (N 1929 293 (N 1898 290 (N 1892 290 L L) (L)) (N 1947 295 L L)) (N 2002 303 (N 1999 303 L L) (N 2026 306 L L)))) (N 2224 331 (N 2140 322 (N 2098 316 (N 2074 312 (N 2070 312 L L) (L)) (N 2130 320 L L)) (N 2177 326 (N 2162 326 L L) (N 2199 327 L L))) (N 2264 335 (N 2241 333 (N 2231 331 L L) (N 2256 335 L L)) (N 2282 339 (N 2266 335 L L) (N 2291 340 L L)))))) (N 3160 446 (N 2725 397 (N 2556 374 (N 2450 363 (N 2345 347 (N 2328 344 (N 2316 344 L L) (L)) (N 2352 349 L L)) (N 2514 368 (N 2479 367 L L) (N 2550 373 L L))) (N 2652 383 (N 2595 378 (N 2561 375 (N 2559 375 L L) (L)) (N 2603 378 L L)) (N 2698 392 (N 2667 386 L L) (N 2708 394 L L)))) (N 2893 418 (N 2828 410 (N 2799 407 (N 2759 402 (N 2756 402 L L) (L)) (N 2810 409 L L)) (N 2848 413 (N 2847 413 L L) (N 2862 416 L L))) (N 2993 429 (N 2947 424 (N 2910 421 L L) (N 2970 428 L L)) (N 3080 440 (N 3043 436 L L) (N 3139 446 L L))))) (N 3706 517 (N 3474 487 (N 3399 478 (N 3318 466 (N 3306 464 (N 3192 452 L L) (L)) (N 3369 474 L L)) (N 3422 480 (N 3406 478 L L) (N 3464 485 L L))) (N 3580 500 (N 3499 489 (N 3476 487 L L) (N 3540 495 L L)) (N 3642 509 (N 3611 504 L L) (N 3660 511 L L)))) (N 4008 553 (N 3901 539 (N 3782 526 (N 3766 523 (N 3735 521 L L) (L)) (N 3818 529 L L)) (N 3982 549 (N 3906 539 L L) (N 3991 550 L L))) (N 4109 565 (N 4032 557 (N 4031 557 L L) (N 4062 560 L L)) (N 4160 573 (N 4112 566 L L) (N 4164 573 L L))))))) (N 6972 896 (N 5550 732 (N 4867 651 (N 4605 623 (N 4422 601 (N 4290 589 (N 4272 586 (N 4239 580 L L) (L)) (N 4361 595 L L)) (N 4556 617 (N 4479 607 L L) (N 4585 620 L L))) (N 4804 647 (N 4763 641 (N 4699 634 (N 4692 634 L L) (L)) (N 4767 641 L L)) (N 4830 649 (N 4825 649 L L) (N 4850 650 L L)))) (N 5219 693 (N 5112 683 (N 5004 670 (N 4970 665 (N 4966 663 L L) (L)) (N 5013 672 L L)) (N 5206 692 (N 5151 686 L L) (N 5216 693 L L))) (N 5384 709 (N 5353 708 (N 5256 697 L L) (N 5356 708 L L)) (N 5421 716 (N 5402 712 L L) (N 5430 716 L L))))) (N 6266 814 (N 5885 775 (N 5633 739 (N 5572 735 (N 5570 735 (N 5562 733 L L) (L)) (N 5617 738 L L)) (N 5747 756 (N 5700 750 L L) (N 5852 769 L L))) (N 6140 800 (N 6009 784 (N 6006 783 (N 5992 783 L L) (L)) (N 6049 789 L L)) (N 6213 808 (N 6162 802 L L) (N 6227 810 L L)))) (N 6554 847 (N 6369 830 (N 6320 822 (N 6282 817 (N 6280 817 L L) (L)) (N 6342 825 L L)) (N 6431 836 (N 6398 834 L L) (N 6480 840 L L))) (N 6702 864 (N 6642 856 (N 6556 847 L L) (N 6649 856 L L)) (N 6790 873 (N 6780 872 L L) (N 6806 876 L L)))))) (N 8905 1108 (N 8001 1007 (N 7482 947 (N 7097 909 (N 7032 904 (N 7006 901 (N 6973 896 L L) (L)) (N 7065 907 L L)) (N 7174 916 (N 7140 914 L L) (N 7310 932 L L))) (N 7656 971 (N 7627 968 (N 7572 960 (N 7498 949 L L) (L)) (N 7634 968 L L)) (N 7856 992 (N 7832 990 L L) (N 7997 1007 L L)))) (N 8477 1059 (N 8190 1027 (N 8057 1012 (N 8016 1009 (N 8010 1008 L L) (L)) (N 8097 1018 L L)) (N 8384 1049 (N 8372 1048 L L) (N 8451 1057 L L))) (N 8589 1069 (N 8535 1063 (N 8488 1059 L L) (N 8556 1066 L L)) (N 8742 1090 (N 8711 1085 L L) (N 8891 1107 L L))))) (N 9869 1217 (N 9310 1151 (N 9042 1123 (N 8973 1116 (N 8930 1110 (N 8917 1108 L L) (L)) (N 8975 1116 L L)) (N 9179 1137 (N 9120 1130 L L) (N 9205 1141 L L))) (N 9591 1184 (N 9316 1152 (N 9312 1152 L L) (N 9506 1177 L L)) (N 9702 1197 (N 9650 1192 L L) (N 9824 1211 L L)))) (N 10302 1263 (N 10149 1245 (N 10100 1240 (N 9997 1229 (N 9900 1220 L L) (L)) (N 10147 1245 L L)) (N 10229 1254 (N 10188 1251 L L) (N 10298 1262 L L))) (N 10511 1285 (N 10430 1276 (N 10363 1271 L L) (N 10506 1285 L L)) (N 10728 1307 (N 10712 1306 L L) (N 10746 1310 L L)))))))) (N 21906 2456 (N 15394 1799 (N 12999 1547 (N 11772 1409 (N 11130 1348 (N 10970 1331 (N 10929 1327 (N 10920 1327 (N 10820 1315 L L) (L)) (N 10959 1331 L L)) (N 11026 1336 (N 10972 1331 L L) (N 11029 1337 L L))) (N 11342 1370 (N 11263 1362 (N 11262 1362 (N 11158 1350 L L) (L)) (N 11325 1369 L L)) (N 11574 1392 (N 11556 1392 L L) (N 11723 1407 L L)))) (N 12485 1489 (N 12142 1452 (N 11990 1438 (N 11932 1429 (N 11788 1412 L L) (L)) (N 12089 1446 L L)) (N 12432 1483 (N 12210 1459 L L) (N 12452 1486 L L))) (N 12714 1518 (N 12656 1512 (N 12639 1509 L L) (N 12712 1517 L L)) (N 12877 1532 (N 12780 1523 L L) (N 12882 1532 L L))))) (N 13978 1650 (N 13480 1598 (N 13281 1577 (N 13110 1560 (N 13062 1555 (N 13040 1553 L L) (L)) (N 13128 1562 L L)) (N 13340 1585 (N 13301 1579 L L) (N 13393 1587 L L))) (N 13603 1608 (N 13572 1605 (N 13541 1603 (N 13527 1602 L L) (L)) (N 13576 1605 L L)) (N 13861 1637 (N 13806 1632 L L) (N 13956 1648 L L)))) (N 14542 1702 (N 14198 1670 (N 14085 1661 (N 14042 1656 (N 13980 1650 L L) (L)) (N 14186 1669 L L)) (N 14520 1700 (N 14280 1675 L L) (N 14532 1700 L L))) (N 14901 1746 (N 14761 1729 (N 14654 1716 L L) (N 14762 1729 L L)) (N 15215 1775 (N 15006 1754 L L) (N 15252 1779 L L)))))) (N 18360 2103 (N 16569 1918 (N 16002 1863 (N 15750 1837 (N 15632 1822 (N 15502 1810 (N 15500 1810 L L) (L)) (N 15747 1836 L L)) (N 15897 1852 (N 15765 1838 L L) (N 15929 1857 L L))) (N 16213 1883 (N 16176 1879 (N 16109 1875 (N 16051 1865 L L) (L)) (N 16209 1883 L L)) (N 16367 1898 (N 16256 1889 L L) (N 16512 1912 L L)))) (N 17469 2008 (N 17190 1979 (N 17030 1964 (N 16808 1939 (N 16770 1938 L L) (L)) (N 17075 1968 L L)) (N 17297 1988 (N 17292 1987 L L) (N 17344 1994 L L))) (N 17822 2043 (N 17563 2018 (N 17556 2018 L L) (N 17723 2034 L L)) (N 18124 2076 (N 18090 2073 L L) (N 18321 2100 L L))))) (N 20045 2266 (N 19244 2182 (N 18929 2154 (N 18827 2146 (N 18706 2135 (N 18632 2129 L L) (L)) (N 18906 2150 L L)) (N 19182 2175 (N 19045 2163 L L) (N 19232 2181 L L))) (N 19740 2234 (N 19460 2206 (N 19338 2191 L L) (N 19540 2215 L L)) (N 19978 2258 (N 19931 2253 L L) (N 20022 2264 L L)))) (N 20592 2321 (N 20373 2302 (N 20217 2285 (N 20093 2271 (N 20081 2270 L L) (L)) (N 20306 2293 L L)) (N 20467 2310 (N 20450 2310 L L) (N 20513 2315 L L))) (N 21408 2404 (N 21170 2380 (N 20880 2348 L L) (N 21253 2388 L L)) (N 21756 2440 (N 21462 2406 L L) (N 21854 2451 L L))))))) (N 29727 3223 (N 25440 2804 (N 23441 2609 (N 22900 2555 (N 22473 2513 (N 22170 2486 (N 22052 2471 (N 21981 2462 L L) (L)) (N 22350 2502 L L)) (N 22734 2540 (N 22650 2530 L L) (N 22824 2550 L L))) (N 23233 2592 (N 23014 2566 (N 22952 2560 (N 22927 2558 L L) (L)) (N 23170 2585 L L)) (N 23358 2604 (N 23256 2593 L L) (N 23381 2606 L L)))) (N 24503 2718 (N 23972 2665 (N 23608 2626 (N 23562 2620 (N 23475 2612 L L) (L)) (N 23870 2654 L L)) (N 24180 2691 (N 24045 2674 L L) (N 24492 2717 L L))) (N 24792 2741 (N 24732 2736 (N 24698 2735 L L) (N 24778 2740 L L)) (N 24961 2757 (N 24806 2743 L L) (N 25122 2773 L L))))) (N 27571 3010 (N 26719 2932 (N 25863 2845 (N 25732 2832 (N 25630 2822 (N 25612 2821 L L) (L)) (N 25760 2836 L L)) (N 26329 2893 (N 26082 2866 L L) (N 26406 2900 L L))) (N 27060 2966 (N 26768 2937 (N 26732 2935 L L) (N 26785 2939 L L)) (N 27287 2988 (N 27246 2982 L L) (N 27390 2993 L L)))) (N 28392 3088 (N 28002 3056 (N 27933 3047 (N 27722 3022 (N 27715 3022 L L) (L)) (N 27944 3049 L L)) (N 28240 3077 (N 28056 3060 L L) (N 28243 3077 L L))) (N 29070 3161 (N 28883 3145 (N 28730 3130 L L) (N 28969 3152 L L)) (N 29299 3183 (N 29116 3163 L L) (N 29412 3196 L L)))))) (N 38104 4023 (N 31862 3423 (N 30450 3288 (N 30102 3254 (N 29899 3238 (N 29811 3229 (N 29756 3225 L L) (L)) (N 30069 3250 L L)) (N 30326 3279 (N 30194 3265 L L) (N 30405 3285 L L))) (N 31332 3377 (N 31152 3355 (N 30800 3319 (N 30540 3297 L L) (L)) (N 31297 3373 L L)) (N 31506 3389 (N 31406 3385 L L) (N 31651 3404 L L)))) (N 34789 3715 (N 33065 3544 (N 32280 3461 (N 32220 3456 (N 32048 3436 L L) (L)) (N 32791 3516 L L)) (N 34071 3644 (N 33794 3619 L L) (N 34142 3648 L L))) (N 35583 3788 (N 35333 3764 (N 34844 3719 L L) (N 35375 3767 L L)) (N 36918 3914 (N 35941 3817 L L) (N 37504 3969 L L))))) (N 44380 4615 (N 41363 4328 (N 39603 4164 (N 38790 4087 (N 38383 4051 (N 38343 4048 L L) (L)) (N 39403 4148 L L)) (N 40524 4248 (N 39910 4196 L L) (N 41308 4324 L L))) (N 42881 4483 (N 42501 4447 (N 41942 4384 L L) (N 42795 4475 L L)) (N 43507 4534 (N 43334 4522 L L) (N 43746 4555 L L)))) (N 49215 5060 (N 46671 4822 (N 46463 4802 (N 46040 4763 (N 45016 4677 L L) (L)) (N 46645 4820 L L)) (N 47854 4932 (N 47695 4915 L L) (N 48191 4961 L L))) (N 51936 5313 (N 50605 5191 (N 49968 5130 L L) (N 51058 5226 L L)) (N 53984 5498 (N 52960 5403 L L) (N 54153 5513 L L)))))))))

private lemma piTree_verified : (verifyPiTree piTree 0 0 (primeMask55k >>> 1)).isSome = true := by rfl

private lemma lookupPi_sound (x v : ℕ) (h : lookupPi piTree x = some v) :
    Nat.primeCounting x = v := by
  have hsome := piTree_verified
  rw [Option.isSome_iff_exists] at hsome
  obtain ⟨⟨cur', acc', pm'⟩, hv⟩ := hsome
  have hpi0 : (0 : ℕ) = Nat.primeCounting 0 := by decide
  exact (verifyPiTree_sound piTree 0 0 (primeMask55k >>> 1) cur' acc' pm'
    (by omega) hpi0 rfl hv).2.2.2 x v h

private def checkRatioAt (t : PiTree) (k : ℕ) : Bool :=
  match lookupPi t k with
  | none => false
  | some p =>
    (if 180 ≤ k && k ≤ 403 then 4 * p ≤ k else true) &&
    (if 100 ≤ k && k ≤ 179 then 11 * p ≤ 3 * k else true) &&
    (if 33 ≤ k && k ≤ 99 then 3 * p ≤ k else true) &&
    (if 20 ≤ k && k ≤ 32 then 5 * p ≤ 2 * k else true) &&
    (if 11 ≤ k && k ≤ 19 then 13 * p ≤ 6 * k else true) &&
    (if 4 ≤ k && k ≤ 10 && k != 5 && k != 7 then 2 * p ≤ k else true)

private def checkRatiosRange (t : PiTree) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => checkRatioAt t lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then checkRatioAt t lo
    else
      let mid := (lo + hi) / 2
      checkRatiosRange t fuel lo mid && checkRatiosRange t fuel (mid + 1) hi

private lemma checkRatiosRange_sound (t : PiTree) (fuel lo hi : ℕ)
    (hok : checkRatiosRange t fuel lo hi = true) (hfuel : hi - lo < 2 ^ fuel) :
    ∀ k, lo ≤ k → k ≤ hi → checkRatioAt t k = true := by
  induction fuel generalizing lo hi with
  | zero =>
    intro k h1 h2
    have heq : k = lo := by simp at hfuel; omega
    subst heq; simpa [checkRatiosRange] using hok
  | succ f ih =>
    unfold checkRatiosRange at hok
    by_cases h : hi ≤ lo
    · simp only [h, ↓reduceIte] at hok
      intro k h1 h2
      have heq : k = lo := by omega
      subst heq; exact hok
    · simp only [h, ↓reduceIte, Bool.and_eq_true] at hok
      intro k h1 h2
      set mid := (lo + hi) / 2
      by_cases hkm : k ≤ mid
      · exact ih lo mid hok.1 (by rw [pow_succ] at hfuel; omega) k h1 hkm
      · exact ih (mid + 1) hi hok.2 (by rw [pow_succ] at hfuel; omega) k (by omega) h2

private lemma ratios_ok : checkRatiosRange piTree 9 4 403 = true := by rfl

private lemma ratio_at_ok (k : ℕ) (h1 : 4 ≤ k) (h2 : k ≤ 403) : checkRatioAt piTree k = true :=
  checkRatiosRange_sound piTree 9 4 403 ratios_ok (by norm_num) k h1 h2

private lemma ratio_180_403 (n : ℕ) (h1 : 180 ≤ n) (h2 : n ≤ 403) : 4 * Nat.primeCounting n ≤ n := by
  have h := ratio_at_ok n (by omega) h2
  unfold checkRatioAt at h
  cases hl : lookupPi piTree n with
  | none => rw [hl] at h; simp at h
  | some p =>
    rw [hl] at h
    have hp := lookupPi_sound n p hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1' := h.1.1.1.1.1
    rw [if_pos ⟨h1, h2⟩, decide_eq_true_eq] at h1'
    rw [hp]; exact h1'

private lemma ratio_100_179 (n : ℕ) (h1 : 100 ≤ n) (h2 : n ≤ 179) : 11 * Nat.primeCounting n ≤ 3 * n := by
  have h := ratio_at_ok n (by omega) (by omega)
  unfold checkRatioAt at h
  cases hl : lookupPi piTree n with
  | none => rw [hl] at h; simp at h
  | some p =>
    rw [hl] at h
    have hp := lookupPi_sound n p hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1' := h.1.1.1.1.2
    rw [if_pos ⟨h1, h2⟩, decide_eq_true_eq] at h1'
    rw [hp]; exact h1'

private lemma ratio_33_99 (n : ℕ) (h1 : 33 ≤ n) (h2 : n ≤ 99) : 3 * Nat.primeCounting n ≤ n := by
  have h := ratio_at_ok n (by omega) (by omega)
  unfold checkRatioAt at h
  cases hl : lookupPi piTree n with
  | none => rw [hl] at h; simp at h
  | some p =>
    rw [hl] at h
    have hp := lookupPi_sound n p hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1' := h.1.1.1.2
    rw [if_pos ⟨h1, h2⟩, decide_eq_true_eq] at h1'
    rw [hp]; exact h1'

private lemma ratio_20_32 (n : ℕ) (h1 : 20 ≤ n) (h2 : n ≤ 32) : 5 * Nat.primeCounting n ≤ 2 * n := by
  have h := ratio_at_ok n (by omega) (by omega)
  unfold checkRatioAt at h
  cases hl : lookupPi piTree n with
  | none => rw [hl] at h; simp at h
  | some p =>
    rw [hl] at h
    have hp := lookupPi_sound n p hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1' := h.1.1.2
    rw [if_pos ⟨h1, h2⟩, decide_eq_true_eq] at h1'
    rw [hp]; exact h1'

private lemma ratio_11_19 (n : ℕ) (h1 : 11 ≤ n) (h2 : n ≤ 19) : 13 * Nat.primeCounting n ≤ 6 * n := by
  have h := ratio_at_ok n (by omega) (by omega)
  unfold checkRatioAt at h
  cases hl : lookupPi piTree n with
  | none => rw [hl] at h; simp at h
  | some p =>
    rw [hl] at h
    have hp := lookupPi_sound n p hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1' := h.1.2
    rw [if_pos ⟨h1, h2⟩, decide_eq_true_eq] at h1'
    rw [hp]; exact h1'

private lemma ratio_4_10 (n : ℕ) (h1 : 4 ≤ n) (h2 : n ≤ 10) (h5 : n ≠ 5) (h7 : n ≠ 7) :
    2 * Nat.primeCounting n ≤ n := by
  have h := ratio_at_ok n (by omega) (by omega)
  unfold checkRatioAt at h
  cases hl : lookupPi piTree n with
  | none => rw [hl] at h; simp at h
  | some p =>
    rw [hl] at h
    have hp := lookupPi_sound n p hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1' := h.2
    have hcond : ((4 ≤ n ∧ n ≤ 10) ∧ (n != 5) = true) ∧ (n != 7) = true :=
      ⟨⟨⟨h1, h2⟩, by simp [h5]⟩, by simp [h7]⟩
    rw [if_pos hcond, decide_eq_true_eq] at h1'
    rw [hp]; exact h1'

/-- Pure Nat monotonicity interval checker (zero Int overhead in kernel). -/
private def checkIvs (t : PiTree) (n pn pm0 pnm0 : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | cur, (lo, hi) :: rest =>
    if cur == lo && lo ≤ hi then
      match lookupPi t (n * lo), lookupPi t hi with
      | some p_nlo, some p_hi =>
        decide (pnm0 + pn * p_hi ≤ p_nlo + pn * pm0) && checkIvs t n pn pm0 pnm0 (hi + 1) rest
      | _, _ => false
    else false

private def lastHi : List (ℕ × ℕ) → ℕ
  | [] => 0
  | [(_, hi)] => hi
  | _ :: rest => lastHi rest

private def checkFinEntry (t : PiTree) (n m0 M : ℕ) (ivs : List (ℕ × ℕ)) : Bool :=
  if 1 ≤ m0 && m0 ≤ n && lastHi ivs + 1 == M then
    match lookupPi t n, lookupPi t m0, lookupPi t (n * m0) with
    | some pn, some pm0, some pnm0 => checkIvs t n pn pm0 pnm0 (n + 1) ivs
    | _, _, _ => false
  else false

private def checkFinTree (t : PiTree) : FinTree → Bool
  | FL => true
  | FN n m0 M ivs l r =>
    checkFinEntry t n m0 M ivs && checkFinTree t l && checkFinTree t r

private def lookupFin : FinTree → ℕ → Option (ℕ × ℕ × List (ℕ × ℕ))
  | FL, _ => none
  | FN n m0 M ivs l r, x =>
    if x == n then some (m0, M, ivs)
    else if x < n then lookupFin l x
    else lookupFin r x

private def finM (n : ℕ) : ℕ :=
  if n == 3 then 13000
  else if n == 7 then 3500
  else if n ≤ 10 then 2000
  else if n ≤ 19 then 2200
  else if n ≤ 32 then 1200
  else if n ≤ 99 then 550
  else 350

private def checkFinCovAt (ft : FinTree) (n : ℕ) : Bool :=
  if n == 5 then true
  else
    match lookupFin ft n with
    | none => false
    | some (_, M, _) => M == finM n

private def checkFinCov (ft : FinTree) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => checkFinCovAt ft lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then checkFinCovAt ft lo
    else
      let mid := (lo + hi) / 2
      checkFinCov ft fuel lo mid && checkFinCov ft fuel (mid + 1) hi

private def finTree : FinTree :=
  FN 92 3 550 [(93,196),(197,448),(449,549)] (FN 48 3 550 [(49,88),(89,166),(167,336),(337,549)] (FN 26 3 1200 [(27,42),(43,72),(73,130),(131,240),(241,466),(467,952),(953,1199)] (FN 15 3 2200 [(16,22),(23,36),(37,58),(59,100),(101,172),(173,306),(307,568),(569,1050),(1051,2026),(2027,2199)] (FN 9 3 2000 [(10,12),(13,18),(19,28),(29,42),(43,66),(67,106),(107,178),(179,310),(311,556),(557,996),(997,1800),(1801,1999)] (FN 6 3 2000 [(7,10),(11,12),(13,16),(17,22),(23,30),(31,42),(43,66),(67,102),(103,162),(163,256),(257,418),(419,676),(677,1116),(1117,1876),(1877,1999)] (FN 4 3 2000 [(5,6),(7,10),(11,16),(17,28),(29,46),(47,72),(73,126),(127,222),(223,388),(389,676),(677,1200),(1201,1999)] (FN 3 3 13000 [(4,4),(5,6),(7,10),(11,12),(13,16),(17,18),(19,22),(23,28),(29,36),(37,46),(47,60),(61,78),(79,100),(101,130),(131,166),(167,222),(223,282),(283,372),(373,490),(491,642),(643,852),(853,1122),(1123,1492),(1493,2002),(2003,2698),(2699,3642),(3643,4966),(4967,6790),(6791,9310),(9311,12780),(12781,12999)] FL FL) (FL)) (FN 8 5 2000 [(9,12),(13,16),(17,22),(23,30),(31,42),(43,60),(61,88),(89,130),(131,192),(193,282),(283,432),(433,672),(673,1060),(1061,1696),(1697,1999)] (FN 7 5 3500 [(8,10),(11,12),(13,16),(17,18),(19,22),(23,28),(29,36),(37,46),(47,58),(59,72),(73,96),(97,130),(131,172),(173,228),(229,310),(311,420),(421,586),(587,820),(821,1150),(1151,1608),(1609,2292),(2293,3318),(3319,3499)] FL FL) (FL))) (FN 12 3 2200 [(13,18),(19,28),(29,42),(43,70),(71,112),(113,192),(193,346),(347,630),(631,1162),(1163,2199)] (FN 11 3 2200 [(12,16),(17,22),(23,30),(31,42),(43,66),(67,100),(101,162),(163,262),(263,432),(433,726),(727,1230),(1231,2130),(2131,2199)] (FN 10 3 2000 [(11,16),(17,28),(29,46),(47,82),(83,150),(151,280),(281,556),(557,1096),(1097,1999)] FL FL) (FL)) (FN 14 3 2200 [(15,18),(19,28),(29,42),(43,66),(67,102),(103,162),(163,268),(269,456),(457,796),(797,1426),(1427,2199)] (FN 13 3 2200 [(14,18),(19,22),(23,30),(31,42),(43,60),(61,88),(89,130),(131,196),(197,306),(307,478),(479,768),(769,1258),(1259,2098),(2099,2199)] FL FL) (FL)))) (FN 21 3 1200 [(22,30),(31,46),(47,72),(73,126),(127,226),(227,408),(409,756),(757,1199)] (FN 18 3 2200 [(19,28),(29,42),(43,70),(71,112),(113,192),(193,348),(349,642),(643,1216),(1217,2199)] (FN 17 3 2200 [(18,22),(23,30),(31,46),(47,70),(71,108),(109,178),(179,306),(307,522),(523,936),(937,1698),(1699,2199)] (FN 16 3 2200 [(17,28),(29,46),(47,78),(79,138),(139,256),(257,490),(491,976),(977,2002),(2003,2199)] FL FL) (FL)) (FN 20 3 1200 [(21,30),(31,46),(47,70),(71,106),(107,178),(179,306),(307,540),(541,976),(977,1199)] (FN 19 3 2200 [(20,28),(29,40),(41,60),(61,88),(89,136),(137,222),(223,366),(367,616),(617,1048),(1049,1830),(1831,2199)] FL FL) (FL))) (FN 24 3 1200 [(25,36),(37,58),(59,96),(97,166),(167,292),(293,546),(547,1032),(1033,1199)] (FN 23 3 1200 [(24,36),(37,58),(59,96),(97,156),(157,262),(263,456),(457,822),(823,1199)] (FN 22 3 1200 [(23,36),(37,60),(61,102),(103,180),(181,346),(347,660),(661,1199)] FL FL) (FL)) (FN 25 3 1200 [(26,40),(41,66),(67,108),(109,192),(193,358),(359,682),(683,1199)] FL FL)))) (FN 37 3 550 [(38,66),(67,126),(127,240),(241,478),(479,549)] (FN 32 3 1200 [(33,52),(53,88),(89,162),(163,306),(307,600),(601,1199)] (FN 29 3 1200 [(30,46),(47,78),(79,138),(139,262),(263,508),(509,1030),(1031,1199)] (FN 28 3 1200 [(29,52),(53,100),(101,198),(199,420),(421,918),(919,1199)] (FN 27 3 1200 [(28,46),(47,82),(83,156),(157,312),(313,646),(647,1199)] FL FL) (FL)) (FN 31 3 1200 [(32,52),(53,88),(89,156),(157,280),(281,522),(523,1020),(1021,1199)] (FN 30 3 1200 [(31,52),(53,96),(97,180),(181,358),(359,738),(739,1199)] FL FL) (FL))) (FN 35 3 550 [(36,66),(67,130),(131,262),(263,549)] (FN 34 3 550 [(35,60),(61,108),(109,210),(211,430),(431,549)] (FN 33 3 550 [(34,58),(59,102),(103,192),(193,382),(383,549)] FL FL) (FL)) (FN 36 3 550 [(37,70),(71,138),(139,282),(283,549)] FL FL))) (FN 43 3 550 [(44,72),(73,130),(131,240),(241,466),(467,549)] (FN 40 3 550 [(41,78),(79,156),(157,336),(337,549)] (FN 39 3 550 [(40,72),(73,138),(139,280),(281,549)] (FN 38 3 550 [(39,70),(71,136),(137,270),(271,549)] FL FL) (FL)) (FN 42 3 550 [(43,78),(79,150),(151,310),(311,549)] (FN 41 3 550 [(42,72),(73,136),(137,268),(269,549)] FL FL) (FL))) (FN 46 3 550 [(47,82),(83,162),(163,336),(337,549)] (FN 45 3 550 [(46,82),(83,156),(157,312),(313,549)] (FN 44 3 550 [(45,78),(79,148),(149,282),(283,549)] FL FL) (FL)) (FN 47 3 550 [(48,82),(83,150),(151,282),(283,549)] FL FL))))) (FN 70 3 550 [(71,148),(149,330),(331,549)] (FN 59 3 550 [(60,108),(109,226),(227,490),(491,549)] (FN 54 3 550 [(55,102),(103,198),(199,420),(421,549)] (FN 51 3 550 [(52,100),(101,198),(199,430),(431,549)] (FN 50 3 550 [(51,96),(97,192),(193,408),(409,549)] (FN 49 3 550 [(50,88),(89,172),(173,352),(353,549)] FL FL) (FL)) (FN 53 3 550 [(54,100),(101,192),(193,400),(401,549)] (FN 52 3 550 [(53,102),(103,210),(211,460),(461,549)] FL FL) (FL))) (FN 57 3 550 [(58,108),(109,232),(233,522),(523,549)] (FN 56 3 550 [(57,106),(107,226),(227,498),(499,549)] (FN 55 3 550 [(56,106),(107,226),(227,486),(487,549)] FL FL) (FL)) (FN 58 3 550 [(59,112),(113,240),(241,549)] FL FL))) (FN 65 3 550 [(66,136),(137,292),(293,549)] (FN 62 3 550 [(63,112),(113,228),(229,486),(487,549)] (FN 61 3 550 [(62,108),(109,222),(223,462),(463,549)] (FN 60 3 550 [(61,112),(113,232),(233,508),(509,549)] FL FL) (FL)) (FN 64 3 550 [(65,130),(131,270),(271,549)] (FN 63 3 550 [(64,126),(127,262),(263,549)] FL FL) (FL))) (FN 68 3 550 [(69,136),(137,282),(283,549)] (FN 67 3 550 [(68,136),(137,280),(281,549)] (FN 66 3 550 [(67,136),(137,292),(293,549)] FL FL) (FL)) (FN 69 3 550 [(70,138),(139,292),(293,549)] FL FL)))) (FN 81 3 550 [(82,166),(167,366),(367,549)] (FN 76 3 550 [(77,156),(157,336),(337,549)] (FN 73 3 550 [(74,138),(139,280),(281,549)] (FN 72 3 550 [(73,148),(149,316),(317,549)] (FN 71 3 550 [(72,138),(139,282),(283,549)] FL FL) (FL)) (FN 75 3 550 [(76,150),(151,312),(313,549)] (FN 74 3 550 [(75,148),(149,310),(311,549)] FL FL) (FL))) (FN 79 3 550 [(80,162),(163,348),(349,549)] (FN 78 3 550 [(79,162),(163,358),(359,549)] (FN 77 3 550 [(78,156),(157,346),(347,549)] FL FL) (FL)) (FN 80 3 550 [(81,162),(163,352),(353,549)] FL FL))) (FN 87 3 550 [(88,180),(181,408),(409,549)] (FN 84 3 550 [(85,172),(173,372),(373,549)] (FN 83 3 550 [(84,166),(167,352),(353,549)] (FN 82 3 550 [(83,172),(173,382),(383,549)] FL FL) (FL)) (FN 86 3 550 [(87,178),(179,396),(397,549)] (FN 85 3 550 [(86,178),(179,388),(389,549)] FL FL) (FL))) (FN 90 3 550 [(91,190),(191,430),(431,549)] (FN 89 3 550 [(90,180),(181,396),(397,549)] (FN 88 3 550 [(89,190),(191,432),(433,549)] FL FL) (FL)) (FN 91 3 550 [(92,192),(193,432),(433,549)] FL FL)))))) (FN 136 3 350 [(137,330),(331,349)] (FN 114 3 350 [(115,238),(239,349)] (FN 103 3 350 [(104,226),(227,349)] (FN 98 3 550 [(99,222),(223,520),(521,549)] (FN 95 3 550 [(96,210),(211,490),(491,549)] (FN 94 3 550 [(95,198),(199,460),(461,549)] (FN 93 3 550 [(94,196),(197,456),(457,549)] FL FL) (FL)) (FN 97 3 550 [(98,210),(211,478),(479,549)] (FN 96 3 550 [(97,222),(223,540),(541,549)] FL FL) (FL))) (FN 101 3 350 [(102,226),(227,349)] (FN 100 3 350 [(101,228),(229,349)] (FN 99 3 550 [(100,226),(227,546),(547,549)] FL FL) (FL)) (FN 102 3 350 [(103,228),(229,349)] FL FL))) (FN 109 3 350 [(110,228),(229,349)] (FN 106 3 350 [(107,232),(233,349)] (FN 105 3 350 [(106,228),(229,349)] (FN 104 3 350 [(105,226),(227,349)] FL FL) (FL)) (FN 108 3 350 [(109,228),(229,349)] (FN 107 3 350 [(108,228),(229,349)] FL FL) (FL))) (FN 112 3 350 [(113,238),(239,349)] (FN 111 3 350 [(112,232),(233,349)] (FN 110 3 350 [(111,232),(233,349)] FL FL) (FL)) (FN 113 3 350 [(114,232),(233,349)] FL FL)))) (FN 125 3 350 [(126,282),(283,349)] (FN 120 3 350 [(121,268),(269,349)] (FN 117 3 350 [(118,256),(257,349)] (FN 116 3 350 [(117,250),(251,349)] (FN 115 3 350 [(116,240),(241,349)] FL FL) (FL)) (FN 119 3 350 [(120,262),(263,349)] (FN 118 3 350 [(119,256),(257,349)] FL FL) (FL))) (FN 123 3 350 [(124,276),(277,349)] (FN 122 3 350 [(123,276),(277,349)] (FN 121 3 350 [(122,270),(271,349)] FL FL) (FL)) (FN 124 3 350 [(125,280),(281,349)] FL FL))) (FN 131 3 350 [(132,292),(293,349)] (FN 128 3 350 [(129,292),(293,349)] (FN 127 3 350 [(128,282),(283,349)] (FN 126 3 350 [(127,292),(293,349)] FL FL) (FL)) (FN 130 3 350 [(131,306),(307,349)] (FN 129 3 350 [(130,306),(307,349)] FL FL) (FL))) (FN 134 3 350 [(135,312),(313,349)] (FN 133 3 350 [(134,310),(311,349)] (FN 132 3 350 [(133,306),(307,349)] FL FL) (FL)) (FN 135 3 350 [(136,316),(317,349)] FL FL))))) (FN 158 3 350 [(159,349)] (FN 147 3 350 [(148,349)] (FN 142 3 350 [(143,336),(337,349)] (FN 139 3 350 [(140,312),(313,349)] (FN 138 3 350 [(139,316),(317,349)] (FN 137 3 350 [(138,312),(313,349)] FL FL) (FL)) (FN 141 3 350 [(142,330),(331,349)] (FN 140 3 350 [(141,316),(317,349)] FL FL) (FL))) (FN 145 3 350 [(146,348),(349,349)] (FN 144 3 350 [(145,346),(347,349)] (FN 143 3 350 [(144,336),(337,349)] FL FL) (FL)) (FN 146 3 350 [(147,349)] FL FL))) (FN 153 3 350 [(154,349)] (FN 150 3 350 [(151,349)] (FN 149 3 350 [(150,349)] (FN 148 3 350 [(149,349)] FL FL) (FL)) (FN 152 3 350 [(153,349)] (FN 151 3 350 [(152,349)] FL FL) (FL))) (FN 156 3 350 [(157,349)] (FN 155 3 350 [(156,349)] (FN 154 3 350 [(155,349)] FL FL) (FL)) (FN 157 3 350 [(158,349)] FL FL)))) (FN 169 3 350 [(170,349)] (FN 164 3 350 [(165,349)] (FN 161 3 350 [(162,349)] (FN 160 3 350 [(161,349)] (FN 159 3 350 [(160,349)] FL FL) (FL)) (FN 163 3 350 [(164,349)] (FN 162 3 350 [(163,349)] FL FL) (FL))) (FN 167 3 350 [(168,349)] (FN 166 3 350 [(167,349)] (FN 165 3 350 [(166,349)] FL FL) (FL)) (FN 168 3 350 [(169,349)] FL FL))) (FN 175 3 350 [(176,349)] (FN 172 3 350 [(173,349)] (FN 171 3 350 [(172,349)] (FN 170 3 350 [(171,349)] FL FL) (FL)) (FN 174 3 350 [(175,349)] (FN 173 3 350 [(174,349)] FL FL) (FL))) (FN 178 3 350 [(179,349)] (FN 177 3 350 [(178,349)] (FN 176 3 350 [(177,349)] FL FL) (FL)) (FN 179 3 350 [(180,349)] FL FL))))))

private lemma finTree_ok : checkFinTree piTree finTree = true := by rfl
private lemma finCov_ok : checkFinCov finTree 8 3 179 = true := by rfl

private lemma checkIvs_sound (n m0 pn pm0 pnm0 cur : ℕ) (ivs : List (ℕ × ℕ))
    (hcur : 1 ≤ cur)
    (hpn : Nat.primeCounting n = pn) (hpm0 : Nat.primeCounting m0 = pm0)
    (hpnm0 : Nat.primeCounting (n * m0) = pnm0)
    (hok : checkIvs piTree n pn pm0 pnm0 cur ivs = true) :
    ∀ m, cur ≤ m → m ≤ lastHi ivs →
      OMA.S_oeis_a294509.f n m0 ≤ OMA.S_oeis_a294509.f n m := by
  induction ivs generalizing cur with
  | nil => intro m h1 h2; simp [lastHi] at h2; omega
  | cons p rest ih =>
    rcases p with ⟨lo, hi⟩
    simp only [checkIvs] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨hcur_eq, hlo_hi⟩ := hcond
      cases h1 : lookupPi piTree (n * lo) with
      | none => rw [h1] at hok; simp at hok
      | some p_nlo =>
        cases h2 : lookupPi piTree hi with
        | none => rw [h1, h2] at hok; simp at hok
        | some p_hi =>
          rw [h1, h2] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨hineq, hrest⟩ := hok
          have hp1 := lookupPi_sound (n * lo) p_nlo h1
          have hp2 := lookupPi_sound hi p_hi h2
          intro m hm1 hm2
          by_cases hmhi : m ≤ hi
          · unfold OMA.S_oeis_a294509.f
            have hmono1 : p_nlo ≤ Nat.primeCounting (n * m) := by
              rw [← hp1]; exact Nat.monotone_primeCounting (Nat.mul_le_mul_left n (by omega))
            have hmono2 : Nat.primeCounting m ≤ p_hi := by
              rw [← hp2]; exact Nat.monotone_primeCounting hmhi
            have hnat : pnm0 + pn * Nat.primeCounting m ≤ Nat.primeCounting (n * m) + pn * pm0 := by
              have hmul : pn * Nat.primeCounting m ≤ pn * p_hi := Nat.mul_le_mul_left pn hmono2
              omega
            rw [hpn, hpm0, hpnm0]
            have hint : (pnm0 : ℤ) + (pn : ℤ) * (Nat.primeCounting m : ℤ) ≤
                (Nat.primeCounting (n * m) : ℤ) + (pn : ℤ) * (pm0 : ℤ) := by exact_mod_cast hnat
            linarith
          · cases rest with
            | nil => simp [lastHi] at hm2; omega
            | cons q rest' =>
              have hlast : lastHi ((lo, hi) :: q :: rest') = lastHi (q :: rest') := rfl
              rw [hlast] at hm2
              exact ih (hi + 1) (by omega) hrest m (by omega) hm2
    · simp at hok

private lemma checkFinTree_lookup (ft : FinTree) (hok : checkFinTree piTree ft = true)
    (n m0 M : ℕ) (ivs : List (ℕ × ℕ)) (hl : lookupFin ft n = some (m0, M, ivs)) :
    checkFinEntry piTree n m0 M ivs = true := by
  induction ft with
  | FL => simp [lookupFin] at hl
  | FN k m0' M' ivs' l r ihl ihr =>
    simp only [checkFinTree, Bool.and_eq_true] at hok
    simp only [lookupFin] at hl
    by_cases hnk : n = k
    · subst hnk
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      exact hok.1.1
    · simp only [beq_iff_eq, hnk, ↓reduceIte] at hl
      split at hl
      · exact ihl hok.1.2 hl
      · exact ihr hok.2 hl

private lemma checkFinCov_sound (ft : FinTree) (fuel lo hi : ℕ)
    (hok : checkFinCov ft fuel lo hi = true) (hfuel : hi - lo < 2 ^ fuel) :
    ∀ n, lo ≤ n → n ≤ hi → checkFinCovAt ft n = true := by
  induction fuel generalizing lo hi with
  | zero =>
    intro n h1 h2
    have heq : n = lo := by simp at hfuel; omega
    subst heq; simpa [checkFinCov] using hok
  | succ f ih =>
    unfold checkFinCov at hok
    by_cases h : hi ≤ lo
    · simp only [h, ↓reduceIte] at hok
      intro n h1 h2
      have heq : n = lo := by omega
      subst heq; exact hok
    · simp only [h, ↓reduceIte, Bool.and_eq_true] at hok
      intro n h1 h2
      set mid := (lo + hi) / 2
      by_cases hnm : n ≤ mid
      · exact ih lo mid hok.1 (by rw [pow_succ] at hfuel; omega) n h1 hnm
      · exact ih (mid + 1) hi hok.2 (by rw [pow_succ] at hfuel; omega) n (by omega) h2

/-- Covers EVERY finite case: 3 <= n <= 179, n != 5, n < m < finM n. -/
private lemma case_finite_all {n m : ℕ} (hn1 : 3 ≤ n) (hn2 : n ≤ 179) (hn5 : n ≠ 5)
    (hnm : n < m) (hmM : m < finM n) :
    OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  have hcov := checkFinCov_sound finTree 8 3 179 finCov_ok (by norm_num) n hn1 hn2
  unfold checkFinCovAt at hcov
  have h5b : (n == 5) = false := beq_false_of_ne hn5
  rw [h5b] at hcov
  simp only [Bool.false_eq_true, ↓reduceIte] at hcov
  cases hl : lookupFin finTree n with
  | none => rw [hl] at hcov; simp at hcov
  | some entry =>
    rcases entry with ⟨m0, M, ivs⟩
    rw [hl] at hcov
    simp only [beq_iff_eq] at hcov
    have hentry := checkFinTree_lookup finTree finTree_ok n m0 M ivs hl
    unfold checkFinEntry at hentry
    split at hentry
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨hm0_1, hm0_n⟩, hlast⟩ := hcond
      cases h1 : lookupPi piTree n with
      | none => rw [h1] at hentry; simp at hentry
      | some pn =>
        cases h2 : lookupPi piTree m0 with
        | none => rw [h1, h2] at hentry; simp at hentry
        | some pm0 =>
          cases h3 : lookupPi piTree (n * m0) with
          | none => rw [h1, h2, h3] at hentry; simp at hentry
          | some pnm0 =>
            rw [h1, h2, h3] at hentry
            have hle := checkIvs_sound n m0 pn pm0 pnm0 (n + 1) ivs (by omega)
              (lookupPi_sound n pn h1) (lookupPi_sound m0 pm0 h2) (lookupPi_sound (n * m0) pnm0 h3)
              hentry m (by omega) (by omega)
            exact a_le_of_witness hm0_1 hm0_n hle
    · simp at hentry

/-- Complete proof of OEIS A294509 conjecture. -/
private theorem main_proved :
    ∀ n : ℕ, 1 ≤ n → n ≠ 5 → ∀ m : ℕ, n < m →
      OMA.S_oeis_a294509.a n ≤ (OMA.S_oeis_a294509.f n m : WithTop ℤ) := by
  intro n hn1 hn5 m hnm
  by_cases h1 : n = 1
  · subst h1; exact case_n_eq_1
  by_cases h2 : n = 2
  · subst h2; exact case_n_eq_2 hnm
  by_cases h404 : 404 ≤ n
  · exact case_n_ge_404 h404 hnm
  by_cases h180 : 180 ≤ n
  · exact case_regime_B h180 (by omega) hnm (ratio_180_403 n h180 (by omega))
  by_cases hfin : m < finM n
  · exact case_finite_all (by omega) (by omega) hn5 hnm hfin
  have hfin_ge : finM n ≤ m := by omega
  by_cases h3 : n = 3
  · subst h3
    have hm : 13000 ≤ m := by simpa [finM] using hfin_ge
    exact case_n_eq_3_ge hm
  by_cases h7 : n = 7
  · subst h7
    have hm : 3500 ≤ m := by simpa [finM] using hfin_ge
    exact case_n_eq_7_ge hm
  by_cases h10 : n ≤ 10
  · have hm : 2000 ≤ m := by
      have : finM n = 2000 := by unfold finM; simp [h3, h7, h10]
      omega
    exact case_regime_G (by omega) h10 hm (ratio_4_10 n (by omega) h10 hn5 h7)
  by_cases h19 : n ≤ 19
  · have hm : 2200 ≤ m := by
      have : finM n = 2200 := by unfold finM; simp [h3, h7, show ¬ n ≤ 10 by omega, h19]
      omega
    exact case_regime_F (by omega) h19 hm (ratio_11_19 n (by omega) h19)
  by_cases h32 : n ≤ 32
  · have hm : 1200 ≤ m := by
      have : finM n = 1200 := by unfold finM; simp [h3, h7, show ¬ n ≤ 10 by omega, show ¬ n ≤ 19 by omega, h32]
      omega
    exact case_regime_E (by omega) h32 hm (ratio_20_32 n (by omega) h32)
  by_cases h99 : n ≤ 99
  · have hm : 550 ≤ m := by
      have : finM n = 550 := by unfold finM; simp [h3, h7, show ¬ n ≤ 10 by omega, show ¬ n ≤ 19 by omega, show ¬ n ≤ 32 by omega, h99]
      omega
    exact case_regime_D (by omega) h99 hm (ratio_33_99 n (by omega) h99)
  · have hm : 350 ≤ m := by
      have : finM n = 350 := by unfold finM; simp [h3, h7, show ¬ n ≤ 10 by omega, show ¬ n ≤ 19 by omega, show ¬ n ≤ 32 by omega, show ¬ n ≤ 99 by omega]
      omega
    exact case_regime_C (by omega) (by omega) hm (ratio_100_179 n (by omega) (by omega))

end OMA.P_oeis_a294509

theorem OMA.solution : type_of% @OMA.S_oeis_a294509.main :=
  OMA.P_oeis_a294509.main_proved
