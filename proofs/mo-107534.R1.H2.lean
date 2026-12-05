import OMAReductions.R_mo_107534_R1

/-!
# Proof of `mo-107534.R1.H2`

For every `n ≥ 1201` (in fact every `n ≥ 1`) and every real `x ≤ -1`, the variance of `log K`
under weights proportional to `k ^ x` on `{1, ..., m}` does not decrease from `m = n` to
`m = n + 1`.

Following the discrete rearrangement + Bhatia–Davis strategy noted by `@sitrucp` (desk note
#508053 on `mo-107534`), we rescale weights to `w_k = (k / (n + 1)) ^ x` and shift values to
`g_k = log(n + 1) - log k`, which preserves the variance and turns the new point `k = n + 1` into
weight `1` at `0`:
1. The variance increase reduces to `M₂ * S * (S + 1) ≤ M₁ ^ 2 * (2 * S + 1)`.
2. Since `d ≤ g_k ≤ L` with `L = log(n + 1)` and `d = g_n = log((n + 1) / n)`, Bhatia–Davis
   gives `M₂ ≤ (L + d) * M₁ - L * d * S`.
3. Bernoulli's inequality shows `k * log((k + 1) / k)` increases in `k ≥ 1`, so `w_k / d_k` and
   `g_k` are both decreasing for `x ≤ -1` (where `d_k = log((k + 1) / k)`). Weighted Chebyshev
   plus telescoping `∑ d_k = L` and `2 ∑ d_k g_k ≥ L ^ 2` gives `L * S ≤ 2 * M₁`.
4. Finally, `w_k ≥ (n + 1) / k ≥ (n + 1) * d_k` gives `S ≥ (n + 1) * L` while `d ≥ 1 / (n + 1)`,
   so `L ≤ S * d`, and elementary algebra closes the inequality.
-/

namespace OMA.Proof_mo_107534_R1_H2

open Finset OMA.S_mo_107534 OMA.R_mo_107534_R1

/-- Bernoulli's inequality implies `((k + 1) / k) ^ k ≤ ((k + 2) / (k + 1)) ^ (k + 1)` for `k ≥ 1`. -/
private lemma pow_one_add_inv_mono_step {k : ℕ} (hk : 1 ≤ k) :
    (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hk2_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
  have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have hge : (-2 : ℝ) ≤ -(1 / ((k : ℝ) + 1) ^ 2) := by
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : 1 / ((k : ℝ) + 1) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
    linarith
  have hbern := one_add_mul_le_pow hge k
  have hratio : (1 : ℝ) + -(1 / ((k : ℝ) + 1) ^ 2) = ((k : ℝ) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2 := by
    field_simp; ring
  rw [hratio] at hbern
  have hmul_ge : (1 : ℝ) ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) * (1 + (k : ℝ) * -(1 / ((k : ℝ) + 1) ^ 2)) := by
    have hpos3 : (0 : ℝ) < ((k : ℝ) + 1) ^ 3 := by positivity
    rw [← sub_nonneg]
    have hident : (((k : ℝ) + 2) / ((k : ℝ) + 1)) * (1 + (k : ℝ) * -(1 / ((k : ℝ) + 1) ^ 2)) - 1 =
        1 / ((k : ℝ) + 1) ^ 3 := by
      field_simp; ring
    rw [hident]
    positivity
  have hprod : (1 : ℝ) ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) *
      (((k : ℝ) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ^ k :=
    hmul_ge.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
  have hpow_pos : (0 : ℝ) < (((k : ℝ) + 1) / (k : ℝ)) ^ k := by positivity
  rw [hcast1, hcast2]
  have hsplit : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 1) =
      (((k : ℝ) + 2) / ((k : ℝ) + 1)) *
      ((((k : ℝ) * ((k : ℝ) + 2)) / ((k : ℝ) + 1) ^ 2) ^ k) *
      (((k : ℝ) + 1) / (k : ℝ)) ^ k := by
    rw [pow_succ', mul_assoc, ← mul_pow]
    congr 1
    congr 1
    field_simp
  rw [hsplit]
  nlinarith

/-- `k * (log (k + 1) - log k)` is increasing in `k ≥ 1`. -/
private lemma mul_log_gap_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (i : ℝ) * (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ)) ≤
      (j : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤
        ((k + 1 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hk2_pos : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hlog := Real.log_le_log (by positivity) (pow_one_add_inv_mono_step hk)
    rw [Real.log_pow, Real.log_pow, Real.log_div hk1_pos.ne' hk_pos.ne',
      Real.log_div hk2_pos.ne' hk1_pos.ne'] at hlog
    simpa [Nat.cast_add, Nat.cast_one] using hlog
  induction j with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (hstep m (by omega))

/-- Telescoping sum of `log (k + 1) - log k` over `1 ≤ k ≤ n`. -/
private lemma sum_log_gap (n : ℕ) :
    (∑ k ∈ Icc 1 n, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) =
      Real.log ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext k; simp; omega,
      Finset.sum_insert hnot, ih]
    ring

/-- Telescoping quadratic lower bound: `L ^ 2 ≤ 2 * ∑_{k=1}^n d_k * g_k`. -/
private lemma sq_le_two_mul_sum_gap_mul (n : ℕ) (L : ℝ) :
    L ^ 2 - (L - Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤
      2 * ∑ k ∈ Icc 1 n,
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (L - Real.log (k : ℝ)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext k; simp; omega,
      Finset.sum_insert hnot]
    set a := L - Real.log ((m + 1 : ℕ) : ℝ)
    set b := L - Real.log ((m + 2 : ℕ) : ℝ)
    have hterm : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) = a - b := by
      dsimp [a, b]; ring
    have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    have hident : 2 * ((a - b) * a) = (a ^ 2 - b ^ 2) + (a - b) ^ 2 := by ring
    change L ^ 2 - b ^ 2 ≤ _
    have hstep : a ^ 2 - b ^ 2 ≤ 2 * ((Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) * a) := by
      rw [hterm, hident]; linarith
    have ih' : L ^ 2 - a ^ 2 ≤
        2 * ∑ k ∈ Icc 1 m, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (L - Real.log (k : ℝ)) := ih
    linarith

/-- Weighted Chebyshev sum inequality for two antitone sequences on `Icc 1 n`. -/
private lemma weighted_chebyshev {n : ℕ} {d f g : ℕ → ℝ}
    (hd : ∀ k ∈ Icc 1 n, 0 ≤ d k)
    (hf : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≤ j → f j ≤ f i)
    (hg : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≤ j → g j ≤ g i) :
    (∑ i ∈ Icc 1 n, d i * f i) * (∑ j ∈ Icc 1 n, d j * g j) ≤
      (∑ i ∈ Icc 1 n, d i * f i * g i) * (∑ j ∈ Icc 1 n, d j) := by
  have hnonneg :
      0 ≤ ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, d i * d j * (f i - f j) * (g i - g j) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    have hdi := hd i hi
    have hdj := hd j hj
    rcases le_total i j with hij | hji
    · have h1 : 0 ≤ f i - f j := sub_nonneg.mpr (hf i hi j hj hij)
      have h2 : 0 ≤ g i - g j := sub_nonneg.mpr (hg i hi j hj hij)
      nlinarith [mul_nonneg hdi hdj, mul_nonneg h1 h2]
    · have h1 : f i - f j ≤ 0 := sub_nonpos.mpr (hf j hj i hi hji)
      have h2 : g i - g j ≤ 0 := sub_nonpos.mpr (hg j hj i hi hji)
      nlinarith [mul_nonneg hdi hdj, mul_nonneg_of_nonpos_of_nonpos h1 h2]
  have hexpand :
      (∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, d i * d j * (f i - f j) * (g i - g j)) =
        2 * ((∑ i ∈ Icc 1 n, d i * f i * g i) * (∑ j ∈ Icc 1 n, d j) -
             (∑ i ∈ Icc 1 n, d i * f i) * (∑ j ∈ Icc 1 n, d j * g j)) := by
    have hterm : ∀ i j : ℕ,
        d i * d j * (f i - f j) * (g i - g j) =
          (d i * f i * g i) * d j - (d i * f i) * (d j * g j) -
          (d i * g i) * (d j * f j) + d i * (d j * f j * g j) := fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Rescaling weights by `c > 0` and shifting values by `L` preserves the discrete variance. -/
private lemma variance_shift_scale {m : ℕ} {x L c : ℝ} (hc : 0 < c) (hm : 1 ≤ m) :
    let w : ℕ → ℝ := fun k => c * (k : ℝ) ^ x
    let g : ℕ → ℝ := fun k => L - Real.log k
    ((∑ k ∈ Icc 1 m, w k * g k ^ 2) * (∑ k ∈ Icc 1 m, w k) -
        (∑ k ∈ Icc 1 m, w k * g k) ^ 2) / (∑ k ∈ Icc 1 m, w k) ^ 2 =
      ((∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k ^ 2) * powerSum m x -
        (∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k) ^ 2) / powerSum m x ^ 2 := by
  dsimp only
  set P0 := powerSum m x
  set P1 := ∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k
  set P2 := ∑ k ∈ Icc 1 m, (k : ℝ) ^ x * Real.log k ^ 2
  have hP0_pos : 0 < P0 := powerSum_pos m hm x
  have hS : (∑ k ∈ Icc 1 m, c * (k : ℝ) ^ x) = c * P0 := by
    rw [← Finset.mul_sum]; rfl
  have hM1 : (∑ k ∈ Icc 1 m, c * (k : ℝ) ^ x * (L - Real.log k)) = c * (L * P0 - P1) := by
    have : ∀ k : ℕ, c * (k : ℝ) ^ x * (L - Real.log k) =
        (c * L) * (k : ℝ) ^ x - c * ((k : ℝ) ^ x * Real.log k) := fun k => by ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (c * L) * P0 - c * P1 = c * (L * P0 - P1)
    ring
  have hM2 : (∑ k ∈ Icc 1 m, c * (k : ℝ) ^ x * (L - Real.log k) ^ 2) =
      c * (L ^ 2 * P0 - 2 * L * P1 + P2) := by
    have : ∀ k : ℕ, c * (k : ℝ) ^ x * (L - Real.log k) ^ 2 =
        (c * L ^ 2) * (k : ℝ) ^ x - (2 * c * L) * ((k : ℝ) ^ x * Real.log k) +
          c * ((k : ℝ) ^ x * Real.log k ^ 2) := fun k => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (c * L ^ 2) * P0 - (2 * c * L) * P1 + c * P2 = c * (L ^ 2 * P0 - 2 * L * P1 + P2)
    ring
  rw [hS, hM1, hM2]
  have hP0_ne : P0 ≠ 0 := hP0_pos.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  field_simp [hP0_ne, hc_ne]
  ring

end OMA.Proof_mo_107534_R1_H2

open Finset OMA.S_mo_107534 OMA.R_mo_107534_R1 OMA.Proof_mo_107534_R1_H2

theorem OMA.solution : OMA.R_mo_107534_R1.H2 := by
  intro n hn x hx
  have hn1 : 1 ≤ n := by omega
  have hn2 : 1 ≤ n + 1 := by omega
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN_gt1 : (1 : ℝ) < N := by
    dsimp [N]
    have : (1 : ℕ) < n + 1 := by omega
    exact_mod_cast this
  have hN_pos : 0 < N := by linarith
  set L : ℝ := Real.log N
  have hL_pos : 0 < L := Real.log_pos hN_gt1
  set c : ℝ := N ^ (-x)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hN_pos (-x)
  let w : ℕ → ℝ := fun k => c * (k : ℝ) ^ x
  let g : ℕ → ℝ := fun k => L - Real.log k
  let dseq : ℕ → ℝ := fun k => Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)
  set d : ℝ := g n
  have hd_pos : 0 < d := by
    dsimp [d, g, L, N]
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    exact sub_pos.mpr (Real.log_lt_log hn_pos hlt)
  -- Step 1: Rewrite both sides via scaled weights w_k and shifted log-gaps g_k
  rw [← variance_shift_scale hc_pos hn1 (x := x) (L := L),
      ← variance_shift_scale hc_pos hn2 (x := x) (L := L)]
  set S : ℝ := ∑ k ∈ Icc 1 n, w k
  set M1 : ℝ := ∑ k ∈ Icc 1 n, w k * g k
  set M2 : ℝ := ∑ k ∈ Icc 1 n, w k * g k ^ 2
  have hw_pos : ∀ k ∈ Icc 1 n, 0 < w k := fun k hk => by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hk).1
    exact mul_pos hc_pos (Real.rpow_pos_of_pos hk_pos x)
  have hS_pos : 0 < S := Finset.sum_pos hw_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
  have hw_top : w (n + 1) = 1 := by
    dsimp only [w, c, N]
    rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
  have hg_top : g (n + 1) = 0 := by
    dsimp only [g, L, N]; ring
  have hnot : n + 1 ∉ Icc 1 n := by simp
  have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by ext k; simp; omega
  have hS_next : (∑ k ∈ Icc 1 (n + 1), w k) = S + 1 := by
    rw [hIcc, Finset.sum_insert hnot, hw_top]; ring
  have hM1_next : (∑ k ∈ Icc 1 (n + 1), w k * g k) = M1 := by
    rw [hIcc, Finset.sum_insert hnot, hg_top]; simp [M1]
  have hM2_next : (∑ k ∈ Icc 1 (n + 1), w k * g k ^ 2) = M2 := by
    rw [hIcc, Finset.sum_insert hnot, hg_top]; simp [M2]
  change (M2 * S - M1 ^ 2) / S ^ 2 ≤
    ((∑ k ∈ Icc 1 (n + 1), w k * g k ^ 2) * (∑ k ∈ Icc 1 (n + 1), w k) -
      (∑ k ∈ Icc 1 (n + 1), w k * g k) ^ 2) / (∑ k ∈ Icc 1 (n + 1), w k) ^ 2
  rw [hS_next, hM1_next, hM2_next]
  -- Step 2: Reduce to M2 * S * (S + 1) ≤ M1 ^ 2 * (2 * S + 1)
  have hS1_pos : 0 < S + 1 := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hS_pos) (sq_pos_of_pos hS1_pos)]
  suffices hmain : M2 * S * (S + 1) ≤ M1 ^ 2 * (2 * S + 1) by
    have hdiff_eq : (M2 * (S + 1) - M1 ^ 2) * S ^ 2 - (M2 * S - M1 ^ 2) * (S + 1) ^ 2 =
        M1 ^ 2 * (2 * S + 1) - M2 * S * (S + 1) := by ring
    linarith
  -- Step 3: Bounds d ≤ g k ≤ L, hence d * S ≤ M1 ≤ L * S and Bhatia-Davis on M2
  have hg_bounds : ∀ k ∈ Icc 1 n, d ≤ g k ∧ g k ≤ L := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
    have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    constructor
    · dsimp [d, g]
      linarith [Real.log_le_log hk_pos hkn']
    · dsimp [g]
      linarith [Real.log_nonneg h1k]
  have hM1_ge : d * S ≤ M1 := by
    calc d * S = ∑ k ∈ Icc 1 n, w k * d := by rw [Finset.mul_sum]; congr 1; ext k; ring
      _ ≤ ∑ k ∈ Icc 1 n, w k * g k := Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hg_bounds k hk).1 (hw_pos k hk).le
  have hM1_le : M1 ≤ L * S := by
    calc M1 = ∑ k ∈ Icc 1 n, w k * g k := rfl
      _ ≤ ∑ k ∈ Icc 1 n, w k * L := Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hg_bounds k hk).2 (hw_pos k hk).le
      _ = L * S := by rw [← Finset.sum_mul, mul_comm]
  have hM1_nonneg : 0 ≤ M1 := le_trans (mul_nonneg hd_pos.le hS_pos.le) hM1_ge
  have hBD : M2 ≤ (L + d) * M1 - L * d * S := by
    have hpt : ∀ k ∈ Icc 1 n, w k * g k ^ 2 ≤ w k * ((L + d) * g k - L * d) := fun k hk => by
      have ⟨hlo, hhi⟩ := hg_bounds k hk
      have hquad : 0 ≤ (g k - d) * (L - g k) := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      exact mul_le_mul_of_nonneg_left (by nlinarith) (hw_pos k hk).le
    have hsum := Finset.sum_le_sum hpt
    have hrhs : (∑ k ∈ Icc 1 n, w k * ((L + d) * g k - L * d)) = (L + d) * M1 - L * d * S := by
      have : ∀ k : ℕ, w k * ((L + d) * g k - L * d) =
          (L + d) * (w k * g k) - (L * d) * w k := fun k => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    exact hsum.trans_eq hrhs
  -- Step 4: Weighted Chebyshev rearrangement gives L * S ≤ 2 * M1
  have hdseq_pos : ∀ k ∈ Icc 1 n, 0 < dseq k := fun k hk => by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hk).1
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    exact sub_pos.mpr (Real.log_lt_log hk_pos hlt)
  have hf_anti : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≤ j → w j / dseq j ≤ w i / dseq i := by
    intro i hi j hj hij
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hdi_pos : 0 < dseq i := hdseq_pos i hi
    have hdj_pos : 0 < dseq j := hdseq_pos j hj
    have hpow : (j : ℝ) ^ (x + 1) ≤ (i : ℝ) ^ (x + 1) :=
      Real.rpow_le_rpow_of_nonpos hi_pos (by exact_mod_cast hij) (by linarith)
    have hgap : (i : ℝ) * dseq i ≤ (j : ℝ) * dseq j := mul_log_gap_mono hi1 hij
    have hrew : ∀ k : ℕ, (0 : ℝ) < k → 0 < dseq k →
        w k / dseq k = c * ((k : ℝ) ^ (x + 1) / ((k : ℝ) * dseq k)) := fun k hk hdk => by
      dsimp only [w]
      rw [Real.rpow_add hk, Real.rpow_one]
      field_simp [hk.ne', hdk.ne']
    rw [hrew i hi_pos hdi_pos, hrew j hj_pos hdj_pos]
    apply mul_le_mul_of_nonneg_left _ hc_pos.le
    exact div_le_div₀ (by positivity) hpow (mul_pos hi_pos hdi_pos) hgap
  have hg_anti : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≤ j → g j ≤ g i := by
    intro i hi j hj hij
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hi).1
    dsimp [g]
    linarith [Real.log_le_log hi_pos (by exact_mod_cast hij : (i : ℝ) ≤ j)]
  have hcheb := weighted_chebyshev (fun k hk => (hdseq_pos k hk).le) hf_anti hg_anti
  have hcheb_l1 : (∑ i ∈ Icc 1 n, dseq i * (w i / dseq i)) = S :=
    Finset.sum_congr rfl fun i hi => mul_div_cancel₀ (w i) (hdseq_pos i hi).ne'
  have hcheb_r1 : (∑ i ∈ Icc 1 n, dseq i * (w i / dseq i) * g i) = M1 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_div_cancel₀ (w i) (hdseq_pos i hi).ne']
  have hcheb_r2 : (∑ j ∈ Icc 1 n, dseq j) = L := sum_log_gap n
  rw [hcheb_l1, hcheb_r1, hcheb_r2] at hcheb
  have hquad_gap : L ^ 2 ≤ 2 * ∑ j ∈ Icc 1 n, dseq j * g j := by
    have hq := sq_le_two_mul_sum_gap_mul n L
    have hzero : L - Real.log ((n + 1 : ℕ) : ℝ) = 0 := by dsimp [L, N]; ring
    rw [hzero] at hq
    simpa [dseq, g] using hq
  have hLS_le_2M1 : L * S ≤ 2 * M1 := by
    have h1 : S * L ^ 2 ≤ S * (2 * ∑ j ∈ Icc 1 n, dseq j * g j) :=
      mul_le_mul_of_nonneg_left hquad_gap hS_pos.le
    have h2 : S * (2 * ∑ j ∈ Icc 1 n, dseq j * g j) = 2 * (S * ∑ j ∈ Icc 1 n, dseq j * g j) := by ring
    have h3 : 2 * (S * ∑ j ∈ Icc 1 n, dseq j * g j) ≤ 2 * (M1 * L) := by linarith
    have h4 : (L * S) * L ≤ (2 * M1) * L := by
      have heq1 : (L * S) * L = S * L ^ 2 := by ring
      have heq2 : (2 * M1) * L = 2 * (M1 * L) := by ring
      linarith
    exact le_of_mul_le_mul_right h4 hL_pos
  -- Step 5: Lower bound L ≤ S * d via S ≥ N * L and d ≥ 1 / N
  have hS_ge_NL : N * L ≤ S := by
    have hpt : ∀ k ∈ Icc 1 n, N * dseq k ≤ w k := fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hd_le_inv : dseq k ≤ 1 / (k : ℝ) := by
        dsimp [dseq]
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
        have hsimp : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hNd : N * dseq k ≤ N / (k : ℝ) := by
        calc N * dseq k ≤ N * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hd_le_inv hN_pos.le
          _ = N / (k : ℝ) := by ring
      have hge1 : (1 : ℝ) ≤ N / (k : ℝ) := by
        rw [one_le_div hk_pos]
        dsimp [N]
        have : k ≤ n + 1 := by omega
        exact_mod_cast this
      have hw_ge : N / (k : ℝ) ≤ w k := by
        have hrew : w k = (N / (k : ℝ)) ^ (-x) := by
          dsimp only [w, c]
          rw [Real.div_rpow hN_pos.le hk_pos.le, Real.rpow_neg hk_pos.le, div_eq_mul_inv, inv_inv]
        rw [hrew]
        simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : (1 : ℝ) ≤ -x)
      exact hNd.trans hw_ge
    calc N * L = N * ∑ k ∈ Icc 1 n, dseq k := by rw [sum_log_gap n]
      _ = ∑ k ∈ Icc 1 n, N * dseq k := by rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Icc 1 n, w k := Finset.sum_le_sum hpt
  have hd_ge_inv : 1 / N ≤ d := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hN_pos)
    rw [Real.log_div hn_pos.ne' hN_pos.ne'] at hlog
    have hsimp : (n : ℝ) / N - 1 = -(1 / N) := by
      dsimp [N]; push_cast; field_simp; ring
    dsimp [d, g, L]
    linarith
  have hL_le_Sd : L ≤ S * d := by
    have h1 : (N * L) * (1 / N) ≤ S * d :=
      mul_le_mul hS_ge_NL hd_ge_inv (by positivity) hS_pos.le
    have h2 : (N * L) * (1 / N) = L := by field_simp [hN_pos.ne']
    linarith
  -- Step 6: Combine Bhatia-Davis, L * S ≤ 2 * M1, M1 ≤ L * S, and L ≤ S * d
  have hident : M1 ^ 2 * (2 * S + 1) - ((L + d) * M1 - L * d * S) * S * (S + 1) =
      S * M1 ^ 2 - (S + 1) * (L * S - M1) * (M1 - d * S) := by ring
  have hstep1 : (S + 1) * (L * S - M1) * (M1 - d * S) ≤ (S + 1) * M1 * (M1 - d * S) := by
    have h1 : L * S - M1 ≤ M1 := by linarith
    have h2 : 0 ≤ M1 - d * S := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hS1_pos.le) h2
  have hstep2 : (S + 1) * M1 * (M1 - d * S) ≤ S * M1 ^ 2 := by
    have hSdS : S * d * S ≤ (S + 1) * d * S := by
      have : 0 ≤ d * S := mul_nonneg hd_pos.le hS_pos.le
      linarith
    have h1 : M1 ≤ (S + 1) * d * S :=
      hM1_le.trans ((mul_le_mul_of_nonneg_right hL_le_Sd hS_pos.le).trans hSdS)
    have h2 : M1 * (M1 - (S + 1) * d * S) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hM1_nonneg (sub_nonpos.mpr h1)
    have h3 : (S + 1) * M1 * (M1 - d * S) - S * M1 ^ 2 = M1 * (M1 - (S + 1) * d * S) := by ring
    linarith
  have hdiff : 0 ≤ M1 ^ 2 * (2 * S + 1) - ((L + d) * M1 - L * d * S) * S * (S + 1) := by
    rw [hident]; linarith
  have hBD_mul : M2 * S * (S + 1) ≤ ((L + d) * M1 - L * d * S) * S * (S + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBD hS_pos.le) hS1_pos.le
  linarith
