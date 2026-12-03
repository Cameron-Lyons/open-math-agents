import OMAStatements.S_mo_414387

/-!
# A counterexample with positive heights

Source: https://mathoverflow.net/questions/414387 (Farzad Aryan). Credit: @Cameron-Lyons.

Use the nontrivial pairs of (2k+1)st roots of unity at a common small positive
height. Add k pairs at angle π with distinct large heights. These pairs barely
affect the weighted moments but contribute −2k to the first cosine moment.
-/


open OMA.S_mo_414387 Real Finset

private lemma kernelSum (k : ℕ) (x : ℝ) :
    (1 + 2 * ∑ j ∈ range k, cos ((2 * (j : ℝ) + 2) * x)) * sin x =
    sin ((2 * (k : ℝ) + 1) * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hp := sin_add ((2 * (k : ℝ) + 2) * x) x
    have hm := sin_sub ((2 * (k : ℝ) + 2) * x) x
    rw [show (2 * (k : ℝ) + 2) * x - x = (2 * k + 1) * x by ring] at hm
    rw [show (2 * ((k : ℝ) + 1) + 1) * x = (2 * k + 2) * x + x by ring]
    linarith only [ih, hp, hm]

private noncomputable def angle (k j : ℕ) : ℝ := (2 * (j : ℝ) + 2) * π / (2 * k + 1)

private lemma cancel (k m : ℕ) (hm : 0 < m) (hk : m ≤ k) :
    2 * ∑ i : Fin k, cos (angle k i * m) = -1 := by
  let x := π * m / (2 * k + 1)
  have hD : 0 < 2 * (k : ℝ) + 1 := by positivity
  have x0 : 0 < x := by dsimp [x]; positivity
  have xpi : x < π := by
    apply (div_lt_iff₀ hD).2
    have : (m : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [pi_pos, mul_le_mul_of_nonneg_left this pi_pos.le, mul_nonneg pi_pos.le (Nat.cast_nonneg k)]
  have h := kernelSum k x
  rw [show (2 * (k : ℝ) + 1) * x = m * π by dsimp [x]; field_simp, sin_nat_mul_pi] at h
  have hc := (mul_eq_zero.mp h).resolve_right (sin_pos_of_pos_of_lt_pi x0 xpi).ne'
  rw [Fin.sum_univ_eq_sum_range (fun i => cos (angle k i * m)) k]
  have hi (j : ℕ) : angle k j * m = (2 * (j : ℝ) + 2) * x := by dsimp [angle, x]; ring
  simp_rw [hi]
  linarith only [hc]

private noncomputable def height (k : ℕ) : Fin k ⊕ Fin k → ℝ :=
  Sum.elim (fun _ => exp (-(k : ℝ)) / (k + 1)) (fun i => 2 * (k : ℝ) + 1 + i.val)

private noncomputable def phase (k : ℕ) : Fin k ⊕ Fin k → ℝ :=
  Sum.elim (fun i => angle k i) (fun _ => π)

private lemma angle_lt (k : ℕ) (i : Fin k) : angle k i < π := by
  apply (div_lt_iff₀ (show (0 : ℝ) < 2 * k + 1 by positivity)).2
  have h : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  nlinarith [mul_le_mul_of_nonneg_right h pi_pos.le, pi_pos]

private lemma distinctPts (k : ℕ) :
    Function.Injective (fun i => (height k i, phase k i)) := by
  intro i j hij
  have h₁ := congrArg Prod.fst hij
  have h₂ := congrArg Prod.snd hij
  obtain i | i := i <;> obtain j | j := j <;> simp [height, phase] at h₁ h₂ ⊢
  · apply Fin.ext
    unfold angle at h₂
    have h := (div_left_inj' (show (2 * (k : ℝ) + 1) ≠ 0 by positivity)).mp h₂
    have h' := mul_right_cancel₀ pi_ne_zero h
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
  · exact (angle_lt k i).ne h₂
  · exact (angle_lt k j).ne h₂.symm
  · exact Fin.ext (by exact_mod_cast h₁)

private lemma positivePts (k : ℕ) (i : Fin k ⊕ Fin k) : 0 < height k i ∧ 0 < phase k i := by
  cases i <;> constructor <;> dsimp [height, phase, angle] <;> positivity

private lemma pureMoment (k : ℕ) (hk : 0 < k) :
    moment (fun _ => 0) (phase k) 1 = -2 * k := by
  have hc := cancel k 1 (by decide) hk
  simp [moment, phase, Fintype.sum_sum_type] at hc ⊢
  linarith



private lemma smallRateEstimate {k m : ℕ} (hmk : m ≤ k) :
    |1 - exp (-(exp (-(k : ℝ)) / (k + 1)) * m)| ≤ exp (-(m : ℝ)) := by
  let d := exp (-(k : ℝ)) / (k + 1)
  change |1 - exp (-d * m)| ≤ _
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hm : (m : ℝ) ≤ k := by exact_mod_cast hmk
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (Nat.cast_nonneg _))))]
  calc
    1 - exp (-d * m) ≤ d * m := by linarith [add_one_le_exp (-d * m)]
    _ ≤ d * (k + 1) := by gcongr; linarith
    _ = exp (-(k : ℝ)) := div_mul_cancel₀ _ (by positivity)
    _ ≤ exp (-(m : ℝ)) := by gcongr

private lemma largeRateEstimate (k m : ℕ) (hm : 1 ≤ m) :
    |2 * ∑ i : Fin k, exp (-(2 * (k : ℝ) + 1 + i.val) * m) * cos (π * m)| ≤
      exp (-(m : ℝ)) := by
  let b := exp (-(2 * (k : ℝ) + 1) * m)
  have bound (i : Fin k) : |exp (-(2 * (k : ℝ) + 1 + i.val) * m) * cos (π * m)| ≤ b := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_right (exp_nonneg _) (abs_cos_le_one _)).trans ?_
    dsimp [b]
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_add_of_nonneg_right (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * ∑ i : Fin k, b := by
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ bound i)
    _ = (2 * k) * b := by simp; ring
    _ ≤ exp (2 * (k : ℝ) * m) * b := by
      have hmm : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have := add_one_le_exp (2 * (k : ℝ) * m)
      gcongr; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hmm)]
    _ = exp (-(m : ℝ)) := by dsimp [b]; rw [← exp_add]; congr 1; ring

private lemma damped (k m : ℕ) (hm : 1 ≤ m) (hk : m ≤ k) :
    |moment (height k) (phase k) m| ≤ 2 * exp (-(m : ℝ)) := by
  let d := exp (-(k : ℝ)) / (k + 1)
  let tail := ∑ i : Fin k, exp (-(2 * (k : ℝ) + 1 + i.val) * m) * cos (π * m)
  have h := cancel k m hm hk
  have ht : |2 * tail| ≤ exp (-(m : ℝ)) := largeRateEstimate k m hm
  have hd : |1 - exp (-d * m)| ≤ exp (-(m : ℝ)) := smallRateEstimate hk
  have he : moment (height k) (phase k) m = (1 - exp (-d * m)) + 2 * tail := by
    simp only [moment, height, phase, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    dsimp only [tail, d]
    linear_combination exp (-(exp (-(k : ℝ)) / (k + 1)) * m) * h
  rw [he]
  linarith only [abs_add_le (1 - exp (-d * m)) (2 * tail), hd, ht]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414387.main) := by
  intro h
  obtain ⟨L, hL⟩ := h 2 2 (1/4) (by norm_num) (by norm_num) (by norm_num) 1 (by decide)
  let k := L + 1
  have hk : 0 < k := by omega
  have hcard : Fintype.card (Fin k ⊕ Fin k) = k + k := by simp
  have H := hL (Fin k ⊕ Fin k) (k+1) (by rw [hcard]; omega)
    (by rw [hcard]; push_cast; linarith)
    (by rw [hcard]; push_cast; have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith)
    (height k) (phase k) (positivePts k) (distinctPts k) (fun m hm hm' => damped k m hm (by omega))
  rw [pureMoment k hk, hcard] at H
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [abs_of_nonpos (by linarith : -2 * (k : ℝ) ≤ 0)] at H
  push_cast at H
  linarith
