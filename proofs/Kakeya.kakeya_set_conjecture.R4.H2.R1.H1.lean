import OMAReductions.R_Kakeya_kakeya_set_conjecture_R4_H2_R1

-- Step Kakeya.kakeya_set_conjecture.R4.H2.R1.H1: hypothesis H1 of reduction Kakeya.kakeya_set_conjecture.R4.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →     ∀ ω x : EuclideanSpace ℝ (Fin n), ‖ω‖ = 1 →       ENNReal.ofReal (c * δ ^ (n - 1)) ≤         volume (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)

open MeasureTheory Metric
open scoped ENNReal

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1.H1 := by
  intro n hn
  let E := EuclideanSpace ℝ (Fin n)
  let V : ℝ≥0∞ := volume (Metric.ball (0 : E) 1)
  have hVpos : 0 < V := Metric.measure_ball_pos volume (0 : E) zero_lt_one
  have hVtop : V ≠ ∞ := measure_ball_lt_top.ne
  have hVreal_pos : 0 < V.toReal := ENNReal.toReal_pos hVpos.ne' hVtop
  refine ⟨V.toReal / (2 : ℝ) ^ (n + 1), by positivity, ?_⟩
  intro δ hδ hδ1 ω x hω
  let m : ℕ := Nat.floor (1 / (2 * δ)) + 1
  let t : Fin m → ℝ := fun k => -(1 / 2 : ℝ) + (2 * (k.val : ℝ)) * δ
  let B : Fin m → Set E := fun k => Metric.ball (x + t k • ω) (δ / 2)
  have ht_mem : ∀ k : Fin m, t k ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro k
    have hk_le : (k.val : ℝ) ≤ (Nat.floor (1 / (2 * δ)) : ℝ) := by
      exact_mod_cast (show k.val ≤ Nat.floor (1 / (2 * δ)) by omega)
    have hfl : (Nat.floor (1 / (2 * δ)) : ℝ) ≤ 1 / (2 * δ) :=
      Nat.floor_le (by positivity)
    have hprod : 2 * (k.val : ℝ) * δ ≤ 1 := by
      have h1 : (k.val : ℝ) ≤ 1 / (2 * δ) := hk_le.trans hfl
      have h2 : (k.val : ℝ) * (2 * δ) ≤ 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp h1
      linarith
    constructor
    · dsimp only [t]
      have : (0 : ℝ) ≤ 2 * (k.val : ℝ) * δ := by positivity
      linarith
    · dsimp only [t]
      linarith
  have hsub : (⋃ k : Fin m, B k) ⊆
      (⋃ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + s • ω) δ) := by
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
    refine Set.mem_iUnion₂.mpr ⟨t k, ht_mem k, ?_⟩
    have hdist : dist y (x + t k • ω) < δ / 2 := Metric.mem_ball.mp hk
    exact Metric.mem_ball.mpr (by linarith)
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro y hyj hyk
    have hdj : dist y (x + t j • ω) < δ / 2 := Metric.mem_ball.mp hyj
    have hdk : dist y (x + t k • ω) < δ / 2 := Metric.mem_ball.mp hyk
    have htri : dist (x + t j • ω) (x + t k • ω) < δ := by
      have := dist_triangle_left (x + t j • ω) (x + t k • ω) y
      linarith
    have hnorm : dist (x + t j • ω) (x + t k • ω) = |t j - t k| := by
      rw [dist_eq_norm, show (x + t j • ω) - (x + t k • ω) = (t j - t k) • ω by
        rw [sub_smul]; abel]
      rw [norm_smul, Real.norm_eq_abs, hω, mul_one]
    have hdiff : t j - t k = 2 * ((j.val : ℝ) - (k.val : ℝ)) * δ := by
      dsimp only [t]
      ring
    have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    have habs_ge : (1 : ℝ) ≤ |(j.val : ℝ) - (k.val : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    have hdist_ge : 2 * δ ≤ dist (x + t j • ω) (x + t k • ω) := by
      rw [hnorm, hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hδ]
      nlinarith
    linarith
  have hmeas : ∀ k : Fin m, MeasurableSet (B k) := fun k => Metric.isOpen_ball.measurableSet
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hvol_ball : ∀ k : Fin m, volume (B k) = ENNReal.ofReal ((δ / 2) ^ n) * V := by
    intro k
    dsimp only [B, V]
    rw [Measure.addHaar_ball volume (x + t k • ω) (by positivity : (0 : ℝ) ≤ δ / 2)]
    rw [finrank_euclideanSpace_fin]
  have hvol_union : volume (⋃ k : Fin m, B k) =
      (m : ℝ≥0∞) * (ENNReal.ofReal ((δ / 2) ^ n) * V) := by
    rw [measure_iUnion hdisj hmeas]
    simp only [tsum_fintype, hvol_ball, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hm_ge : 1 / (2 * δ) ≤ (m : ℝ) := by
    have hlt : 1 / (2 * δ) < (Nat.floor (1 / (2 * δ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcast : ((m : ℕ) : ℝ) = (Nat.floor (1 / (2 * δ)) : ℝ) + 1 := by
      dsimp only [m]
      push_cast
      rfl
    linarith
  have hreal_le : V.toReal / (2 : ℝ) ^ (n + 1) * δ ^ (n - 1) ≤
      (m : ℝ) * (δ / 2) ^ n * V.toReal := by
    have hpow : δ ^ n = δ * δ ^ (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ']
    have h1 : (1 / (2 * δ)) * (δ / 2) ^ n = δ ^ (n - 1) / (2 : ℝ) ^ (n + 1) := by
      rw [div_pow, hpow, pow_succ']
      field_simp [hδ.ne']
    have h2 : (1 / (2 * δ)) * (δ / 2) ^ n * V.toReal ≤ (m : ℝ) * (δ / 2) ^ n * V.toReal := by
      have hfac : (0 : ℝ) ≤ (δ / 2) ^ n * V.toReal := by positivity
      nlinarith
    linarith [show (1 / (2 * δ)) * (δ / 2) ^ n * V.toReal =
      V.toReal / (2 : ℝ) ^ (n + 1) * δ ^ (n - 1) by rw [h1]; ring]
  calc
    ENNReal.ofReal (V.toReal / (2 : ℝ) ^ (n + 1) * δ ^ (n - 1))
        ≤ ENNReal.ofReal ((m : ℝ) * (δ / 2) ^ n * V.toReal) :=
      ENNReal.ofReal_le_ofReal hreal_le
    _ = ENNReal.ofReal (m : ℝ) * ENNReal.ofReal ((δ / 2) ^ n) * ENNReal.ofReal V.toReal := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ = (m : ℝ≥0∞) * (ENNReal.ofReal ((δ / 2) ^ n) * V) := by
      rw [ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hVtop, mul_assoc]
    _ = volume (⋃ k : Fin m, B k) := hvol_union.symm
    _ ≤ volume (⋃ s ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Metric.ball (x + s • ω) δ) :=
      measure_mono hsub
