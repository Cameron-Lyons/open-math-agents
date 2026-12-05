import OMAReductions.R_mo_324112_R1

/-!
# Attainment of the dual maximizer for Laguerre diagrams (`mo-324112.R1.H1`)

For an instance `P` with `0 < d`, `1 < n`, probability measure `P.μ`, and positive target weights
`P.α` summing to `1`, we prove that `dual P : W n → ℝ` attains its global maximum.

The proof has four short steps, requiring no moment assumption on `P.μ`:
1. **Uniform Lipschitz bound on the envelope**: For all `w₁, w₂ : W n` and `x : E d`,
   `|lowerEnvelope P w₁ x - lowerEnvelope P w₂ x| ≤ ‖w₁ - w₂‖`. Because `lowerEnvelope P w` is
   continuous in `x`, `lowerEnvelope P w - lowerEnvelope P 0` is bounded and `P.μ`-integrable, and
   `dual P` is `2`-Lipschitz (hence continuous).
2. **Shift invariance**: Subtracting a constant `c` from all coordinates of `w` increases
   `lowerEnvelope P w` by `c` and decreases `∑ i, P.α i * w i` by `c` (since `∑ i, P.α i = 1`),
   leaving `dual P` unchanged.
3. **Coercivity without moments**: Let `α_min = min_i P.α i > 0`. Choose a ball `B = ball 0 R`
   with `P.μ.real B ≥ 1 - α_min / 2`, and let `C_R = ∑ j, (R + ‖P.site j‖)^2`. For any `w` with
   `min_i w i = 0` and `max_i w i = M > C_R`, we have `lowerEnvelope P w - lowerEnvelope P 0 ≤ 0`
   everywhere and `≤ C_R - M` on `B`, yielding
   `dual P w ≤ (1 - α_min) * M + (C_R - M) * (1 - α_min / 2) ≤ C_R - (α_min / 2) * M < 0 = dual P 0`
   for `M > M₀`.
4. **Compact maximization**: Maximizing the continuous function `dual P` on the compact box
   `[0, M₀]^n` yields a global maximizer `w₀` of `dual P`.
-/

namespace OMA_mo_324112_R1_H1

open OMA.S_mo_324112 MeasureTheory Filter Set
open scoped Topology

noncomputable section

private lemma lowerEnvelope_eq_finset_inf' {d n : ℕ} (hn : 0 < n) (P : Instance d n) (w : W n)
    (x : E d) :
    lowerEnvelope P w x =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun i : Fin n => dist x (P.site i) ^ 2 - w i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold lowerEnvelope
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun i _ => ciInf_le (Set.finite_range _).bddBelow i
  · exact le_ciInf fun i => Finset.inf'_le _ (Finset.mem_univ i)

private lemma continuous_lowerEnvelope {d n : ℕ} (hn : 0 < n) (P : Instance d n) (w : W n) :
    Continuous (lowerEnvelope P w) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfn : lowerEnvelope P w =
      fun x => Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun i : Fin n => dist x (P.site i) ^ 2 - w i) :=
    funext fun x => lowerEnvelope_eq_finset_inf' hn P w x
  rw [hfn]
  have hgen : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Continuous (fun x : E d => s.inf' hs (fun i => dist x (P.site i) ^ 2 - w i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert a s ha ih =>
      intro hs
      by_cases hse : s.Nonempty
      · have heq : (fun x : E d => (insert a s).inf' hs (fun i => dist x (P.site i) ^ 2 - w i)) =
            fun x => min (dist x (P.site a) ^ 2 - w a)
              (s.inf' hse (fun i => dist x (P.site i) ^ 2 - w i)) := by
          funext x
          exact Finset.inf'_insert hse (f := fun i => dist x (P.site i) ^ 2 - w i) (b := a)
        rw [heq]
        exact (((continuous_id.dist continuous_const).pow 2).sub continuous_const).min (ih hse)
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        have heq : (fun x : E d => (insert a (∅ : Finset (Fin n))).inf' hs
              (fun i => dist x (P.site i) ^ 2 - w i)) =
            fun x => dist x (P.site a) ^ 2 - w a := by
          funext x
          exact Finset.inf'_singleton (f := fun i => dist x (P.site i) ^ 2 - w i)
        rw [heq]
        exact ((continuous_id.dist continuous_const).pow 2).sub continuous_const
  exact hgen Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)

private lemma lowerEnvelope_le {d n : ℕ} (P : Instance d n) (w : W n) (x : E d) (i : Fin n) :
    lowerEnvelope P w x ≤ dist x (P.site i) ^ 2 - w i :=
  ciInf_le (Set.finite_range _).bddBelow i

private lemma abs_lowerEnvelope_sub_le {d n : ℕ} (hn : 0 < n) (P : Instance d n)
    (w₁ w₂ : W n) (x : E d) :
    |lowerEnvelope P w₁ x - lowerEnvelope P w₂ x| ≤ ‖w₁ - w₂‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h12 : ∀ u v : W n, lowerEnvelope P u x - lowerEnvelope P v x ≤ ‖u - v‖ := by
    intro u v
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin n => dist x (P.site j) ^ 2 - v j)
    have hle : lowerEnvelope P u x ≤ dist x (P.site i) ^ 2 - u i := lowerEnvelope_le P u x i
    have hnorm : v i - u i ≤ ‖u - v‖ := by
      calc
        v i - u i ≤ |u i - v i| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        _ = ‖(u - v) i‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
    change lowerEnvelope P u x - (⨅ j : Fin n, dist x (P.site j) ^ 2 - v j) ≤ ‖u - v‖
    rw [← hi]
    linarith
  rw [abs_le]
  refine ⟨?_, h12 w₁ w₂⟩
  have h21 := h12 w₂ w₁
  rw [norm_sub_rev] at h21
  linarith

private lemma integrable_envelope_sub {d n : ℕ} (hn : 0 < n) (P : Instance d n) (w : W n) :
    Integrable (fun x => lowerEnvelope P w x - lowerEnvelope P 0 x) P.μ := by
  let _ := P.prob
  refine Integrable.of_bound
    ((continuous_lowerEnvelope hn P w).sub (continuous_lowerEnvelope hn P 0)).aestronglyMeasurable
    ‖w‖ (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  simpa using abs_lowerEnvelope_sub_le hn P w 0 x

private lemma continuous_dual {d n : ℕ} (hn : 0 < n) (P : Instance d n) :
    Continuous (dual P) := by
  let _ := P.prob
  have hlip : ∀ w₁ w₂ : W n, dist (dual P w₁) (dual P w₂) ≤ ((2 : NNReal) : ℝ) * dist w₁ w₂ := by
    intro w₁ w₂
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : |(∑ i, P.α i * w₁ i) - (∑ i, P.α i * w₂ i)| ≤ ‖w₁ - w₂‖ := by
      have hsub : (∑ i, P.α i * w₁ i) - (∑ i, P.α i * w₂ i) =
          ∑ i, P.α i * (w₁ i - w₂ i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsub]
      calc
        |∑ i, P.α i * (w₁ i - w₂ i)| ≤ ∑ i, |P.α i * (w₁ i - w₂ i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, P.α i * |w₁ i - w₂ i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_pos (P.positive i)]
        _ ≤ ∑ i, P.α i * ‖w₁ - w₂‖ := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.positive i).le
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (w₁ - w₂) i
        _ = (∑ i, P.α i) * ‖w₁ - w₂‖ := by rw [Finset.sum_mul]
        _ = ‖w₁ - w₂‖ := by rw [P.total, one_mul]
    have h2 : |(∫ x, lowerEnvelope P w₁ x - lowerEnvelope P 0 x ∂P.μ) -
        (∫ x, lowerEnvelope P w₂ x - lowerEnvelope P 0 x ∂P.μ)| ≤ ‖w₁ - w₂‖ := by
      rw [← integral_sub (integrable_envelope_sub hn P w₁) (integrable_envelope_sub hn P w₂)]
      have hsimp : (fun x => (lowerEnvelope P w₁ x - lowerEnvelope P 0 x) -
          (lowerEnvelope P w₂ x - lowerEnvelope P 0 x)) =
          fun x => lowerEnvelope P w₁ x - lowerEnvelope P w₂ x := by
        funext x; ring
      rw [hsimp]
      calc
        |∫ x, lowerEnvelope P w₁ x - lowerEnvelope P w₂ x ∂P.μ|
            ≤ ∫ x, |lowerEnvelope P w₁ x - lowerEnvelope P w₂ x| ∂P.μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : E d, ‖w₁ - w₂‖ ∂P.μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun x => abs_lowerEnvelope_sub_le hn P w₁ w₂ x)
        _ = ‖w₁ - w₂‖ := by simp
    unfold dual
    have hsplit : ((∑ i, P.α i * w₁ i) + ∫ x, lowerEnvelope P w₁ x - lowerEnvelope P 0 x ∂P.μ) -
        ((∑ i, P.α i * w₂ i) + ∫ x, lowerEnvelope P w₂ x - lowerEnvelope P 0 x ∂P.μ) =
        ((∑ i, P.α i * w₁ i) - (∑ i, P.α i * w₂ i)) +
        ((∫ x, lowerEnvelope P w₁ x - lowerEnvelope P 0 x ∂P.μ) -
          (∫ x, lowerEnvelope P w₂ x - lowerEnvelope P 0 x ∂P.μ)) := by ring
    rw [hsplit]
    calc
      |_ + _| ≤ |(∑ i, P.α i * w₁ i) - (∑ i, P.α i * w₂ i)| +
          |(∫ x, lowerEnvelope P w₁ x - lowerEnvelope P 0 x ∂P.μ) -
            (∫ x, lowerEnvelope P w₂ x - lowerEnvelope P 0 x ∂P.μ)| := abs_add_le _ _
      _ ≤ ‖w₁ - w₂‖ + ‖w₁ - w₂‖ := add_le_add h1 h2
      _ = ((2 : NNReal) : ℝ) * ‖w₁ - w₂‖ := by norm_num; ring
  exact (LipschitzWith.of_dist_le_mul hlip).continuous

private lemma lowerEnvelope_sub_const {d n : ℕ} (hn : 0 < n) (P : Instance d n) (w : W n)
    (c : ℝ) (x : E d) :
    lowerEnvelope P (fun i => w i - c) x = lowerEnvelope P w x + c := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold lowerEnvelope
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin n => dist x (P.site j) ^ 2 - w j)
    rw [← hi]
    calc
      (⨅ j : Fin n, dist x (P.site j) ^ 2 - (w j - c))
          ≤ dist x (P.site i) ^ 2 - (w i - c) := ciInf_le (Set.finite_range _).bddBelow i
      _ = dist x (P.site i) ^ 2 - w i + c := by ring
  · refine le_ciInf fun j => ?_
    have hj : (⨅ i : Fin n, dist x (P.site i) ^ 2 - w i) ≤ dist x (P.site j) ^ 2 - w j :=
      ciInf_le (Set.finite_range _).bddBelow j
    linarith

private lemma dual_sub_const {d n : ℕ} (hn : 0 < n) (P : Instance d n) (w : W n) (c : ℝ) :
    dual P (fun i => w i - c) = dual P w := by
  let _ := P.prob
  unfold dual
  have hsum : (∑ i, P.α i * (w i - c)) = (∑ i, P.α i * w i) - c := by
    calc
      ∑ i, P.α i * (w i - c) = ∑ i, (P.α i * w i - P.α i * c) := by
        refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i, P.α i * w i) - (∑ i, P.α i) * c := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (∑ i, P.α i * w i) - c := by rw [P.total, one_mul]
  have hint : (∫ x, lowerEnvelope P (fun i => w i - c) x - lowerEnvelope P 0 x ∂P.μ) =
      (∫ x, lowerEnvelope P w x - lowerEnvelope P 0 x ∂P.μ) + c := by
    have hfun : (fun x => lowerEnvelope P (fun i => w i - c) x - lowerEnvelope P 0 x) =
        fun x => (lowerEnvelope P w x - lowerEnvelope P 0 x) + c := by
      funext x
      rw [lowerEnvelope_sub_const hn P w c x]
      ring
    rw [hfun, integral_add (integrable_envelope_sub hn P w) (integrable_const c)]
    simp
  rw [hsum, hint]
  ring

private lemma dual_zero {d n : ℕ} (P : Instance d n) : dual P 0 = 0 := by
  simp [dual]

private lemma exists_ball_large_measure {d n : ℕ} (P : Instance d n) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ 1 - ε ≤ P.μ.real (Metric.ball (0 : E d) R) := by
  let _ := P.prob
  have hunion : (⋃ k : ℕ, Metric.ball (0 : E d) (k : ℝ)) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_ball, dist_zero_right, mem_univ, iff_true]
    exact exists_nat_gt ‖x‖
  have hmono : Monotone (fun k : ℕ => Metric.ball (0 : E d) (k : ℝ)) := by
    intro a b hab
    exact Metric.ball_subset_ball (Nat.cast_le.mpr hab)
  have htend : Tendsto (fun k : ℕ => P.μ (Metric.ball (0 : E d) (k : ℝ))) atTop (𝓝 (P.μ Set.univ)) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have htend_real : Tendsto (fun k : ℕ => P.μ.real (Metric.ball (0 : E d) (k : ℝ))) atTop (𝓝 1) := by
    have hcont : ContinuousAt ENNReal.toReal (P.μ Set.univ) :=
      ENNReal.continuousAt_toReal (by simp)
    have h := hcont.tendsto.comp htend
    simpa [Function.comp_def, Measure.real] using h
  have hev : ∀ᶠ k : ℕ in atTop, 1 - ε < P.μ.real (Metric.ball (0 : E d) (k : ℝ)) :=
    htend_real.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨k, hk⟩ := hev.exists
  exact ⟨(k : ℝ), Nat.cast_nonneg k, hk.le⟩

end

end OMA_mo_324112_R1_H1

theorem OMA.solution : OMA.R_mo_324112_R1.H1 := by
  intro d n _ hn P
  open OMA.S_mo_324112 OMA_mo_324112_R1_H1 MeasureTheory Set in
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let _ := P.prob
  let α_min : ℝ := ⨅ i : Fin n, P.α i
  obtain ⟨i_α, hi_α⟩ := exists_eq_ciInf_of_finite (f := P.α)
  have hα_pos : 0 < α_min := by
    change 0 < ⨅ i : Fin n, P.α i
    rw [← hi_α]
    exact P.positive i_α
  have hα_le : ∀ i : Fin n, α_min ≤ P.α i := fun i =>
    ciInf_le (Set.finite_range _).bddBelow i
  obtain ⟨R, hR0, hBR⟩ := exists_ball_large_measure P (ε := α_min / 2) (by linarith)
  let B : Set (E d) := Metric.ball (0 : E d) R
  let C_R : ℝ := ∑ j : Fin n, (R + ‖P.site j‖) ^ 2
  have hCR0 : 0 ≤ C_R := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hdist_le : ∀ x ∈ B, ∀ j : Fin n, dist x (P.site j) ^ 2 ≤ C_R := by
    intro x hx j
    have hxR : ‖x‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
    have hd : dist x (P.site j) ≤ R + ‖P.site j‖ := by
      calc
        dist x (P.site j) ≤ dist x 0 + dist 0 (P.site j) := dist_triangle x 0 (P.site j)
        _ = ‖x‖ + ‖P.site j‖ := by simp [dist_zero_right, dist_zero_left]
        _ ≤ R + ‖P.site j‖ := by linarith
    have hsq : dist x (P.site j) ^ 2 ≤ (R + ‖P.site j‖) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hd 2
    have hmem : (R + ‖P.site j‖) ^ 2 ≤ ∑ k : Fin n, (R + ‖P.site k‖) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin n => (R + ‖P.site k‖) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    exact hsq.trans hmem
  let M₀ : ℝ := max C_R (2 * C_R / α_min + 1)
  have hM₀_ge_CR : C_R ≤ M₀ := le_max_left _ _
  have hM₀_ge_bd : 2 * C_R / α_min + 1 ≤ M₀ := le_max_right _ _
  have hM₀_nonneg : 0 ≤ M₀ := hCR0.trans hM₀_ge_CR
  have hcoercive : ∀ w : W n, (∀ i, 0 ≤ w i) → (∃ i₀, w i₀ = 0) → (∃ i₁, M₀ < w i₁) →
      dual P w < 0 := by
    intro w hw0 ⟨i₀, hi₀⟩ ⟨i₁, hi₁⟩
    obtain ⟨i_max, hi_max⟩ := exists_eq_ciSup_of_finite (f := w)
    let M : ℝ := w i_max
    have hw_le_M : ∀ i : Fin n, w i ≤ M := by
      intro i
      change w i ≤ w i_max
      rw [hi_max]
      exact le_ciSup (Set.finite_range _).bddAbove i
    have hM_gt : M₀ < M := lt_of_lt_of_le hi₁ (hw_le_M i₁)
    have hM_gt_CR : C_R < M := lt_of_le_of_lt hM₀_ge_CR hM_gt
    have hM_pos : 0 < M := lt_of_le_of_lt hCR0 hM_gt_CR
    have hlin : ∑ i : Fin n, P.α i * w i ≤ (1 - α_min) * M := by
      have herase : ∑ i : Fin n, P.α i * w i =
          ∑ i ∈ Finset.univ.erase i₀, P.α i * w i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, mul_zero, zero_add]
      rw [herase]
      calc
        ∑ i ∈ Finset.univ.erase i₀, P.α i * w i
            ≤ ∑ i ∈ Finset.univ.erase i₀, P.α i * M := by
              refine Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hw_le_M i) (P.positive i).le
        _ = (∑ i ∈ Finset.univ.erase i₀, P.α i) * M := by rw [Finset.sum_mul]
        _ = (1 - P.α i₀) * M := by
              have h1 := Finset.add_sum_erase Finset.univ P.α (Finset.mem_univ i₀)
              rw [P.total] at h1
              have h2 : ∑ i ∈ Finset.univ.erase i₀, P.α i = 1 - P.α i₀ := by linarith
              rw [h2]
        _ ≤ (1 - α_min) * M := by
              have hle := hα_le i₀
              nlinarith
    have hint : ∫ x, lowerEnvelope P w x - lowerEnvelope P 0 x ∂P.μ ≤
        (C_R - M) * (1 - α_min / 2) := by
      let g : E d → ℝ := B.indicator (fun _ => C_R - M)
      have hg_int : Integrable g P.μ :=
        (integrable_const (C_R - M)).indicator Metric.isOpen_ball.measurableSet
      have hfg : ∀ x : E d, lowerEnvelope P w x - lowerEnvelope P 0 x ≤ g x := by
        intro x
        by_cases hx : x ∈ B
        · simp only [g, indicator_of_mem hx]
          have h0 : 0 ≤ lowerEnvelope P 0 x := by
            unfold lowerEnvelope
            refine le_ciInf fun j => ?_
            simp
          have hw_le : lowerEnvelope P w x ≤ C_R - M := by
            calc
              lowerEnvelope P w x ≤ dist x (P.site i_max) ^ 2 - w i_max :=
                lowerEnvelope_le P w x i_max
              _ ≤ C_R - M := by linarith [hdist_le x hx i_max]
          linarith
        · simp only [g, indicator_of_notMem hx]
          have hle0 : lowerEnvelope P w x ≤ lowerEnvelope P 0 x := by
            unfold lowerEnvelope
            refine le_ciInf fun j => ?_
            have h1 : (⨅ i : Fin n, dist x (P.site i) ^ 2 - w i) ≤ dist x (P.site j) ^ 2 - w j :=
              ciInf_le (Set.finite_range _).bddBelow j
            have h2 := hw0 j
            simp only [Pi.zero_apply, sub_zero]
            linarith
          linarith
      calc
        ∫ x, lowerEnvelope P w x - lowerEnvelope P 0 x ∂P.μ
            ≤ ∫ x, g x ∂P.μ :=
              integral_mono (integrable_envelope_sub hn0 P w) hg_int hfg
        _ = (C_R - M) * P.μ.real B := by
              rw [show g = B.indicator (fun _ => C_R - M) from rfl,
                integral_indicator Metric.isOpen_ball.measurableSet,
                setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ (C_R - M) * (1 - α_min / 2) := by
              nlinarith
    have hαM : C_R < (α_min / 2) * M := by
      have h1 : 2 * C_R / α_min < M := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (show 0 < α_min / 2 by linarith)
      have h3 : α_min / 2 * (2 * C_R / α_min) = C_R := by
        field_simp [hα_pos.ne']
      linarith
    have hCR_le : C_R * (1 - α_min / 2) ≤ C_R := by nlinarith
    unfold dual
    linarith
  let K : Set (W n) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) M₀)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have h0_mem : (0 : W n) ∈ K := fun _ _ => ⟨le_rfl, hM₀_nonneg⟩
  obtain ⟨w₀, _, hw₀_max⟩ :=
    hK_compact.exists_isMaxOn ⟨0, h0_mem⟩ (continuous_dual hn0 P).continuousOn
  have hw₀_nonneg : 0 ≤ dual P w₀ := by
    rw [← dual_zero P]
    exact hw₀_max h0_mem
  refine ⟨w₀, fun v => ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := v)
  let m : ℝ := v i₀
  let v' : W n := fun i => v i - m
  have hv'_dual : dual P v' = dual P v := dual_sub_const hn0 P v m
  have hv'_nonneg : ∀ i, 0 ≤ v' i := by
    intro i
    change 0 ≤ v i - v i₀
    have hle : v i₀ ≤ v i := by
      rw [hi₀]
      exact ciInf_le (Set.finite_range _).bddBelow i
    linarith
  have hv'_zero : v' i₀ = 0 := sub_self (v i₀)
  rw [← hv'_dual]
  by_cases hbound : ∀ i : Fin n, v' i ≤ M₀
  · exact hw₀_max (fun i _ => ⟨hv'_nonneg i, hbound i⟩)
  · push Not at hbound
    exact (hcoercive v' hv'_nonneg ⟨i₀, hv'_zero⟩ hbound).le.trans hw₀_nonneg
