import OMAReductions.R_mo_324112_R1

/-!
# Continuity of Laguerre cell mass profiles and differentiability of the dual (`mo-324112.R1.H2`)

For a Laguerre diagram instance `P` (`0 < d`, `1 < n`, `P.μ ≪ volume`, `IsProbabilityMeasure P.μ`,
injective sites `P.site`), any weight vector `w : W n`, and any site `i : Fin n`, we prove:
1. `Continuous (profile P w i)`: Each pairwise bisector `{x | dist x (site i)^2 - dist x (site j)^2 = c}`
   (`j ≠ i`) is a translate of the kernel of the nonzero linear functional `x ↦ ⟪x, site j - site i⟫`,
   hence has zero Lebesgue measure (`Measure.addHaar_submodule`) and therefore zero `P.μ`-measure.
   Monotone continuity from above (`tendsto_measure_iInter_atTop`) and from below
   (`tendsto_measure_iUnion_atTop`) then gives left and right continuity of `profile P w i`.
2. `HasDerivAt (fun s => dual P (Function.update w i s)) (P.α i - mass P w i) (w i)`:
   For any `s₁ ≤ s₂` with `h = s₂ - s₁`, pointwise comparison on `cell P (update w i s₁) i` and
   `cell P (update w i s₂) i` yields
   `-h * profile P w i s₂ ≤ G s₂ - G s₁ ≤ -h * profile P w i s₁` for the envelope integral `G`.
   Dividing by `s - w i` for `s ≠ w i` traps the difference quotient between `-profile P w i s`
   and `-profile P w i (w i)`; squeezing by continuity of `profile P w i` gives
   `HasDerivAt G (-mass P w i) (w i)`. Adding the linear term `P.α i * s` finishes the proof.
-/

namespace OMA_mo_324112_R1_H2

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

private lemma abs_lowerEnvelope_sub_le {d n : ℕ} (hn : 0 < n) (P : Instance d n)
    (w₁ w₂ : W n) (x : E d) :
    |lowerEnvelope P w₁ x - lowerEnvelope P w₂ x| ≤ ‖w₁ - w₂‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h12 : ∀ u v : W n, lowerEnvelope P u x - lowerEnvelope P v x ≤ ‖u - v‖ := by
    intro u v
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun j : Fin n => dist x (P.site j) ^ 2 - v j)
    have hle : lowerEnvelope P u x ≤ dist x (P.site i) ^ 2 - u i :=
      ciInf_le (Set.finite_range _).bddBelow i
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

private lemma isClosed_cell {d n : ℕ} (P : Instance d n) (w : W n) (i : Fin n) :
    IsClosed (cell P w i) := by
  have hcell : cell P w i = ⋂ j : Fin n, {x : E d | dist x (P.site i) ^ 2 - w i ≤ dist x (P.site j) ^ 2 - w j} := by
    ext x
    simp [cell]
  rw [hcell]
  refine isClosed_iInter fun j => isClosed_le ?_ ?_
  · exact ((continuous_id.dist continuous_const).pow 2).sub continuous_const
  · exact ((continuous_id.dist continuous_const).pow 2).sub continuous_const

private lemma bisector_measure_zero {d n : ℕ} (P : Instance d n) {i j : Fin n} (hij : j ≠ i)
    (c : ℝ) :
    P.μ {x : E d | dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 = c} = 0 := by
  apply P.ac
  let v : E d := P.site j - P.site i
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr fun h => hij (P.distinct h)
  have hvn_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let r : ℝ := (c - (‖P.site i‖ ^ 2 - ‖P.site j‖ ^ 2)) / 2
  let x₀ : E d := (r / ‖v‖ ^ 2) • v
  let φ : E d →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  have hker_ne : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hv_mem : v ∈ LinearMap.ker φ := by rw [htop]; trivial
    have h0 : inner ℝ v v = 0 := by simpa [φ] using hv_mem
    have hsq : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact h0
    linarith
  have hker_vol : volume (LinearMap.ker φ : Set (E d)) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker φ) hker_ne
  have hx0_inner : inner ℝ x₀ v = r := by
    simp only [x₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hvn_pos.ne']
  have hset : {x : E d | dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 = c} =
      (fun x : E d => x + (-x₀)) ⁻¹' (LinearMap.ker φ : Set (E d)) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, φ,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    have hdiff : dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 =
        2 * inner ℝ x v + (‖P.site i‖ ^ 2 - ‖P.site j‖ ^ 2) := by
      rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real]
      have hlin : inner ℝ x v = inner ℝ x (P.site j) - inner ℝ x (P.site i) := by
        simp [v, inner_sub_right]
      linarith
    have hshift : inner ℝ v (x + -x₀) = inner ℝ x v - r := by
      rw [real_inner_comm, inner_add_left, inner_neg_left, hx0_inner]
      ring
    rw [hdiff, hshift]
    constructor <;> intro h <;> dsimp only [r] at h ⊢ <;> linarith
  rw [hset, measure_preimage_add_right volume (-x₀) (LinearMap.ker φ : Set (E d)), hker_vol]

private lemma cell_update_mono {d n : ℕ} (P : Instance d n) (w : W n) (i : Fin n) {s₁ s₂ : ℝ}
    (h : s₁ ≤ s₂) :
    cell P (Function.update w i s₁) i ⊆ cell P (Function.update w i s₂) i := by
  intro x hx j
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · have hxj := hx j
    simp only [Function.update_self, Function.update_of_ne hji] at hxj ⊢
    linarith

private lemma profile_mono {d n : ℕ} (P : Instance d n) (w : W n) (i : Fin n) :
    Monotone (profile P w i) := by
  let _ := P.prob
  intro s₁ s₂ h
  exact measureReal_mono (cell_update_mono P w i h) (measure_ne_top _ _)

private lemma continuous_profile {d n : ℕ} (P : Instance d n) (w : W n) (i : Fin n) :
    Continuous (profile P w i) := by
  let _ := P.prob
  rw [continuous_iff_continuousAt]
  intro s₀
  let A : ℝ → Set (E d) := fun s => cell P (Function.update w i s) i
  have hA_meas : ∀ s : ℝ, MeasurableSet (A s) := fun s => (isClosed_cell P _ i).measurableSet
  -- Continuity from above
  have hiInter : (⋂ k : ℕ, A (s₀ + 1 / ((k : ℝ) + 1))) = A s₀ := by
    ext x
    simp only [mem_iInter, A, cell]
    constructor
    · intro hx j
      by_cases hji : j = i
      · subst hji; exact le_rfl
      · simp only [Function.update_self, Function.update_of_ne hji]
        have hk : ∀ k : ℕ, dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 ≤
            s₀ + 1 / ((k : ℝ) + 1) - w j := by
          intro k
          have := hx k j
          simp only [Function.update_self, Function.update_of_ne hji] at this
          linarith
        have ht : Tendsto (fun k : ℕ => s₀ + 1 / ((k : ℝ) + 1) - w j) atTop (𝓝 (s₀ - w j)) := by
          have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using (tendsto_const_nhds.add h0).sub tendsto_const_nhds
        have hle : dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 ≤ s₀ - w j :=
          ge_of_tendsto ht (Filter.Eventually.of_forall hk)
        linarith
    · intro hx k
      exact cell_update_mono P w i (le_add_of_nonneg_right (by positivity)) hx
  have hanti : Antitone (fun k : ℕ => A (s₀ + 1 / ((k : ℝ) + 1))) := by
    intro a b hab
    refine cell_update_mono P w i ?_
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := one_div_le_one_div_of_le hpos hle
    linarith
  have htend_above : Tendsto (fun k : ℕ => profile P w i (s₀ + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (profile P w i s₀)) := by
    have hm : Tendsto (fun k : ℕ => P.μ (A (s₀ + 1 / ((k : ℝ) + 1)))) atTop (𝓝 (P.μ (A s₀))) := by
      rw [← hiInter]
      exact tendsto_measure_iInter_atTop (fun k => (hA_meas _).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
    have hcont : ContinuousAt ENNReal.toReal (P.μ (A s₀)) :=
      ENNReal.continuousAt_toReal (measure_ne_top _ _)
    have h := hcont.tendsto.comp hm
    simpa [Function.comp_def, profile, mass, Measure.real, A] using h
  -- Continuity from below
  let U₀ : Set (E d) := {x : E d | ∀ j : Fin n, j ≠ i →
    dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 < s₀ - w j}
  have hiUnion : (⋃ k : ℕ, A (s₀ - 1 / ((k : ℝ) + 1))) = U₀ := by
    ext x
    simp only [mem_iUnion, A, cell, U₀, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩ j hji
      have hxj := hk j
      simp only [Function.update_self, Function.update_of_ne hji] at hxj
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hx
      have hfin : ∀ j ∈ Finset.univ.erase i,
          ∃ k : ℕ, 1 / ((k : ℝ) + 1) ≤ (s₀ - w j) - (dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2) := by
        intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hgap : 0 < (s₀ - w j) - (dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2) :=
          sub_pos.mpr (hx j hji)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
        exact ⟨k, hk.le⟩
      choose kf hkf using hfin
      let K : ℕ := (Finset.univ.erase i).sup (fun j => if h : j ∈ Finset.univ.erase i then kf j h else 0)
      refine ⟨K, fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; exact le_rfl
      · have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hleK : kf j hjmem ≤ K := by
          have := Finset.le_sup (f := fun j => if h : j ∈ Finset.univ.erase i then kf j h else 0) hjmem
          simpa only [dif_pos hjmem] using this
        have hpos : (0 : ℝ) < (kf j hjmem : ℝ) + 1 := by positivity
        have hdiv : 1 / ((K : ℝ) + 1) ≤ 1 / ((kf j hjmem : ℝ) + 1) :=
          one_div_le_one_div_of_le hpos (by exact_mod_cast Nat.add_le_add_right hleK 1)
        have hgap := hkf j hjmem
        simp only [Function.update_self, Function.update_of_ne hji]
        linarith
  have hU_sub : U₀ ⊆ A s₀ := by
    intro x hx j
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · have hlt := hx j hji
      simp only [Function.update_self, Function.update_of_ne hji]
      linarith
  let N : Set (E d) := ⋃ j ∈ Finset.univ.erase i,
    {x : E d | dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 = s₀ - w j}
  have hN_zero : P.μ N = 0 := by
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun j hj => ?_
    exact bisector_measure_zero P (Finset.ne_of_mem_erase hj) (s₀ - w j)
  have hdiff_sub : A s₀ \ U₀ ⊆ N := by
    intro x ⟨hxA, hxU⟩
    simp only [U₀, mem_ofPred_eq] at hxU
    push Not at hxU
    obtain ⟨j, hji, hge⟩ := hxU
    have hle := hxA j
    simp only [Function.update_self, Function.update_of_ne hji] at hle
    have heq : dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 = s₀ - w j := by linarith
    exact mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) heq
  have hU_eq : P.μ U₀ = P.μ (A s₀) := by
    have hsub_zero : P.μ (A s₀ \ U₀) = 0 := measure_mono_null hdiff_sub hN_zero
    have hU_meas : MeasurableSet U₀ := by
      rw [← hiUnion]
      exact MeasurableSet.iUnion fun k => hA_meas _
    have hsplit : P.μ (A s₀) = P.μ (A s₀ ∩ U₀) + P.μ (A s₀ \ U₀) :=
      (measure_inter_add_sdiff (A s₀) hU_meas).symm
    rw [inter_eq_right.mpr hU_sub, hsub_zero, add_zero] at hsplit
    exact hsplit.symm
  have hmono_below : Monotone (fun k : ℕ => A (s₀ - 1 / ((k : ℝ) + 1))) := by
    intro a b hab
    refine cell_update_mono P w i ?_
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := one_div_le_one_div_of_le hpos hle
    linarith
  have htend_below : Tendsto (fun k : ℕ => profile P w i (s₀ - 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (profile P w i s₀)) := by
    have hm : Tendsto (fun k : ℕ => P.μ (A (s₀ - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (P.μ (A s₀))) := by
      rw [← hU_eq, ← hiUnion]
      exact tendsto_measure_iUnion_atTop hmono_below
    have hcont : ContinuousAt ENNReal.toReal (P.μ (A s₀)) :=
      ENNReal.continuousAt_toReal (measure_ne_top _ _)
    have h := hcont.tendsto.comp hm
    simpa [Function.comp_def, profile, mass, Measure.real, A] using h
  -- Combine left and right convergence with monotonicity
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hev1 : ∀ᶠ k : ℕ in atTop, profile P w i (s₀ + 1 / ((k : ℝ) + 1)) < profile P w i s₀ + ε :=
    htend_above.eventually (Iio_mem_nhds (by linarith))
  have hev2 : ∀ᶠ k : ℕ in atTop, profile P w i s₀ - ε < profile P w i (s₀ - 1 / ((k : ℝ) + 1)) :=
    htend_below.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hs1 : s₀ - 1 / ((k : ℝ) + 1) ≤ s := by linarith [(abs_lt.mp hs).1]
  have hs2 : s ≤ s₀ + 1 / ((k : ℝ) + 1) := by linarith [(abs_lt.mp hs).2]
  have hp1 : profile P w i (s₀ - 1 / ((k : ℝ) + 1)) ≤ profile P w i s := profile_mono P w i hs1
  have hp2 : profile P w i s ≤ profile P w i (s₀ + 1 / ((k : ℝ) + 1)) := profile_mono P w i hs2
  rw [abs_lt]
  constructor <;> linarith

private lemma lowerEnvelope_update_bounds {d n : ℕ} (hn : 0 < n) (P : Instance d n) (w : W n)
    (i : Fin n) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (x : E d) :
    -((s₂ - s₁) * (cell P (Function.update w i s₂) i).indicator (fun _ => (1 : ℝ)) x) ≤
      lowerEnvelope P (Function.update w i s₂) x - lowerEnvelope P (Function.update w i s₁) x ∧
    lowerEnvelope P (Function.update w i s₂) x - lowerEnvelope P (Function.update w i s₁) x ≤
      -((s₂ - s₁) * (cell P (Function.update w i s₁) i).indicator (fun _ => (1 : ℝ)) x) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcell_val : ∀ s : ℝ, x ∈ cell P (Function.update w i s) i →
      lowerEnvelope P (Function.update w i s) x = dist x (P.site i) ^ 2 - s := by
    intro s hx
    unfold lowerEnvelope
    apply le_antisymm
    · have hle := ciInf_le (f := fun k : Fin n => dist x (P.site k) ^ 2 - Function.update w i s k)
        (Set.finite_range _).bddBelow i
      simpa using hle
    · refine le_ciInf fun j => ?_
      have hxj := hx j
      simpa using hxj
  have hmono_env : lowerEnvelope P (Function.update w i s₂) x ≤
      lowerEnvelope P (Function.update w i s₁) x := by
    unfold lowerEnvelope
    refine le_ciInf fun j => ?_
    have hle : (⨅ k : Fin n, dist x (P.site k) ^ 2 - Function.update w i s₂ k) ≤
        dist x (P.site j) ^ 2 - Function.update w i s₂ j :=
      ciInf_le (Set.finite_range _).bddBelow j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at hle ⊢
      linarith
    · simp only [Function.update_of_ne hji] at hle ⊢
      exact hle
  constructor
  · by_cases hx2 : x ∈ cell P (Function.update w i s₂) i
    · simp only [indicator_of_mem hx2, mul_one]
      rw [hcell_val s₂ hx2]
      have hle1 : lowerEnvelope P (Function.update w i s₁) x ≤ dist x (P.site i) ^ 2 - s₁ := by
        have h := ciInf_le (f := fun k : Fin n => dist x (P.site k) ^ 2 - Function.update w i s₁ k)
          (Set.finite_range _).bddBelow i
        simpa [lowerEnvelope] using h
      linarith
    · simp only [indicator_of_notMem hx2, mul_zero, neg_zero]
      obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite
        (f := fun k : Fin n => dist x (P.site k) ^ 2 - Function.update w i s₂ k)
      have hji : j ≠ i := by
        intro heq
        subst j
        apply hx2
        intro k
        have hk : (⨅ m : Fin n, dist x (P.site m) ^ 2 - Function.update w i s₂ m) ≤
            dist x (P.site k) ^ 2 - Function.update w i s₂ k :=
          ciInf_le (Set.finite_range _).bddBelow k
        rw [← hj] at hk
        exact hk
      have hle1 : lowerEnvelope P (Function.update w i s₁) x ≤
          dist x (P.site j) ^ 2 - Function.update w i s₁ j :=
        ciInf_le (f := fun k : Fin n => dist x (P.site k) ^ 2 - Function.update w i s₁ k)
          (Set.finite_range _).bddBelow j
      have hupd : Function.update w i s₁ j = Function.update w i s₂ j := by
        simp [Function.update_of_ne hji]
      change 0 ≤ (⨅ k : Fin n, dist x (P.site k) ^ 2 - Function.update w i s₂ k) -
        lowerEnvelope P (Function.update w i s₁) x
      rw [← hj, ← hupd]
      linarith
  · by_cases hx1 : x ∈ cell P (Function.update w i s₁) i
    · simp only [indicator_of_mem hx1, mul_one]
      rw [hcell_val s₁ hx1]
      have hle2 : lowerEnvelope P (Function.update w i s₂) x ≤ dist x (P.site i) ^ 2 - s₂ := by
        have h := ciInf_le (f := fun k : Fin n => dist x (P.site k) ^ 2 - Function.update w i s₂ k)
          (Set.finite_range _).bddBelow i
        simpa [lowerEnvelope] using h
      linarith
    · simp only [indicator_of_notMem hx1, mul_zero, neg_zero]
      linarith

private lemma hasDerivAt_dual_update {d n : ℕ} (hn : 0 < n) (P : Instance d n) (w : W n)
    (i : Fin n) :
    HasDerivAt (fun s => dual P (Function.update w i s)) (P.α i - mass P w i) (w i) := by
  let _ := P.prob
  let L : ℝ → ℝ := fun s => ∑ j : Fin n, P.α j * Function.update w i s j
  let G : ℝ → ℝ := fun s => ∫ x, lowerEnvelope P (Function.update w i s) x - lowerEnvelope P 0 x ∂P.μ
  have hdual_eq : (fun s => dual P (Function.update w i s)) = fun s => L s + G s := rfl
  rw [hdual_eq]
  have hL : HasDerivAt L (P.α i) (w i) := by
    have hL_eq : L = fun s => P.α i * s + ∑ j ∈ Finset.univ.erase i, P.α j * w j := by
      funext s
      simp only [L]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hL_eq]
    simpa using ((hasDerivAt_id (w i)).const_mul (P.α i)).add_const
      (∑ j ∈ Finset.univ.erase i, P.α j * w j)
  have hG_bounds : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ →
      -(s₂ - s₁) * profile P w i s₂ ≤ G s₂ - G s₁ ∧
        G s₂ - G s₁ ≤ -(s₂ - s₁) * profile P w i s₁ := by
    intro s₁ s₂ hs
    have hsub : G s₂ - G s₁ =
        ∫ x, lowerEnvelope P (Function.update w i s₂) x - lowerEnvelope P (Function.update w i s₁) x ∂P.μ := by
      simp only [G]
      rw [← integral_sub (integrable_envelope_sub hn P _) (integrable_envelope_sub hn P _)]
      congr 1
      funext x
      ring
    rw [hsub]
    have hint_diff : Integrable
        (fun x => lowerEnvelope P (Function.update w i s₂) x - lowerEnvelope P (Function.update w i s₁) x) P.μ := by
      have h1 := (integrable_envelope_sub hn P (Function.update w i s₂)).sub
        (integrable_envelope_sub hn P (Function.update w i s₁))
      exact h1.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    have hint_ind : ∀ s : ℝ,
        Integrable (fun x => -((s₂ - s₁) * (cell P (Function.update w i s) i).indicator (fun _ => (1 : ℝ)) x)) P.μ := by
      intro s
      have h1 : Integrable ((cell P (Function.update w i s) i).indicator (fun _ => (1 : ℝ))) P.μ :=
        (integrable_const (1 : ℝ)).indicator (isClosed_cell P _ i).measurableSet
      exact (h1.const_mul (s₂ - s₁)).neg
    have hval_ind : ∀ s : ℝ,
        ∫ x, -((s₂ - s₁) * (cell P (Function.update w i s) i).indicator (fun _ => (1 : ℝ)) x) ∂P.μ =
          -(s₂ - s₁) * profile P w i s := by
      intro s
      rw [integral_neg, integral_const_mul,
        integral_indicator (isClosed_cell P _ i).measurableSet,
        setIntegral_const, smul_eq_mul, mul_one]
      simp only [profile, mass]
      ring
    constructor
    · rw [← hval_ind s₂]
      exact integral_mono (hint_ind s₂) hint_diff fun x =>
        (lowerEnvelope_update_bounds hn P w i hs x).1
    · rw [← hval_ind s₁]
      exact integral_mono hint_diff (hint_ind s₁) fun x =>
        (lowerEnvelope_update_bounds hn P w i hs x).2
  have hG : HasDerivAt G (-mass P w i) (w i) := by
    have hprof_wi : profile P w i (w i) = mass P w i := by simp [profile]
    rw [← hprof_wi, hasDerivAt_iff_tendsto_slope]
    have hcont : Tendsto (fun s => -profile P w i s) (𝓝[≠] (w i)) (𝓝 (-profile P w i (w i))) :=
      ((continuous_profile P w i).neg.continuousAt (x := w i)).tendsto.mono_left nhdsWithin_le_nhds
    have hlo : Tendsto (fun s => min (-profile P w i s) (-profile P w i (w i)))
        (𝓝[≠] (w i)) (𝓝 (-profile P w i (w i))) := by
      simpa using hcont.min (tendsto_const_nhds (x := -profile P w i (w i)))
    have hhi : Tendsto (fun s => max (-profile P w i s) (-profile P w i (w i)))
        (𝓝[≠] (w i)) (𝓝 (-profile P w i (w i))) := by
      simpa using hcont.max (tendsto_const_nhds (x := -profile P w i (w i)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [mem_compl_iff, mem_singleton_iff] at hs
      rw [slope_def_field]
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · have hb := (hG_bounds hlt.le).1
        have hneg : s - w i < 0 := sub_neg.mpr hlt
        have hle : -profile P w i (w i) ≤ (G s - G (w i)) / (s - w i) := by
          rw [le_div_iff_of_neg hneg]
          linarith
        exact (min_le_right _ _).trans hle
      · have hb := (hG_bounds hgt.le).1
        have hpos : 0 < s - w i := sub_pos.mpr hgt
        have hle : -profile P w i s ≤ (G s - G (w i)) / (s - w i) := by
          rw [le_div_iff₀ hpos]
          linarith
        exact (min_le_left _ _).trans hle
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [mem_compl_iff, mem_singleton_iff] at hs
      rw [slope_def_field]
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · have hb := (hG_bounds hlt.le).2
        have hneg : s - w i < 0 := sub_neg.mpr hlt
        have hle : (G s - G (w i)) / (s - w i) ≤ -profile P w i s := by
          rw [div_le_iff_of_neg hneg]
          linarith
        exact hle.trans (le_max_left _ _)
      · have hb := (hG_bounds hgt.le).2
        have hpos : 0 < s - w i := sub_pos.mpr hgt
        have hle : (G s - G (w i)) / (s - w i) ≤ -profile P w i (w i) := by
          rw [div_le_iff₀ hpos]
          linarith
        exact hle.trans (le_max_right _ _)
  rw [sub_eq_add_neg]
  exact hL.add hG

end

end OMA_mo_324112_R1_H2

theorem OMA.solution : OMA.R_mo_324112_R1.H2 := by
  intro d n _ hn P w i
  exact ⟨OMA_mo_324112_R1_H2.continuous_profile P w i,
    OMA_mo_324112_R1_H2.hasDerivAt_dual_update (by omega) P w i⟩
