import OMAReductions.R_mo_242112_R1

/-!
# Compactness for Weighted-Proportional Cake Cutting (`mo-242112.R1.H2`)

We deduce exact weighted-proportional cake cutting with `2n - 2` cuts from the
`ε`-approximate version for every `ε > 0`.

Take a sequence of `(1 / (m + 1))`-approximate divisions `(c_m, owner_m)`.
Since `Fin (k + 1) → Fin n` is finite, pass to a subsequence with constant
ownership `owner`. Since each `c_m` lies in the compact hypercube `[0, 1]^(k + 2)`,
pass to a further subsequence converging pointwise to a monotone `c` with
`c 0 = 0` and `c (last) = 1`.

For each agent `i` and each `r : ℕ`, let `U r` be the union of the `1 / (r + 1)`-
inflations of the closed subintervals owned by `i` under `(c, owner)`. For all
sufficiently large indices in the subsequence, agent `i`'s approximate piece is
contained in `U r`, so passing to the limit along the subsequence yields
`target i ≤ μ i (U r)`. Finally, `U` is antitone with finite-union intersection
`⋂ r, U r = ⋃_{owner j = i} [c j, c (j + 1)]`, so continuity from above for the
probability measure `μ i` gives `target i ≤ μ i (⋃_{owner j = i} [c j, c (j + 1)])`.
-/

open MeasureTheory Filter Topology

namespace OMA.P_mo_242112_R1_H2

private lemma tendsto_one_div_add_one_nat (f : ℕ → ℕ) (hf : StrictMono f) :
    Tendsto (fun m : ℕ => (1 : ℝ) / ((f m : ℝ) + 1)) atTop (nhds 0) := by
  have hbase : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact hbase.comp hf.tendsto_atTop

end OMA.P_mo_242112_R1_H2

theorem OMA.solution : OMA.R_mo_242112_R1.H2 := by
  intro n _hn μ hprob _hatom _hnorm p _hp happrox
  set k : ℕ := 2 * n - 2
  have hex : ∀ m : ℕ,
      ∃ c : Fin (k + 2) → ℝ,
        ∃ owner : Fin (k + 1) → Fin n,
          Monotone c ∧ c 0 = 0 ∧ c (Fin.last (k + 1)) = 1 ∧
            ∀ i : Fin n,
              ENNReal.ofReal ((p i : ℝ) / (∑ j : Fin n, (p j : ℝ))) ≤
                μ i (⋃ j ∈ {j : Fin (k + 1) | owner j = i},
                  Set.Icc (c j.castSucc) (c j.succ)) +
                  ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)) := by
    intro m
    have hε : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
    exact happrox ((1 : ℝ) / ((m : ℝ) + 1)) hε
  choose c_seq owner_seq hc_mono hc_zero hc_last hfair using hex
  obtain ⟨owner, hinf_owner_coe⟩ := Finite.exists_infinite_fiber owner_seq
  have hinf_owner : Set.Infinite (owner_seq ⁻¹' {owner}) := Set.infinite_coe_iff.mp hinf_owner_coe
  let φ : ℕ → ℕ := Nat.nth (· ∈ owner_seq ⁻¹' {owner})
  have hφ_strict : StrictMono φ := Nat.nth_strictMono hinf_owner
  have hφ_owner : ∀ m, owner_seq (φ m) = owner := fun m =>
    Nat.nth_mem_of_infinite hinf_owner m
  have hmem_cube : ∀ m, c_seq (φ m) ∈ Set.pi Set.univ (fun _ : Fin (k + 2) => Set.Icc (0 : ℝ) 1) := by
    intro m j _
    refine ⟨?_, ?_⟩
    · rw [← hc_zero (φ m)]
      exact hc_mono (φ m) (Fin.zero_le j)
    · rw [← hc_last (φ m)]
      exact hc_mono (φ m) (Fin.le_last j)
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin (k + 2) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨c, _hc_mem, ψ, hψ_strict, hc_tend⟩ := hcomp.tendsto_subseq hmem_cube
  let τ : ℕ → ℕ := φ ∘ ψ
  have hτ_strict : StrictMono τ := hφ_strict.comp hψ_strict
  have hτ_owner : ∀ m, owner_seq (τ m) = owner := fun m => hφ_owner (ψ m)
  have hc_coord : ∀ j : Fin (k + 2), Tendsto (fun m => c_seq (τ m) j) atTop (nhds (c j)) :=
    fun j => (tendsto_pi_nhds.mp hc_tend) j
  refine ⟨c, owner, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hle
    exact le_of_tendsto_of_tendsto (hc_coord j₁) (hc_coord j₂)
      (Eventually.of_forall fun m => hc_mono (τ m) hle)
  · exact tendsto_nhds_unique (hc_coord 0) (by simp [hc_zero])
  · exact tendsto_nhds_unique (hc_coord (Fin.last (k + 1))) (by simp [hc_last])
  · intro i
    have : IsProbabilityMeasure (μ i) := hprob i
    set target : ENNReal := ENNReal.ofReal ((p i : ℝ) / (∑ j : Fin n, (p j : ℝ)))
    let S : Set ℝ :=
      ⋃ j ∈ {j : Fin (k + 1) | owner j = i}, Set.Icc (c j.castSucc) (c j.succ)
    let U : ℕ → Set ℝ := fun r =>
      ⋃ j ∈ {j : Fin (k + 1) | owner j = i},
        Set.Icc (c j.castSucc - (1 : ℝ) / ((r : ℝ) + 1))
          (c j.succ + (1 : ℝ) / ((r : ℝ) + 1))
    have hU_bound : ∀ r : ℕ, target ≤ μ i (U r) := by
      intro r
      set δ : ℝ := (1 : ℝ) / ((r : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hev_coord : ∀ j : Fin (k + 2),
          ∀ᶠ m in atTop, c j - δ ≤ c_seq (τ m) j ∧ c_seq (τ m) j ≤ c j + δ := by
        intro j
        have h1 : ∀ᶠ m in atTop, c j - δ < c_seq (τ m) j :=
          (hc_coord j).eventually (Ioi_mem_nhds (by linarith))
        have h2 : ∀ᶠ m in atTop, c_seq (τ m) j < c j + δ :=
          (hc_coord j).eventually (Iio_mem_nhds (by linarith))
        filter_upwards [h1, h2] with m hm1 hm2
        exact ⟨le_of_lt hm1, le_of_lt hm2⟩
      have hev_all : ∀ᶠ m in atTop,
          ∀ j : Fin (k + 2), c j - δ ≤ c_seq (τ m) j ∧ c_seq (τ m) j ≤ c j + δ :=
        Filter.eventually_all.mpr hev_coord
      have hev_le : ∀ᶠ m in atTop,
          target ≤ μ i (U r) + ENNReal.ofReal ((1 : ℝ) / ((τ m : ℝ) + 1)) := by
        filter_upwards [hev_all] with m hm
        have hsub :
            (⋃ j ∈ {j : Fin (k + 1) | owner_seq (τ m) j = i},
              Set.Icc (c_seq (τ m) j.castSucc) (c_seq (τ m) j.succ)) ⊆ U r := by
          intro x hx
          simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx ⊢
          rcases hx with ⟨j, hj, hxj⟩
          refine ⟨j, ?_, ?_, ?_⟩
          · simpa [hτ_owner m] using hj
          · exact le_trans (hm j.castSucc).1 hxj.1
          · exact le_trans hxj.2 (hm j.succ).2
        calc
          target ≤ μ i (⋃ j ∈ {j : Fin (k + 1) | owner_seq (τ m) j = i},
              Set.Icc (c_seq (τ m) j.castSucc) (c_seq (τ m) j.succ)) +
              ENNReal.ofReal ((1 : ℝ) / ((τ m : ℝ) + 1)) := hfair (τ m) i
          _ ≤ μ i (U r) + ENNReal.ofReal ((1 : ℝ) / ((τ m : ℝ) + 1)) :=
              add_le_add (measure_mono hsub) le_rfl
      have hlim_err :
          Tendsto (fun m : ℕ => ENNReal.ofReal ((1 : ℝ) / ((τ m : ℝ) + 1))) atTop (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp
          (OMA.P_mo_242112_R1_H2.tendsto_one_div_add_one_nat τ hτ_strict)
      have hlim_rhs :
          Tendsto (fun m : ℕ => μ i (U r) + ENNReal.ofReal ((1 : ℝ) / ((τ m : ℝ) + 1)))
            atTop (nhds (μ i (U r))) := by
        simpa [add_zero] using tendsto_const_nhds.add hlim_err
      exact ge_of_tendsto hlim_rhs hev_le
    have hU_inter : (⋂ r : ℕ, U r) = S := by
      ext x
      constructor
      · intro hx
        have hx' : ∀ r : ℕ, ∃ j : Fin (k + 1), owner j = i ∧
            x ∈ Set.Icc (c j.castSucc - (1 : ℝ) / ((r : ℝ) + 1))
              (c j.succ + (1 : ℝ) / ((r : ℝ) + 1)) := by
          intro r
          have hxr := Set.mem_iInter.mp hx r
          simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hxr
          exact hxr
        choose j_seq hj_own hj_mem using hx'
        obtain ⟨j₀, hinf_j_coe⟩ := Finite.exists_infinite_fiber j_seq
        have hinf_j : Set.Infinite (j_seq ⁻¹' {j₀}) := Set.infinite_coe_iff.mp hinf_j_coe
        let σ : ℕ → ℕ := Nat.nth (· ∈ j_seq ⁻¹' {j₀})
        have hσ_strict : StrictMono σ := Nat.nth_strictMono hinf_j
        have hσ_eq : ∀ m, j_seq (σ m) = j₀ := fun m => Nat.nth_mem_of_infinite hinf_j m
        have hj₀_own : owner j₀ = i := by
          rw [← hσ_eq 0]
          exact hj_own (σ 0)
        have hlim_eps := OMA.P_mo_242112_R1_H2.tendsto_one_div_add_one_nat σ hσ_strict
        have hlo : c j₀.castSucc ≤ x := by
          have hlim_lo :
              Tendsto (fun m : ℕ => c j₀.castSucc - (1 : ℝ) / ((σ m : ℝ) + 1))
                atTop (nhds (c j₀.castSucc)) := by
            simpa [sub_zero] using tendsto_const_nhds.sub hlim_eps
          refine le_of_tendsto hlim_lo (Eventually.of_forall fun m => ?_)
          have hm := (hj_mem (σ m)).1
          rwa [hσ_eq m] at hm
        have hhi : x ≤ c j₀.succ := by
          have hlim_hi :
              Tendsto (fun m : ℕ => c j₀.succ + (1 : ℝ) / ((σ m : ℝ) + 1))
                atTop (nhds (c j₀.succ)) := by
            simpa [add_zero] using tendsto_const_nhds.add hlim_eps
          refine ge_of_tendsto hlim_hi (Eventually.of_forall fun m => ?_)
          have hm := (hj_mem (σ m)).2
          rwa [hσ_eq m] at hm
        simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨j₀, hj₀_own, hlo, hhi⟩
      · intro hx
        simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx
        rcases hx with ⟨j, hj, hlo, hhi⟩
        refine Set.mem_iInter.mpr fun r => ?_
        have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((r : ℝ) + 1) := by positivity
        simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨j, hj, by linarith, by linarith⟩
    have hU_anti : Antitone U := by
      intro r₁ r₂ hle x hx
      simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx ⊢
      rcases hx with ⟨j, hj, hlo, hhi⟩
      have hdiv : (1 : ℝ) / ((r₂ : ℝ) + 1) ≤ (1 : ℝ) / ((r₁ : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hle
        linarith
      exact ⟨j, hj, by linarith, by linarith⟩
    have hU_meas : ∀ r : ℕ, NullMeasurableSet (U r) (μ i) := by
      intro r
      refine (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => ?_).nullMeasurableSet
      exact measurableSet_Icc
    have hU_fin : ∃ r : ℕ, μ i (U r) ≠ ⊤ := ⟨0, measure_ne_top (μ i) (U 0)⟩
    have hlim_U : Tendsto (fun r : ℕ => μ i (U r)) atTop (nhds (μ i S)) := by
      rw [← hU_inter]
      exact tendsto_measure_iInter_atTop hU_meas hU_anti hU_fin
    exact ge_of_tendsto hlim_U (Eventually.of_forall hU_bound)
