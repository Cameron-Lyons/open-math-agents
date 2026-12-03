import OMAStatements.S_mo_375795

-- Credit: @Cameron-Lyons

open OMA.S_mo_375795 Finset

private lemma badTriples {n : ℕ} (B : Finset (Fin n)) :
    ((triples n).filter (fun t ↦ ¬2 ≤ (t \ B).card)).card ≤ B.card.choose 2 * (n - 2) := by
  let extensions (p : Finset (Fin n)) := (triples n).filter (p ⊆ ·)
  have cover : ((triples n).filter (fun t ↦ ¬2 ≤ (t \ B).card)) ⊆
      (B.powersetCard 2).biUnion extensions := by
    intro t ht
    obtain ⟨ht, hbad⟩ := mem_filter.mp ht
    have ht3 : t.card = 3 := (mem_powersetCard.mp ht).2
    have htwo : 2 ≤ (t ∩ B).card := by have := card_sdiff_add_card_inter t B; omega
    obtain ⟨p, hp, hpc⟩ := exists_subset_card_eq htwo
    exact mem_biUnion.mpr ⟨p, mem_powersetCard.mpr ⟨hp.trans inter_subset_right, hpc⟩,
      mem_filter.mpr ⟨ht, hp.trans inter_subset_left⟩⟩
  refine (card_le_card cover).trans ?_
  rw [← card_powersetCard 2 B]
  apply card_biUnion_le_card_mul
  intro p hp
  have hpc := (mem_powersetCard.mp hp).2
  dsimp [extensions, triples]
  rw [card_filter_powersetCard_subset _ _ _ (subset_univ p) (by omega)]
  simp [hpc]

private lemma finiteBound : ∀ (n a w : ℕ) (_ : 3 ≤ n) (M : Fin a → Finset (Fin n)),
    (∀ i, M i ∈ triples n) → 1 - 3 * (w : ℝ) * (3*a).choose 2 / n.choose 2 ≤ success w M := by
  classical
  intro n a w hn M hM
  unfold success
  let B := black M
  let G := (triples n).filter fun t ↦ 2 ≤ (t \ B).card
  have hblack (i : Fin a) : M i ⊆ B := subset_biUnion_of_mem M (mem_univ i)
  have hm (i : Fin a) : (M i).card = 3 := (mem_powersetCard.mp (hM i)).2
  have hball : B.card ≤ 3 * a := by
    simpa [B, black, Nat.mul_comm] using card_biUnion_le_card_mul univ M 3 (fun i _ ↦ (hm i).le)
  have menOK (i : Fin a) : 2 ≤ ((M i) ∩ B).card := by rw [inter_eq_left.mpr (hblack i), hm]; decide
  have hsets : (profiles n w).filter (wins B M) = Fintype.piFinset (fun _ : Fin w ↦ G) := by
    ext W
    simp only [profiles, mem_filter, Fintype.mem_piFinset, wins, G]
    constructor
    · rintro ⟨ht, _, hw⟩ i; exact ⟨ht i, hw i⟩
    · intro h; exact ⟨fun i ↦ (h i).1, menOK, fun i ↦ (h i).2⟩
  change _ ≤ (((profiles n w).filter (wins B M)).card : ℝ) / (profiles n w).card
  rw [hsets, Fintype.card_piFinset_const, profiles, Fintype.card_piFinset_const]
  have htotal : (triples n).card = n.choose 3 := by simp [triples]
  rw [htotal, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  let T : ℝ := n.choose 3
  have hT : 0 < T := by dsimp [T]; exact_mod_cast Nat.choose_pos hn
  have hP : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have hsize := (triples n).card_filter_add_card_filter_not (fun t ↦ 2 ≤ (t \ B).card)
  rw [htotal] at hsize
  have bad := (badTriples B).trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hball))
  have hfail : T - G.card ≤ ((3*a).choose 2 : ℝ) * (n-2 : ℕ) := by
    have h' : n.choose 3 ≤ G.card + (3*a).choose 2 * (n-2) := by dsimp [G]; omega
    dsimp [T]; exact sub_le_iff_le_add.mpr (by exact_mod_cast (by omega : n.choose 3 ≤ (3*a).choose 2 * (n-2) + G.card))
  have hid : (n.choose 2 : ℝ) * (n-2 : ℕ) = T * 3 := by
    dsimp [T]
    exact_mod_cast (Nat.choose_succ_right_eq n 2).symm
  have hs : 1 - G.card / T ≤ 3 * ((3*a).choose 2 : ℝ) / n.choose 2 := by
    rw [le_div_iff₀ hP, ← mul_le_mul_iff_left₀ hT]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hfail hP.le,
      congrArg (fun x : ℝ ↦ ((3*a).choose 2 : ℝ) * x) hid]
  have hratio : (0:ℝ) ≤ G.card / T := by positivity
  have bern := one_add_mul_sub_le_pow (a := G.card / T) (by linarith only [hratio]) w
  change _ ≤ (G.card / T) ^ w
  calc
    _ = 1 - (w : ℝ) * (3 * ((3*a).choose 2 : ℝ) / n.choose 2) := by ring
    _ ≤ 1 - (w : ℝ) * (1 - G.card / T) := sub_le_sub_left (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg w)) _
    _ = 1 + (w : ℝ) * (G.card / T - 1) := by ring
    _ ≤ _ := bern

private lemma quadraticBound (n a w : ℕ) (hn : 3 ≤ n) :
    3 * (w : ℝ) * (3*a).choose 2 / n.choose 2 ≤ 54 * ((w : ℝ) * (a : ℝ)^2 / (n : ℝ)^2) := by
  have hD : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnum : ((3*a).choose 2 : ℝ) ≤ 9/2 * (a : ℝ)^2 := by
    rw [Nat.cast_choose_two]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hden : (n : ℝ)^2 ≤ 4 * (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]; nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)-2 by linarith) (Nat.cast_nonneg n)]
  rw [← mul_div_assoc, div_le_div_iff₀ hD (by positivity : 0 < (n : ℝ)^2)]
  calc
    _ ≤ (3 * (w : ℝ) * (9/2*(a : ℝ)^2)) * (4 * (n.choose 2 : ℝ)) := by gcongr
    _ = _ := by ring

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  classical
  refine ⟨finiteBound, ?_⟩
  intro n a w M hM hn hratio
  have low := (tendsto_const_nhds (x := (1 : ℝ))).sub (hratio.const_mul 54)
  simp only [mul_zero, sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [hn.eventually_ge_atTop 3] with k hk
    exact (sub_le_sub_left (quadraticBound (n k) (a k) (w k) hk) 1).trans
      (finiteBound (n k) (a k) (w k) hk (M k) (hM k))
  · exact Eventually.of_forall fun k ↦ div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)
