import OMAStatements.S_oeis_a234962

-- Credit: @Cameron-Lyons

open OMA.S_oeis_a234962 Filter Finset

private instance (p q : ℕ) : Decidable (Child p q) := by unfold Child; infer_instance

private lemma generated_prime {p : ℕ} (h : Generated p) : p.Prime := by
  cases h with
  | root => decide
  | child _ h => exact h.1

private lemma missing71 : ¬Generated 71 := by
  intro h
  cases h with
  | @child p _ h hc =>
    have hp := generated_prime h
    rcases hc.2 with ⟨hlo, hn⟩ | ⟨hhi, hn⟩
    · have hbound : 2*p ≤ 73 := by
        by_contra! h'; exact hn 73 (mem_Ioo.mpr ⟨by decide, h'⟩) (by decide)
      have : p = 36 := by omega
      subst p; norm_num at hp
    · have hbound : 67 ≤ 2*p := by
        by_contra! h'; exact hn 67 (mem_Ioo.mpr ⟨h', by decide⟩) (by decide)
      have : p = 34 ∨ p = 35 := by omega
      rcases this with rfl | rfl <;> norm_num at hp

private lemma generated_small (q : ℕ) (hq : q.Prime) (h70 : q ≤ 70) : Generated q := by
  have cert : ∀ n ∈ Nat.primesLE 70, n ≠ 2 → ∃ p ∈ (n-1).primesLE, Child p n := by decide
  induction q using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 2 with rfl | hn
    · exact .root
    obtain ⟨p, hp, hc⟩ := cert n (Nat.mem_primesLE.mpr ⟨h70, hq⟩) hn
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact .child (ih p (by have := hq.pos; omega) hprime (by omega)) hc

theorem OMA.solution : type_of% @OMA.S_oeis_a234962.main := by
  classical
  refine ⟨⟨⟨by decide, missing71⟩, fun p hp ↦ ?_⟩, fun h ↦ ?_⟩
  · by_contra! h
    exact hp.2 (generated_small p hp.1 (by omega))
  · have lim := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)) |>.sub h
    apply (show Tendsto (fun n ↦ 1 - relativeCount Generated n) atTop (nhds 1) by simpa using lim).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : 0 < n.primeCounting := lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting hn)
    have hsum := n.primesLE.card_filter_add_card_filter_not Generated
    rw [Nat.primesLE_card_eq_primeCounting] at hsum
    simp only [relativeCount]
    field_simp [show (n.primeCounting : ℝ) ≠ 0 by positivity]
    rw [sub_eq_iff_eq_add, add_comm, ← Nat.cast_add, Nat.cast_inj]
    convert hsum.symm using 3 <;> ext p <;> simp
