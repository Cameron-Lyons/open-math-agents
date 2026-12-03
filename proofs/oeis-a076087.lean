import OMAStatements.S_oeis_a076087

-- Credit: @Cameron-Lyons

open OMA.S_oeis_a076087 Filter

theorem OMA.solution : type_of% @OMA.S_oeis_a076087.main := by
  intro h
  have stable (i : ℕ) (hi : 0 < i) : ∃ b ∈ ({1, 2, 4} : Finset ℕ),
      ∀ᶠ k : ℕ in atTop, collatz^[3 * k] i = b := by
    obtain ⟨j, hj⟩ := h i hi
    have cycle : Function.IsPeriodicPt collatz 3 1 := rfl
    refine ⟨collatz^[(2 * j) % 3] 1, ?_, eventually_atTop.2 ⟨j, fun k hk => ?_⟩⟩
    · have := Nat.mod_lt (2 * j) (by decide : 0 < 3)
      interval_cases r : (2 * j) % 3 <;> decide
    · rw [show 3 * k = (3 * k - j) + j by omega, Function.iterate_add_apply, hj,
        ← cycle.iterate_mod_apply (3 * k - j), show (3 * k - j) % 3 = (2 * j) % 3 by omega]
  choose! b hb he using stable
  refine ⟨b, fun i hi => ⟨hb i hi, fun c => ⟨fun hc => ?_, fun e => e ▸ he i hi⟩⟩, fun n _ => ?_⟩
  · obtain ⟨k, hkc, hkb⟩ := (hc.and (he i hi)).exists
    exact hkc.symm.trans hkb
  · have hs := (eventually_all_finset (Finset.Icc 1 n)).2 fun i hi => he i (Finset.mem_Icc.mp hi).1
    filter_upwards [hs] with k hk
    simpa [term] using Finset.sum_congr rfl (fun i hi => congrArg (fun a : ℕ => (a : ℤ)) (hk i hi))
