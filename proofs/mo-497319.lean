import OMAStatements.S_mo_497319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_497319.main := by
  intro a
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · by_contra hc
    push_neg at hc
    obtain ⟨hne, hlt⟩ := hc
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hlt
    have h2 : n + n = n := by exact_mod_cast h
    apply hne
    have h3 : n = 0 := by omega
    rw [h3]
    simp
  · rintro (rfl | h)
    · simp
    · exact Cardinal.add_eq_self h
  · by_contra hc
    push_neg at hc
    obtain ⟨h0, h2, hlt⟩ := hc
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hlt
    rw [Cardinal.power_natCast, Cardinal.power_natCast] at h
    have hn : 2 ^ n = n ^ n := by exact_mod_cast h
    have h0' : n ≠ 0 := by exact_mod_cast h0
    have h2' : n ≠ 2 := by exact_mod_cast h2
    rcases Nat.lt_or_gt_of_ne h2' with hlt2 | hgt2
    · have h1 : n = 1 := by omega
      subst h1
      norm_num at hn
    · exact absurd hn (Nat.pow_lt_pow_left hgt2 h0').ne
  · rintro (rfl | rfl | h)
    · simp
    · rfl
    · exact (Cardinal.power_self_eq h).symm
