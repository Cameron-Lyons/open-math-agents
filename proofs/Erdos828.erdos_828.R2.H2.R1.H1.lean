import OMAReductions.R_Erdos828_erdos_828_R2_H2_R1

/-! Cofinal natural-number witnesses for the odd shift k give arbitrarily
large members of the integer divisibility set for the shift −k. -/

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R2_H2_R1.H1 := by
  intro cofinal a ha ha0
  let k := (-a).toNat
  have hk : (k : ℤ) = -a := Int.toNat_of_nonneg (by omega)
  have oddk : Odd k := by
    have hi : Odd (k : ℤ) := hk ▸ ha.neg
    exact_mod_cast hi
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨n, hN, hnk, hodd, hdiv⟩ := cofinal k oddk (N + 1)
  refine ⟨n, ⟨hodd, ?_⟩, by omega⟩
  have h : (n.totient : ℤ) ∣ ((n - k : ℕ) : ℤ) := by exact_mod_cast hdiv
  rwa [Nat.cast_sub hnk, hk, sub_neg_eq_add] at h
