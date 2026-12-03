import OMAStatements.S_mo_176951

-- Credit: @Cameron-Lyons

open OMA.S_mo_176951 Finset

private theorem memBox {k r} {A : Matrix (Fin k) (Fin k) ℤ} :
    A ∈ matrixBox k r ↔ ∀ i j, |A i j| ≤ r := by
  exact Fintype.mem_piFinset.trans <| forall_congr' fun _ => Fintype.mem_piFinset.trans <|
    forall_congr' fun _ => mem_Icc.trans abs_le.symm

private theorem cardBox (k r : ℕ) : (matrixBox k r).card = (2 * r + 1) ^ (k * k) := by
  simp [matrixBox, Matrix, Int.card_Icc, pow_mul, show ((r : ℤ) + 1 + r).toNat = 2 * r + 1 by omega]

theorem OMA.solution : type_of% @OMA.S_mo_176951.main := by
  intro k B C hk _ _ t ht hC
  classical
  let i : Fin k := ⟨0, hk⟩
  let flip (A : Matrix (Fin k) (Fin k) ℤ) := A.updateRow i (-A i)
  have flipDet (A) : (flip A).det = - A.det := by
    simpa [flip] using A.det_updateRow_smul i (-1 : ℤ) (A i)
  have flipSq (A) : flip (flip A) = A := by
    ext a b
    by_cases h : a = i <;> simp [flip, h]
  have flipBox (A) (r) : flip A ∈ matrixBox k r ↔ A ∈ matrixBox k r := by
    simp only [memBox]
    congr! 2 with a b
    by_cases h : a = i <;> simp [flip, h]
  let s := (matrixBox k B).filter fun A => (C : ℤ) < A.det
  have ex {A} (ha : A ∈ s) : A ∉ matrixBox k t := by
    intro h
    have hd := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (memBox.mp h)
    simp at hd
    have hh : (k.factorial : ℤ) * (t : ℤ) ^ k ≤ C := by exact_mod_cast hC
    exact (mem_filter.mp ha).2.not_ge ((le_abs_self _).trans (hd.trans hh))
  have ds : Disjoint s (s.image flip) := by
    rw [disjoint_left]
    rintro A ha h
    obtain ⟨M, hm, rfl⟩ := mem_image.mp h
    have hd := (mem_filter.mp ha).2
    rw [flipDet] at hd
    have := (mem_filter.mp hm).2
    omega
  have sub : s ∪ s.image flip ⊆ matrixBox k B \ matrixBox k t := by
    intro A ha
    rcases mem_union.mp ha with h | h
    · exact mem_sdiff.mpr ⟨(mem_filter.mp h).1, ex h⟩
    · obtain ⟨M, hm, rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨(flipBox M B).mpr (mem_filter.mp hm).1, (ex hm).comp (flipBox M t).mp⟩
  have small : matrixBox k t ⊆ matrixBox k B := fun A h => memBox.mpr fun a b =>
    (memBox.mp h a b).trans (by exact_mod_cast ht)
  have := card_le_card sub
  rwa [card_union_of_disjoint ds, card_image_of_injective _ (Function.LeftInverse.injective flipSq),
    card_sdiff_of_subset small, cardBox, cardBox, ← two_mul] at this
