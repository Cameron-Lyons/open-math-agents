import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1

-- Credit: @Cameron-Lyons
/-! Taking an m-th root of the cofinal integer bounds gives the real exponent
in @Oceanswave's reduction. -/

open Erdos322

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro h k hk
  obtain ⟨m, hm, hcofinal⟩ := h k hk
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(m : ℝ)⁻¹, inv_pos.mpr hmpos, Set.infinite_of_forall_exists_gt ?_⟩
  intro N
  obtain ⟨n, hn, hcount⟩ := hcofinal (N + 1)
  refine ⟨n, ?_, by omega⟩
  have hcast : (n : ℝ) < (representationCount k n : ℝ) ^ m := by exact_mod_cast hcount
  calc
    (n : ℝ) ^ (m : ℝ)⁻¹ < ((representationCount k n : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
      Real.rpow_lt_rpow (Nat.cast_nonneg n) hcast (inv_pos.mpr hmpos)
    _ = representationCount k n :=
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)
