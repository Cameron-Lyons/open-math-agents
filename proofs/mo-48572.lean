import OMAStatements.S_mo_48572
import Mathlib

open OMA.S_mo_48572

theorem OMA.solution : type_of% @OMA.S_mo_48572.main := by
  intro H _ _ _ M τ hII hgs
  exfalso
  obtain ⟨hfac, hdiff, hτ⟩ := hII
  obtain ⟨u, hu, huu, -, hτu, -⟩ := hgs M le_rfl hdiff ∅ 1 one_pos
  obtain ⟨z, hz⟩ := hfac u hu.2
  have h1 : τ u = z := by
    rw [hz, map_smul, hτ.normalized, smul_eq_mul, mul_one]
  have hz0 : z = 0 := h1.symm.trans hτu
  rw [hz0, zero_smul] at hz
  rw [hz, mul_zero] at huu
  have h2 := hτ.normalized
  rw [← huu, map_zero] at h2
  exact zero_ne_one h2
