import OMAStatements.S_mo_310913

/-! Proof of the two-point transport formula for MathOverflow 310913, by @Cameron-Lyons. -/

open OMA.S_mo_310913 in
theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  constructor
  · intro a b c d h
    rcases h with ⟨ha, hb, hc, hd, hab, hcd, hac, hbd⟩
    apply mul_le_mul_of_nonneg_left _ hD
    apply abs_le.mpr
    constructor <;> linarith
  · by_cases h : p ≤ 1 / 2
    · refine ⟨p, 1/2 - p, 0, 1/2, ?_, ?_⟩
      · unfold coupling
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · rw [abs_of_nonpos (by linarith : p - 1 / 2 ≤ 0)]
        ring
    · refine ⟨1/2, 0, p - 1/2, 1 - p, ?_, ?_⟩
      · unfold coupling
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ p - 1 / 2)]
        ring
