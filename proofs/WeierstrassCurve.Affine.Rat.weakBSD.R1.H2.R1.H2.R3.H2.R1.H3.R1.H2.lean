import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H3.R1.H2
-- Credit: @Cameron-Lyons

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R1.H2 := by
  intro s hs n
  induction n with
  | zero =>
    exact ⟨1, by ring⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨q, hq⟩ := hs n
    refine ⟨t * q, ?_⟩
    rw [ht, hq]
    ring
