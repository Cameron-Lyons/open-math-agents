import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1

-- Step Erdos85.erdos_85.R1.H2.R1.H2: hypothesis H2 of reduction Erdos85.erdos_85.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ n d : ℕ, (d < Erdos85.f n ↔ ∃ G : SimpleGraph (Fin n), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree)

theorem OMA.solution : OMA.R_Erdos85_erdos_85_R1_H2_R1.H2 :=
  fun _ _ => OMA.R_Erdos85_erdos_85_R1.lt_threshold_iff
