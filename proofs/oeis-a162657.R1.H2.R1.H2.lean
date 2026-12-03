import OMAReductions.R_oeis_a162657_R1_H2_R1

/-! The divisor-sum bridge follows directly from the upstream `sigma_eq` theorem
in the parent reduction of A162657. -/

theorem OMA.solution : OMA.R_oeis_a162657_R1_H2_R1.H2 :=
  OMA.R_oeis_a162657_R1.sigma_eq
