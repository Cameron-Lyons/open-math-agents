import OMAReductions.R_oeis_a284760_R2_H2_R1

-- Step oeis-a284760.R2.H2.R1.H2: hypothesis H2 of reduction oeis-a284760.R2.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ n : ℕ, Odd n → (n^4 ∣ ∑ i ∈ Ico 1 n, i^(n-2) ↔ n^2 ∣ (bernoulli (n-3)).num.natAbs)

theorem OMA.solution : OMA.R_oeis_a284760_R2_H2_R1.H2 :=
  fun _ hon => OMA.QuarticIff284760.original_iff hon
