import OMAReductions.R_mo_435208_R1_H1_R1

-- Step mo-435208.R1.H1.R1.H2
-- Credit: @Cameron-Lyons

theorem OMA.solution : OMA.R_mo_435208_R1_H1_R1.H2 := by
  intro n hnsq
  by_contra hno
  push Not at hno
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hnsq ⟨0, by simp⟩
  have heven : ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
    intro p hp
    exact Nat.not_odd_iff_even.mp (hno p (Nat.prime_of_mem_primeFactors hp))
  apply hnsq
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.factorization_prod_pow_eq_self hn0
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hprod.symm
    _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul]
      congr 1
      obtain ⟨k, hk⟩ := heven p hp
      omega
    _ = (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)) ^ 2 := by
      rw [Finset.prod_pow]
    _ = (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)) *
        (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)) := by
      rw [pow_two]
