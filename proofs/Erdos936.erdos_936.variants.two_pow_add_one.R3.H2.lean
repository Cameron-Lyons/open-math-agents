import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3

/-!
# Proof of Erdos936.erdos_936.variants.two_pow_add_one.R3.H2

For any positive powerful natural number `c`, every prime factor `p` of `c` divides `c` to
exponent at least `2`, so `(∏ p ∈ c.primeFactors, p) ^ 2 ∣ c`.
-/

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3.H2 := by
  intro c hc hpow
  rw [← Finset.prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hc.ne']
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ^ 2 ∣ c := hpow p hp
  have hle : 2 ≤ c.factorization p :=
    (hp_prime.pow_dvd_iff_le_factorization hc.ne').mp hp2
  exact Nat.pow_dvd_pow p hle
