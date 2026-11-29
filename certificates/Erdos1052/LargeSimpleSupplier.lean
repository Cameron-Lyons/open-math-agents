import OMAReductions.R_Erdos1052_erdos_1052_R2

namespace UnitarySupply
open Finset
open OMA.R_Erdos1052_erdos_1052_R2

/-- A set of distinct odd suppliers cannot provide k copies of an odd prime
q with all shifted primes strictly below 2qk when k ≤ q. -/
theorem large_supplier (S : Finset ℕ) (q k : ℕ) (hq : q.Prime) (hodd : q ≠ 2)
    (hk : 0 < k) (hsmall : k ≤ q)
    (shifts : ∀ s ∈ S, Odd s ∧ q ∣ s+1)
    (budget : k ≤ ∑ s ∈ S, (s+1).factorization q) :
    ∃ s ∈ S, 2*q*k ≤ s+1 := by
  classical
  by_contra! short
  let j (s : ℕ) := (s+1)/(2*q)
  have h2q : 0 < 2*q := Nat.mul_pos (by decide) hq.pos
  have factor (s : ℕ) (hs : s ∈ S) : 2*q*j s = s+1 := by
    have ⟨ho,hd⟩ := shifts s hs
    have he : 2 ∣ s+1 := by obtain ⟨a,ha⟩ := ho; exact ⟨a+1, by omega⟩
    have hd' := (hq.odd_of_ne_two hodd).coprime_two_left.mul_dvd_of_dvd_of_dvd he hd
    exact (Nat.mul_div_cancel' hd')
  have jp (s : ℕ) (hs : s ∈ S) : 0 < j s := by
    by_contra! hz
    have he := factor s hs
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at he
    omega
  have jl (s : ℕ) (hs : s ∈ S) : j s < k := by
    apply (Nat.mul_lt_mul_left h2q).mp
    rw [factor s hs]
    exact short s hs
  have hq3 : 2 < q := by have := hq.two_le; omega
  have val (s : ℕ) (hs : s ∈ S) : (s+1).factorization q = 1 := by
    rw [← factor s hs, Nat.factorization_mul h2q.ne' (jp s hs).ne',
      Nat.factorization_mul (by decide : 2 ≠ 0) hq.ne_zero]
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_lt hq3,
      hq.factorization_self, Nat.factorization_eq_zero_of_lt (lt_of_lt_of_le (jl s hs) hsmall)]
  have hcard : S.card ≤ ((range k).erase 0).card := by
    apply card_le_card_of_injOn j
    · intro s hs
      exact mem_erase.mpr ⟨(jp s hs).ne', mem_range.mpr (jl s hs)⟩
    · intro s hs t ht he
      have eq := congrArg (fun u => 2*q*u) he
      change 2*q*j s = 2*q*j t at eq
      rw [factor s hs, factor t ht] at eq
      omega
  have htotal : (∑ s ∈ S, (s+1).factorization q) = S.card := by
    calc _ = ∑ s ∈ S, 1 := sum_congr rfl val
         _ = _ := by simp
  rw [card_erase_of_mem (mem_range.mpr hk), card_range] at hcard
  omega

/-- Suppose every prime-power shift contributing q comes from a simple odd
prime. At least one contributing prime s satisfies s+1 ≥ 2q min(v_q(n),q). -/
theorem unitary_large_simple_supplier {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hqmem : q ∈ n.primeFactors) (hqodd : q ≠ 2)
    (simple : ∀ s ∈ n.primeFactors, q ∣ 1 + s ^ n.factorization s →
      s ≠ 2 ∧ n.factorization s = 1) :
    ∃ s ∈ n.primeFactors, n.factorization s = 1 ∧ q ∣ s+1 ∧
      2*q*min (n.factorization q) q ≤ s+1 := by
  classical
  obtain ⟨hnpos, heq⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at heq
  have hq := Nat.prime_of_mem_primeFactors hqmem
  have hq3 : 2 < q := by have := hq.two_le; omega
  have hd := Nat.dvd_of_mem_primeFactors hqmem
  have ep := hq.factorization_pos_of_dvd hnpos.ne' hd
  let S := n.primeFactors.filter fun s => q ∣ 1+s^n.factorization s
  have good (s : ℕ) (hs : s ∈ S) : Odd s ∧ q ∣ s+1 ∧ n.factorization s = 1 := by
    obtain ⟨hm,hd⟩ := mem_filter.mp hs
    obtain ⟨ho,he⟩ := simple s hm hd
    exact ⟨(Nat.prime_of_mem_primeFactors hm).odd_of_ne_two ho, by simpa [he,Nat.add_comm] using hd, he⟩
  have total : (∑ s ∈ n.primeFactors, (1+s^n.factorization s).factorization q) = n.factorization q := by
    rw [← Nat.factorization_prod_apply (fun s _ => by omega), heq,
      Nat.factorization_mul (by decide : 2 ≠ 0) hnpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_lt hq3, Nat.zero_add]
  have mass : (∑ s ∈ S, (s+1).factorization q) = n.factorization q := by
    rw [← total]
    calc _ = ∑ s ∈ S, (1+s^n.factorization s).factorization q := by
                  apply sum_congr rfl
                  intro s hs
                  simp [(good s hs).2.2,Nat.add_comm]
         _ = _ := by
           apply sum_subset (filter_subset _ _)
           intro s hs hnS
           exact Nat.factorization_eq_zero_of_not_dvd (fun h => hnS (mem_filter.mpr ⟨hs,h⟩))
  obtain ⟨s,hs,large⟩ := large_supplier S q (min (n.factorization q) q) hq hqodd
    (lt_min ep hq.pos) (min_le_right _ _) (fun s hs => ⟨(good s hs).1,(good s hs).2.1⟩)
    (by rw [mass]; exact min_le_left _ _)
  exact ⟨s, (mem_filter.mp hs).1, (good s hs).2.2, (good s hs).2.1, large⟩

end UnitarySupply

#print axioms UnitarySupply.unitary_large_simple_supplier
