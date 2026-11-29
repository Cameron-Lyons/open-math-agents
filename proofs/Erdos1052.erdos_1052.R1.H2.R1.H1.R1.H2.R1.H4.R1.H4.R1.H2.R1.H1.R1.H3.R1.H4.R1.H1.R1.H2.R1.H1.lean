import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

private theorem binaryPower {p : ℕ} (x : ZMod p) (n : ℕ) :
    x^n = npowBinRec n x := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ,npowBinRec_succ,ih]

/-- Lucas certificates use the complete factorization of p-1. -/
private theorem certify (p g : ℕ) (f : List (ℕ × ℕ))
    (prod : p-1 = (f.map (fun z => z.1^z.2)).prod)
    (primes : ∀ z ∈ f, Nat.Prime z.1)
    (power : npowBinRec (p-1) (g : ZMod p) = 1)
    (tests : ∀ z ∈ f, npowBinRec ((p-1)/z.1) (g : ZMod p) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · rwa [binaryPower]
  intro q hq hd
  rw [prod] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have eq := (Nat.prime_dvd_prime_iff_eq hq (primes z hz)).mp (hq.dvd_of_dvd_pow hqx)
  rw [eq,binaryPower]
  exact tests z hz

-- The prime q divides 19^8192 + 1, and its successor supplies a second factor of five.
private theorem witness_prime : Nat.Prime 9509784532697089 := by
  apply certify 9509784532697089 31 [(2,14), (3,5), (191,1), (631,1), (19819,1)]
    (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem witness_dvd : 9509784532697089 ∣ 19 ^ 8192 + 1 :=
  Nat.dvd_of_mod_eq_zero (by decide +kernel)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1 (ud_pow_add_one_dvd ledger5_kill)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS he ha _ _ _ _ _ _ _
  have repeated := (hS 19).mpr rfl
  have h19 : 19 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨repeated.1, (dvd_pow_self 19 (by decide : 2 ≠ 0)).trans repeated.2.2, hn.2.ne'⟩
  have hq := witness_dvd.trans (ud_pow_add_one_dvd (K := 8192) hn h19 he)
  exact (ledger5_kill hn hS (by decide) ha witness_prime hq (by decide) (by decide)).elim
