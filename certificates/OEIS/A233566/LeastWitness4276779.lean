import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum.Prime

/-! The least prime witness for the input 4,276,779 in Sun's second conjecture.
Each rejected prime has a checked proper divisor. The primality of the successful
value uses the Lucas certificate method from the project's Pixelstorm44 reduction. -/
namespace TotientWitnessRecord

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


private theorem prime_122011 : Nat.Prime 122011 := by
  apply certify 122011 2 [(2,1), (3,1), (5,1), (7,2), (83,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_16431221371 : Nat.Prime 16431221371 := by
  apply certify 16431221371 2 [(2,1), (3,1), (5,1), (67,2), (122011,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_122011

private theorem prime_953010839519 : Nat.Prime 953010839519 := by
  apply certify 953010839519 7 [(2,1), (29,1), (16431221371,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_16431221371

private def phi (m : ℕ) : ℕ :=
  (m / ∏ q ∈ m.primeFactors, q) * ∏ q ∈ m.primeFactors, (q-1)

private def value (p : ℕ) : ℕ := p^2 * phi (4276779-p) - 1

private theorem value_eq (p : ℕ) : value p = p^2 * (4276779-p).totient - 1 := by
  simp only [value, phi, ← Nat.totient_eq_div_primeFactors_mul]

private def divisors : Array ℕ := #[
  0, 0, 13, 19, 0, 3, 0, 5, 0, 0, 0, 3, 0, 5, 0, 0, 0, 13, 0, 7, 0, 0,
  0, 157, 0, 0, 0, 0, 0, 151, 0, 19, 0, 0, 0, 0, 0, 10867, 0, 0, 0, 157, 0, 379,
  0, 0, 0, 5, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2423, 0, 3, 0, 0, 0, 0,
  0, 7, 0, 0, 0, 23, 0, 101, 0, 0, 0, 0, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0,
  0, 449, 0, 0, 0, 0, 0, 0, 0, 827, 0, 0, 0, 5, 0, 7, 0, 0, 0, 61, 0, 53,
  0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53, 0, 0, 0, 3,
  0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 7, 0, 0,
  0, 0, 0, 61, 0, 0, 0, 0, 0, 5, 0, 0, 0, 19, 0, 0, 0, 0, 0, 7, 0, 0,
  0, 0, 0, 11, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 3,
  0, 9293, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5051, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 53, 0, 0, 0, 5, 0, 32009, 0, 0, 0, 11321, 0, 0, 0, 0, 0, 157, 0, 17,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 13,
  0, 0, 0, 0, 0, 31657, 0, 166669, 0, 0, 0, 0, 0, 47, 0, 0, 0, 3, 0, 983, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3,
  0, 0, 0, 7, 0, 229, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 3, 0, 0, 0, 0, 0, 98639, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79, 0, 7, 0, 0,
  0, 11, 0, 0, 0, 0, 0, 2251, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 5,
  0, 0, 0, 0, 0, 3, 0, 0, 0, 17, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0,
  0, 109, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 11, 0, 0, 0, 0, 0, 59,
  0, 0, 0, 67, 0, 0, 0, 0, 0, 143333, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 5,
  0, 941, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0,
  0, 0, 0, 17, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 67, 0, 0,
  0, 0, 0, 809, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 19, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 43, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 137, 0, 0, 0, 0, 0, 7, 0, 31,
  0, 0, 0, 0, 0, 227, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3,
  0, 0, 0, 0, 0, 61, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 181, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 283, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 23, 0, 3, 0, 0, 0, 5, 0, 0, 0, 0, 0, 40787, 0, 0, 0, 0, 0, 13,
  0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 31, 0, 0, 0, 0,
  0, 41, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0, 0,
  0, 0, 0, 0, 0, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 523, 0, 0, 0, 0, 0, 0,
  0, 877, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 73, 0, 0, 0, 103, 0, 0, 0, 0,
  0, 0, 0, 7, 0, 0, 0, 0, 0, 3, 0, 0, 0, 291199, 0, 0, 0, 0, 0, 0, 0, 7,
  0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 5, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3, 0, 13, 0, 0, 0, 142061, 0]

private def rejected (p : ℕ) : Bool :=
  let d := divisors[p]?.getD 0
  decide (2 ≤ d ∧ d < value p ∧ d ∣ value p)

set_option maxRecDepth 8192 in
private theorem checked : (List.range 829).all (fun p => !decide p.Prime || rejected p) = true := by
  decide +kernel

theorem least_witness :
    Nat.Prime 829 ∧ Nat.Prime (829^2 * (4276779-829).totient - 1) ∧
    ∀ p < 829, p.Prime → ¬ Nat.Prime (p^2 * (4276779-p).totient - 1) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [← value_eq, show value 829 = 953010839519 by decide +kernel]
    exact prime_953010839519
  · intro p hp pp
    have ok := List.all_eq_true.mp checked p (List.mem_range.mpr hp)
    have h := (show 2 ≤ (divisors[p]?.getD 0) ∧ (divisors[p]?.getD 0) < value p ∧
        (divisors[p]?.getD 0) ∣ value p by simpa [pp,rejected] using ok)
    rw [← value_eq]
    exact Nat.not_prime_of_dvd_of_lt h.2.2 h.1 h.2.1

end TotientWitnessRecord
#print axioms TotientWitnessRecord.least_witness
