import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LucasPrimality

/-! A width-seven aligned window for Erdős 396 in which the endpoint plus one is a square.
The proof verifies each prime factor and its required high base-p digits, then determines
the exact number of consecutive factors dividing the central binomial coefficient.
The Lucas primality checks follow the method used by Pixelstorm44 on this project. -/

namespace AlignedWidthSeven
open Finset

def tall (p n : ℕ) :=
  ((Icc 1 (Nat.log p (2*n))).filter (fun j => p ≤ 2*((n / p^(j-1)) % p))).card

lemma verify_row {k n i p : ℕ} (row : List (ℕ × ℕ))
    (prod : n-i = (row.map (fun z => z.1^z.2)).prod)
    (checked : ∀ z ∈ row, z.1.Prime ∧ (k < z.1 →
      ¬ z.1^(z.2+1) ∣ n-i ∧ z.2 ≤ tall z.1 n))
    (hi : i < n) (hp : p.Prime) (hk : k < p) (hd : p ∣ n-i) :
    padicValNat p (n-i) ≤ tall p n := by
  rw [prod] at hd
  obtain ⟨x, hx, hd⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hq, cert⟩ := checked z hz
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  obtain ⟨hn, hc⟩ := cert hk
  apply le_trans _ hc
  by_contra! h
  rw [← Nat.factorization_def _ hq] at h
  exact hn ((hq.pow_dvd_iff_le_factorization (by omega : n-i ≠ 0)).2 h)


lemma enough_positions {n p v : ℕ} (hp : p.Prime) (J : Finset ℕ)
    (hc : v ≤ J.card)
    (hj : ∀ j ∈ J, 1 ≤ j ∧ p^j ≤ 2*n ∧ p ≤ 2*((n / p^(j-1)) % p)) :
    v ≤ tall p n := by
  refine hc.trans (Finset.card_le_card ?_)
  intro j h
  obtain ⟨h1,h2,h3⟩ := hj j h
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,Nat.le_log_of_pow_le hp.one_lt h2⟩,h3⟩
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


private theorem prime_183373 : Nat.Prime 183373 := by
  apply certify 183373 2 [(2,2), (3,1), (7,1), (37,1), (59,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_2153 : Nat.Prime 2153 := by
  apply certify 2153 3 [(2,3), (269,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_12919 : Nat.Prime 12919 := by
  apply certify 12919 6 [(2,1), (3,1), (2153,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_2153

private theorem prime_8500703 : Nat.Prime 8500703 := by
  apply certify 8500703 5 [(2,1), (7,1), (47,1), (12919,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_12919

private theorem prime_17001407 : Nat.Prime 17001407 := by
  apply certify 17001407 5 [(2,1), (8500703,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_8500703

private theorem prime_28603 : Nat.Prime 28603 := by
  apply certify 28603 2 [(2,1), (3,2), (7,1), (227,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1669 : Nat.Prime 1669 := by
  apply certify 1669 2 [(2,2), (3,1), (139,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_3361367 : Nat.Prime 3361367 := by
  apply certify 3361367 5 [(2,1), (19,1), (53,1), (1669,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_1669

private theorem prime_200943426829091 : Nat.Prime 200943426829091 := by
  apply certify 200943426829091 2 [(2,1), (5,1), (11,1), (19,1), (28603,1), (3361367,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_28603
  · exact prime_3361367

private theorem prime_1993 : Nat.Prime 1993 := by
  apply certify 1993 5 [(2,3), (3,1), (83,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_4391 : Nat.Prime 4391 := by
  apply certify 4391 14 [(2,1), (5,1), (439,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1667 : Nat.Prime 1667 := by
  apply certify 1667 2 [(2,1), (7,2), (17,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_11715677 : Nat.Prime 11715677 := by
  apply certify 11715677 2 [(2,2), (7,1), (251,1), (1667,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_1667

private theorem prime_93725417 : Nat.Prime 93725417 := by
  apply certify 93725417 3 [(2,3), (11715677,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_11715677

private theorem prime_2161 : Nat.Prime 2161 := by
  apply certify 2161 23 [(2,4), (3,3), (5,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_21611 : Nat.Prime 21611 := by
  apply certify 21611 2 [(2,1), (5,1), (2161,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_2161

private theorem prime_43223 : Nat.Prime 43223 := by
  apply certify 43223 5 [(2,1), (21611,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_21611

private theorem prime_5186761 : Nat.Prime 5186761 := by
  apply certify 5186761 11 [(2,3), (3,1), (5,1), (43223,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_43223

private theorem prime_949727059667 : Nat.Prime 949727059667 := by
  apply certify 949727059667 2 [(2,1), (7,1), (11,1), (29,1), (41,1), (5186761,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_5186761

private theorem prime_53184715341353 : Nat.Prime 53184715341353 := by
  apply certify 53184715341353 3 [(2,3), (7,1), (949727059667,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_949727059667

private theorem prime_2978344059115769 : Nat.Prime 2978344059115769 := by
  apply certify 2978344059115769 6 [(2,3), (7,1), (53184715341353,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_53184715341353

private theorem prime_6359 : Nat.Prime 6359 := by
  apply certify 6359 13 [(2,1), (11,1), (17,2)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_6803 : Nat.Prime 6803 := by
  apply certify 6803 2 [(2,1), (19,1), (179,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_15061 : Nat.Prime 15061 := by
  apply certify 15061 2 [(2,2), (3,1), (5,1), (251,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_165550513 : Nat.Prime 165550513 := by
  apply certify 165550513 5 [(2,4), (3,1), (229,1), (15061,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_15061

private theorem prime_1093 : Nat.Prime 1093 := by
  apply certify 1093 5 [(2,2), (3,1), (7,1), (13,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_17489 : Nat.Prime 17489 := by
  apply certify 17489 3 [(2,4), (1093,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_1093

private theorem prime_32879321 : Nat.Prime 32879321 := by
  apply certify 32879321 3 [(2,3), (5,1), (47,1), (17489,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_17489

private theorem prime_65758643 : Nat.Prime 65758643 := by
  apply certify 65758643 2 [(2,1), (32879321,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_32879321

private theorem prime_2739768101953 : Nat.Prime 2739768101953 := by
  apply certify 2739768101953 5 [(2,6), (3,1), (7,1), (31,1), (65758643,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_65758643

private theorem prime_874009 : Nat.Prime 874009 := by
  apply certify 874009 7 [(2,3), (3,2), (61,1), (199,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_23858587 : Nat.Prime 23858587 := by
  apply certify 23858587 3 [(2,1), (3,2), (53,1), (89,1), (281,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_4409 : Nat.Prime 4409 := by
  apply certify 4409 3 [(2,3), (19,1), (29,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1279 : Nat.Prime 1279 := by
  apply certify 1279 3 [(2,1), (3,2), (71,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_7663769 : Nat.Prime 7663769 := by
  apply certify 7663769 3 [(2,3), (7,1), (107,1), (1279,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_1279

private theorem prime_6774771797 : Nat.Prime 6774771797 := by
  apply certify 6774771797 2 [(2,2), (13,1), (17,1), (7663769,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_7663769

private theorem prime_1249 : Nat.Prime 1249 := by
  apply certify 1249 7 [(2,5), (3,1), (13,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1641751 : Nat.Prime 1641751 := by
  apply certify 1641751 3 [(2,1), (3,1), (5,3), (11,1), (199,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_91079 : Nat.Prime 91079 := by
  apply certify 91079 7 [(2,1), (13,1), (31,1), (113,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_182159 : Nat.Prime 182159 := by
  apply certify 182159 19 [(2,1), (91079,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_91079

private theorem prime_1457273 : Nat.Prime 1457273 := by
  apply certify 1457273 3 [(2,3), (182159,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_182159

private theorem prime_160300031 : Nat.Prime 160300031 := by
  apply certify 160300031 17 [(2,1), (5,1), (11,1), (1457273,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_1457273

private theorem prime_638364416451611 : Nat.Prime 638364416451611 := by
  apply certify 638364416451611 6 [(2,1), (5,1), (37,1), (47,1), (229,1), (160300031,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_160300031

private theorem prime_150767 : Nat.Prime 150767 := by
  apply certify 150767 5 [(2,1), (7,1), (11,2), (89,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_173713 : Nat.Prime 173713 := by
  apply certify 173713 5 [(2,4), (3,1), (7,1), (11,1), (47,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1291 : Nat.Prime 1291 := by
  apply certify 1291 2 [(2,1), (3,1), (5,1), (43,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_229799 : Nat.Prime 229799 := by
  apply certify 229799 11 [(2,1), (89,1), (1291,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_1291

private theorem prime_574433 : Nat.Prime 574433 := by
  apply certify 574433 3 [(2,5), (29,1), (619,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_13332589931 : Nat.Prime 13332589931 := by
  apply certify 13332589931 6 [(2,1), (5,1), (11,1), (211,1), (574433,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_574433

private theorem prime_3146491223717 : Nat.Prime 3146491223717 := by
  apply certify 3146491223717 2 [(2,2), (59,1), (13332589931,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_13332589931

private theorem prime_1459 : Nat.Prime 1459 := by
  apply certify 1459 3 [(2,1), (3,6)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_71707 : Nat.Prime 71707 := by
  apply certify 71707 2 [(2,1), (3,1), (17,1), (19,1), (37,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_82889 : Nat.Prime 82889 := by
  apply certify 82889 3 [(2,3), (13,1), (797,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1997 : Nat.Prime 1997 := by
  apply certify 1997 2 [(2,2), (499,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1513727 : Nat.Prime 1513727 := by
  apply certify 1513727 5 [(2,1), (379,1), (1997,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_1997

private theorem prime_27487 : Nat.Prime 27487 := by
  apply certify 27487 3 [(2,1), (3,3), (509,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_42879721 : Nat.Prime 42879721 := by
  apply certify 42879721 7 [(2,3), (3,1), (5,1), (13,1), (27487,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_27487

private theorem prime_53170854041 : Nat.Prime 53170854041 := by
  apply certify 53170854041 3 [(2,3), (5,1), (31,1), (42879721,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_42879721

private theorem prime_1327 : Nat.Prime 1327 := by
  apply certify 1327 3 [(2,1), (3,1), (13,1), (17,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_91513 : Nat.Prime 91513 := by
  apply certify 91513 10 [(2,3), (3,2), (31,1), (41,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_9419 : Nat.Prime 9419 := by
  apply certify 9419 2 [(2,1), (17,1), (277,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_138181 : Nat.Prime 138181 := by
  apply certify 138181 2 [(2,2), (3,1), (5,1), (7,2), (47,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_18221375747 : Nat.Prime 18221375747 := by
  apply certify 18221375747 2 [(2,1), (7,1), (9419,1), (138181,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_9419
  · exact prime_138181

private theorem prime_191251559840513 : Nat.Prime 191251559840513 := by
  apply certify 191251559840513 3 [(2,8), (41,1), (18221375747,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_18221375747

theorem square_width7 :
    ∃ n : ℕ, n+1 = 2210377695120000^2 ∧ 7 < n ∧
      (∀ p : ℕ, p.Prime → p ≤ 7 → p^(7+1) ∣ n+1) ∧
      (∀ p : ℕ, p.Prime → 7 < p → ∀ i : ℕ, i ≤ 7 → p ∣ n-i →
        padicValNat p (n-i) ≤ tall p n) := by
  refine ⟨4885769555084003671814399999999, by decide, by decide, ?_, ?_⟩
  · intro p hp hpk
    interval_cases p <;> first | decide | norm_num at hp
  · intro p hp hpk i hi hd
    interval_cases i
    · apply verify_row (k:=7) (n:=4885769555084003671814399999999) (i:=0) [(709,1), (183373,1), (17001407,1), (11,1), (200943426829091,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=709) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_183373, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=183373) prime_183373 {2} (by decide) (by decide)
      · refine ⟨prime_17001407, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=17001407) prime_17001407 {3} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=11) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_200943426829091, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=200943426829091) prime_200943426829091 {2} (by decide) (by decide)
    · apply verify_row (k:=7) (n:=4885769555084003671814399999999) (i:=1) [(2,1), (1993,1), (4391,1), (93725417,1), (2978344059115769,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨prime_1993, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1993) prime_1993 {2} (by decide) (by decide)
      · refine ⟨prime_4391, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=4391) prime_4391 {3} (by decide) (by decide)
      · refine ⟨prime_93725417, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=93725417) prime_93725417 {3} (by decide) (by decide)
      · refine ⟨prime_2978344059115769, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=2978344059115769) prime_2978344059115769 {2} (by decide) (by decide)
    · apply verify_row (k:=7) (n:=4885769555084003671814399999999) (i:=2) [(3,1), (83,1), (6359,1), (6803,1), (165550513,1), (2739768101953,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=83) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_6359, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=6359) prime_6359 {2} (by decide) (by decide)
      · refine ⟨prime_6803, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=6803) prime_6803 {2} (by decide) (by decide)
      · refine ⟨prime_165550513, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=165550513) prime_165550513 {3} (by decide) (by decide)
      · refine ⟨prime_2739768101953, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=2739768101953) prime_2739768101953 {2} (by decide) (by decide)
    · apply verify_row (k:=7) (n:=4885769555084003671814399999999) (i:=3) [(2,2), (53,1), (874009,1), (23858587,1), (37,1), (4409,1), (6774771797,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=53) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_874009, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=874009) prime_874009 {3} (by decide) (by decide)
      · refine ⟨prime_23858587, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=23858587) prime_23858587 {2} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=37) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_4409, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=4409) prime_4409 {2} (by decide) (by decide)
      · refine ⟨prime_6774771797, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=6774771797) prime_6774771797 {2} (by decide) (by decide)
    · apply verify_row (k:=7) (n:=4885769555084003671814399999999) (i:=4) [(5,1), (19,1), (101,1), (389,1), (1249,1), (1641751,1), (638364416451611,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=19) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=101) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=389) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_1249, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1249) prime_1249 {2} (by decide) (by decide)
      · refine ⟨prime_1641751, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1641751) prime_1641751 {3} (by decide) (by decide)
      · refine ⟨prime_638364416451611, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=638364416451611) prime_638364416451611 {2} (by decide) (by decide)
    · apply verify_row (k:=7) (n:=4885769555084003671814399999999) (i:=5) [(2,1), (3,1), (43,1), (150767,1), (173713,1), (229799,1), (3146491223717,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=43) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_150767, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=150767) prime_150767 {3} (by decide) (by decide)
      · refine ⟨prime_173713, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=173713) prime_173713 {5} (by decide) (by decide)
      · refine ⟨prime_229799, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=229799) prime_229799 {2} (by decide) (by decide)
      · refine ⟨prime_3146491223717, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=3146491223717) prime_3146491223717 {2} (by decide) (by decide)
    · apply verify_row (k:=7) (n:=4885769555084003671814399999999) (i:=6) [(7,1), (1459,1), (71707,1), (82889,1), (1513727,1), (53170854041,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨prime_1459, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1459) prime_1459 {4} (by decide) (by decide)
      · refine ⟨prime_71707, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=71707) prime_71707 {2} (by decide) (by decide)
      · refine ⟨prime_82889, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=82889) prime_82889 {3} (by decide) (by decide)
      · refine ⟨prime_1513727, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1513727) prime_1513727 {4} (by decide) (by decide)
      · refine ⟨prime_53170854041, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=53170854041) prime_53170854041 {2} (by decide) (by decide)
    · apply verify_row (k:=7) (n:=4885769555084003671814399999999) (i:=7) [(2,3), (89,1), (359,1), (823,1), (1327,1), (91513,1), (191251559840513,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=89) (by norm_num) {10} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=359) (by norm_num) {3} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=823) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_1327, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1327) prime_1327 {2} (by decide) (by decide)
      · refine ⟨prime_91513, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=91513) prime_91513 {3} (by decide) (by decide)
      · refine ⟨prime_191251559840513, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=191251559840513) prime_191251559840513 {2} (by decide) (by decide)

theorem width7 :
    ∃ n : ℕ, 7 < n ∧
      (∀ p : ℕ, p.Prime → p ≤ 7 → p^(7+1) ∣ n+1) ∧
      (∀ p : ℕ, p.Prime → 7 < p → ∀ i : ℕ, i ≤ 7 → p ∣ n-i →
        padicValNat p (n-i) ≤ tall p n) := by
  obtain ⟨n, _, h⟩ := square_width7
  exact ⟨n, h⟩

private theorem prime_37591 : Nat.Prime 37591 := by
  apply certify 37591 6 [(2, 1), (3, 1), (5, 1), (7, 1), (179, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_50741 : Nat.Prime 50741 := by
  apply certify 50741 2 [(2, 2), (5, 1), (43, 1), (59, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_3957799 : Nat.Prime 3957799 := by
  apply certify 3957799 6 [(2, 1), (3, 1), (13, 1), (50741, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_50741

private theorem prime_13901 : Nat.Prime 13901 := by
  apply certify 13901 2 [(2, 2), (5, 2), (139, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_31027033 : Nat.Prime 31027033 := by
  apply certify 31027033 10 [(2, 3), (3, 2), (31, 1), (13901, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_13901

private theorem prime_186162199 : Nat.Prime 186162199 := by
  apply certify 186162199 3 [(2, 1), (3, 1), (31027033, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_31027033

private theorem prime_23371 : Nat.Prime 23371 := by
  apply certify 23371 2 [(2, 1), (3, 1), (5, 1), (19, 1), (41, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_2243617 : Nat.Prime 2243617 := by
  apply certify 2243617 5 [(2, 5), (3, 1), (23371, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_23371

private theorem prime_53846809 : Nat.Prime 53846809 := by
  apply certify 53846809 17 [(2, 3), (3, 1), (2243617, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_2243617

private theorem prime_1507710653 : Nat.Prime 1507710653 := by
  apply certify 1507710653 2 [(2, 2), (7, 1), (53846809, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_53846809

private theorem prime_95791 : Nat.Prime 95791 := by
  apply certify 95791 3 [(2, 1), (3, 1), (5, 1), (31, 1), (103, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1423 : Nat.Prime 1423 := by
  apply certify 1423 3 [(2, 1), (3, 2), (79, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_8539 : Nat.Prime 8539 := by
  apply certify 8539 2 [(2, 1), (3, 1), (1423, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_1423

private theorem prime_34157 : Nat.Prime 34157 := by
  apply certify 34157 2 [(2, 2), (8539, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_8539

private theorem prime_819769 : Nat.Prime 819769 := by
  apply certify 819769 7 [(2, 3), (3, 1), (34157, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_34157

private theorem prime_2851 : Nat.Prime 2851 := by
  apply certify 2851 2 [(2, 1), (3, 1), (5, 2), (19, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_4028405981 : Nat.Prime 4028405981 := by
  apply certify 4028405981 2 [(2, 2), (5, 1), (31, 1), (43, 1), (53, 1), (2851, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_2851

private theorem prime_570180582550741 : Nat.Prime 570180582550741 := by
  apply certify 570180582550741 6 [(2, 2), (3, 1), (5, 1), (7, 1), (337, 1), (4028405981, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_4028405981

private theorem prime_15760546951883882812304516129 : Nat.Prime 15760546951883882812304516129 := by
  apply certify 15760546951883882812304516129 3 [(2, 5), (11, 1), (95791, 1), (819769, 1), (570180582550741, 1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_95791
  · exact prime_819769
  · exact prime_570180582550741

/-- A finite list of carries in n+n gives a lower bound on the binomial valuation. -/
private theorem carries {n p e : ℕ} (hp : p.Prime) (js : Finset ℕ) (hc : e ≤ js.card)
    (hj : ∀ j ∈ js, 1 ≤ j ∧ p^j ≤ n+n ∧ p^j ≤ n % p^j + n % p^j) :
    e ≤ (Nat.centralBinom n).factorization p := by
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply hc.trans (Finset.card_le_card ?_)
  intro j h
  obtain ⟨h1, h2, h3⟩ := hj j h
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨h1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt h2)⟩, h3⟩

private theorem from_prime_powers {n d : ℕ} (f : List (ℕ × ℕ)) (hd : d ≠ 0)
    (hprod : d = (f.map (fun z => z.1^z.2)).prod)
    (h : ∀ z ∈ f, z.1.Prime ∧ ¬ z.1^(z.2+1) ∣ d ∧ z.2 ≤ (Nat.centralBinom n).factorization z.1) :
    d ∣ Nat.centralBinom n := by
  apply (Nat.factorization_prime_le_iff_dvd hd (Nat.centralBinom_ne_zero n)).mp
  intro p hp
  by_cases hpd : p ∣ d
  · rw [hprod] at hpd
    obtain ⟨x, hx, hxpd⟩ := (Prime.dvd_prod_iff hp.prime).mp hpd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hzp, hn, hc⟩ := h z hz
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hzp).mp (hp.dvd_of_dvd_pow hxpd)
    apply le_trans _ hc
    by_contra! hlt
    exact hn ((hzp.pow_dvd_iff_le_factorization hd).2 hlt)
  · simp [Nat.factorization_eq_zero_of_not_dvd hpd]

/-- At this square endpoint the nine factors through n−8 divide the central binomial coefficient. -/
theorem nine_factors_dvd : Nat.descFactorial 4885769555084003671814399999999 9 ∣ Nat.centralBinom 4885769555084003671814399999999 := by
  apply from_prime_powers [(2,7), (3,4), (5,1), (7,1), (11,1), (13,1), (19,1), (37,1), (43,1), (53,1), (83,1), (89,1), (101,1), (359,1), (389,1), (709,1), (823,1), (1249,1), (1327,1), (1459,1), (1993,1), (4391,1), (4409,1), (6359,1), (6803,1), (37591,1), (71707,1), (82889,1), (91513,1), (150767,1), (173713,1), (183373,1), (229799,1), (874009,1), (1513727,1), (1641751,1), (3957799,1), (17001407,1), (23858587,1), (93725417,1), (165550513,1), (186162199,1), (1507710653,1), (6774771797,1), (53170854041,1), (2739768101953,1), (3146491223717,1), (191251559840513,1), (200943426829091,1), (638364416451611,1), (2978344059115769,1)] (by decide) (by decide)
  intro z hz
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=2) (by norm_num) {1, 2, 3, 4, 5, 6, 7} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=3) (by norm_num) {1, 2, 3, 4} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=5) (by norm_num) {1} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=7) (by norm_num) {1} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=11) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=13) (by norm_num) {1} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=19) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=37) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=43) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=53) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=83) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=89) (by norm_num) {10} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=101) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=359) (by norm_num) {3} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=389) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=709) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨(by norm_num), by decide, ?_⟩
    exact carries (p:=823) (by norm_num) {2} (by decide) (by decide)
  · refine ⟨prime_1249, by decide, ?_⟩
    exact carries (p:=1249) prime_1249 {2} (by decide) (by decide)
  · refine ⟨prime_1327, by decide, ?_⟩
    exact carries (p:=1327) prime_1327 {2} (by decide) (by decide)
  · refine ⟨prime_1459, by decide, ?_⟩
    exact carries (p:=1459) prime_1459 {4} (by decide) (by decide)
  · refine ⟨prime_1993, by decide, ?_⟩
    exact carries (p:=1993) prime_1993 {2} (by decide) (by decide)
  · refine ⟨prime_4391, by decide, ?_⟩
    exact carries (p:=4391) prime_4391 {3} (by decide) (by decide)
  · refine ⟨prime_4409, by decide, ?_⟩
    exact carries (p:=4409) prime_4409 {2} (by decide) (by decide)
  · refine ⟨prime_6359, by decide, ?_⟩
    exact carries (p:=6359) prime_6359 {2} (by decide) (by decide)
  · refine ⟨prime_6803, by decide, ?_⟩
    exact carries (p:=6803) prime_6803 {2} (by decide) (by decide)
  · refine ⟨prime_37591, by decide, ?_⟩
    exact carries (p:=37591) prime_37591 {4} (by decide) (by decide)
  · refine ⟨prime_71707, by decide, ?_⟩
    exact carries (p:=71707) prime_71707 {2} (by decide) (by decide)
  · refine ⟨prime_82889, by decide, ?_⟩
    exact carries (p:=82889) prime_82889 {3} (by decide) (by decide)
  · refine ⟨prime_91513, by decide, ?_⟩
    exact carries (p:=91513) prime_91513 {3} (by decide) (by decide)
  · refine ⟨prime_150767, by decide, ?_⟩
    exact carries (p:=150767) prime_150767 {3} (by decide) (by decide)
  · refine ⟨prime_173713, by decide, ?_⟩
    exact carries (p:=173713) prime_173713 {5} (by decide) (by decide)
  · refine ⟨prime_183373, by decide, ?_⟩
    exact carries (p:=183373) prime_183373 {2} (by decide) (by decide)
  · refine ⟨prime_229799, by decide, ?_⟩
    exact carries (p:=229799) prime_229799 {2} (by decide) (by decide)
  · refine ⟨prime_874009, by decide, ?_⟩
    exact carries (p:=874009) prime_874009 {3} (by decide) (by decide)
  · refine ⟨prime_1513727, by decide, ?_⟩
    exact carries (p:=1513727) prime_1513727 {4} (by decide) (by decide)
  · refine ⟨prime_1641751, by decide, ?_⟩
    exact carries (p:=1641751) prime_1641751 {3} (by decide) (by decide)
  · refine ⟨prime_3957799, by decide, ?_⟩
    exact carries (p:=3957799) prime_3957799 {3} (by decide) (by decide)
  · refine ⟨prime_17001407, by decide, ?_⟩
    exact carries (p:=17001407) prime_17001407 {3} (by decide) (by decide)
  · refine ⟨prime_23858587, by decide, ?_⟩
    exact carries (p:=23858587) prime_23858587 {2} (by decide) (by decide)
  · refine ⟨prime_93725417, by decide, ?_⟩
    exact carries (p:=93725417) prime_93725417 {3} (by decide) (by decide)
  · refine ⟨prime_165550513, by decide, ?_⟩
    exact carries (p:=165550513) prime_165550513 {3} (by decide) (by decide)
  · refine ⟨prime_186162199, by decide, ?_⟩
    exact carries (p:=186162199) prime_186162199 {2} (by decide) (by decide)
  · refine ⟨prime_1507710653, by decide, ?_⟩
    exact carries (p:=1507710653) prime_1507710653 {3} (by decide) (by decide)
  · refine ⟨prime_6774771797, by decide, ?_⟩
    exact carries (p:=6774771797) prime_6774771797 {2} (by decide) (by decide)
  · refine ⟨prime_53170854041, by decide, ?_⟩
    exact carries (p:=53170854041) prime_53170854041 {2} (by decide) (by decide)
  · refine ⟨prime_2739768101953, by decide, ?_⟩
    exact carries (p:=2739768101953) prime_2739768101953 {2} (by decide) (by decide)
  · refine ⟨prime_3146491223717, by decide, ?_⟩
    exact carries (p:=3146491223717) prime_3146491223717 {2} (by decide) (by decide)
  · refine ⟨prime_191251559840513, by decide, ?_⟩
    exact carries (p:=191251559840513) prime_191251559840513 {2} (by decide) (by decide)
  · refine ⟨prime_200943426829091, by decide, ?_⟩
    exact carries (p:=200943426829091) prime_200943426829091 {2} (by decide) (by decide)
  · refine ⟨prime_638364416451611, by decide, ?_⟩
    exact carries (p:=638364416451611) prime_638364416451611 {2} (by decide) (by decide)
  · refine ⟨prime_2978344059115769, by decide, ?_⟩
    exact carries (p:=2978344059115769) prime_2978344059115769 {2} (by decide) (by decide)

/-- The tenth factor contributes a prime at which n+n has no base-p carry. -/
theorem ten_factors_not_dvd : ¬ Nat.descFactorial 4885769555084003671814399999999 10 ∣ Nat.centralBinom 4885769555084003671814399999999 := by
  let n : ℕ := 4885769555084003671814399999999
  let p : ℕ := 15760546951883882812304516129
  change ¬ n.descFactorial 10 ∣ n.centralBinom
  have hp : p.Prime := prime_15760546951883882812304516129
  have hq : p ∣ n.descFactorial 10 := by decide
  have hlog : Nat.log p (n+n) < 2 := Nat.log_lt_of_lt_pow' (by decide) (by decide)
  have hzero : n.centralBinom.factorization p = 0 := by
    rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hlog]
    decide
  intro h
  have hpos := (hp.pow_dvd_iff_le_factorization (n.centralBinom_ne_zero)).mp
    (show p^1 ∣ n.centralBinom by simpa using hq.trans h)
  omega

private theorem descFactorial_dvd_later (n : ℕ) {j k : ℕ} (h : j ≤ k) :
    n.descFactorial j ∣ n.descFactorial k := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih =>
    rw [Nat.descFactorial_succ]
    exact ih.trans (dvd_mul_left _ _)

/-- Exactly the first nine consecutive factors can be included at this endpoint. -/
theorem exact_length (k : ℕ) :
    Nat.descFactorial 4885769555084003671814399999999 k ∣
      Nat.centralBinom 4885769555084003671814399999999 ↔ k ≤ 9 := by
  constructor
  · intro h
    by_contra! hk
    exact ten_factors_not_dvd ((descFactorial_dvd_later _ hk).trans h)
  · intro hk
    exact (descFactorial_dvd_later _ hk).trans nine_factors_dvd

end AlignedWidthSeven
#print axioms AlignedWidthSeven.square_width7
#print axioms AlignedWidthSeven.width7
#print axioms AlignedWidthSeven.nine_factors_dvd
#print axioms AlignedWidthSeven.ten_factors_not_dvd
#print axioms AlignedWidthSeven.exact_length
