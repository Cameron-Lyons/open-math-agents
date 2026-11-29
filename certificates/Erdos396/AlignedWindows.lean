import Mathlib
import Mathlib.NumberTheory.LucasPrimality

/-! Exact factor certificates for an aligned window in Erdős 396. -/

namespace WindowWitness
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


private theorem prime_11399 : Nat.Prime 11399 := by
  apply certify 11399 11 [(2,1), (41,1), (139,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_20089 : Nat.Prime 20089 := by
  apply certify 20089 7 [(2,3), (3,4), (31,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_17291 : Nat.Prime 17291 := by
  apply certify 17291 6 [(2,1), (5,1), (7,1), (13,1), (19,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_34583 : Nat.Prime 34583 := by
  apply certify 34583 5 [(2,1), (17291,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_17291

private theorem prime_1063 : Nat.Prime 1063 := by
  apply certify 1063 3 [(2,1), (3,2), (59,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_21013 : Nat.Prime 21013 := by
  apply certify 21013 2 [(2,2), (3,1), (17,1), (103,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_14561 : Nat.Prime 14561 := by
  apply certify 14561 6 [(2,5), (5,1), (7,1), (13,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_29123 : Nat.Prime 29123 := by
  apply certify 29123 2 [(2,1), (14561,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_14561

private theorem prime_4077221 : Nat.Prime 4077221 := by
  apply certify 4077221 2 [(2,2), (5,1), (7,1), (29123,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_29123

private theorem prime_1297 : Nat.Prime 1297 := by
  apply certify 1297 10 [(2,4), (3,4)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_5563 : Nat.Prime 5563 := by
  apply certify 5563 2 [(2,1), (3,3), (103,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_55631 : Nat.Prime 55631 := by
  apply certify 55631 7 [(2,1), (5,1), (5563,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_5563

private theorem prime_111263 : Nat.Prime 111263 := by
  apply certify 111263 5 [(2,1), (55631,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_55631

private theorem prime_222527 : Nat.Prime 222527 := by
  apply certify 222527 5 [(2,1), (111263,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_111263

private theorem prime_3115379 : Nat.Prime 3115379 := by
  apply certify 3115379 2 [(2,1), (7,1), (222527,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_222527

private theorem prime_6230759 : Nat.Prime 6230759 := by
  apply certify 6230759 13 [(2,1), (3115379,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_3115379

private theorem prime_3837133 : Nat.Prime 3837133 := by
  apply certify 3837133 2 [(2,2), (3,4), (13,1), (911,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_15348533 : Nat.Prime 15348533 := by
  apply certify 15348533 2 [(2,2), (3837133,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_3837133

private theorem prime_1381 : Nat.Prime 1381 := by
  apply certify 1381 2 [(2,2), (3,1), (5,1), (23,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_96527 : Nat.Prime 96527 := by
  apply certify 96527 5 [(2,1), (17,2), (167,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_239873 : Nat.Prime 239873 := by
  apply certify 239873 3 [(2,8), (937,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_241981 : Nat.Prime 241981 := by
  apply certify 241981 17 [(2,2), (3,1), (5,1), (37,1), (109,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_2129 : Nat.Prime 2129 := by
  apply certify 2129 3 [(2,4), (7,1), (19,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_499801 : Nat.Prime 499801 := by
  apply certify 499801 23 [(2,3), (3,1), (5,2), (7,2), (17,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1777 : Nat.Prime 1777 := by
  apply certify 1777 5 [(2,4), (3,1), (37,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_230992231 : Nat.Prime 230992231 := by
  apply certify 230992231 3 [(2,1), (3,1), (5,1), (7,1), (619,1), (1777,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_1777

private theorem prime_87473 : Nat.Prime 87473 := by
  apply certify 87473 5 [(2,4), (7,1), (11,1), (71,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_2624191 : Nat.Prime 2624191 := by
  apply certify 2624191 3 [(2,1), (3,1), (5,1), (87473,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_87473

private theorem prime_2741 : Nat.Prime 2741 := by
  apply certify 2741 2 [(2,2), (5,1), (137,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_169943 : Nat.Prime 169943 := by
  apply certify 169943 5 [(2,1), (31,1), (2741,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_2741

private theorem prime_9516809 : Nat.Prime 9516809 := by
  apply certify 9516809 3 [(2,3), (7,1), (169943,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_169943

private theorem prime_1151 : Nat.Prime 1151 := by
  apply certify 1151 17 [(2,1), (5,2), (23,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_10289 : Nat.Prime 10289 := by
  apply certify 10289 3 [(2,4), (643,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_1301 : Nat.Prime 1301 := by
  apply certify 1301 2 [(2,2), (5,2), (13,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_26021 : Nat.Prime 26021 := by
  apply certify 26021 2 [(2,2), (5,1), (1301,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_1301

private theorem prime_156127 : Nat.Prime 156127 := by
  apply certify 156127 3 [(2,1), (3,1), (26021,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_26021

private theorem prime_624509 : Nat.Prime 624509 := by
  apply certify 624509 2 [(2,2), (156127,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_156127

private theorem prime_1249019 : Nat.Prime 1249019 := by
  apply certify 1249019 2 [(2,1), (624509,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_624509

private theorem prime_1217 : Nat.Prime 1217 := by
  apply certify 1217 3 [(2,6), (19,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_30211 : Nat.Prime 30211 := by
  apply certify 30211 2 [(2,1), (3,1), (5,1), (19,1), (53,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_2473 : Nat.Prime 2473 := by
  apply certify 2473 5 [(2,3), (3,1), (103,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_707279 : Nat.Prime 707279 := by
  apply certify 707279 11 [(2,1), (11,1), (13,1), (2473,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_2473

private theorem prime_3257 : Nat.Prime 3257 := by
  apply certify 3257 3 [(2,3), (11,1), (37,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_3499 : Nat.Prime 3499 := by
  apply certify 3499 2 [(2,1), (3,1), (11,1), (53,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_4159 : Nat.Prime 4159 := by
  apply certify 4159 3 [(2,1), (3,3), (7,1), (11,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_124771 : Nat.Prime 124771 := by
  apply certify 124771 10 [(2,1), (3,1), (5,1), (4159,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_4159

private theorem prime_1497253 : Nat.Prime 1497253 := by
  apply certify 1497253 2 [(2,2), (3,1), (124771,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_124771

private theorem prime_14153 : Nat.Prime 14153 := by
  apply certify 14153 3 [(2,3), (29,1), (61,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_3583 : Nat.Prime 3583 := by
  apply certify 3583 3 [(2,1), (3,2), (199,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_57329 : Nat.Prime 57329 := by
  apply certify 57329 3 [(2,4), (3583,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_3583

private theorem prime_114659 : Nat.Prime 114659 := by
  apply certify 114659 2 [(2,1), (57329,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_57329

private theorem prime_332161 : Nat.Prime 332161 := by
  apply certify 332161 13 [(2,7), (3,1), (5,1), (173,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_25244237 : Nat.Prime 25244237 := by
  apply certify 25244237 2 [(2,2), (19,1), (332161,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact prime_332161

private theorem prime_12517 : Nat.Prime 12517 := by
  apply certify 12517 6 [(2,2), (3,1), (7,1), (149,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_50069 : Nat.Prime 50069 := by
  apply certify 50069 2 [(2,2), (12517,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · exact (by norm_num)
  · exact prime_12517

private theorem prime_406561 : Nat.Prime 406561 := by
  apply certify 406561 29 [(2,5), (3,1), (5,1), (7,1), (11,2)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem prime_12074677 : Nat.Prime 12074677 := by
  apply certify 12074677 2 [(2,2), (3,1), (47,1), (79,1), (271,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

theorem width5 :
    ∃ n : ℕ, 5 < n ∧
      (∀ p : ℕ, p.Prime → p ≤ 5 → p^(5+1) ∣ n+1) ∧
      (∀ p : ℕ, p.Prime → 5 < p → ∀ i : ℕ, i ≤ 5 → p ∣ n-i →
        padicValNat p (n-i) ≤ tall p n) := by
  refine ⟨182144294999999, by decide, ?_, ?_⟩
  · intro p hp hpk
    interval_cases p <;> first | decide | norm_num at hp
  · intro p hp hpk i hi hd
    interval_cases i
    · apply verify_row (k:=5) (n:=182144294999999) (i:=0) [(23,1), (11399,1), (20089,1), (34583,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=23) (by norm_num) {3} (by decide) (by decide)
      · refine ⟨prime_11399, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=11399) prime_11399 {3} (by decide) (by decide)
      · refine ⟨prime_20089, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=20089) prime_20089 {2} (by decide) (by decide)
      · refine ⟨prime_34583, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=34583) prime_34583 {2} (by decide) (by decide)
    · apply verify_row (k:=5) (n:=182144294999999) (i:=1) [(2,1), (1063,1), (21013,1), (4077221,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨prime_1063, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1063) prime_1063 {2} (by decide) (by decide)
      · refine ⟨prime_21013, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=21013) prime_21013 {2} (by decide) (by decide)
      · refine ⟨prime_4077221, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=4077221) prime_4077221 {2} (by decide) (by decide)
    · apply verify_row (k:=5) (n:=182144294999999) (i:=2) [(3,1), (11,1), (683,1), (1297,1), (6230759,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=11) (by norm_num) {8} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=683) (by norm_num) {3} (by decide) (by decide)
      · refine ⟨prime_1297, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1297) prime_1297 {3} (by decide) (by decide)
      · refine ⟨prime_6230759, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=6230759) prime_6230759 {2} (by decide) (by decide)
    · apply verify_row (k:=5) (n:=182144294999999) (i:=3) [(2,2), (7,2), (191,1), (317,1), (15348533,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=7) (by norm_num) {13,17} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=191) (by norm_num) {4} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=317) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_15348533, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=15348533) prime_15348533 {2} (by decide) (by decide)
    · apply verify_row (k:=5) (n:=182144294999999) (i:=4) [(5,1), (19,2), (757,1), (1381,1), (96527,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=19) (by norm_num) {8,10} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=757) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_1381, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1381) prime_1381 {3} (by decide) (by decide)
      · refine ⟨prime_96527, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=96527) prime_96527 {2} (by decide) (by decide)
    · apply verify_row (k:=5) (n:=182144294999999) (i:=5) [(2,1), (3,1), (523,1), (239873,1), (241981,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=523) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_239873, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=239873) prime_239873 {2} (by decide) (by decide)
      · refine ⟨prime_241981, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=241981) prime_241981 {2} (by decide) (by decide)

theorem width6 :
    ∃ n : ℕ, 6 < n ∧
      (∀ p : ℕ, p.Prime → p ≤ 6 → p^(6+1) ∣ n+1) ∧
      (∀ p : ℕ, p.Prime → 6 < p → ∀ i : ℕ, i ≤ 6 → p ∣ n-i →
        padicValNat p (n-i) ≤ tall p n) := by
  refine ⟨245793365189999999, by decide, ?_, ?_⟩
  · intro p hp hpk
    interval_cases p <;> first | decide | norm_num at hp
  · intro p hp hpk i hi hd
    interval_cases i
    · apply verify_row (k:=6) (n:=245793365189999999) (i:=0) [(2129,1), (499801,1), (230992231,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl
      · refine ⟨prime_2129, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=2129) prime_2129 {2} (by decide) (by decide)
      · refine ⟨prime_499801, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=499801) prime_499801 {2} (by decide) (by decide)
      · refine ⟨prime_230992231, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=230992231) prime_230992231 {2} (by decide) (by decide)
    · apply verify_row (k:=6) (n:=245793365189999999) (i:=1) [(2,1), (7,1), (19,1), (37,1), (2624191,1), (9516809,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=7) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=19) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=37) (by norm_num) {3} (by decide) (by decide)
      · refine ⟨prime_2624191, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=2624191) prime_2624191 {2} (by decide) (by decide)
      · refine ⟨prime_9516809, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=9516809) prime_9516809 {2} (by decide) (by decide)
    · apply verify_row (k:=6) (n:=245793365189999999) (i:=2) [(3,1), (29,1), (191,1), (1151,1), (10289,1), (1249019,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=29) (by norm_num) {3} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=191) (by norm_num) {6} (by decide) (by decide)
      · refine ⟨prime_1151, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1151) prime_1151 {5} (by decide) (by decide)
      · refine ⟨prime_10289, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=10289) prime_10289 {3} (by decide) (by decide)
      · refine ⟨prime_1249019, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1249019) prime_1249019 {2} (by decide) (by decide)
    · apply verify_row (k:=6) (n:=245793365189999999) (i:=3) [(2,2), (17,1), (139,1), (1217,1), (30211,1), (707279,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=17) (by norm_num) {4} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=139) (by norm_num) {2} (by decide) (by decide)
      · refine ⟨prime_1217, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1217) prime_1217 {2} (by decide) (by decide)
      · refine ⟨prime_30211, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=30211) prime_30211 {2} (by decide) (by decide)
      · refine ⟨prime_707279, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=707279) prime_707279 {3} (by decide) (by decide)
    · apply verify_row (k:=6) (n:=245793365189999999) (i:=4) [(5,1), (43,1), (67,1), (3257,1), (3499,1), (1497253,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=43) (by norm_num) {4} (by decide) (by decide)
      · refine ⟨(by norm_num), fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=67) (by norm_num) {3} (by decide) (by decide)
      · refine ⟨prime_3257, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=3257) prime_3257 {5} (by decide) (by decide)
      · refine ⟨prime_3499, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=3499) prime_3499 {2} (by decide) (by decide)
      · refine ⟨prime_1497253, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=1497253) prime_1497253 {2} (by decide) (by decide)
    · apply verify_row (k:=6) (n:=245793365189999999) (i:=5) [(2,1), (3,1), (14153,1), (114659,1), (25244237,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(by norm_num), by decide⟩
      · exact ⟨(by norm_num), by decide⟩
      · refine ⟨prime_14153, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=14153) prime_14153 {2} (by decide) (by decide)
      · refine ⟨prime_114659, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=114659) prime_114659 {2} (by decide) (by decide)
      · refine ⟨prime_25244237, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=25244237) prime_25244237 {2} (by decide) (by decide)
    · apply verify_row (k:=6) (n:=245793365189999999) (i:=6) [(50069,1), (406561,1), (12074677,1)] (by decide) _ (by decide) hp hpk hd
      intro z hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl
      · refine ⟨prime_50069, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=50069) prime_50069 {2} (by decide) (by decide)
      · refine ⟨prime_406561, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=406561) prime_406561 {2} (by decide) (by decide)
      · refine ⟨prime_12074677, fun _ => ⟨by decide, ?_⟩⟩
        exact enough_positions (p:=12074677) prime_12074677 {2} (by decide) (by decide)

end WindowWitness

#print axioms WindowWitness.width5
#print axioms WindowWitness.width6
