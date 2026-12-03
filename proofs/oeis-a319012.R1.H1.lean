import OMAReductions.R_oeis_a319012_R1

/-!
# Proof of Step H1 of `oeis-a319012.R1`

Evaluates `OMA.S_oeis_a319012.a n` for `1 ≤ n ≤ 16` via a pure binary-arithmetic
trial-division characterization `fastPrime` below `41 ^ 2 = 1681` together with
`Nat.nth_count` at the 96 required prime indices `≤ 255`, then verifies
`IsSquare (a n) ↔ n = 2 ∨ n = 3`.
-/

namespace OMA.ProofOeisA319012R1H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def fastPrime (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes.all (fun p => p == m || m % p != 0)

private lemma mem_smallPrimes_of_prime_lt {q : ℕ} (hq : q.Prime) (hlt : q < 41) :
    q ∈ smallPrimes := by
  interval_cases q <;> first | decide | (exfalso; norm_num at hq)

private lemma prime_iff_fastPrime {m : ℕ} (hm : m < 1681) :
    m.Prime ↔ fastPrime m = true := by
  constructor
  · intro hp
    rw [fastPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hp.two_le, fun p hp_mem => ?_⟩
    rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    by_cases hdiv : m % p = 0
    · have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hdiv
      have hp_gt1 : 1 < p := by
        simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
        omega
      rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | rfl
      · omega
      · exact Or.inl rfl
    · exact Or.inr hdiv
  · intro hf
    rw [fastPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
    obtain ⟨hm2, hall⟩ := hf
    by_contra hnot
    have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmin_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnot
    have hmin_lt : m.minFac < 41 := by
      by_contra hge
      have h41 : 41 ≤ m.minFac := by omega
      have hsq41 : 41 * 41 ≤ m.minFac * m.minFac := Nat.mul_le_mul h41 h41
      rw [sq] at hmin_sq
      omega
    have hmem : m.minFac ∈ smallPrimes := mem_smallPrimes_of_prime_lt hmin_p hmin_lt
    have hcheck := hall m.minFac hmem
    rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcheck
    rcases hcheck with heq | hmod
    · exact hnot (heq ▸ hmin_p)
    · exact hmod (Nat.mod_eq_zero_of_dvd hmin_dvd)

private def fastCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => fastCount n + if fastPrime n then 1 else 0

private lemma count_prime_eq_fastCount {n : ℕ} (hn : n ≤ 1681) :
    Nat.count Nat.Prime n = fastCount n := by
  induction n with
  | zero => simp [fastCount]
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), fastCount]
    by_cases h : fastPrime m = true
    · rw [if_pos h, if_pos ((prime_iff_fastPrime (by omega)).mpr h)]
    · have hf : fastPrime m = false := Bool.eq_false_iff.mpr h
      have hnp : ¬ m.Prime := fun hp => h ((prime_iff_fastPrime (by omega)).mp hp)
      rw [hf]
      simp [hnp]

private lemma nth_eq_of_fast {p k : ℕ} (hlt : p < 1681)
    (hp : fastPrime p = true) (hc : fastCount p = k) :
    Nat.nth Nat.Prime k = p := by
  have hp' : p.Prime := (prime_iff_fastPrime hlt).mpr hp
  have hc' : Nat.count Nat.Prime p = k := (count_prime_eq_fastCount (by omega)).trans hc
  rw [← hc']
  exact Nat.nth_count hp'

private def sum1 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => sum1 m f + f (m + 1)

private lemma sum_Icc_eq_sum1 (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = sum1 n f := by
  induction n with
  | zero => simp [sum1]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, sum1]

private lemma not_isSquare_of_between {m r : ℕ} (h1 : r * r < m) (h2 : m < (r + 1) * (r + 1)) :
    ¬ IsSquare m := by
  rintro ⟨s, rfl⟩
  by_cases hsr : s ≤ r
  · have hle : s * s ≤ r * r := Nat.mul_le_mul hsr hsr
    omega
  · have hrs : r + 1 ≤ s := by omega
    have hge : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul hrs hrs
    omega

private lemma nth_0 : Nat.nth Nat.Prime 0 = 2 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_3 : Nat.nth Nat.Prime 3 = 7 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_4 : Nat.nth Nat.Prime 4 = 11 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_5 : Nat.nth Nat.Prime 5 = 13 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_6 : Nat.nth Nat.Prime 6 = 17 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_7 : Nat.nth Nat.Prime 7 = 19 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_8 : Nat.nth Nat.Prime 8 = 23 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_9 : Nat.nth Nat.Prime 9 = 29 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_10 : Nat.nth Nat.Prime 10 = 31 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_11 : Nat.nth Nat.Prime 11 = 37 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_12 : Nat.nth Nat.Prime 12 = 41 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_13 : Nat.nth Nat.Prime 13 = 43 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_14 : Nat.nth Nat.Prime 14 = 47 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_15 : Nat.nth Nat.Prime 15 = 53 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_16 : Nat.nth Nat.Prime 16 = 59 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_17 : Nat.nth Nat.Prime 17 = 61 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_18 : Nat.nth Nat.Prime 18 = 67 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_20 : Nat.nth Nat.Prime 20 = 73 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_21 : Nat.nth Nat.Prime 21 = 79 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_22 : Nat.nth Nat.Prime 22 = 83 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_24 : Nat.nth Nat.Prime 24 = 97 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_26 : Nat.nth Nat.Prime 26 = 103 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_27 : Nat.nth Nat.Prime 27 = 107 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_28 : Nat.nth Nat.Prime 28 = 109 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_30 : Nat.nth Nat.Prime 30 = 127 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_32 : Nat.nth Nat.Prime 32 = 137 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_33 : Nat.nth Nat.Prime 33 = 139 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_34 : Nat.nth Nat.Prime 34 = 149 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_35 : Nat.nth Nat.Prime 35 = 151 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_36 : Nat.nth Nat.Prime 36 = 157 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_39 : Nat.nth Nat.Prime 39 = 173 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_40 : Nat.nth Nat.Prime 40 = 179 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_42 : Nat.nth Nat.Prime 42 = 191 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_44 : Nat.nth Nat.Prime 44 = 197 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_45 : Nat.nth Nat.Prime 45 = 199 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_48 : Nat.nth Nat.Prime 48 = 227 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_50 : Nat.nth Nat.Prime 50 = 233 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_51 : Nat.nth Nat.Prime 51 = 239 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_52 : Nat.nth Nat.Prime 52 = 241 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_54 : Nat.nth Nat.Prime 54 = 257 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_55 : Nat.nth Nat.Prime 55 = 263 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_56 : Nat.nth Nat.Prime 56 = 269 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_60 : Nat.nth Nat.Prime 60 = 283 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_63 : Nat.nth Nat.Prime 63 = 311 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_64 : Nat.nth Nat.Prime 64 = 313 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_65 : Nat.nth Nat.Prime 65 = 317 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_66 : Nat.nth Nat.Prime 66 = 331 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_68 : Nat.nth Nat.Prime 68 = 347 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_70 : Nat.nth Nat.Prime 70 = 353 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_72 : Nat.nth Nat.Prime 72 = 367 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_75 : Nat.nth Nat.Prime 75 = 383 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_77 : Nat.nth Nat.Prime 77 = 397 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_78 : Nat.nth Nat.Prime 78 = 401 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_80 : Nat.nth Nat.Prime 80 = 419 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_84 : Nat.nth Nat.Prime 84 = 439 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_85 : Nat.nth Nat.Prime 85 = 443 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_88 : Nat.nth Nat.Prime 88 = 461 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_90 : Nat.nth Nat.Prime 90 = 467 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_91 : Nat.nth Nat.Prime 91 = 479 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_96 : Nat.nth Nat.Prime 96 = 509 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_98 : Nat.nth Nat.Prime 98 = 523 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_99 : Nat.nth Nat.Prime 99 = 541 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_102 : Nat.nth Nat.Prime 102 = 563 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_104 : Nat.nth Nat.Prime 104 = 571 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_105 : Nat.nth Nat.Prime 105 = 577 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_108 : Nat.nth Nat.Prime 108 = 599 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_112 : Nat.nth Nat.Prime 112 = 617 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_117 : Nat.nth Nat.Prime 117 = 647 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_119 : Nat.nth Nat.Prime 119 = 659 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_120 : Nat.nth Nat.Prime 120 = 661 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_126 : Nat.nth Nat.Prime 126 = 709 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_128 : Nat.nth Nat.Prime 128 = 727 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_130 : Nat.nth Nat.Prime 130 = 739 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_135 : Nat.nth Nat.Prime 135 = 769 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_136 : Nat.nth Nat.Prime 136 = 773 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_140 : Nat.nth Nat.Prime 140 = 811 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_143 : Nat.nth Nat.Prime 143 = 827 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_144 : Nat.nth Nat.Prime 144 = 829 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_150 : Nat.nth Nat.Prime 150 = 877 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_153 : Nat.nth Nat.Prime 153 = 887 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_154 : Nat.nth Nat.Prime 154 = 907 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_160 : Nat.nth Nat.Prime 160 = 947 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_165 : Nat.nth Nat.Prime 165 = 983 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_168 : Nat.nth Nat.Prime 168 = 1009 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_170 : Nat.nth Nat.Prime 170 = 1019 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_176 : Nat.nth Nat.Prime 176 = 1051 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_180 : Nat.nth Nat.Prime 180 = 1087 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_187 : Nat.nth Nat.Prime 187 = 1123 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_192 : Nat.nth Nat.Prime 192 = 1171 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_195 : Nat.nth Nat.Prime 195 = 1193 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_204 : Nat.nth Nat.Prime 204 = 1259 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_208 : Nat.nth Nat.Prime 208 = 1289 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_221 : Nat.nth Nat.Prime 221 = 1399 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_224 : Nat.nth Nat.Prime 224 = 1427 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_238 : Nat.nth Nat.Prime 238 = 1499 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma nth_255 : Nat.nth Nat.Prime 255 = 1619 :=
  nth_eq_of_fast (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma a_eq_1 : OMA.S_oeis_a319012.a 1 = 2 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0]

private lemma a_eq_2 : OMA.S_oeis_a319012.a 2 = 9 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_3]

private lemma a_eq_3 : OMA.S_oeis_a319012.a 3 = 36 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_4, nth_8]

private lemma a_eq_4 : OMA.S_oeis_a319012.a 4 = 99 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_5, nth_10, nth_15]

private lemma a_eq_5 : OMA.S_oeis_a319012.a 5 = 224 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_6, nth_12, nth_18, nth_24]

private lemma a_eq_6 : OMA.S_oeis_a319012.a 6 = 407 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_7, nth_14, nth_21, nth_28, nth_35]

private lemma a_eq_7 : OMA.S_oeis_a319012.a 7 = 724 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_8, nth_16, nth_24, nth_32, nth_40, nth_48]

private lemma a_eq_8 : OMA.S_oeis_a319012.a 8 = 1129 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_9, nth_18, nth_27, nth_36, nth_45, nth_54, nth_63]

private lemma a_eq_9 : OMA.S_oeis_a319012.a 9 = 1700 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_10, nth_20, nth_30, nth_40, nth_50, nth_60, nth_70, nth_80]

private lemma a_eq_10 : OMA.S_oeis_a319012.a 10 = 2451 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_11, nth_22, nth_33, nth_44, nth_55, nth_66, nth_77, nth_88, nth_99]

private lemma a_eq_11 : OMA.S_oeis_a319012.a 11 = 3382 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_12, nth_24, nth_36, nth_48, nth_60, nth_72, nth_84, nth_96, nth_108, nth_120]

private lemma a_eq_12 : OMA.S_oeis_a319012.a 12 = 4543 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_13, nth_26, nth_39, nth_52, nth_65, nth_78, nth_91, nth_104, nth_117, nth_130, nth_143]

private lemma a_eq_13 : OMA.S_oeis_a319012.a 13 = 5986 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_14, nth_28, nth_42, nth_56, nth_70, nth_84, nth_98, nth_112, nth_126, nth_140, nth_154, nth_168]

private lemma a_eq_14 : OMA.S_oeis_a319012.a 14 = 7661 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_15, nth_30, nth_45, nth_60, nth_75, nth_90, nth_105, nth_120, nth_135, nth_150, nth_165, nth_180, nth_195]

private lemma a_eq_15 : OMA.S_oeis_a319012.a 15 = 9724 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_16, nth_32, nth_48, nth_64, nth_80, nth_96, nth_112, nth_128, nth_144, nth_160, nth_176, nth_192, nth_208, nth_224]

private lemma a_eq_16 : OMA.S_oeis_a319012.a 16 = 12041 := by
  rw [OMA.S_oeis_a319012.a, sum_Icc_eq_sum1]
  dsimp only [sum1]
  rw [nth_0, nth_17, nth_34, nth_51, nth_68, nth_85, nth_102, nth_119, nth_136, nth_153, nth_170, nth_187, nth_204, nth_221, nth_238, nth_255]

theorem prove_h1 : OMA.R_oeis_a319012_R1.H1 := by
  intro n hn1 hn16
  interval_cases n
  · rw [a_eq_1]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 1) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_2]
    constructor
    · intro _; exact Or.inl rfl
    · intro _; exact ⟨3, by decide +kernel⟩
  · rw [a_eq_3]
    constructor
    · intro _; exact Or.inr rfl
    · intro _; exact ⟨6, by decide +kernel⟩
  · rw [a_eq_4]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 9) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_5]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 14) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_6]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 20) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_7]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 26) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_8]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 33) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_9]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 41) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_10]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 49) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_11]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 58) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_12]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 67) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_13]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 77) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_14]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 87) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_15]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 98) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega
  · rw [a_eq_16]
    constructor
    · intro hsq; exact False.elim (not_isSquare_of_between (r := 109) (by decide +kernel) (by decide +kernel) hsq)
    · intro h; omega

end OMA.ProofOeisA319012R1H1

theorem OMA.solution : OMA.R_oeis_a319012_R1.H1 :=
  OMA.ProofOeisA319012R1H1.prove_h1
