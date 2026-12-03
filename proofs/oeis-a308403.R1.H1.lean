import OMAReductions.R_oeis_a308403_R1

-- Credit: @Cameron-Lyons

/-! For the finite step of Sun's A308403 conjecture, scan the primes in order.
The alternating sum at the next prime is that prime minus the previous sum.
A bit at position n records a representation, so translating the bitset by
a power of 3 and then by a power of 6 adds the two remaining summands. The numerical searches by
Sun and Resta reported at https://oeis.org/A308403 reach much farther. -/

namespace AlternatingPrimeSums
open OMA.S_oeis_a308403

private theorem sum_succ (k : ℕ) : s (k + 1) = pr (k + 1) - s k := by
  unfold s
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
  simp only [Nat.sub_self, pow_zero, one_mul]
  have h : (∑ m ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - m) * pr m) =
      -(∑ m ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - m) * pr m) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hm' := (Finset.mem_Icc.mp hm).2
    rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ]
    ring
  rw [h]
  ring

-- Above 157 and below 158², a composite number shares a factor with 157!.
private def smallFactorial : ℕ := 117295687942641442819215807155131552511541831623044593627324799557544824622696635505477776012587322789677057983246655387237020188804608945581290772992175589402436306154362961985393763847475223716979100487761173428095446685622490578985733324800000000000000000000000000000000000000
private theorem factorial_eq : smallFactorial = (157 : ℕ).factorial := by decide +kernel

private def primeFlag (n : ℕ) : Bool :=
  if n ≤ 157 ∨ 24964 ≤ n then decide n.Prime else decide (n.gcd smallFactorial = 1)

private theorem primeFlag_iff (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  unfold primeFlag
  split
  · simp
  · rename_i h
    rw [decide_eq_true_eq, factorial_eq]
    change n.Coprime (157 : ℕ).factorial ↔ n.Prime
    have hn : 157 < n := by omega
    constructor
    · intro hc
      have hmin := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
      by_contra hp
      have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hp
      nlinarith [show n.minFac ≥ 158 by omega, show n < 24964 by omega]
    · exact fun hp => hp.coprime_factorial_of_lt hn

private structure State where
  count : ℕ
  last : ℤ
  bits : ℕ

private def record (u : State) (p : ℕ) : State :=
  if primeFlag p then
    let a := (p : ℤ) - u.last
    ⟨u.count + 1, a, if 0 ≤ a then u.bits ||| (1 <<< a.toNat) else u.bits⟩
  else u

private def Valid (p : ℕ) (u : State) : Prop :=
  u.count = Nat.count Nat.Prime p ∧ u.last = s u.count ∧
  ∀ n, u.bits.testBit n = true → ∃ k : ℕ, 0 < k ∧ (n : ℤ) = s k

private theorem advance {p : ℕ} {u : State} (h : Valid p u) : Valid (p+1) (record u p) := by
  obtain ⟨hc, ha, hb⟩ := h
  unfold record
  split
  · rename_i hflag
    have hp := (primeFlag_iff p).mp hflag
    have eq : pr (u.count + 1) = p := by
      simpa [pr, hc] using Nat.nth_count hp
    have next : (p : ℤ) - u.last = s (u.count+1) := by rw [sum_succ, eq, ha]
    refine ⟨by simp [Nat.count_succ, hp, hc], next, ?_⟩
    intro n hn
    dsimp at hn
    split at hn
    · rename_i hpos
      rw [Nat.testBit_or, Bool.or_eq_true] at hn
      rcases hn with old | one
      · exact hb n old
      · have hn' : ((p : ℤ) - u.last).toNat = n := by
          simpa [Nat.one_shiftLeft, Nat.testBit_two_pow] using one
        exact ⟨u.count + 1, by omega, by rw [← hn', Int.toNat_of_nonneg hpos, next]⟩
    · exact hb n hn
  · rename_i hflag
    have hp := mt (primeFlag_iff p).mpr hflag
    exact ⟨by simpa [Nat.count_succ, hp] using hc, ha, hb⟩

private def scan (p : ℕ) (u : State) : ℕ → State
  | 0 => u
  | t+1 => scan (p+1) (record u p) t

private theorem scan_valid (p : ℕ) (u : State) (h : Valid p u) (t : ℕ) :
    Valid (p+t) (scan p u t) := by
  induction t generalizing p u with
  | zero => simpa [scan]
  | succ t ih =>
    simpa [scan, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (ih (p+1) (record u p) (advance h))

private def translate (b word : ℕ) : ℕ → ℕ
  | 0 => 0
  | u+1 => (word <<< b^u) ||| translate b word u

private theorem translate_sound {b word t n : ℕ} (h : (translate b word t).testBit n = true) :
    ∃ i m : ℕ, n = b^i + m ∧ word.testBit m = true := by
  induction t with
  | zero => simp [translate] at h
  | succ t ih =>
    simp only [translate, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · have ⟨hle, hbit⟩ : b^t ≤ n ∧ word.testBit (n-b^t) = true := by simpa using h
      exact ⟨t, n-b^t, by omega, hbit⟩
    · exact ih h

-- Each row gives the prime count and alternating sum before the next 256 integers.
private def checks : Array (ℕ × ℤ) := #[
  (0, 0), (54, 113), (97, 288), (135, 398), (172, 483), (207, 650), (242, 773),
  (278, 903), (309, 1000), (342, 1187), (375, 1256), (409, 1380), (439, 1510), (468, 1681),
  (502, 1797), (532, 1921), (564, 2041), (594, 2153), (623, 2306), (651, 2410), (685, 2544),
  (708, 2719), (739, 2804), (775, 2894), (801, 2994), (834, 3263), (857, 3314), (889, 3404),
  (916, 3615), (941, 3676), (973, 3792), (1002, 4037), (1028, 4163), (1057, 4134), (1084, 4473),
  (1113, 4352), (1142, 4727), (1173, 4648), (1199, 4742), (1229, 4856), (1254, 5281), (1283, 5100),
  (1310, 5485), (1336, 5655), (1362, 5785), (1389, 5622), (1409, 5754), (1440, 6143), (1469, 6022),
  (1498, 6421), (1526, 6555), (1555, 6364), (1580, 6795), (1605, 6630), (1633, 6756), (1659, 6922),
  (1681, 7028), (1709, 7166), (1739, 7300), (1764, 7655), (1794, 7785), (1820, 7895), (1848, 8043),
  (1877, 7960), (1900, 8351), (1924, 8455), (1948, 8577), (1975, 8462), (2002, 8817), (2029, 8718),
  (2053, 8868), (2082, 9197), (2110, 9305), (2133, 9260), (2154, 9543), (2176, 9651), (2205, 9670),
  (2231, 9794), (2257, 9926), (2286, 10167), (2312, 10287), (2334, 10445), (2360, 10533), (2388, 10669),
  (2413, 10692), (2441, 10798), (2466, 11077), (2493, 11052), (2517, 11202), (2546, 11449), (2571, 11468),
  (2597, 11596), (2618, 11813), (2647, 11846), (2676, 12099), (2701, 12114), (2725, 12268)]

private def initial (i : ℕ) : State := ⟨(checks[i]!).1, (checks[i]!).2, 0⟩
private def block (i : ℕ) : State := scan (256*i) (initial i) 256

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem agrees : ∀ i : Fin 96,
    (block i).count = (initial (i.val+1)).count ∧ (block i).last = (initial (i.val+1)).last := by
  decide +kernel

private theorem initial_valid (i : ℕ) (hi : i ≤ 96) : Valid (256*i) (initial i) := by
  induction i with
  | zero => change 0 = Nat.count Nat.Prime 0 ∧ (0 : ℤ) = s 0 ∧ _; simp [s, initial]
  | succ i ih =>
    have h := scan_valid _ _ (ih (by omega)) 256
    change Valid (256*i+256) (block i) at h
    obtain ⟨hc, hs, _⟩ := h
    obtain ⟨hc', hs'⟩ := agrees ⟨i, by omega⟩
    change (block i).count = (initial (i+1)).count at hc'
    change (block i).last = (initial (i+1)).last at hs'
    refine ⟨?_, ?_, ?_⟩
    · rw [← hc', Nat.mul_succ, hc]
    · rw [← hs', ← hc', hs]
    · simp [initial]

private def combine : ℕ → ℕ
  | 0 => 0
  | i+1 => (block i).bits ||| combine i

private theorem combine_sound (i : ℕ) (hi : i ≤ 96) (n : ℕ) (hn : (combine i).testBit n = true) :
    ∃ k : ℕ, 0 < k ∧ (n : ℤ) = s k := by
  induction i with
  | zero => simp [combine] at hn
  | succ i ih =>
    rw [combine, Nat.testBit_or, Bool.or_eq_true] at hn
    rcases hn with h | h
    · exact (scan_valid _ _ (initial_valid i (by omega)) 256).2.2 n h
    · exact ih (by omega) h

private def covered := translate 6 (translate 3 (combine 96) 10) 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certificate : ((covered >>> 3) % 2^12498) = 2^12498 - 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every integer from 3 through 12500 has the requested representation. -/
theorem through_12500 (n : ℕ) (hn : 2 < n) (hle : n ≤ 12500) :
    ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 6 ^ i + 3 ^ j + s k := by
  have index : n-3 < 12498 := by omega
  have hh := congrArg (fun x : ℕ => x.testBit (n-3)) certificate
  have hbit : covered.testBit n = true := by
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      index, decide_true, Bool.true_and, show n-3+3=n by omega, show 3+(n-3)=n by omega] using hh
  obtain ⟨i, m, hi, hm⟩ := translate_sound (b := 6) (t := 6) (word := translate 3 (combine 96) 10) hbit
  obtain ⟨j, r, hj, hr⟩ := translate_sound (b := 3) (t := 10) (word := (combine 96)) hm
  obtain ⟨k, hk, eq⟩ := combine_sound 96 (by decide) r hr
  exact ⟨i,j,k,hk,by rw [hi,hj]; push_cast; linarith⟩

end AlternatingPrimeSums

theorem OMA.solution : OMA.R_oeis_a308403_R1.H1 := by
  intro n hn hle
  exact AlternatingPrimeSums.through_12500 n hn (by omega)
