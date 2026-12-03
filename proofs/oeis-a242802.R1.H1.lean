import OMAReductions.R_oeis_a242802_R1

/-! Forty indices suffice. For each index the certificate records its indexed prime
and the prime modular inverse. Shifting a mask of primes by these indices verifies
that their sums cover every integer from 4 through 3000. -/
-- Credit: @Cameron-Lyons

open OMA.S_oeis_a242802

/-- A single gcd tests all divisors up to 55, enough for this interval. -/
private def sieveProduct : ℕ := 12696403353658275925965100847566516959580321051449436762275840000000000000

private theorem sieveProduct_eq : sieveProduct = Nat.factorial 55 := by decide +kernel

private def isPrimeFast (n : ℕ) : Bool :=
  if 55 < n ∧ n < 56 * 56 then decide (n.Coprime sieveProduct)
  else decide n.Prime

private theorem isPrimeFast_sound (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with h
  · rw [decide_eq_true_eq, sieveProduct_eq]
    constructor
    · intro hc
      apply Nat.prime_def_le_sqrt.mpr
      refine ⟨by omega, ?_⟩
      intro d hd hs hdvd
      have hmin := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
      have hsmall : n.sqrt < 56 := Nat.sqrt_lt.mpr h.2
      have := Nat.minFac_le_of_dvd hd hdvd
      omega
    · exact fun hp => hp.coprime_factorial_of_lt h.1
  · simp

private def countPrimes : ℕ → ℕ
  | 0 => 0
  | k+1 => countPrimes k + if isPrimeFast k then 1 else 0

private theorem countPrimes_eq (n : ℕ) : countPrimes n = Nat.count Nat.Prime n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countPrimes, Nat.count_succ, ih, isPrimeFast_sound]

private def indices : List (ℕ × ℕ × ℕ) := [
  (2, 3, 2), (3, 5, 2), (4, 7, 2), (6, 13, 11),
  (7, 17, 5), (10, 29, 3), (11, 31, 17), (13, 41, 19),
  (17, 59, 7), (18, 61, 17), (21, 73, 7), (31, 127, 41),
  (37, 157, 17), (40, 173, 13), (41, 179, 131), (46, 199, 13),
  (48, 223, 79), (49, 227, 139), (52, 239, 23), (53, 241, 191),
  (58, 271, 257), (60, 281, 89), (64, 311, 277), (66, 317, 293),
  (70, 349, 5), (71, 353, 179), (72, 359, 5), (73, 367, 181),
  (75, 379, 283), (81, 419, 269), (85, 439, 31), (92, 479, 151),
  (93, 487, 199), (96, 503, 131), (100, 541, 211), (102, 557, 71),
  (109, 599, 11), (117, 643, 11), (119, 653, 439), (140, 809, 757)]

private def valid (w : ℕ × ℕ × ℕ) : Bool :=
  let (k, p, q) := w
  decide (1 ≤ k ∧ p.Prime ∧ countPrimes p = k - 1 ∧
    q.Prime ∧ q < p ∧ (k * q) % p = 1)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
private theorem verified : indices.all valid = true := by decide +kernel

private theorem qualifying {w : ℕ × ℕ × ℕ} (hw : w ∈ indices) : InA242754 w.1 := by
  rcases w with ⟨k, p, q⟩
  obtain ⟨hk, hp, hc, hq, hqp, hm⟩ := of_decide_eq_true
    (show decide (1 ≤ k ∧ p.Prime ∧ countPrimes p = k - 1 ∧
      q.Prime ∧ q < p ∧ (k * q) % p = 1) = true from List.all_eq_true.mp verified _ hw)
  rw [countPrimes_eq] at hc
  have h : nthPrime k = p := by
    unfold nthPrime
    rw [← hc, Nat.nth_count hp]
  exact ⟨hk, q, hq, by simpa [h] using hqp, by simpa [h] using hm⟩

private def primeMask : ℕ := 615115963954015209624249655058701755054409009644069724097928745935511433694483754841473430857928790629622607076360612365554068718037597375227404914608928200800207582329395774490827329265491753202202193985069832100280894282829895610905532032985447386929681110051127099309117984052318257446290512137320421341651375993919743529393940332703544978295842796604681157612830617816147441563180370599453891242446531666776542384697979279248918917153507610164300805095450234117991931855274987439668423638977294634463539618876877188304288668656469780644256162349589129621426182918689571037910429842717895996425368051996418302035214156761003425019969436865083388532952592498928426806378768225671525760470839622146056740661625695097690610502171131144421839426711904585778798337729449528726194728203117818395871346533433471556181319639944879527718432404275941351464919022279495359775473056761118535897057482334702020780

private def primesBelow : ℕ → ℕ
  | 0 => 0
  | j+1 => if isPrimeFast j then primesBelow j ||| (2^j) else primesBelow j

set_option maxRecDepth 15000 in
private theorem primeMask_eq : primesBelow 3001 = primeMask := by decide +kernel

private theorem bits_sound {n : ℕ} (j : ℕ) :
    (primesBelow j).testBit n = true → n.Prime := by
  induction j with
  | zero => simp [primesBelow]
  | succ j ih =>
    intro h
    by_cases hp : isPrimeFast j = true
    · simp only [primesBelow, hp, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_two_pow, decide_eq_true_eq] at h
      rcases h with hb | rfl
      · exact ih hb
      · exact (isPrimeFast_sound _).mp hp
    · exact ih (by simpa only [primesBelow, if_neg hp] using h)

private def sums (ws : List (ℕ × ℕ × ℕ)) : ℕ :=
  ws.foldr (fun w acc => (primeMask <<< w.1) ||| acc) 0

private theorem extract {ws : List (ℕ × ℕ × ℕ)} {n : ℕ} (h : (sums ws).testBit n = true) :
    ∃ w ∈ ws, w.1 ≤ n ∧ primeMask.testBit (n - w.1) = true := by
  induction ws with
  | nil => simp [sums] at h
  | cons w ws ih =>
    change ((primeMask <<< w.1) ||| sums ws).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ht | ht
    · rw [Nat.testBit_shiftLeft] at ht
      by_cases hw : w.1 ≤ n
      · exact ⟨w, List.mem_cons_self, hw, by simpa [hw] using ht⟩
      · simp [hw] at ht
    · obtain ⟨v, hv, hk, hp⟩ := ih ht
      exact ⟨v, List.mem_cons_of_mem _ hv, hk, hp⟩

private theorem covered : (sums indices >>> 4) &&& (2 ^ 2997 - 1) = 2 ^ 2997 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a242802_R1.H1 := by
  intro n hn hmax
  have hk : n - 4 < 2997 := by omega
  have h := congrArg (fun x : ℕ => x.testBit (n - 4)) covered
  have hit : (sums indices).testBit n = true := by
    simpa [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hk,
      show 4 + (n - 4) = n by omega, show n - 4 + 4 = n by omega] using h
  obtain ⟨w, hw, hle, hp⟩ := extract hit
  have hg := qualifying hw
  have hpos := hg.1
  refine ⟨n - w.1, bits_sound 3001 (primeMask_eq.symm ▸ hp), by omega, ?_⟩
  simpa [show n - (n - w.1) = w.1 by omega] using hg
