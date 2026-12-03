import OMAReductions.R_oeis_a239617_R1

/- A list of 26 primes with prime π(2p) - π(p) supplies a summand for
every even number 2n in the stated range. -/
-- Credit: @Cameron-Lyons

open OMA.S_oeis_a239617

/-- A single gcd tests all divisors up to 184, enough for this interval. -/
private def sieveProduct : ℕ := 222838537954982745247605724535360168027834983462910692423250174342678484642385413049022198925438228887221917358693265932135721906864890352653834946279054097997205240028170467609365663179710268540256280194835590525207409333795988386246815815268464000063598852082447047816427717217400374445264076800000000000000000000000000000000000000000000

private theorem sieveProduct_eq : sieveProduct = Nat.factorial 184 := by decide +kernel

private def isPrimeFast (n : ℕ) : Bool :=
  if 184 < n ∧ n < 185 * 185 then decide (n.Coprime sieveProduct)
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
      have hsmall : n.sqrt < 185 := Nat.sqrt_lt.mpr h.2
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

private def eligible (p : ℕ) : Bool :=
  isPrimeFast p && isPrimeFast (countPrimes (2*p+1) - countPrimes (p+1))

private theorem eligible_sound {p : ℕ} (h : eligible p = true) :
    p.Prime ∧ (Nat.primeCounting (2*p) - Nat.primeCounting p).Prime := by
  simpa only [eligible, Bool.and_eq_true, isPrimeFast_sound, countPrimes_eq,
    Nat.primeCounting, Nat.primeCounting'] using h

private def candidates : List ℕ :=
  [7, 11, 13, 23, 31, 53, 59, 67, 73, 97, 103, 107, 127, 131,
   251, 263, 379, 383, 409, 443, 449, 463, 487, 491, 499, 1009]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem primes_checked : ∀ p ∈ candidates,
    p.Prime ∧ (Nat.primeCounting (2*p) - Nat.primeCounting p).Prime := by
  have ht : candidates.all eligible = true := by decide +kernel
  exact fun p hp => eligible_sound (List.all_eq_true.mp ht p hp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover_checked : ∀ i : Fin 2996,
    candidates.any (fun p => decide (p ≤ 2 * (i.val + 5)) && isPrimeFast (2 * (i.val + 5) - p)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a239617_R1.H1 := by
  intro n hn hle
  have hc := cover_checked ⟨n-5, by omega⟩
  dsimp only at hc
  rw [show n-5+5=n by omega] at hc
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeFast_sound] at hq
  obtain ⟨hl, hq'⟩ := hq
  have hfinite : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    refine ((Set.finite_Iic (2*n)).prod (Set.finite_Iic (2*n))).subset ?_
    intro t ht
    have hs : t.1 + t.2 = 2 * n := ht.1
    exact ⟨by change t.1 ≤ 2*n; omega, by change t.2 ≤ 2*n; omega⟩
  apply (Set.ncard_pos hfinite).mpr
  exact ⟨(p, 2*n-p), by exact ⟨by omega, (primes_checked p hp).1, hq', (primes_checked p hp).2⟩⟩
