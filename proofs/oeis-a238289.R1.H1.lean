import OMAReductions.R_oeis_a238289_R1

/- The witnesses for the 100 inputs use prime indices at most 67735. Check
prime counts at the queried primes by counting in short successive intervals.
For primes up to 851573 a possible least prime factor of a composite is at
most 923, so a gcd with the least common multiple through 923 suffices. -/
-- Credit: @Cameron-Lyons

open OMA.S_oeis_a238289

private def commonMultiple : ℕ := 349146993849472677016987554420149237452050393422779748910912646336045602258312706888564244993551583793186191882502982965482817667948134171392939213732399181162752896329117249357055153285114664006559601649560285791485980648185099900320649299161371200510978968519359173253265604632081099845407960876005857906246892570604682655868661364353130768890011979252894014613485060580829508882991798872324160000

private theorem small_dvd : ∀ i : Fin 924, 0 < i.val → i.val ∣ commonMultiple := by
  decide +kernel

private theorem commonMultiple_dvd : commonMultiple ∣ Nat.factorial 923 := by
  decide +kernel

private def smallFlag (n : ℕ) : Bool :=
  if 31 < n ∧ n < 1024 then decide (n.Coprime 8222838654177922817725562880000000)
  else decide n.Prime

private theorem smallFlag_iff (n : ℕ) : smallFlag n = true ↔ n.Prime := by
  unfold smallFlag
  split_ifs with h
  · rw [decide_eq_true_eq, show (8222838654177922817725562880000000 : ℕ) = Nat.factorial 31 by decide +kernel]
    constructor
    · intro hc
      have hm := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
      by_contra hp
      have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hp
      nlinarith [Nat.mul_self_le_mul_self (show 32 ≤ n.minFac by omega)]
    · exact fun hp => hp.coprime_factorial_of_lt h.1
  · simp

private def primeFlag (n : ℕ) : Bool :=
  if 923 < n ∧ n < 924 * 924 then decide (n.Coprime commonMultiple)
  else smallFlag n

private theorem primeFlag_iff (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  unfold primeFlag
  split_ifs with h
  · rw [decide_eq_true_eq]
    constructor
    · intro hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hn
      have hl : n.minFac < 924 := by
        by_contra! h'
        nlinarith [Nat.mul_self_le_mul_self h']
      have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hd := small_dvd ⟨n.minFac, hl⟩ hp.pos
      exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hd)
    · intro hp
      exact (hp.coprime_factorial_of_lt h.1).of_dvd_right commonMultiple_dvd
  · exact smallFlag_iff n

private def countBlock (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => countBlock start t + if primeFlag (start+t) then 1 else 0

private theorem count_add (start len : ℕ) :
    Nat.count Nat.Prime (start+len) = Nat.count Nat.Prime start + countBlock start len := by
  induction len with
  | zero => simp [countBlock]
  | succ t ih =>
    rw [Nat.add_succ, Nat.count_succ, ih, countBlock, Nat.add_assoc]
    simp only [primeFlag_iff]

private theorem advance {start old new : ℕ} (len : ℕ)
    (h : Nat.count Nat.Prime start = old) (h' : old + countBlock start len = new) :
    Nat.count Nat.Prime (start + len) = new := by rwa [count_add, h]

private theorem prime_at {p i : ℕ} (hc : Nat.count Nat.Prime p = i-1)
    (hp : primeFlag p = true) : pr i = p := by
  unfold pr
  rw [← hc]
  exact Nat.nth_count ((primeFlag_iff _).mp hp)

private theorem witness {n k : ℕ} (hk : 0 < k) (hb : k < 3 * pr n + 9)
    (he : pr (k*n) + pr ((k+2)*n) = 2*pr ((k+1)*n)) :
    0 < a n ∧ a n < 3 * pr n + 9 := by
  let S : Set ℕ := {j | 0 < j ∧ pr (j*n) + pr ((j+2)*n) = 2 * pr ((j+1)*n)}
  have h : k ∈ S := ⟨hk, he⟩
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨k, h⟩)
  exact ⟨hs.1, lt_of_le_of_lt (Nat.sInf_le h) hb⟩

private theorem c0 : Nat.count Nat.Prime 0 = 0 := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2 : Nat.count Nat.Prime 2 = 0 :=
  advance (start := 0) 2 c0 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3 : Nat.count Nat.Prime 3 = 1 :=
  advance (start := 2) 1 c2 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c5 : Nat.count Nat.Prime 5 = 2 :=
  advance (start := 3) 2 c3 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c7 : Nat.count Nat.Prime 7 = 3 :=
  advance (start := 5) 2 c5 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c11 : Nat.count Nat.Prime 11 = 4 :=
  advance (start := 7) 4 c7 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c13 : Nat.count Nat.Prime 13 = 5 :=
  advance (start := 11) 2 c11 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c17 : Nat.count Nat.Prime 17 = 6 :=
  advance (start := 13) 4 c13 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c19 : Nat.count Nat.Prime 19 = 7 :=
  advance (start := 17) 2 c17 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c23 : Nat.count Nat.Prime 23 = 8 :=
  advance (start := 19) 4 c19 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c29 : Nat.count Nat.Prime 29 = 9 :=
  advance (start := 23) 6 c23 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c31 : Nat.count Nat.Prime 31 = 10 :=
  advance (start := 29) 2 c29 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c37 : Nat.count Nat.Prime 37 = 11 :=
  advance (start := 31) 6 c31 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c41 : Nat.count Nat.Prime 41 = 12 :=
  advance (start := 37) 4 c37 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c43 : Nat.count Nat.Prime 43 = 13 :=
  advance (start := 41) 2 c41 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c47 : Nat.count Nat.Prime 47 = 14 :=
  advance (start := 43) 4 c43 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c53 : Nat.count Nat.Prime 53 = 15 :=
  advance (start := 47) 6 c47 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c59 : Nat.count Nat.Prime 59 = 16 :=
  advance (start := 53) 6 c53 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c61 : Nat.count Nat.Prime 61 = 17 :=
  advance (start := 59) 2 c59 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c67 : Nat.count Nat.Prime 67 = 18 :=
  advance (start := 61) 6 c61 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c71 : Nat.count Nat.Prime 71 = 19 :=
  advance (start := 67) 4 c67 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c73 : Nat.count Nat.Prime 73 = 20 :=
  advance (start := 71) 2 c71 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c79 : Nat.count Nat.Prime 79 = 21 :=
  advance (start := 73) 6 c73 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c83 : Nat.count Nat.Prime 83 = 22 :=
  advance (start := 79) 4 c79 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c89 : Nat.count Nat.Prime 89 = 23 :=
  advance (start := 83) 6 c83 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c97 : Nat.count Nat.Prime 97 = 24 :=
  advance (start := 89) 8 c89 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c101 : Nat.count Nat.Prime 101 = 25 :=
  advance (start := 97) 4 c97 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c103 : Nat.count Nat.Prime 103 = 26 :=
  advance (start := 101) 2 c101 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c107 : Nat.count Nat.Prime 107 = 27 :=
  advance (start := 103) 4 c103 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c109 : Nat.count Nat.Prime 109 = 28 :=
  advance (start := 107) 2 c107 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c113 : Nat.count Nat.Prime 113 = 29 :=
  advance (start := 109) 4 c109 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c127 : Nat.count Nat.Prime 127 = 30 :=
  advance (start := 113) 14 c113 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c131 : Nat.count Nat.Prime 131 = 31 :=
  advance (start := 127) 4 c127 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c137 : Nat.count Nat.Prime 137 = 32 :=
  advance (start := 131) 6 c131 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c139 : Nat.count Nat.Prime 139 = 33 :=
  advance (start := 137) 2 c137 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c149 : Nat.count Nat.Prime 149 = 34 :=
  advance (start := 139) 10 c139 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c151 : Nat.count Nat.Prime 151 = 35 :=
  advance (start := 149) 2 c149 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c157 : Nat.count Nat.Prime 157 = 36 :=
  advance (start := 151) 6 c151 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c163 : Nat.count Nat.Prime 163 = 37 :=
  advance (start := 157) 6 c157 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c167 : Nat.count Nat.Prime 167 = 38 :=
  advance (start := 163) 4 c163 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c173 : Nat.count Nat.Prime 173 = 39 :=
  advance (start := 167) 6 c167 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c179 : Nat.count Nat.Prime 179 = 40 :=
  advance (start := 173) 6 c173 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c181 : Nat.count Nat.Prime 181 = 41 :=
  advance (start := 179) 2 c179 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c191 : Nat.count Nat.Prime 191 = 42 :=
  advance (start := 181) 10 c181 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c193 : Nat.count Nat.Prime 193 = 43 :=
  advance (start := 191) 2 c191 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c197 : Nat.count Nat.Prime 197 = 44 :=
  advance (start := 193) 4 c193 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c199 : Nat.count Nat.Prime 199 = 45 :=
  advance (start := 197) 2 c197 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c211 : Nat.count Nat.Prime 211 = 46 :=
  advance (start := 199) 12 c199 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c223 : Nat.count Nat.Prime 223 = 47 :=
  advance (start := 211) 12 c211 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c227 : Nat.count Nat.Prime 227 = 48 :=
  advance (start := 223) 4 c223 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c229 : Nat.count Nat.Prime 229 = 49 :=
  advance (start := 227) 2 c227 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c233 : Nat.count Nat.Prime 233 = 50 :=
  advance (start := 229) 4 c229 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c239 : Nat.count Nat.Prime 239 = 51 :=
  advance (start := 233) 6 c233 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c241 : Nat.count Nat.Prime 241 = 52 :=
  advance (start := 239) 2 c239 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c251 : Nat.count Nat.Prime 251 = 53 :=
  advance (start := 241) 10 c241 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c257 : Nat.count Nat.Prime 257 = 54 :=
  advance (start := 251) 6 c251 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c263 : Nat.count Nat.Prime 263 = 55 :=
  advance (start := 257) 6 c257 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c269 : Nat.count Nat.Prime 269 = 56 :=
  advance (start := 263) 6 c263 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c271 : Nat.count Nat.Prime 271 = 57 :=
  advance (start := 269) 2 c269 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c277 : Nat.count Nat.Prime 277 = 58 :=
  advance (start := 271) 6 c271 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c281 : Nat.count Nat.Prime 281 = 59 :=
  advance (start := 277) 4 c277 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c283 : Nat.count Nat.Prime 283 = 60 :=
  advance (start := 281) 2 c281 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c293 : Nat.count Nat.Prime 293 = 61 :=
  advance (start := 283) 10 c283 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c307 : Nat.count Nat.Prime 307 = 62 :=
  advance (start := 293) 14 c293 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c311 : Nat.count Nat.Prime 311 = 63 :=
  advance (start := 307) 4 c307 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c313 : Nat.count Nat.Prime 313 = 64 :=
  advance (start := 311) 2 c311 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c317 : Nat.count Nat.Prime 317 = 65 :=
  advance (start := 313) 4 c313 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c331 : Nat.count Nat.Prime 331 = 66 :=
  advance (start := 317) 14 c317 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c337 : Nat.count Nat.Prime 337 = 67 :=
  advance (start := 331) 6 c331 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c347 : Nat.count Nat.Prime 347 = 68 :=
  advance (start := 337) 10 c337 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c349 : Nat.count Nat.Prime 349 = 69 :=
  advance (start := 347) 2 c347 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c353 : Nat.count Nat.Prime 353 = 70 :=
  advance (start := 349) 4 c349 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c359 : Nat.count Nat.Prime 359 = 71 :=
  advance (start := 353) 6 c353 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c367 : Nat.count Nat.Prime 367 = 72 :=
  advance (start := 359) 8 c359 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c373 : Nat.count Nat.Prime 373 = 73 :=
  advance (start := 367) 6 c367 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c379 : Nat.count Nat.Prime 379 = 74 :=
  advance (start := 373) 6 c373 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c383 : Nat.count Nat.Prime 383 = 75 :=
  advance (start := 379) 4 c379 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c389 : Nat.count Nat.Prime 389 = 76 :=
  advance (start := 383) 6 c383 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c397 : Nat.count Nat.Prime 397 = 77 :=
  advance (start := 389) 8 c389 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c401 : Nat.count Nat.Prime 401 = 78 :=
  advance (start := 397) 4 c397 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c409 : Nat.count Nat.Prime 409 = 79 :=
  advance (start := 401) 8 c401 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c419 : Nat.count Nat.Prime 419 = 80 :=
  advance (start := 409) 10 c409 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c421 : Nat.count Nat.Prime 421 = 81 :=
  advance (start := 419) 2 c419 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c431 : Nat.count Nat.Prime 431 = 82 :=
  advance (start := 421) 10 c421 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c433 : Nat.count Nat.Prime 433 = 83 :=
  advance (start := 431) 2 c431 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c439 : Nat.count Nat.Prime 439 = 84 :=
  advance (start := 433) 6 c433 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c443 : Nat.count Nat.Prime 443 = 85 :=
  advance (start := 439) 4 c439 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c449 : Nat.count Nat.Prime 449 = 86 :=
  advance (start := 443) 6 c443 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c457 : Nat.count Nat.Prime 457 = 87 :=
  advance (start := 449) 8 c449 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c461 : Nat.count Nat.Prime 461 = 88 :=
  advance (start := 457) 4 c457 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c463 : Nat.count Nat.Prime 463 = 89 :=
  advance (start := 461) 2 c461 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c467 : Nat.count Nat.Prime 467 = 90 :=
  advance (start := 463) 4 c463 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c479 : Nat.count Nat.Prime 479 = 91 :=
  advance (start := 467) 12 c467 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c487 : Nat.count Nat.Prime 487 = 92 :=
  advance (start := 479) 8 c479 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c491 : Nat.count Nat.Prime 491 = 93 :=
  advance (start := 487) 4 c487 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c499 : Nat.count Nat.Prime 499 = 94 :=
  advance (start := 491) 8 c491 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c503 : Nat.count Nat.Prime 503 = 95 :=
  advance (start := 499) 4 c499 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c509 : Nat.count Nat.Prime 509 = 96 :=
  advance (start := 503) 6 c503 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c521 : Nat.count Nat.Prime 521 = 97 :=
  advance (start := 509) 12 c509 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c523 : Nat.count Nat.Prime 523 = 98 :=
  advance (start := 521) 2 c521 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c541 : Nat.count Nat.Prime 541 = 99 :=
  advance (start := 523) 18 c523 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c593 : Nat.count Nat.Prime 593 = 107 :=
  advance (start := 541) 52 c541 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c643 : Nat.count Nat.Prime 643 = 116 :=
  advance (start := 593) 50 c593 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c659 : Nat.count Nat.Prime 659 = 119 :=
  advance (start := 643) 16 c643 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c701 : Nat.count Nat.Prime 701 = 125 :=
  advance (start := 659) 42 c659 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c719 : Nat.count Nat.Prime 719 = 127 :=
  advance (start := 701) 18 c701 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c733 : Nat.count Nat.Prime 733 = 129 :=
  advance (start := 719) 14 c719 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c743 : Nat.count Nat.Prime 743 = 131 :=
  advance (start := 733) 10 c733 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c823 : Nat.count Nat.Prime 823 = 142 :=
  advance (start := 743) 80 c743 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c827 : Nat.count Nat.Prime 827 = 143 :=
  advance (start := 823) 4 c823 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c829 : Nat.count Nat.Prime 829 = 144 :=
  advance (start := 827) 2 c827 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c863 : Nat.count Nat.Prime 863 = 149 :=
  advance (start := 829) 34 c829 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c941 : Nat.count Nat.Prime 941 = 159 :=
  advance (start := 863) 78 c863 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c953 : Nat.count Nat.Prime 953 = 161 :=
  advance (start := 941) 12 c941 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1033 : Nat.count Nat.Prime 1033 = 173 :=
  advance (start := 953) 80 c953 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1117 : Nat.count Nat.Prime 1117 = 186 :=
  advance (start := 1033) 84 c1033 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1163 : Nat.count Nat.Prime 1163 = 191 :=
  advance (start := 1117) 46 c1117 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1213 : Nat.count Nat.Prime 1213 = 197 :=
  advance (start := 1163) 50 c1163 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1223 : Nat.count Nat.Prime 1223 = 199 :=
  advance (start := 1213) 10 c1213 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1237 : Nat.count Nat.Prime 1237 = 202 :=
  advance (start := 1223) 14 c1223 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1249 : Nat.count Nat.Prime 1249 = 203 :=
  advance (start := 1237) 12 c1237 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1381 : Nat.count Nat.Prime 1381 = 220 :=
  advance (start := 1249) 132 c1249 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1453 : Nat.count Nat.Prime 1453 = 230 :=
  advance (start := 1381) 72 c1381 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1549 : Nat.count Nat.Prime 1549 = 243 :=
  advance (start := 1453) 96 c1453 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1553 : Nat.count Nat.Prime 1553 = 244 :=
  advance (start := 1549) 4 c1549 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1583 : Nat.count Nat.Prime 1583 = 249 :=
  advance (start := 1553) 30 c1553 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1693 : Nat.count Nat.Prime 1693 = 263 :=
  advance (start := 1583) 110 c1583 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1747 : Nat.count Nat.Prime 1747 = 271 :=
  advance (start := 1693) 54 c1693 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1811 : Nat.count Nat.Prime 1811 = 279 :=
  advance (start := 1747) 64 c1747 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1877 : Nat.count Nat.Prime 1877 = 287 :=
  advance (start := 1811) 66 c1811 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c1931 : Nat.count Nat.Prime 1931 = 293 :=
  advance (start := 1877) 54 c1877 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2003 : Nat.count Nat.Prime 2003 = 303 :=
  advance (start := 1931) 72 c1931 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2011 : Nat.count Nat.Prime 2011 = 304 :=
  advance (start := 2003) 8 c2003 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2017 : Nat.count Nat.Prime 2017 = 305 :=
  advance (start := 2011) 6 c2011 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2129 : Nat.count Nat.Prime 2129 = 319 :=
  advance (start := 2017) 112 c2017 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2267 : Nat.count Nat.Prime 2267 = 335 :=
  advance (start := 2129) 138 c2129 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2287 : Nat.count Nat.Prime 2287 = 339 :=
  advance (start := 2267) 20 c2267 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2309 : Nat.count Nat.Prime 2309 = 342 :=
  advance (start := 2287) 22 c2287 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2357 : Nat.count Nat.Prime 2357 = 349 :=
  advance (start := 2309) 48 c2309 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2473 : Nat.count Nat.Prime 2473 = 365 :=
  advance (start := 2357) 116 c2357 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2657 : Nat.count Nat.Prime 2657 = 383 :=
  advance (start := 2473) 184 c2473 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2801 : Nat.count Nat.Prime 2801 = 407 :=
  advance (start := 2657) 144 c2657 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2843 : Nat.count Nat.Prime 2843 = 412 :=
  advance (start := 2801) 42 c2801 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2887 : Nat.count Nat.Prime 2887 = 417 :=
  advance (start := 2843) 44 c2843 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2903 : Nat.count Nat.Prime 2903 = 419 :=
  advance (start := 2887) 16 c2887 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2963 : Nat.count Nat.Prime 2963 = 426 :=
  advance (start := 2903) 60 c2903 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c2971 : Nat.count Nat.Prime 2971 = 428 :=
  advance (start := 2963) 8 c2963 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3011 : Nat.count Nat.Prime 3011 = 431 :=
  advance (start := 2971) 40 c2971 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3079 : Nat.count Nat.Prime 3079 = 439 :=
  advance (start := 3011) 68 c3011 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3187 : Nat.count Nat.Prime 3187 = 450 :=
  advance (start := 3079) 108 c3079 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3221 : Nat.count Nat.Prime 3221 = 455 :=
  advance (start := 3187) 34 c3187 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3271 : Nat.count Nat.Prime 3271 = 461 :=
  advance (start := 3221) 50 c3221 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3389 : Nat.count Nat.Prime 3389 = 476 :=
  advance (start := 3271) 118 c3271 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3607 : Nat.count Nat.Prime 3607 = 503 :=
  advance (start := 3389) 218 c3389 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3671 : Nat.count Nat.Prime 3671 = 511 :=
  advance (start := 3607) 64 c3607 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3673 : Nat.count Nat.Prime 3673 = 512 :=
  advance (start := 3671) 2 c3671 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3739 : Nat.count Nat.Prime 3739 = 521 :=
  advance (start := 3673) 66 c3673 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c3821 : Nat.count Nat.Prime 3821 = 529 :=
  advance (start := 3739) 82 c3739 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4003 : Nat.count Nat.Prime 4003 = 551 :=
  advance (start := 3821) 182 c3821 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4057 : Nat.count Nat.Prime 4057 = 559 :=
  advance (start := 4003) 54 c4003 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4096 : Nat.count Nat.Prime 4096 = 564 :=
  advance (start := 4057) 39 c4057 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4157 : Nat.count Nat.Prime 4157 = 571 :=
  advance (start := 4096) 61 c4096 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4211 : Nat.count Nat.Prime 4211 = 575 :=
  advance (start := 4157) 54 c4157 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4253 : Nat.count Nat.Prime 4253 = 582 :=
  advance (start := 4211) 42 c4211 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4357 : Nat.count Nat.Prime 4357 = 594 :=
  advance (start := 4253) 104 c4253 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4547 : Nat.count Nat.Prime 4547 = 615 :=
  advance (start := 4357) 190 c4357 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4591 : Nat.count Nat.Prime 4591 = 620 :=
  advance (start := 4547) 44 c4547 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4657 : Nat.count Nat.Prime 4657 = 629 :=
  advance (start := 4591) 66 c4591 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4729 : Nat.count Nat.Prime 4729 = 637 :=
  advance (start := 4657) 72 c4657 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4751 : Nat.count Nat.Prime 4751 = 639 :=
  advance (start := 4729) 22 c4729 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4789 : Nat.count Nat.Prime 4789 = 643 :=
  advance (start := 4751) 38 c4751 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4813 : Nat.count Nat.Prime 4813 = 647 :=
  advance (start := 4789) 24 c4789 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4937 : Nat.count Nat.Prime 4937 = 659 :=
  advance (start := 4813) 124 c4813 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c4987 : Nat.count Nat.Prime 4987 = 666 :=
  advance (start := 4937) 50 c4937 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c5179 : Nat.count Nat.Prime 5179 = 689 :=
  advance (start := 4987) 192 c4987 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c5233 : Nat.count Nat.Prime 5233 = 695 :=
  advance (start := 5179) 54 c5179 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c5443 : Nat.count Nat.Prime 5443 = 719 :=
  advance (start := 5233) 210 c5233 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c5711 : Nat.count Nat.Prime 5711 = 751 :=
  advance (start := 5443) 268 c5443 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c5737 : Nat.count Nat.Prime 5737 = 753 :=
  advance (start := 5711) 26 c5711 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c5939 : Nat.count Nat.Prime 5939 = 779 :=
  advance (start := 5737) 202 c5737 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c6073 : Nat.count Nat.Prime 6073 = 791 :=
  advance (start := 5939) 134 c5939 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c6131 : Nat.count Nat.Prime 6131 = 798 :=
  advance (start := 6073) 58 c6073 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c6299 : Nat.count Nat.Prime 6299 = 818 :=
  advance (start := 6131) 168 c6131 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c6551 : Nat.count Nat.Prime 6551 = 845 :=
  advance (start := 6299) 252 c6299 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c6577 : Nat.count Nat.Prime 6577 = 850 :=
  advance (start := 6551) 26 c6551 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c6659 : Nat.count Nat.Prime 6659 = 857 :=
  advance (start := 6577) 82 c6577 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c6907 : Nat.count Nat.Prime 6907 = 887 :=
  advance (start := 6659) 248 c6659 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c7237 : Nat.count Nat.Prime 7237 = 924 :=
  advance (start := 6907) 330 c6907 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c8192 : Nat.count Nat.Prime 8192 = 1028 :=
  advance (start := 7237) 955 c7237 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c10163 : Nat.count Nat.Prime 10163 = 1247 :=
  advance (start := 8192) 1971 c8192 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c10303 : Nat.count Nat.Prime 10303 = 1263 :=
  advance (start := 10163) 140 c10163 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c10531 : Nat.count Nat.Prime 10531 = 1287 :=
  advance (start := 10303) 228 c10303 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c10987 : Nat.count Nat.Prime 10987 = 1333 :=
  advance (start := 10531) 456 c10531 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c11059 : Nat.count Nat.Prime 11059 = 1339 :=
  advance (start := 10987) 72 c10987 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c11083 : Nat.count Nat.Prime 11083 = 1342 :=
  advance (start := 11059) 24 c11059 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c11087 : Nat.count Nat.Prime 11087 = 1343 :=
  advance (start := 11083) 4 c11083 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c11251 : Nat.count Nat.Prime 11251 = 1359 :=
  advance (start := 11087) 164 c11087 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c11443 : Nat.count Nat.Prime 11443 = 1379 :=
  advance (start := 11251) 192 c11251 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c11863 : Nat.count Nat.Prime 11863 = 1421 :=
  advance (start := 11443) 420 c11443 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c12011 : Nat.count Nat.Prime 12011 = 1439 :=
  advance (start := 11863) 148 c11863 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c12288 : Nat.count Nat.Prime 12288 = 1469 :=
  advance (start := 12011) 277 c12011 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c12739 : Nat.count Nat.Prime 12739 = 1519 :=
  advance (start := 12288) 451 c12288 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c12919 : Nat.count Nat.Prime 12919 = 1538 :=
  advance (start := 12739) 180 c12739 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c13099 : Nat.count Nat.Prime 13099 = 1557 :=
  advance (start := 12919) 180 c12919 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c13633 : Nat.count Nat.Prime 13633 = 1611 :=
  advance (start := 13099) 534 c13099 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c14143 : Nat.count Nat.Prime 14143 = 1663 :=
  advance (start := 13633) 510 c13633 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c14419 : Nat.count Nat.Prime 14419 = 1689 :=
  advance (start := 14143) 276 c14143 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c14653 : Nat.count Nat.Prime 14653 = 1715 :=
  advance (start := 14419) 234 c14419 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c15013 : Nat.count Nat.Prime 15013 = 1754 :=
  advance (start := 14653) 360 c14653 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c15607 : Nat.count Nat.Prime 15607 = 1819 :=
  advance (start := 15013) 594 c15013 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c15733 : Nat.count Nat.Prime 15733 = 1833 :=
  advance (start := 15607) 126 c15607 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c15859 : Nat.count Nat.Prime 15859 = 1847 :=
  advance (start := 15733) 126 c15733 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c16111 : Nat.count Nat.Prime 16111 = 1875 :=
  advance (start := 15859) 252 c15859 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c16363 : Nat.count Nat.Prime 16363 = 1897 :=
  advance (start := 16111) 252 c16111 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c16384 : Nat.count Nat.Prime 16384 = 1900 :=
  advance (start := 16363) 21 c16363 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c16633 : Nat.count Nat.Prime 16633 = 1923 :=
  advance (start := 16384) 249 c16384 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c16903 : Nat.count Nat.Prime 16903 = 1949 :=
  advance (start := 16633) 270 c16633 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c20357 : Nat.count Nat.Prime 20357 = 2299 :=
  advance (start := 16903) 3454 c16903 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c20480 : Nat.count Nat.Prime 20480 = 2312 :=
  advance (start := 20357) 123 c20357 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c20627 : Nat.count Nat.Prime 20627 = 2324 :=
  advance (start := 20480) 147 c20480 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c20897 : Nat.count Nat.Prime 20897 = 2349 :=
  advance (start := 20627) 270 c20627 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c21401 : Nat.count Nat.Prime 21401 = 2402 :=
  advance (start := 20897) 504 c20897 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c22259 : Nat.count Nat.Prime 22259 = 2491 :=
  advance (start := 21401) 858 c21401 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c22409 : Nat.count Nat.Prime 22409 = 2507 :=
  advance (start := 22259) 150 c22259 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c22709 : Nat.count Nat.Prime 22709 = 2536 :=
  advance (start := 22409) 300 c22409 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c23117 : Nat.count Nat.Prime 23117 = 2580 :=
  advance (start := 22709) 408 c22709 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c23159 : Nat.count Nat.Prime 23159 = 2583 :=
  advance (start := 23117) 42 c23117 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c23291 : Nat.count Nat.Prime 23291 = 2595 :=
  advance (start := 23159) 132 c23159 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c23873 : Nat.count Nat.Prime 23873 = 2654 :=
  advance (start := 23291) 582 c23291 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c23909 : Nat.count Nat.Prime 23909 = 2659 :=
  advance (start := 23873) 36 c23873 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c24576 : Nat.count Nat.Prime 24576 = 2725 :=
  advance (start := 23909) 667 c23909 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c26399 : Nat.count Nat.Prime 26399 = 2899 :=
  advance (start := 24576) 1823 c24576 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c27449 : Nat.count Nat.Prime 27449 = 2999 :=
  advance (start := 26399) 1050 c26399 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c28499 : Nat.count Nat.Prime 28499 = 3099 :=
  advance (start := 27449) 1050 c27449 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c28672 : Nat.count Nat.Prime 28672 = 3124 :=
  advance (start := 28499) 173 c28499 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c29033 : Nat.count Nat.Prime 29033 = 3158 :=
  advance (start := 28672) 361 c28672 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c29921 : Nat.count Nat.Prime 29921 = 3239 :=
  advance (start := 29033) 888 c29033 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c30559 : Nat.count Nat.Prime 30559 = 3299 :=
  advance (start := 29921) 638 c29921 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c30809 : Nat.count Nat.Prime 30809 = 3320 :=
  advance (start := 30559) 250 c30559 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c30871 : Nat.count Nat.Prime 30871 = 3329 :=
  advance (start := 30809) 62 c30809 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c31079 : Nat.count Nat.Prime 31079 = 3347 :=
  advance (start := 30871) 208 c30871 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c31183 : Nat.count Nat.Prime 31183 = 3359 :=
  advance (start := 31079) 104 c31079 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c31721 : Nat.count Nat.Prime 31721 = 3409 :=
  advance (start := 31183) 538 c31183 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c32363 : Nat.count Nat.Prime 32363 = 3471 :=
  advance (start := 31721) 642 c31721 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c32423 : Nat.count Nat.Prime 32423 = 3479 :=
  advance (start := 32363) 60 c32363 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c32491 : Nat.count Nat.Prime 32491 = 3485 :=
  advance (start := 32423) 68 c32423 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c32768 : Nat.count Nat.Prime 32768 = 3512 :=
  advance (start := 32491) 277 c32491 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c32917 : Nat.count Nat.Prime 32917 = 3527 :=
  advance (start := 32768) 149 c32768 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c33317 : Nat.count Nat.Prime 33317 = 3566 :=
  advance (start := 32917) 400 c32917 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c33331 : Nat.count Nat.Prime 33331 = 3568 :=
  advance (start := 33317) 14 c33317 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c33343 : Nat.count Nat.Prime 33343 = 3569 :=
  advance (start := 33331) 12 c33331 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c34171 : Nat.count Nat.Prime 34171 = 3651 :=
  advance (start := 33343) 828 c33343 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c34211 : Nat.count Nat.Prime 34211 = 3653 :=
  advance (start := 34171) 40 c34171 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c34213 : Nat.count Nat.Prime 34213 = 3654 :=
  advance (start := 34211) 2 c34211 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c34549 : Nat.count Nat.Prime 34549 = 3691 :=
  advance (start := 34213) 336 c34213 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c35083 : Nat.count Nat.Prime 35083 = 3739 :=
  advance (start := 34549) 534 c34549 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c35323 : Nat.count Nat.Prime 35323 = 3762 :=
  advance (start := 35083) 240 c35083 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c36097 : Nat.count Nat.Prime 36097 = 3833 :=
  advance (start := 35323) 774 c35323 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c36864 : Nat.count Nat.Prime 36864 = 3908 :=
  advance (start := 36097) 767 c36097 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c38501 : Nat.count Nat.Prime 38501 = 4058 :=
  advance (start := 36864) 1637 c36864 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c38921 : Nat.count Nat.Prime 38921 = 4099 :=
  advance (start := 38501) 420 c38501 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c39341 : Nat.count Nat.Prime 39341 = 4140 :=
  advance (start := 38921) 420 c38921 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c40829 : Nat.count Nat.Prime 40829 = 4274 :=
  advance (start := 39341) 1488 c39341 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c40960 : Nat.count Nat.Prime 40960 = 4288 :=
  advance (start := 40829) 131 c40829 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c41399 : Nat.count Nat.Prime 41399 = 4331 :=
  advance (start := 40960) 439 c40960 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c41969 : Nat.count Nat.Prime 41969 = 4388 :=
  advance (start := 41399) 570 c41399 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c44263 : Nat.count Nat.Prime 44263 = 4605 :=
  advance (start := 41969) 2294 c41969 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c45056 : Nat.count Nat.Prime 45056 = 4678 :=
  advance (start := 44263) 793 c44263 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c45307 : Nat.count Nat.Prime 45307 = 4699 :=
  advance (start := 45056) 251 c45056 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c46351 : Nat.count Nat.Prime 46351 = 4793 :=
  advance (start := 45307) 1044 c45307 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c47119 : Nat.count Nat.Prime 47119 = 4859 :=
  advance (start := 46351) 768 c46351 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c47389 : Nat.count Nat.Prime 47389 = 4886 :=
  advance (start := 47119) 270 c47119 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c47659 : Nat.count Nat.Prime 47659 = 4913 :=
  advance (start := 47389) 270 c47389 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c48049 : Nat.count Nat.Prime 48049 = 4949 :=
  advance (start := 47659) 390 c47659 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c48541 : Nat.count Nat.Prime 48541 = 4994 :=
  advance (start := 48049) 492 c48049 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c49033 : Nat.count Nat.Prime 49033 = 5039 :=
  advance (start := 48541) 492 c48541 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c49152 : Nat.count Nat.Prime 49152 = 5051 :=
  advance (start := 49033) 119 c49033 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c52813 : Nat.count Nat.Prime 52813 = 5389 :=
  advance (start := 49152) 3661 c49152 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c53248 : Nat.count Nat.Prime 53248 = 5432 :=
  advance (start := 52813) 435 c52813 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c53881 : Nat.count Nat.Prime 53881 = 5487 :=
  advance (start := 53248) 633 c53248 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c54949 : Nat.count Nat.Prime 54949 = 5585 :=
  advance (start := 53881) 1068 c53881 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c57344 : Nat.count Nat.Prime 57344 = 5814 :=
  advance (start := 54949) 2395 c54949 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c61043 : Nat.count Nat.Prime 61043 = 6149 :=
  advance (start := 57344) 3699 c57344 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c61440 : Nat.count Nat.Prime 61440 = 6179 :=
  advance (start := 61043) 397 c61043 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c61813 : Nat.count Nat.Prime 61813 = 6215 :=
  advance (start := 61440) 373 c61440 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c61991 : Nat.count Nat.Prime 61991 = 6231 :=
  advance (start := 61813) 178 c61813 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c62533 : Nat.count Nat.Prime 62533 = 6277 :=
  advance (start := 61991) 542 c61991 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c62653 : Nat.count Nat.Prime 62653 = 6289 :=
  advance (start := 62533) 120 c62533 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c62939 : Nat.count Nat.Prime 62939 = 6313 :=
  advance (start := 62653) 286 c62653 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c63493 : Nat.count Nat.Prime 63493 = 6363 :=
  advance (start := 62939) 554 c62939 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c64453 : Nat.count Nat.Prime 64453 = 6449 :=
  advance (start := 63493) 960 c63493 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c65536 : Nat.count Nat.Prime 65536 = 6542 :=
  advance (start := 64453) 1083 c64453 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c69632 : Nat.count Nat.Prime 69632 = 6906 :=
  advance (start := 65536) 4096 c65536 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c73681 : Nat.count Nat.Prime 73681 = 7275 :=
  advance (start := 69632) 4049 c69632 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c73728 : Nat.count Nat.Prime 73728 = 7281 :=
  advance (start := 73681) 47 c73681 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c74449 : Nat.count Nat.Prime 74449 = 7343 :=
  advance (start := 73728) 721 c73728 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c75013 : Nat.count Nat.Prime 75013 = 7394 :=
  advance (start := 74449) 564 c74449 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c75217 : Nat.count Nat.Prime 75217 = 7411 :=
  advance (start := 75013) 204 c75013 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c75577 : Nat.count Nat.Prime 75577 = 7445 :=
  advance (start := 75217) 360 c75217 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c76487 : Nat.count Nat.Prime 76487 = 7523 :=
  advance (start := 75577) 910 c75577 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c76919 : Nat.count Nat.Prime 76919 = 7561 :=
  advance (start := 76487) 432 c76487 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c77351 : Nat.count Nat.Prime 77351 = 7599 :=
  advance (start := 76919) 432 c76919 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c77824 : Nat.count Nat.Prime 77824 = 7649 :=
  advance (start := 77351) 473 c77351 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c81920 : Nat.count Nat.Prime 81920 = 8009 :=
  advance (start := 77824) 4096 c77824 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c83177 : Nat.count Nat.Prime 83177 = 8119 :=
  advance (start := 81920) 1257 c81920 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c83813 : Nat.count Nat.Prime 83813 = 8175 :=
  advance (start := 83177) 636 c83177 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c84449 : Nat.count Nat.Prime 84449 = 8231 :=
  advance (start := 83813) 636 c83813 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c84523 : Nat.count Nat.Prime 84523 = 8240 :=
  advance (start := 84449) 74 c84449 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c85333 : Nat.count Nat.Prime 85333 = 8307 :=
  advance (start := 84523) 810 c84523 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c86016 : Nat.count Nat.Prime 86016 = 8363 :=
  advance (start := 85333) 683 c85333 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c86143 : Nat.count Nat.Prime 86143 = 8374 :=
  advance (start := 86016) 127 c86016 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c89269 : Nat.count Nat.Prime 89269 = 8645 :=
  advance (start := 86143) 3126 c86143 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c89983 : Nat.count Nat.Prime 89983 = 8711 :=
  advance (start := 89269) 714 c89269 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c90112 : Nat.count Nat.Prime 90112 = 8727 :=
  advance (start := 89983) 129 c89983 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c90263 : Nat.count Nat.Prime 90263 = 8741 :=
  advance (start := 90112) 151 c90112 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c90641 : Nat.count Nat.Prime 90641 = 8772 :=
  advance (start := 90263) 378 c90263 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c90697 : Nat.count Nat.Prime 90697 = 8777 :=
  advance (start := 90641) 56 c90641 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c91019 : Nat.count Nat.Prime 91019 = 8803 :=
  advance (start := 90697) 322 c90697 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c94208 : Nat.count Nat.Prime 94208 = 9087 :=
  advance (start := 91019) 3189 c91019 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c96233 : Nat.count Nat.Prime 96233 = 9270 :=
  advance (start := 94208) 2025 c94208 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c96953 : Nat.count Nat.Prime 96953 = 9330 :=
  advance (start := 96233) 720 c96233 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c97103 : Nat.count Nat.Prime 97103 = 9343 :=
  advance (start := 96953) 150 c96953 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c97463 : Nat.count Nat.Prime 97463 = 9373 :=
  advance (start := 97103) 360 c97103 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c97973 : Nat.count Nat.Prime 97973 = 9416 :=
  advance (start := 97463) 510 c97463 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c98304 : Nat.count Nat.Prime 98304 = 9439 :=
  advance (start := 97973) 331 c97973 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c101089 : Nat.count Nat.Prime 101089 = 9679 :=
  advance (start := 98304) 2785 c98304 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c101653 : Nat.count Nat.Prime 101653 = 9734 :=
  advance (start := 101089) 564 c101089 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c102217 : Nat.count Nat.Prime 102217 = 9789 :=
  advance (start := 101653) 564 c101653 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c102400 : Nat.count Nat.Prime 102400 = 9805 :=
  advance (start := 102217) 183 c102217 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c105913 : Nat.count Nat.Prime 105913 = 10097 :=
  advance (start := 102400) 3513 c102400 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c106349 : Nat.count Nat.Prime 106349 = 10136 :=
  advance (start := 105913) 436 c105913 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c106496 : Nat.count Nat.Prime 106496 = 10151 :=
  advance (start := 106349) 147 c106349 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c106501 : Nat.count Nat.Prime 106501 = 10151 :=
  advance (start := 106496) 5 c106496 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c107089 : Nat.count Nat.Prime 107089 = 10205 :=
  advance (start := 106501) 588 c106501 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c107441 : Nat.count Nat.Prime 107441 = 10229 :=
  advance (start := 107089) 352 c107089 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c108533 : Nat.count Nat.Prime 108533 = 10322 :=
  advance (start := 107441) 1092 c107441 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c110592 : Nat.count Nat.Prime 110592 = 10499 :=
  advance (start := 108533) 2059 c108533 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c114688 : Nat.count Nat.Prime 114688 = 10846 :=
  advance (start := 110592) 4096 c110592 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c118399 : Nat.count Nat.Prime 118399 = 11164 :=
  advance (start := 114688) 3711 c114688 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c118784 : Nat.count Nat.Prime 118784 = 11196 :=
  advance (start := 118399) 385 c118399 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c119299 : Nat.count Nat.Prime 119299 = 11241 :=
  advance (start := 118784) 515 c118784 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c120199 : Nat.count Nat.Prime 120199 = 11318 :=
  advance (start := 119299) 900 c119299 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c122880 : Nat.count Nat.Prime 122880 = 11554 :=
  advance (start := 120199) 2681 c120199 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c126976 : Nat.count Nat.Prime 126976 = 11900 :=
  advance (start := 122880) 4096 c122880 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c131072 : Nat.count Nat.Prime 131072 = 12251 :=
  advance (start := 126976) 4096 c126976 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c135168 : Nat.count Nat.Prime 135168 = 12589 :=
  advance (start := 131072) 4096 c131072 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c137251 : Nat.count Nat.Prime 137251 = 12779 :=
  advance (start := 135168) 2083 c135168 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c138337 : Nat.count Nat.Prime 138337 = 12869 :=
  advance (start := 137251) 1086 c137251 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c139264 : Nat.count Nat.Prime 139264 = 12941 :=
  advance (start := 138337) 927 c138337 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c139423 : Nat.count Nat.Prime 139423 = 12959 :=
  advance (start := 139264) 159 c139264 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c143360 : Nat.count Nat.Prime 143360 = 13289 :=
  advance (start := 139423) 3937 c139423 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c147456 : Nat.count Nat.Prime 147456 = 13631 :=
  advance (start := 143360) 4096 c143360 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c150617 : Nat.count Nat.Prime 150617 = 13903 :=
  advance (start := 147456) 3161 c147456 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c151552 : Nat.count Nat.Prime 151552 = 13982 :=
  advance (start := 150617) 935 c150617 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c151637 : Nat.count Nat.Prime 151637 = 13991 :=
  advance (start := 151552) 85 c151552 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c152657 : Nat.count Nat.Prime 152657 = 14079 :=
  advance (start := 151637) 1020 c151637 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c155648 : Nat.count Nat.Prime 155648 = 14327 :=
  advance (start := 152657) 2991 c152657 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c159744 : Nat.count Nat.Prime 159744 = 14662 :=
  advance (start := 155648) 4096 c155648 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c163840 : Nat.count Nat.Prime 163840 = 14999 :=
  advance (start := 159744) 4096 c159744 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c167936 : Nat.count Nat.Prime 167936 = 15334 :=
  advance (start := 163840) 4096 c163840 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c172032 : Nat.count Nat.Prime 172032 = 15670 :=
  advance (start := 167936) 4096 c167936 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c176128 : Nat.count Nat.Prime 176128 = 16003 :=
  advance (start := 172032) 4096 c172032 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c178603 : Nat.count Nat.Prime 178603 = 16211 :=
  advance (start := 176128) 2475 c176128 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c179533 : Nat.count Nat.Prime 179533 = 16295 :=
  advance (start := 178603) 930 c178603 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c180224 : Nat.count Nat.Prime 180224 = 16357 :=
  advance (start := 179533) 691 c179533 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c180463 : Nat.count Nat.Prime 180463 = 16379 :=
  advance (start := 180224) 239 c180224 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c184320 : Nat.count Nat.Prime 184320 = 16690 :=
  advance (start := 180463) 3857 c180463 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c188416 : Nat.count Nat.Prime 188416 = 17032 :=
  advance (start := 184320) 4096 c184320 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c189617 : Nat.count Nat.Prime 189617 = 17135 :=
  advance (start := 188416) 1201 c188416 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c190403 : Nat.count Nat.Prime 190403 = 17198 :=
  advance (start := 189617) 786 c189617 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c191189 : Nat.count Nat.Prime 191189 = 17261 :=
  advance (start := 190403) 786 c190403 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c192512 : Nat.count Nat.Prime 192512 = 17369 :=
  advance (start := 191189) 1323 c191189 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c196608 : Nat.count Nat.Prime 196608 = 17704 :=
  advance (start := 192512) 4096 c192512 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c200704 : Nat.count Nat.Prime 200704 = 18038 :=
  advance (start := 196608) 4096 c196608 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c204800 : Nat.count Nat.Prime 204800 = 18367 :=
  advance (start := 200704) 4096 c200704 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c208896 : Nat.count Nat.Prime 208896 = 18710 :=
  advance (start := 204800) 4096 c204800 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c212992 : Nat.count Nat.Prime 212992 = 19045 :=
  advance (start := 208896) 4096 c208896 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c217088 : Nat.count Nat.Prime 217088 = 19370 :=
  advance (start := 212992) 4096 c212992 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c221184 : Nat.count Nat.Prime 221184 = 19709 :=
  advance (start := 217088) 4096 c217088 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c222289 : Nat.count Nat.Prime 222289 = 19799 :=
  advance (start := 221184) 1105 c221184 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c223219 : Nat.count Nat.Prime 223219 = 19874 :=
  advance (start := 222289) 930 c222289 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c224149 : Nat.count Nat.Prime 224149 = 19949 :=
  advance (start := 223219) 930 c223219 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c225280 : Nat.count Nat.Prime 225280 = 20043 :=
  advance (start := 224149) 1131 c224149 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c229376 : Nat.count Nat.Prime 229376 = 20379 :=
  advance (start := 225280) 4096 c225280 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c233472 : Nat.count Nat.Prime 233472 = 20709 :=
  advance (start := 229376) 4096 c229376 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c237568 : Nat.count Nat.Prime 237568 = 21022 :=
  advance (start := 233472) 4096 c233472 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c241664 : Nat.count Nat.Prime 241664 = 21359 :=
  advance (start := 237568) 4096 c237568 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c245760 : Nat.count Nat.Prime 245760 = 21695 :=
  advance (start := 241664) 4096 c241664 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c249856 : Nat.count Nat.Prime 249856 = 22031 :=
  advance (start := 245760) 4096 c245760 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c253952 : Nat.count Nat.Prime 253952 = 22358 :=
  advance (start := 249856) 4096 c249856 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c258048 : Nat.count Nat.Prime 258048 = 22678 :=
  advance (start := 253952) 4096 c253952 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c259537 : Nat.count Nat.Prime 259537 = 22799 :=
  advance (start := 258048) 1489 c258048 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c260569 : Nat.count Nat.Prime 260569 = 22879 :=
  advance (start := 259537) 1032 c259537 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c261601 : Nat.count Nat.Prime 261601 = 22959 :=
  advance (start := 260569) 1032 c260569 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c262144 : Nat.count Nat.Prime 262144 = 23000 :=
  advance (start := 261601) 543 c261601 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c266240 : Nat.count Nat.Prime 266240 = 23332 :=
  advance (start := 262144) 4096 c262144 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c270336 : Nat.count Nat.Prime 270336 = 23672 :=
  advance (start := 266240) 4096 c266240 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c274432 : Nat.count Nat.Prime 274432 = 23992 :=
  advance (start := 270336) 4096 c270336 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c278528 : Nat.count Nat.Prime 278528 = 24318 :=
  advance (start := 274432) 4096 c274432 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c282624 : Nat.count Nat.Prime 282624 = 24651 :=
  advance (start := 278528) 4096 c278528 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c286720 : Nat.count Nat.Prime 286720 = 24973 :=
  advance (start := 282624) 4096 c282624 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c290816 : Nat.count Nat.Prime 290816 = 25293 :=
  advance (start := 286720) 4096 c286720 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c292703 : Nat.count Nat.Prime 292703 = 25439 :=
  advance (start := 290816) 1887 c290816 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c293507 : Nat.count Nat.Prime 293507 = 25499 :=
  advance (start := 292703) 804 c292703 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c294311 : Nat.count Nat.Prime 294311 = 25559 :=
  advance (start := 293507) 804 c293507 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c294912 : Nat.count Nat.Prime 294912 = 25607 :=
  advance (start := 294311) 601 c294311 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c299008 : Nat.count Nat.Prime 299008 = 25919 :=
  advance (start := 294912) 4096 c294912 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c303104 : Nat.count Nat.Prime 303104 = 26248 :=
  advance (start := 299008) 4096 c299008 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c307200 : Nat.count Nat.Prime 307200 = 26588 :=
  advance (start := 303104) 4096 c303104 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c311296 : Nat.count Nat.Prime 311296 = 26899 :=
  advance (start := 307200) 4096 c307200 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c315392 : Nat.count Nat.Prime 315392 = 27223 :=
  advance (start := 311296) 4096 c311296 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c319488 : Nat.count Nat.Prime 319488 = 27566 :=
  advance (start := 315392) 4096 c315392 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c323584 : Nat.count Nat.Prime 323584 = 27891 :=
  advance (start := 319488) 4096 c319488 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c327680 : Nat.count Nat.Prime 327680 = 28223 :=
  advance (start := 323584) 4096 c323584 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c331776 : Nat.count Nat.Prime 331776 = 28546 :=
  advance (start := 327680) 4096 c327680 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c335872 : Nat.count Nat.Prime 335872 = 28865 :=
  advance (start := 331776) 4096 c331776 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c339968 : Nat.count Nat.Prime 339968 = 29181 :=
  advance (start := 335872) 4096 c335872 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c344064 : Nat.count Nat.Prime 344064 = 29504 :=
  advance (start := 339968) 4096 c339968 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c348160 : Nat.count Nat.Prime 348160 = 29828 :=
  advance (start := 344064) 4096 c344064 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c352256 : Nat.count Nat.Prime 352256 = 30152 :=
  advance (start := 348160) 4096 c348160 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c356352 : Nat.count Nat.Prime 356352 = 30480 :=
  advance (start := 352256) 4096 c352256 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c360448 : Nat.count Nat.Prime 360448 = 30789 :=
  advance (start := 356352) 4096 c356352 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c364544 : Nat.count Nat.Prime 364544 = 31107 :=
  advance (start := 360448) 4096 c360448 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c368640 : Nat.count Nat.Prime 368640 = 31431 :=
  advance (start := 364544) 4096 c364544 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c372736 : Nat.count Nat.Prime 372736 = 31725 :=
  advance (start := 368640) 4096 c368640 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c376832 : Nat.count Nat.Prime 376832 = 32055 :=
  advance (start := 372736) 4096 c372736 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c379909 : Nat.count Nat.Prime 379909 = 32291 :=
  advance (start := 376832) 3077 c376832 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c380928 : Nat.count Nat.Prime 380928 = 32366 :=
  advance (start := 379909) 1019 c379909 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c381169 : Nat.count Nat.Prime 381169 = 32383 :=
  advance (start := 380928) 241 c380928 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c382429 : Nat.count Nat.Prime 382429 = 32475 :=
  advance (start := 381169) 1260 c381169 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c385024 : Nat.count Nat.Prime 385024 = 32683 :=
  advance (start := 382429) 2595 c382429 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c389120 : Nat.count Nat.Prime 389120 = 32995 :=
  advance (start := 385024) 4096 c385024 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c393216 : Nat.count Nat.Prime 393216 = 33335 :=
  advance (start := 389120) 4096 c389120 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c397312 : Nat.count Nat.Prime 397312 = 33647 :=
  advance (start := 393216) 4096 c393216 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c401408 : Nat.count Nat.Prime 401408 = 33961 :=
  advance (start := 397312) 4096 c397312 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c405504 : Nat.count Nat.Prime 405504 = 34262 :=
  advance (start := 401408) 4096 c401408 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c409600 : Nat.count Nat.Prime 409600 = 34579 :=
  advance (start := 405504) 4096 c405504 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c413696 : Nat.count Nat.Prime 413696 = 34891 :=
  advance (start := 409600) 4096 c409600 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c417792 : Nat.count Nat.Prime 417792 = 35213 :=
  advance (start := 413696) 4096 c413696 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c421888 : Nat.count Nat.Prime 421888 = 35531 :=
  advance (start := 417792) 4096 c417792 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c425984 : Nat.count Nat.Prime 425984 = 35851 :=
  advance (start := 421888) 4096 c421888 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c430080 : Nat.count Nat.Prime 430080 = 36168 :=
  advance (start := 425984) 4096 c425984 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c434176 : Nat.count Nat.Prime 434176 = 36493 :=
  advance (start := 430080) 4096 c430080 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c438272 : Nat.count Nat.Prime 438272 = 36809 :=
  advance (start := 434176) 4096 c434176 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c442368 : Nat.count Nat.Prime 442368 = 37126 :=
  advance (start := 438272) 4096 c438272 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c446464 : Nat.count Nat.Prime 446464 = 37450 :=
  advance (start := 442368) 4096 c442368 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c450560 : Nat.count Nat.Prime 450560 = 37757 :=
  advance (start := 446464) 4096 c446464 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c454656 : Nat.count Nat.Prime 454656 = 38057 :=
  advance (start := 450560) 4096 c450560 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c458752 : Nat.count Nat.Prime 458752 = 38368 :=
  advance (start := 454656) 4096 c454656 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c462848 : Nat.count Nat.Prime 462848 = 38666 :=
  advance (start := 458752) 4096 c458752 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c466944 : Nat.count Nat.Prime 466944 = 38980 :=
  advance (start := 462848) 4096 c462848 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c471040 : Nat.count Nat.Prime 471040 = 39311 :=
  advance (start := 466944) 4096 c466944 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c475136 : Nat.count Nat.Prime 475136 = 39627 :=
  advance (start := 471040) 4096 c471040 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c479232 : Nat.count Nat.Prime 479232 = 39949 :=
  advance (start := 475136) 4096 c475136 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c483328 : Nat.count Nat.Prime 483328 = 40264 :=
  advance (start := 479232) 4096 c479232 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c487424 : Nat.count Nat.Prime 487424 = 40558 :=
  advance (start := 483328) 4096 c483328 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c491520 : Nat.count Nat.Prime 491520 = 40883 :=
  advance (start := 487424) 4096 c487424 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c495616 : Nat.count Nat.Prime 495616 = 41202 :=
  advance (start := 491520) 4096 c491520 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c499712 : Nat.count Nat.Prime 499712 = 41519 :=
  advance (start := 495616) 4096 c495616 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c503808 : Nat.count Nat.Prime 503808 = 41817 :=
  advance (start := 499712) 4096 c499712 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c507904 : Nat.count Nat.Prime 507904 = 42132 :=
  advance (start := 503808) 4096 c503808 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c512000 : Nat.count Nat.Prime 512000 = 42445 :=
  advance (start := 507904) 4096 c507904 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c516096 : Nat.count Nat.Prime 516096 = 42745 :=
  advance (start := 512000) 4096 c512000 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c520192 : Nat.count Nat.Prime 520192 = 43073 :=
  advance (start := 516096) 4096 c516096 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c524288 : Nat.count Nat.Prime 524288 = 43390 :=
  advance (start := 520192) 4096 c520192 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c528384 : Nat.count Nat.Prime 528384 = 43703 :=
  advance (start := 524288) 4096 c524288 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c532480 : Nat.count Nat.Prime 532480 = 44011 :=
  advance (start := 528384) 4096 c528384 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c536576 : Nat.count Nat.Prime 536576 = 44319 :=
  advance (start := 532480) 4096 c532480 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c540672 : Nat.count Nat.Prime 540672 = 44622 :=
  advance (start := 536576) 4096 c536576 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c544768 : Nat.count Nat.Prime 544768 = 44930 :=
  advance (start := 540672) 4096 c540672 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c548864 : Nat.count Nat.Prime 548864 = 45235 :=
  advance (start := 544768) 4096 c544768 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c552960 : Nat.count Nat.Prime 552960 = 45544 :=
  advance (start := 548864) 4096 c548864 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c557056 : Nat.count Nat.Prime 557056 = 45858 :=
  advance (start := 552960) 4096 c552960 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c561152 : Nat.count Nat.Prime 561152 = 46170 :=
  advance (start := 557056) 4096 c557056 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c565248 : Nat.count Nat.Prime 565248 = 46463 :=
  advance (start := 561152) 4096 c561152 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c569344 : Nat.count Nat.Prime 569344 = 46769 :=
  advance (start := 565248) 4096 c565248 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c573440 : Nat.count Nat.Prime 573440 = 47088 :=
  advance (start := 569344) 4096 c569344 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c577536 : Nat.count Nat.Prime 577536 = 47401 :=
  advance (start := 573440) 4096 c573440 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c581632 : Nat.count Nat.Prime 581632 = 47711 :=
  advance (start := 577536) 4096 c577536 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c585728 : Nat.count Nat.Prime 585728 = 48018 :=
  advance (start := 581632) 4096 c581632 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c589824 : Nat.count Nat.Prime 589824 = 48340 :=
  advance (start := 585728) 4096 c585728 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c593920 : Nat.count Nat.Prime 593920 = 48640 :=
  advance (start := 589824) 4096 c589824 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c598016 : Nat.count Nat.Prime 598016 = 48954 :=
  advance (start := 593920) 4096 c593920 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c602112 : Nat.count Nat.Prime 602112 = 49258 :=
  advance (start := 598016) 4096 c598016 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c606208 : Nat.count Nat.Prime 606208 = 49569 :=
  advance (start := 602112) 4096 c602112 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c610304 : Nat.count Nat.Prime 610304 = 49878 :=
  advance (start := 606208) 4096 c606208 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c614400 : Nat.count Nat.Prime 614400 = 50185 :=
  advance (start := 610304) 4096 c610304 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c618496 : Nat.count Nat.Prime 618496 = 50505 :=
  advance (start := 614400) 4096 c614400 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c622592 : Nat.count Nat.Prime 622592 = 50805 :=
  advance (start := 618496) 4096 c618496 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c626688 : Nat.count Nat.Prime 626688 = 51101 :=
  advance (start := 622592) 4096 c622592 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c630593 : Nat.count Nat.Prime 630593 = 51380 :=
  advance (start := 626688) 3905 c626688 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c630784 : Nat.count Nat.Prime 630784 = 51392 :=
  advance (start := 630593) 191 c630593 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c631901 : Nat.count Nat.Prime 631901 = 51479 :=
  advance (start := 630784) 1117 c630784 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c633209 : Nat.count Nat.Prime 633209 = 51578 :=
  advance (start := 631901) 1308 c631901 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c634880 : Nat.count Nat.Prime 634880 = 51709 :=
  advance (start := 633209) 1671 c633209 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c634937 : Nat.count Nat.Prime 634937 = 51713 :=
  advance (start := 634880) 57 c634880 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c635969 : Nat.count Nat.Prime 635969 = 51791 :=
  advance (start := 634937) 1032 c634937 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c637001 : Nat.count Nat.Prime 637001 = 51869 :=
  advance (start := 635969) 1032 c635969 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c638976 : Nat.count Nat.Prime 638976 = 51999 :=
  advance (start := 637001) 1975 c637001 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c643072 : Nat.count Nat.Prime 643072 = 52297 :=
  advance (start := 638976) 4096 c638976 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c643507 : Nat.count Nat.Prime 643507 = 52324 :=
  advance (start := 643072) 435 c643072 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c644647 : Nat.count Nat.Prime 644647 = 52415 :=
  advance (start := 643507) 1140 c643507 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c645787 : Nat.count Nat.Prime 645787 = 52506 :=
  advance (start := 644647) 1140 c644647 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c647168 : Nat.count Nat.Prime 647168 = 52609 :=
  advance (start := 645787) 1381 c645787 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c651264 : Nat.count Nat.Prime 651264 = 52915 :=
  advance (start := 647168) 4096 c647168 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c655360 : Nat.count Nat.Prime 655360 = 53228 :=
  advance (start := 651264) 4096 c651264 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c659456 : Nat.count Nat.Prime 659456 = 53520 :=
  advance (start := 655360) 4096 c655360 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c663552 : Nat.count Nat.Prime 663552 = 53828 :=
  advance (start := 659456) 4096 c659456 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c667648 : Nat.count Nat.Prime 667648 = 54141 :=
  advance (start := 663552) 4096 c663552 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c671744 : Nat.count Nat.Prime 671744 = 54439 :=
  advance (start := 667648) 4096 c667648 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c675840 : Nat.count Nat.Prime 675840 = 54748 :=
  advance (start := 671744) 4096 c671744 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c679936 : Nat.count Nat.Prime 679936 = 55056 :=
  advance (start := 675840) 4096 c675840 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c684032 : Nat.count Nat.Prime 684032 = 55362 :=
  advance (start := 679936) 4096 c679936 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c688128 : Nat.count Nat.Prime 688128 = 55672 :=
  advance (start := 684032) 4096 c684032 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c690919 : Nat.count Nat.Prime 690919 = 55871 :=
  advance (start := 688128) 2791 c688128 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c692221 : Nat.count Nat.Prime 692221 = 55968 :=
  advance (start := 690919) 1302 c690919 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c692224 : Nat.count Nat.Prime 692224 = 55969 :=
  advance (start := 692221) 3 c692221 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c693523 : Nat.count Nat.Prime 693523 = 56065 :=
  advance (start := 692224) 1299 c692224 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c696320 : Nat.count Nat.Prime 696320 = 56277 :=
  advance (start := 693523) 2797 c693523 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c700416 : Nat.count Nat.Prime 700416 = 56576 :=
  advance (start := 696320) 4096 c696320 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c704512 : Nat.count Nat.Prime 704512 = 56884 :=
  advance (start := 700416) 4096 c700416 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c708608 : Nat.count Nat.Prime 708608 = 57205 :=
  advance (start := 704512) 4096 c704512 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c712704 : Nat.count Nat.Prime 712704 = 57510 :=
  advance (start := 708608) 4096 c708608 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c716800 : Nat.count Nat.Prime 716800 = 57808 :=
  advance (start := 712704) 4096 c712704 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c720896 : Nat.count Nat.Prime 720896 = 58096 :=
  advance (start := 716800) 4096 c716800 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c724992 : Nat.count Nat.Prime 724992 = 58417 :=
  advance (start := 720896) 4096 c720896 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c729088 : Nat.count Nat.Prime 729088 = 58720 :=
  advance (start := 724992) 4096 c724992 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c733184 : Nat.count Nat.Prime 733184 = 59019 :=
  advance (start := 729088) 4096 c729088 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c737280 : Nat.count Nat.Prime 737280 = 59323 :=
  advance (start := 733184) 4096 c733184 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c741376 : Nat.count Nat.Prime 741376 = 59627 :=
  advance (start := 737280) 4096 c737280 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c745472 : Nat.count Nat.Prime 745472 = 59906 :=
  advance (start := 741376) 4096 c741376 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c749568 : Nat.count Nat.Prime 749568 = 60209 :=
  advance (start := 745472) 4096 c745472 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c753664 : Nat.count Nat.Prime 753664 = 60509 :=
  advance (start := 749568) 4096 c749568 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c757760 : Nat.count Nat.Prime 757760 = 60807 :=
  advance (start := 753664) 4096 c753664 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c761856 : Nat.count Nat.Prime 761856 = 61124 :=
  advance (start := 757760) 4096 c757760 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c765952 : Nat.count Nat.Prime 765952 = 61432 :=
  advance (start := 761856) 4096 c761856 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c770048 : Nat.count Nat.Prime 770048 = 61737 :=
  advance (start := 765952) 4096 c765952 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c774144 : Nat.count Nat.Prime 774144 = 62044 :=
  advance (start := 770048) 4096 c770048 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c778240 : Nat.count Nat.Prime 778240 = 62336 :=
  advance (start := 774144) 4096 c774144 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c782336 : Nat.count Nat.Prime 782336 = 62648 :=
  advance (start := 778240) 4096 c778240 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c786432 : Nat.count Nat.Prime 786432 = 62946 :=
  advance (start := 782336) 4096 c782336 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c790528 : Nat.count Nat.Prime 790528 = 63247 :=
  advance (start := 786432) 4096 c786432 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c794624 : Nat.count Nat.Prime 794624 = 63560 :=
  advance (start := 790528) 4096 c790528 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c798720 : Nat.count Nat.Prime 798720 = 63864 :=
  advance (start := 794624) 4096 c794624 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c802816 : Nat.count Nat.Prime 802816 = 64162 :=
  advance (start := 798720) 4096 c798720 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c806912 : Nat.count Nat.Prime 806912 = 64459 :=
  advance (start := 802816) 4096 c802816 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c811008 : Nat.count Nat.Prime 811008 = 64761 :=
  advance (start := 806912) 4096 c806912 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c815104 : Nat.count Nat.Prime 815104 = 65057 :=
  advance (start := 811008) 4096 c811008 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c819200 : Nat.count Nat.Prime 819200 = 65348 :=
  advance (start := 815104) 4096 c815104 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c823296 : Nat.count Nat.Prime 823296 = 65668 :=
  advance (start := 819200) 4096 c819200 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c827392 : Nat.count Nat.Prime 827392 = 65978 :=
  advance (start := 823296) 4096 c823296 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c831488 : Nat.count Nat.Prime 831488 = 66270 :=
  advance (start := 827392) 4096 c827392 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c835584 : Nat.count Nat.Prime 835584 = 66570 :=
  advance (start := 831488) 4096 c831488 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c839680 : Nat.count Nat.Prime 839680 = 66867 :=
  advance (start := 835584) 4096 c835584 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c843776 : Nat.count Nat.Prime 843776 = 67166 :=
  advance (start := 839680) 4096 c839680 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c847872 : Nat.count Nat.Prime 847872 = 67463 :=
  advance (start := 843776) 4096 c843776 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c848933 : Nat.count Nat.Prime 848933 = 67544 :=
  advance (start := 847872) 1061 c847872 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c850253 : Nat.count Nat.Prime 850253 = 67639 :=
  advance (start := 848933) 1320 c848933 (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem c851573 : Nat.count Nat.Prime 851573 = 67734 :=
  advance (start := 850253) 1320 c850253 (by decide +kernel)

private theorem p1 : pr 1 = 2 := prime_at c2 (by decide +kernel)
private theorem p2 : pr 2 = 3 := prime_at c3 (by decide +kernel)
private theorem p3 : pr 3 = 5 := prime_at c5 (by decide +kernel)
private theorem p4 : pr 4 = 7 := prime_at c7 (by decide +kernel)
private theorem p5 : pr 5 = 11 := prime_at c11 (by decide +kernel)
private theorem p6 : pr 6 = 13 := prime_at c13 (by decide +kernel)
private theorem p7 : pr 7 = 17 := prime_at c17 (by decide +kernel)
private theorem p8 : pr 8 = 19 := prime_at c19 (by decide +kernel)
private theorem p9 : pr 9 = 23 := prime_at c23 (by decide +kernel)
private theorem p10 : pr 10 = 29 := prime_at c29 (by decide +kernel)
private theorem p11 : pr 11 = 31 := prime_at c31 (by decide +kernel)
private theorem p12 : pr 12 = 37 := prime_at c37 (by decide +kernel)
private theorem p13 : pr 13 = 41 := prime_at c41 (by decide +kernel)
private theorem p14 : pr 14 = 43 := prime_at c43 (by decide +kernel)
private theorem p15 : pr 15 = 47 := prime_at c47 (by decide +kernel)
private theorem p16 : pr 16 = 53 := prime_at c53 (by decide +kernel)
private theorem p17 : pr 17 = 59 := prime_at c59 (by decide +kernel)
private theorem p18 : pr 18 = 61 := prime_at c61 (by decide +kernel)
private theorem p19 : pr 19 = 67 := prime_at c67 (by decide +kernel)
private theorem p20 : pr 20 = 71 := prime_at c71 (by decide +kernel)
private theorem p21 : pr 21 = 73 := prime_at c73 (by decide +kernel)
private theorem p22 : pr 22 = 79 := prime_at c79 (by decide +kernel)
private theorem p23 : pr 23 = 83 := prime_at c83 (by decide +kernel)
private theorem p24 : pr 24 = 89 := prime_at c89 (by decide +kernel)
private theorem p25 : pr 25 = 97 := prime_at c97 (by decide +kernel)
private theorem p26 : pr 26 = 101 := prime_at c101 (by decide +kernel)
private theorem p27 : pr 27 = 103 := prime_at c103 (by decide +kernel)
private theorem p28 : pr 28 = 107 := prime_at c107 (by decide +kernel)
private theorem p29 : pr 29 = 109 := prime_at c109 (by decide +kernel)
private theorem p30 : pr 30 = 113 := prime_at c113 (by decide +kernel)
private theorem p31 : pr 31 = 127 := prime_at c127 (by decide +kernel)
private theorem p32 : pr 32 = 131 := prime_at c131 (by decide +kernel)
private theorem p33 : pr 33 = 137 := prime_at c137 (by decide +kernel)
private theorem p34 : pr 34 = 139 := prime_at c139 (by decide +kernel)
private theorem p35 : pr 35 = 149 := prime_at c149 (by decide +kernel)
private theorem p36 : pr 36 = 151 := prime_at c151 (by decide +kernel)
private theorem p37 : pr 37 = 157 := prime_at c157 (by decide +kernel)
private theorem p38 : pr 38 = 163 := prime_at c163 (by decide +kernel)
private theorem p39 : pr 39 = 167 := prime_at c167 (by decide +kernel)
private theorem p40 : pr 40 = 173 := prime_at c173 (by decide +kernel)
private theorem p41 : pr 41 = 179 := prime_at c179 (by decide +kernel)
private theorem p42 : pr 42 = 181 := prime_at c181 (by decide +kernel)
private theorem p43 : pr 43 = 191 := prime_at c191 (by decide +kernel)
private theorem p44 : pr 44 = 193 := prime_at c193 (by decide +kernel)
private theorem p45 : pr 45 = 197 := prime_at c197 (by decide +kernel)
private theorem p46 : pr 46 = 199 := prime_at c199 (by decide +kernel)
private theorem p47 : pr 47 = 211 := prime_at c211 (by decide +kernel)
private theorem p48 : pr 48 = 223 := prime_at c223 (by decide +kernel)
private theorem p49 : pr 49 = 227 := prime_at c227 (by decide +kernel)
private theorem p50 : pr 50 = 229 := prime_at c229 (by decide +kernel)
private theorem p51 : pr 51 = 233 := prime_at c233 (by decide +kernel)
private theorem p52 : pr 52 = 239 := prime_at c239 (by decide +kernel)
private theorem p53 : pr 53 = 241 := prime_at c241 (by decide +kernel)
private theorem p54 : pr 54 = 251 := prime_at c251 (by decide +kernel)
private theorem p55 : pr 55 = 257 := prime_at c257 (by decide +kernel)
private theorem p56 : pr 56 = 263 := prime_at c263 (by decide +kernel)
private theorem p57 : pr 57 = 269 := prime_at c269 (by decide +kernel)
private theorem p58 : pr 58 = 271 := prime_at c271 (by decide +kernel)
private theorem p59 : pr 59 = 277 := prime_at c277 (by decide +kernel)
private theorem p60 : pr 60 = 281 := prime_at c281 (by decide +kernel)
private theorem p61 : pr 61 = 283 := prime_at c283 (by decide +kernel)
private theorem p62 : pr 62 = 293 := prime_at c293 (by decide +kernel)
private theorem p63 : pr 63 = 307 := prime_at c307 (by decide +kernel)
private theorem p64 : pr 64 = 311 := prime_at c311 (by decide +kernel)
private theorem p65 : pr 65 = 313 := prime_at c313 (by decide +kernel)
private theorem p66 : pr 66 = 317 := prime_at c317 (by decide +kernel)
private theorem p67 : pr 67 = 331 := prime_at c331 (by decide +kernel)
private theorem p68 : pr 68 = 337 := prime_at c337 (by decide +kernel)
private theorem p69 : pr 69 = 347 := prime_at c347 (by decide +kernel)
private theorem p70 : pr 70 = 349 := prime_at c349 (by decide +kernel)
private theorem p71 : pr 71 = 353 := prime_at c353 (by decide +kernel)
private theorem p72 : pr 72 = 359 := prime_at c359 (by decide +kernel)
private theorem p73 : pr 73 = 367 := prime_at c367 (by decide +kernel)
private theorem p74 : pr 74 = 373 := prime_at c373 (by decide +kernel)
private theorem p75 : pr 75 = 379 := prime_at c379 (by decide +kernel)
private theorem p76 : pr 76 = 383 := prime_at c383 (by decide +kernel)
private theorem p77 : pr 77 = 389 := prime_at c389 (by decide +kernel)
private theorem p78 : pr 78 = 397 := prime_at c397 (by decide +kernel)
private theorem p79 : pr 79 = 401 := prime_at c401 (by decide +kernel)
private theorem p80 : pr 80 = 409 := prime_at c409 (by decide +kernel)
private theorem p81 : pr 81 = 419 := prime_at c419 (by decide +kernel)
private theorem p82 : pr 82 = 421 := prime_at c421 (by decide +kernel)
private theorem p83 : pr 83 = 431 := prime_at c431 (by decide +kernel)
private theorem p84 : pr 84 = 433 := prime_at c433 (by decide +kernel)
private theorem p85 : pr 85 = 439 := prime_at c439 (by decide +kernel)
private theorem p86 : pr 86 = 443 := prime_at c443 (by decide +kernel)
private theorem p87 : pr 87 = 449 := prime_at c449 (by decide +kernel)
private theorem p88 : pr 88 = 457 := prime_at c457 (by decide +kernel)
private theorem p89 : pr 89 = 461 := prime_at c461 (by decide +kernel)
private theorem p90 : pr 90 = 463 := prime_at c463 (by decide +kernel)
private theorem p91 : pr 91 = 467 := prime_at c467 (by decide +kernel)
private theorem p92 : pr 92 = 479 := prime_at c479 (by decide +kernel)
private theorem p93 : pr 93 = 487 := prime_at c487 (by decide +kernel)
private theorem p94 : pr 94 = 491 := prime_at c491 (by decide +kernel)
private theorem p95 : pr 95 = 499 := prime_at c499 (by decide +kernel)
private theorem p96 : pr 96 = 503 := prime_at c503 (by decide +kernel)
private theorem p97 : pr 97 = 509 := prime_at c509 (by decide +kernel)
private theorem p98 : pr 98 = 521 := prime_at c521 (by decide +kernel)
private theorem p99 : pr 99 = 523 := prime_at c523 (by decide +kernel)
private theorem p100 : pr 100 = 541 := prime_at c541 (by decide +kernel)
private theorem p108 : pr 108 = 593 := prime_at c593 (by decide +kernel)
private theorem p117 : pr 117 = 643 := prime_at c643 (by decide +kernel)
private theorem p120 : pr 120 = 659 := prime_at c659 (by decide +kernel)
private theorem p126 : pr 126 = 701 := prime_at c701 (by decide +kernel)
private theorem p128 : pr 128 = 719 := prime_at c719 (by decide +kernel)
private theorem p130 : pr 130 = 733 := prime_at c733 (by decide +kernel)
private theorem p132 : pr 132 = 743 := prime_at c743 (by decide +kernel)
private theorem p143 : pr 143 = 823 := prime_at c823 (by decide +kernel)
private theorem p144 : pr 144 = 827 := prime_at c827 (by decide +kernel)
private theorem p145 : pr 145 = 829 := prime_at c829 (by decide +kernel)
private theorem p150 : pr 150 = 863 := prime_at c863 (by decide +kernel)
private theorem p160 : pr 160 = 941 := prime_at c941 (by decide +kernel)
private theorem p162 : pr 162 = 953 := prime_at c953 (by decide +kernel)
private theorem p174 : pr 174 = 1033 := prime_at c1033 (by decide +kernel)
private theorem p187 : pr 187 = 1117 := prime_at c1117 (by decide +kernel)
private theorem p192 : pr 192 = 1163 := prime_at c1163 (by decide +kernel)
private theorem p198 : pr 198 = 1213 := prime_at c1213 (by decide +kernel)
private theorem p200 : pr 200 = 1223 := prime_at c1223 (by decide +kernel)
private theorem p203 : pr 203 = 1237 := prime_at c1237 (by decide +kernel)
private theorem p204 : pr 204 = 1249 := prime_at c1249 (by decide +kernel)
private theorem p221 : pr 221 = 1381 := prime_at c1381 (by decide +kernel)
private theorem p231 : pr 231 = 1453 := prime_at c1453 (by decide +kernel)
private theorem p244 : pr 244 = 1549 := prime_at c1549 (by decide +kernel)
private theorem p245 : pr 245 = 1553 := prime_at c1553 (by decide +kernel)
private theorem p250 : pr 250 = 1583 := prime_at c1583 (by decide +kernel)
private theorem p264 : pr 264 = 1693 := prime_at c1693 (by decide +kernel)
private theorem p272 : pr 272 = 1747 := prime_at c1747 (by decide +kernel)
private theorem p280 : pr 280 = 1811 := prime_at c1811 (by decide +kernel)
private theorem p288 : pr 288 = 1877 := prime_at c1877 (by decide +kernel)
private theorem p294 : pr 294 = 1931 := prime_at c1931 (by decide +kernel)
private theorem p304 : pr 304 = 2003 := prime_at c2003 (by decide +kernel)
private theorem p305 : pr 305 = 2011 := prime_at c2011 (by decide +kernel)
private theorem p306 : pr 306 = 2017 := prime_at c2017 (by decide +kernel)
private theorem p320 : pr 320 = 2129 := prime_at c2129 (by decide +kernel)
private theorem p336 : pr 336 = 2267 := prime_at c2267 (by decide +kernel)
private theorem p340 : pr 340 = 2287 := prime_at c2287 (by decide +kernel)
private theorem p343 : pr 343 = 2309 := prime_at c2309 (by decide +kernel)
private theorem p350 : pr 350 = 2357 := prime_at c2357 (by decide +kernel)
private theorem p366 : pr 366 = 2473 := prime_at c2473 (by decide +kernel)
private theorem p384 : pr 384 = 2657 := prime_at c2657 (by decide +kernel)
private theorem p408 : pr 408 = 2801 := prime_at c2801 (by decide +kernel)
private theorem p413 : pr 413 = 2843 := prime_at c2843 (by decide +kernel)
private theorem p418 : pr 418 = 2887 := prime_at c2887 (by decide +kernel)
private theorem p420 : pr 420 = 2903 := prime_at c2903 (by decide +kernel)
private theorem p427 : pr 427 = 2963 := prime_at c2963 (by decide +kernel)
private theorem p429 : pr 429 = 2971 := prime_at c2971 (by decide +kernel)
private theorem p432 : pr 432 = 3011 := prime_at c3011 (by decide +kernel)
private theorem p440 : pr 440 = 3079 := prime_at c3079 (by decide +kernel)
private theorem p451 : pr 451 = 3187 := prime_at c3187 (by decide +kernel)
private theorem p456 : pr 456 = 3221 := prime_at c3221 (by decide +kernel)
private theorem p462 : pr 462 = 3271 := prime_at c3271 (by decide +kernel)
private theorem p477 : pr 477 = 3389 := prime_at c3389 (by decide +kernel)
private theorem p504 : pr 504 = 3607 := prime_at c3607 (by decide +kernel)
private theorem p512 : pr 512 = 3671 := prime_at c3671 (by decide +kernel)
private theorem p513 : pr 513 = 3673 := prime_at c3673 (by decide +kernel)
private theorem p522 : pr 522 = 3739 := prime_at c3739 (by decide +kernel)
private theorem p530 : pr 530 = 3821 := prime_at c3821 (by decide +kernel)
private theorem p552 : pr 552 = 4003 := prime_at c4003 (by decide +kernel)
private theorem p560 : pr 560 = 4057 := prime_at c4057 (by decide +kernel)
private theorem p572 : pr 572 = 4157 := prime_at c4157 (by decide +kernel)
private theorem p576 : pr 576 = 4211 := prime_at c4211 (by decide +kernel)
private theorem p583 : pr 583 = 4253 := prime_at c4253 (by decide +kernel)
private theorem p595 : pr 595 = 4357 := prime_at c4357 (by decide +kernel)
private theorem p616 : pr 616 = 4547 := prime_at c4547 (by decide +kernel)
private theorem p621 : pr 621 = 4591 := prime_at c4591 (by decide +kernel)
private theorem p630 : pr 630 = 4657 := prime_at c4657 (by decide +kernel)
private theorem p638 : pr 638 = 4729 := prime_at c4729 (by decide +kernel)
private theorem p640 : pr 640 = 4751 := prime_at c4751 (by decide +kernel)
private theorem p644 : pr 644 = 4789 := prime_at c4789 (by decide +kernel)
private theorem p648 : pr 648 = 4813 := prime_at c4813 (by decide +kernel)
private theorem p660 : pr 660 = 4937 := prime_at c4937 (by decide +kernel)
private theorem p667 : pr 667 = 4987 := prime_at c4987 (by decide +kernel)
private theorem p690 : pr 690 = 5179 := prime_at c5179 (by decide +kernel)
private theorem p696 : pr 696 = 5233 := prime_at c5233 (by decide +kernel)
private theorem p720 : pr 720 = 5443 := prime_at c5443 (by decide +kernel)
private theorem p752 : pr 752 = 5711 := prime_at c5711 (by decide +kernel)
private theorem p754 : pr 754 = 5737 := prime_at c5737 (by decide +kernel)
private theorem p780 : pr 780 = 5939 := prime_at c5939 (by decide +kernel)
private theorem p792 : pr 792 = 6073 := prime_at c6073 (by decide +kernel)
private theorem p799 : pr 799 = 6131 := prime_at c6131 (by decide +kernel)
private theorem p819 : pr 819 = 6299 := prime_at c6299 (by decide +kernel)
private theorem p846 : pr 846 = 6551 := prime_at c6551 (by decide +kernel)
private theorem p851 : pr 851 = 6577 := prime_at c6577 (by decide +kernel)
private theorem p858 : pr 858 = 6659 := prime_at c6659 (by decide +kernel)
private theorem p888 : pr 888 = 6907 := prime_at c6907 (by decide +kernel)
private theorem p925 : pr 925 = 7237 := prime_at c7237 (by decide +kernel)
private theorem p1248 : pr 1248 = 10163 := prime_at c10163 (by decide +kernel)
private theorem p1264 : pr 1264 = 10303 := prime_at c10303 (by decide +kernel)
private theorem p1288 : pr 1288 = 10531 := prime_at c10531 (by decide +kernel)
private theorem p1334 : pr 1334 = 10987 := prime_at c10987 (by decide +kernel)
private theorem p1340 : pr 1340 = 11059 := prime_at c11059 (by decide +kernel)
private theorem p1343 : pr 1343 = 11083 := prime_at c11083 (by decide +kernel)
private theorem p1344 : pr 1344 = 11087 := prime_at c11087 (by decide +kernel)
private theorem p1360 : pr 1360 = 11251 := prime_at c11251 (by decide +kernel)
private theorem p1380 : pr 1380 = 11443 := prime_at c11443 (by decide +kernel)
private theorem p1422 : pr 1422 = 11863 := prime_at c11863 (by decide +kernel)
private theorem p1440 : pr 1440 = 12011 := prime_at c12011 (by decide +kernel)
private theorem p1520 : pr 1520 = 12739 := prime_at c12739 (by decide +kernel)
private theorem p1539 : pr 1539 = 12919 := prime_at c12919 (by decide +kernel)
private theorem p1558 : pr 1558 = 13099 := prime_at c13099 (by decide +kernel)
private theorem p1612 : pr 1612 = 13633 := prime_at c13633 (by decide +kernel)
private theorem p1664 : pr 1664 = 14143 := prime_at c14143 (by decide +kernel)
private theorem p1690 : pr 1690 = 14419 := prime_at c14419 (by decide +kernel)
private theorem p1716 : pr 1716 = 14653 := prime_at c14653 (by decide +kernel)
private theorem p1755 : pr 1755 = 15013 := prime_at c15013 (by decide +kernel)
private theorem p1820 : pr 1820 = 15607 := prime_at c15607 (by decide +kernel)
private theorem p1834 : pr 1834 = 15733 := prime_at c15733 (by decide +kernel)
private theorem p1848 : pr 1848 = 15859 := prime_at c15859 (by decide +kernel)
private theorem p1876 : pr 1876 = 16111 := prime_at c16111 (by decide +kernel)
private theorem p1898 : pr 1898 = 16363 := prime_at c16363 (by decide +kernel)
private theorem p1924 : pr 1924 = 16633 := prime_at c16633 (by decide +kernel)
private theorem p1950 : pr 1950 = 16903 := prime_at c16903 (by decide +kernel)
private theorem p2300 : pr 2300 = 20357 := prime_at c20357 (by decide +kernel)
private theorem p2325 : pr 2325 = 20627 := prime_at c20627 (by decide +kernel)
private theorem p2350 : pr 2350 = 20897 := prime_at c20897 (by decide +kernel)
private theorem p2403 : pr 2403 = 21401 := prime_at c21401 (by decide +kernel)
private theorem p2492 : pr 2492 = 22259 := prime_at c22259 (by decide +kernel)
private theorem p2508 : pr 2508 = 22409 := prime_at c22409 (by decide +kernel)
private theorem p2537 : pr 2537 = 22709 := prime_at c22709 (by decide +kernel)
private theorem p2581 : pr 2581 = 23117 := prime_at c23117 (by decide +kernel)
private theorem p2584 : pr 2584 = 23159 := prime_at c23159 (by decide +kernel)
private theorem p2596 : pr 2596 = 23291 := prime_at c23291 (by decide +kernel)
private theorem p2655 : pr 2655 = 23873 := prime_at c23873 (by decide +kernel)
private theorem p2660 : pr 2660 = 23909 := prime_at c23909 (by decide +kernel)
private theorem p2900 : pr 2900 = 26399 := prime_at c26399 (by decide +kernel)
private theorem p3000 : pr 3000 = 27449 := prime_at c27449 (by decide +kernel)
private theorem p3100 : pr 3100 = 28499 := prime_at c28499 (by decide +kernel)
private theorem p3159 : pr 3159 = 29033 := prime_at c29033 (by decide +kernel)
private theorem p3240 : pr 3240 = 29921 := prime_at c29921 (by decide +kernel)
private theorem p3300 : pr 3300 = 30559 := prime_at c30559 (by decide +kernel)
private theorem p3321 : pr 3321 = 30809 := prime_at c30809 (by decide +kernel)
private theorem p3330 : pr 3330 = 30871 := prime_at c30871 (by decide +kernel)
private theorem p3348 : pr 3348 = 31079 := prime_at c31079 (by decide +kernel)
private theorem p3360 : pr 3360 = 31183 := prime_at c31183 (by decide +kernel)
private theorem p3410 : pr 3410 = 31721 := prime_at c31721 (by decide +kernel)
private theorem p3472 : pr 3472 = 32363 := prime_at c32363 (by decide +kernel)
private theorem p3480 : pr 3480 = 32423 := prime_at c32423 (by decide +kernel)
private theorem p3486 : pr 3486 = 32491 := prime_at c32491 (by decide +kernel)
private theorem p3528 : pr 3528 = 32917 := prime_at c32917 (by decide +kernel)
private theorem p3567 : pr 3567 = 33317 := prime_at c33317 (by decide +kernel)
private theorem p3569 : pr 3569 = 33331 := prime_at c33331 (by decide +kernel)
private theorem p3570 : pr 3570 = 33343 := prime_at c33343 (by decide +kernel)
private theorem p3652 : pr 3652 = 34171 := prime_at c34171 (by decide +kernel)
private theorem p3654 : pr 3654 = 34211 := prime_at c34211 (by decide +kernel)
private theorem p3655 : pr 3655 = 34213 := prime_at c34213 (by decide +kernel)
private theorem p3692 : pr 3692 = 34549 := prime_at c34549 (by decide +kernel)
private theorem p3740 : pr 3740 = 35083 := prime_at c35083 (by decide +kernel)
private theorem p3763 : pr 3763 = 35323 := prime_at c35323 (by decide +kernel)
private theorem p3834 : pr 3834 = 36097 := prime_at c36097 (by decide +kernel)
private theorem p4059 : pr 4059 = 38501 := prime_at c38501 (by decide +kernel)
private theorem p4100 : pr 4100 = 38921 := prime_at c38921 (by decide +kernel)
private theorem p4141 : pr 4141 = 39341 := prime_at c39341 (by decide +kernel)
private theorem p4275 : pr 4275 = 40829 := prime_at c40829 (by decide +kernel)
private theorem p4332 : pr 4332 = 41399 := prime_at c41399 (by decide +kernel)
private theorem p4389 : pr 4389 = 41969 := prime_at c41969 (by decide +kernel)
private theorem p4606 : pr 4606 = 44263 := prime_at c44263 (by decide +kernel)
private theorem p4700 : pr 4700 = 45307 := prime_at c45307 (by decide +kernel)
private theorem p4794 : pr 4794 = 46351 := prime_at c46351 (by decide +kernel)
private theorem p4860 : pr 4860 = 47119 := prime_at c47119 (by decide +kernel)
private theorem p4887 : pr 4887 = 47389 := prime_at c47389 (by decide +kernel)
private theorem p4914 : pr 4914 = 47659 := prime_at c47659 (by decide +kernel)
private theorem p4950 : pr 4950 = 48049 := prime_at c48049 (by decide +kernel)
private theorem p4995 : pr 4995 = 48541 := prime_at c48541 (by decide +kernel)
private theorem p5040 : pr 5040 = 49033 := prime_at c49033 (by decide +kernel)
private theorem p5390 : pr 5390 = 52813 := prime_at c52813 (by decide +kernel)
private theorem p5488 : pr 5488 = 53881 := prime_at c53881 (by decide +kernel)
private theorem p5586 : pr 5586 = 54949 := prime_at c54949 (by decide +kernel)
private theorem p6150 : pr 6150 = 61043 := prime_at c61043 (by decide +kernel)
private theorem p6216 : pr 6216 = 61813 := prime_at c61813 (by decide +kernel)
private theorem p6232 : pr 6232 = 61991 := prime_at c61991 (by decide +kernel)
private theorem p6278 : pr 6278 = 62533 := prime_at c62533 (by decide +kernel)
private theorem p6290 : pr 6290 = 62653 := prime_at c62653 (by decide +kernel)
private theorem p6314 : pr 6314 = 62939 := prime_at c62939 (by decide +kernel)
private theorem p6364 : pr 6364 = 63493 := prime_at c63493 (by decide +kernel)
private theorem p6450 : pr 6450 = 64453 := prime_at c64453 (by decide +kernel)
private theorem p7276 : pr 7276 = 73681 := prime_at c73681 (by decide +kernel)
private theorem p7344 : pr 7344 = 74449 := prime_at c74449 (by decide +kernel)
private theorem p7395 : pr 7395 = 75013 := prime_at c75013 (by decide +kernel)
private theorem p7412 : pr 7412 = 75217 := prime_at c75217 (by decide +kernel)
private theorem p7446 : pr 7446 = 75577 := prime_at c75577 (by decide +kernel)
private theorem p7524 : pr 7524 = 76487 := prime_at c76487 (by decide +kernel)
private theorem p7562 : pr 7562 = 76919 := prime_at c76919 (by decide +kernel)
private theorem p7600 : pr 7600 = 77351 := prime_at c77351 (by decide +kernel)
private theorem p8120 : pr 8120 = 83177 := prime_at c83177 (by decide +kernel)
private theorem p8176 : pr 8176 = 83813 := prime_at c83813 (by decide +kernel)
private theorem p8232 : pr 8232 = 84449 := prime_at c84449 (by decide +kernel)
private theorem p8241 : pr 8241 = 84523 := prime_at c84523 (by decide +kernel)
private theorem p8308 : pr 8308 = 85333 := prime_at c85333 (by decide +kernel)
private theorem p8375 : pr 8375 = 86143 := prime_at c86143 (by decide +kernel)
private theorem p8646 : pr 8646 = 89269 := prime_at c89269 (by decide +kernel)
private theorem p8712 : pr 8712 = 89983 := prime_at c89983 (by decide +kernel)
private theorem p8742 : pr 8742 = 90263 := prime_at c90263 (by decide +kernel)
private theorem p8773 : pr 8773 = 90641 := prime_at c90641 (by decide +kernel)
private theorem p8778 : pr 8778 = 90697 := prime_at c90697 (by decide +kernel)
private theorem p8804 : pr 8804 = 91019 := prime_at c91019 (by decide +kernel)
private theorem p9271 : pr 9271 = 96233 := prime_at c96233 (by decide +kernel)
private theorem p9331 : pr 9331 = 96953 := prime_at c96953 (by decide +kernel)
private theorem p9344 : pr 9344 = 97103 := prime_at c97103 (by decide +kernel)
private theorem p9374 : pr 9374 = 97463 := prime_at c97463 (by decide +kernel)
private theorem p9417 : pr 9417 = 97973 := prime_at c97973 (by decide +kernel)
private theorem p9680 : pr 9680 = 101089 := prime_at c101089 (by decide +kernel)
private theorem p9735 : pr 9735 = 101653 := prime_at c101653 (by decide +kernel)
private theorem p9790 : pr 9790 = 102217 := prime_at c102217 (by decide +kernel)
private theorem p10098 : pr 10098 = 105913 := prime_at c105913 (by decide +kernel)
private theorem p10137 : pr 10137 = 106349 := prime_at c106349 (by decide +kernel)
private theorem p10152 : pr 10152 = 106501 := prime_at c106501 (by decide +kernel)
private theorem p10206 : pr 10206 = 107089 := prime_at c107089 (by decide +kernel)
private theorem p10230 : pr 10230 = 107441 := prime_at c107441 (by decide +kernel)
private theorem p10323 : pr 10323 = 108533 := prime_at c108533 (by decide +kernel)
private theorem p11165 : pr 11165 = 118399 := prime_at c118399 (by decide +kernel)
private theorem p11242 : pr 11242 = 119299 := prime_at c119299 (by decide +kernel)
private theorem p11319 : pr 11319 = 120199 := prime_at c120199 (by decide +kernel)
private theorem p12780 : pr 12780 = 137251 := prime_at c137251 (by decide +kernel)
private theorem p12870 : pr 12870 = 138337 := prime_at c138337 (by decide +kernel)
private theorem p12960 : pr 12960 = 139423 := prime_at c139423 (by decide +kernel)
private theorem p13904 : pr 13904 = 150617 := prime_at c150617 (by decide +kernel)
private theorem p13992 : pr 13992 = 151637 := prime_at c151637 (by decide +kernel)
private theorem p14080 : pr 14080 = 152657 := prime_at c152657 (by decide +kernel)
private theorem p16212 : pr 16212 = 178603 := prime_at c178603 (by decide +kernel)
private theorem p16296 : pr 16296 = 179533 := prime_at c179533 (by decide +kernel)
private theorem p16380 : pr 16380 = 180463 := prime_at c180463 (by decide +kernel)
private theorem p17136 : pr 17136 = 189617 := prime_at c189617 (by decide +kernel)
private theorem p17199 : pr 17199 = 190403 := prime_at c190403 (by decide +kernel)
private theorem p17262 : pr 17262 = 191189 := prime_at c191189 (by decide +kernel)
private theorem p19800 : pr 19800 = 222289 := prime_at c222289 (by decide +kernel)
private theorem p19875 : pr 19875 = 223219 := prime_at c223219 (by decide +kernel)
private theorem p19950 : pr 19950 = 224149 := prime_at c224149 (by decide +kernel)
private theorem p22800 : pr 22800 = 259537 := prime_at c259537 (by decide +kernel)
private theorem p22880 : pr 22880 = 260569 := prime_at c260569 (by decide +kernel)
private theorem p22960 : pr 22960 = 261601 := prime_at c261601 (by decide +kernel)
private theorem p25440 : pr 25440 = 292703 := prime_at c292703 (by decide +kernel)
private theorem p25500 : pr 25500 = 293507 := prime_at c293507 (by decide +kernel)
private theorem p25560 : pr 25560 = 294311 := prime_at c294311 (by decide +kernel)
private theorem p32292 : pr 32292 = 379909 := prime_at c379909 (by decide +kernel)
private theorem p32384 : pr 32384 = 381169 := prime_at c381169 (by decide +kernel)
private theorem p32476 : pr 32476 = 382429 := prime_at c382429 (by decide +kernel)
private theorem p51381 : pr 51381 = 630593 := prime_at c630593 (by decide +kernel)
private theorem p51480 : pr 51480 = 631901 := prime_at c631901 (by decide +kernel)
private theorem p51579 : pr 51579 = 633209 := prime_at c633209 (by decide +kernel)
private theorem p51714 : pr 51714 = 634937 := prime_at c634937 (by decide +kernel)
private theorem p51792 : pr 51792 = 635969 := prime_at c635969 (by decide +kernel)
private theorem p51870 : pr 51870 = 637001 := prime_at c637001 (by decide +kernel)
private theorem p52325 : pr 52325 = 643507 := prime_at c643507 (by decide +kernel)
private theorem p52416 : pr 52416 = 644647 := prime_at c644647 (by decide +kernel)
private theorem p52507 : pr 52507 = 645787 := prime_at c645787 (by decide +kernel)
private theorem p55872 : pr 55872 = 690919 := prime_at c690919 (by decide +kernel)
private theorem p55969 : pr 55969 = 692221 := prime_at c692221 (by decide +kernel)
private theorem p56066 : pr 56066 = 693523 := prime_at c693523 (by decide +kernel)
private theorem p67545 : pr 67545 = 848933 := prime_at c848933 (by decide +kernel)
private theorem p67640 : pr 67640 = 850253 := prime_at c850253 (by decide +kernel)
private theorem p67735 : pr 67735 = 851573 := prime_at c851573 (by decide +kernel)

private theorem row1 : 0 < a 1 ∧ a 1 < 3 * pr 1 + 9 := by
  apply witness (k := 2) (by decide)
  · rw [p1]
    decide
  · change pr 2 + pr 4 = 2 * pr 3
    rw [p2, p4, p3]

private theorem row2 : 0 < a 2 ∧ a 2 < 3 * pr 2 + 9 := by
  apply witness (k := 2) (by decide)
  · rw [p2]
    decide
  · change pr 4 + pr 8 = 2 * pr 6
    rw [p4, p8, p6]

private theorem row3 : 0 < a 3 ∧ a 3 < 3 * pr 3 + 9 := by
  apply witness (k := 17) (by decide)
  · rw [p3]
    decide
  · change pr 51 + pr 57 = 2 * pr 54
    rw [p51, p57, p54]

private theorem row4 : 0 < a 4 ∧ a 4 < 3 * pr 4 + 9 := by
  apply witness (k := 4) (by decide)
  · rw [p4]
    decide
  · change pr 16 + pr 24 = 2 * pr 20
    rw [p16, p24, p20]

private theorem row5 : 0 < a 5 ∧ a 5 < 3 * pr 5 + 9 := by
  apply witness (k := 1) (by decide)
  · rw [p5]
    decide
  · change pr 5 + pr 15 = 2 * pr 10
    rw [p5, p15, p10]

private theorem row6 : 0 < a 6 ∧ a 6 < 3 * pr 6 + 9 := by
  apply witness (k := 1) (by decide)
  · rw [p6]
    decide
  · change pr 6 + pr 18 = 2 * pr 12
    rw [p6, p18, p12]

private theorem row7 : 0 < a 7 ∧ a 7 < 3 * pr 7 + 9 := by
  apply witness (k := 59) (by decide)
  · rw [p7]
    decide
  · change pr 413 + pr 427 = 2 * pr 420
    rw [p413, p427, p420]

private theorem row8 : 0 < a 8 ∧ a 8 < 3 * pr 8 + 9 := by
  apply witness (k := 3) (by decide)
  · rw [p8]
    decide
  · change pr 24 + pr 40 = 2 * pr 32
    rw [p24, p40, p32]

private theorem row9 : 0 < a 9 ∧ a 9 < 3 * pr 9 + 9 := by
  apply witness (k := 56) (by decide)
  · rw [p9]
    decide
  · change pr 504 + pr 522 = 2 * pr 513
    rw [p504, p522, p513]

private theorem row10 : 0 < a 10 ∧ a 10 < 3 * pr 10 + 9 := by
  apply witness (k := 1) (by decide)
  · rw [p10]
    decide
  · change pr 10 + pr 30 = 2 * pr 20
    rw [p10, p30, p20]

private theorem row11 : 0 < a 11 ∧ a 11 < 3 * pr 11 + 9 := by
  apply witness (k := 39) (by decide)
  · rw [p11]
    decide
  · change pr 429 + pr 451 = 2 * pr 440
    rw [p429, p451, p440]

private theorem row12 : 0 < a 12 ∧ a 12 < 3 * pr 12 + 9 := by
  apply witness (k := 10) (by decide)
  · rw [p12]
    decide
  · change pr 120 + pr 144 = 2 * pr 132
    rw [p120, p144, p132]

private theorem row13 : 0 < a 13 ∧ a 13 < 3 * pr 13 + 9 := by
  apply witness (k := 9) (by decide)
  · rw [p13]
    decide
  · change pr 117 + pr 143 = 2 * pr 130
    rw [p117, p143, p130]

private theorem row14 : 0 < a 14 ∧ a 14 < 3 * pr 14 + 9 := by
  apply witness (k := 130) (by decide)
  · rw [p14]
    decide
  · change pr 1820 + pr 1848 = 2 * pr 1834
    rw [p1820, p1848, p1834]

private theorem row15 : 0 < a 15 ∧ a 15 < 3 * pr 15 + 9 := by
  apply witness (k := 2) (by decide)
  · rw [p15]
    decide
  · change pr 30 + pr 60 = 2 * pr 45
    rw [p30, p60, p45]

private theorem row16 : 0 < a 16 ∧ a 16 < 3 * pr 16 + 9 := by
  apply witness (k := 18) (by decide)
  · rw [p16]
    decide
  · change pr 288 + pr 320 = 2 * pr 304
    rw [p288, p320, p304]

private theorem row17 : 0 < a 17 ∧ a 17 < 3 * pr 17 + 9 := by
  apply witness (k := 11) (by decide)
  · rw [p17]
    decide
  · change pr 187 + pr 221 = 2 * pr 204
    rw [p187, p221, p204]

private theorem row18 : 0 < a 18 ∧ a 18 < 3 * pr 18 + 9 := by
  apply witness (k := 7) (by decide)
  · rw [p18]
    decide
  · change pr 126 + pr 162 = 2 * pr 144
    rw [p126, p162, p144]

private theorem row19 : 0 < a 19 ∧ a 19 < 3 * pr 19 + 9 := by
  apply witness (k := 80) (by decide)
  · rw [p19]
    decide
  · change pr 1520 + pr 1558 = 2 * pr 1539
    rw [p1520, p1558, p1539]

private theorem row20 : 0 < a 20 ∧ a 20 < 3 * pr 20 + 9 := by
  apply witness (k := 67) (by decide)
  · rw [p20]
    decide
  · change pr 1340 + pr 1380 = 2 * pr 1360
    rw [p1340, p1380, p1360]

private theorem row21 : 0 < a 21 ∧ a 21 < 3 * pr 21 + 9 := by
  apply witness (k := 2) (by decide)
  · rw [p21]
    decide
  · change pr 42 + pr 84 = 2 * pr 63
    rw [p42, p84, p63]

private theorem row22 : 0 < a 22 ∧ a 22 < 3 * pr 22 + 9 := by
  apply witness (k := 19) (by decide)
  · rw [p22]
    decide
  · change pr 418 + pr 462 = 2 * pr 440
    rw [p418, p462, p440]

private theorem row23 : 0 < a 23 ∧ a 23 < 3 * pr 23 + 9 := by
  apply witness (k := 27) (by decide)
  · rw [p23]
    decide
  · change pr 621 + pr 667 = 2 * pr 644
    rw [p621, p667, p644]

private theorem row24 : 0 < a 24 ∧ a 24 < 3 * pr 24 + 9 := by
  apply witness (k := 17) (by decide)
  · rw [p24]
    decide
  · change pr 408 + pr 456 = 2 * pr 432
    rw [p408, p456, p432]

private theorem row25 : 0 < a 25 ∧ a 25 < 3 * pr 25 + 9 := by
  apply witness (k := 92) (by decide)
  · rw [p25]
    decide
  · change pr 2300 + pr 2350 = 2 * pr 2325
    rw [p2300, p2350, p2325]

private theorem row26 : 0 < a 26 ∧ a 26 < 3 * pr 26 + 9 := by
  apply witness (k := 73) (by decide)
  · rw [p26]
    decide
  · change pr 1898 + pr 1950 = 2 * pr 1924
    rw [p1898, p1950, p1924]

private theorem row27 : 0 < a 27 ∧ a 27 < 3 * pr 27 + 9 := by
  apply witness (k := 180) (by decide)
  · rw [p27]
    decide
  · change pr 4860 + pr 4914 = 2 * pr 4887
    rw [p4860, p4914, p4887]

private theorem row28 : 0 < a 28 ∧ a 28 < 3 * pr 28 + 9 := by
  apply witness (k := 65) (by decide)
  · rw [p28]
    decide
  · change pr 1820 + pr 1876 = 2 * pr 1848
    rw [p1820, p1876, p1848]

private theorem row29 : 0 < a 29 ∧ a 29 < 3 * pr 29 + 9 := by
  apply witness (k := 5) (by decide)
  · rw [p29]
    decide
  · change pr 145 + pr 203 = 2 * pr 174
    rw [p145, p203, p174]

private theorem row30 : 0 < a 30 ∧ a 30 < 3 * pr 30 + 9 := by
  apply witness (k := 110) (by decide)
  · rw [p30]
    decide
  · change pr 3300 + pr 3360 = 2 * pr 3330
    rw [p3300, p3360, p3330]

private theorem row31 : 0 < a 31 ∧ a 31 < 3 * pr 31 + 9 := by
  apply witness (k := 282) (by decide)
  · rw [p31]
    decide
  · change pr 8742 + pr 8804 = 2 * pr 8773
    rw [p8742, p8804, p8773]

private theorem row32 : 0 < a 32 ∧ a 32 < 3 * pr 32 + 9 := by
  apply witness (k := 4) (by decide)
  · rw [p32]
    decide
  · change pr 128 + pr 192 = 2 * pr 160
    rw [p128, p192, p160]

private theorem row33 : 0 < a 33 ∧ a 33 < 3 * pr 33 + 9 := by
  apply witness (k := 6) (by decide)
  · rw [p33]
    decide
  · change pr 198 + pr 264 = 2 * pr 231
    rw [p198, p264, p231]

private theorem row34 : 0 < a 34 ∧ a 34 < 3 * pr 34 + 9 := by
  apply witness (k := 8) (by decide)
  · rw [p34]
    decide
  · change pr 272 + pr 340 = 2 * pr 306
    rw [p272, p340, p306]

private theorem row35 : 0 < a 35 ∧ a 35 < 3 * pr 35 + 9 := by
  apply witness (k := 16) (by decide)
  · rw [p35]
    decide
  · change pr 560 + pr 630 = 2 * pr 595
    rw [p560, p630, p595]

private theorem row36 : 0 < a 36 ∧ a 36 < 3 * pr 36 + 9 := by
  apply witness (k := 2) (by decide)
  · rw [p36]
    decide
  · change pr 72 + pr 144 = 2 * pr 108
    rw [p72, p144, p108]

private theorem row37 : 0 < a 37 ∧ a 37 < 3 * pr 37 + 9 := by
  apply witness (k := 23) (by decide)
  · rw [p37]
    decide
  · change pr 851 + pr 925 = 2 * pr 888
    rw [p851, p925, p888]

private theorem row38 : 0 < a 38 ∧ a 38 < 3 * pr 38 + 9 := by
  apply witness (k := 198) (by decide)
  · rw [p38]
    decide
  · change pr 7524 + pr 7600 = 2 * pr 7562
    rw [p7524, p7600, p7562]

private theorem row39 : 0 < a 39 ∧ a 39 < 3 * pr 39 + 9 := by
  apply witness (k := 20) (by decide)
  · rw [p39]
    decide
  · change pr 780 + pr 858 = 2 * pr 819
    rw [p780, p858, p819]

private theorem row40 : 0 < a 40 ∧ a 40 < 3 * pr 40 + 9 := by
  apply witness (k := 3) (by decide)
  · rw [p40]
    decide
  · change pr 120 + pr 200 = 2 * pr 160
    rw [p120, p200, p160]

private theorem row41 : 0 < a 41 ∧ a 41 < 3 * pr 41 + 9 := by
  apply witness (k := 99) (by decide)
  · rw [p41]
    decide
  · change pr 4059 + pr 4141 = 2 * pr 4100
    rw [p4059, p4141, p4100]

private theorem row42 : 0 < a 42 ∧ a 42 < 3 * pr 42 + 9 := by
  apply witness (k := 83) (by decide)
  · rw [p42]
    decide
  · change pr 3486 + pr 3570 = 2 * pr 3528
    rw [p3486, p3570, p3528]

private theorem row43 : 0 < a 43 ∧ a 43 < 3 * pr 43 + 9 := by
  apply witness (k := 217) (by decide)
  · rw [p43]
    decide
  · change pr 9331 + pr 9417 = 2 * pr 9374
    rw [p9331, p9417, p9374]

private theorem row44 : 0 < a 44 ∧ a 44 < 3 * pr 44 + 9 := by
  apply witness (k := 13) (by decide)
  · rw [p44]
    decide
  · change pr 572 + pr 660 = 2 * pr 616
    rw [p572, p660, p616]

private theorem row45 : 0 < a 45 ∧ a 45 < 3 * pr 45 + 9 := by
  apply witness (k := 110) (by decide)
  · rw [p45]
    decide
  · change pr 4950 + pr 5040 = 2 * pr 4995
    rw [p4950, p5040, p4995]

private theorem row46 : 0 < a 46 ∧ a 46 < 3 * pr 46 + 9 := by
  apply witness (k := 28) (by decide)
  · rw [p46]
    decide
  · change pr 1288 + pr 1380 = 2 * pr 1334
    rw [p1288, p1380, p1334]

private theorem row47 : 0 < a 47 ∧ a 47 < 3 * pr 47 + 9 := by
  apply witness (k := 16) (by decide)
  · rw [p47]
    decide
  · change pr 752 + pr 846 = 2 * pr 799
    rw [p752, p846, p799]

private theorem row48 : 0 < a 48 ∧ a 48 < 3 * pr 48 + 9 := by
  apply witness (k := 6) (by decide)
  · rw [p48]
    decide
  · change pr 288 + pr 384 = 2 * pr 336
    rw [p288, p384, p336]

private theorem row49 : 0 < a 49 ∧ a 49 < 3 * pr 49 + 9 := by
  apply witness (k := 5) (by decide)
  · rw [p49]
    decide
  · change pr 245 + pr 343 = 2 * pr 294
    rw [p245, p343, p294]

private theorem row50 : 0 < a 50 ∧ a 50 < 3 * pr 50 + 9 := by
  apply witness (k := 3) (by decide)
  · rw [p50]
    decide
  · change pr 150 + pr 250 = 2 * pr 200
    rw [p150, p250, p200]

private theorem row51 : 0 < a 51 ∧ a 51 < 3 * pr 51 + 9 := by
  apply witness (k := 144) (by decide)
  · rw [p51]
    decide
  · change pr 7344 + pr 7446 = 2 * pr 7395
    rw [p7344, p7446, p7395]

private theorem row52 : 0 < a 52 ∧ a 52 < 3 * pr 52 + 9 := by
  apply witness (k := 31) (by decide)
  · rw [p52]
    decide
  · change pr 1612 + pr 1716 = 2 * pr 1664
    rw [p1612, p1716, p1664]

private theorem row53 : 0 < a 53 ∧ a 53 < 3 * pr 53 + 9 := by
  apply witness (k := 9) (by decide)
  · rw [p53]
    decide
  · change pr 477 + pr 583 = 2 * pr 530
    rw [p477, p583, p530]

private theorem row54 : 0 < a 54 ∧ a 54 < 3 * pr 54 + 9 := by
  apply witness (k := 187) (by decide)
  · rw [p54]
    decide
  · change pr 10098 + pr 10206 = 2 * pr 10152
    rw [p10098, p10206, p10152]

private theorem row55 : 0 < a 55 ∧ a 55 < 3 * pr 55 + 9 := by
  apply witness (k := 176) (by decide)
  · rw [p55]
    decide
  · change pr 9680 + pr 9790 = 2 * pr 9735
    rw [p9680, p9790, p9735]

private theorem row56 : 0 < a 56 ∧ a 56 < 3 * pr 56 + 9 := by
  apply witness (k := 145) (by decide)
  · rw [p56]
    decide
  · change pr 8120 + pr 8232 = 2 * pr 8176
    rw [p8120, p8232, p8176]

private theorem row57 : 0 < a 57 ∧ a 57 < 3 * pr 57 + 9 := by
  apply witness (k := 75) (by decide)
  · rw [p57]
    decide
  · change pr 4275 + pr 4389 = 2 * pr 4332
    rw [p4275, p4389, p4332]

private theorem row58 : 0 < a 58 ∧ a 58 < 3 * pr 58 + 9 := by
  apply witness (k := 11) (by decide)
  · rw [p58]
    decide
  · change pr 638 + pr 754 = 2 * pr 696
    rw [p638, p754, p696]

private theorem row59 : 0 < a 59 ∧ a 59 < 3 * pr 59 + 9 := by
  apply witness (k := 43) (by decide)
  · rw [p59]
    decide
  · change pr 2537 + pr 2655 = 2 * pr 2596
    rw [p2537, p2655, p2596]

private theorem row60 : 0 < a 60 ∧ a 60 < 3 * pr 60 + 9 := by
  apply witness (k := 424) (by decide)
  · rw [p60]
    decide
  · change pr 25440 + pr 25560 = 2 * pr 25500
    rw [p25440, p25560, p25500]

private theorem row61 : 0 < a 61 ∧ a 61 < 3 * pr 61 + 9 := by
  apply witness (k := 4) (by decide)
  · rw [p61]
    decide
  · change pr 244 + pr 366 = 2 * pr 305
    rw [p244, p366, p305]

private theorem row62 : 0 < a 62 ∧ a 62 < 3 * pr 62 + 9 := by
  apply witness (k := 54) (by decide)
  · rw [p62]
    decide
  · change pr 3348 + pr 3472 = 2 * pr 3410
    rw [p3348, p3472, p3410]

private theorem row63 : 0 < a 63 ∧ a 63 < 3 * pr 63 + 9 := by
  apply witness (k := 272) (by decide)
  · rw [p63]
    decide
  · change pr 17136 + pr 17262 = 2 * pr 17199
    rw [p17136, p17262, p17199]

private theorem row64 : 0 < a 64 ∧ a 64 < 3 * pr 64 + 9 := by
  apply witness (k := 8) (by decide)
  · rw [p64]
    decide
  · change pr 512 + pr 640 = 2 * pr 576
    rw [p512, p640, p576]

private theorem row65 : 0 < a 65 ∧ a 65 < 3 * pr 65 + 9 := by
  apply witness (k := 26) (by decide)
  · rw [p65]
    decide
  · change pr 1690 + pr 1820 = 2 * pr 1755
    rw [p1690, p1820, p1755]

private theorem row66 : 0 < a 66 ∧ a 66 < 3 * pr 66 + 9 := by
  apply witness (k := 131) (by decide)
  · rw [p66]
    decide
  · change pr 8646 + pr 8778 = 2 * pr 8712
    rw [p8646, p8778, p8712]

private theorem row67 : 0 < a 67 ∧ a 67 < 3 * pr 67 + 9 := by
  apply witness (k := 123) (by decide)
  · rw [p67]
    decide
  · change pr 8241 + pr 8375 = 2 * pr 8308
    rw [p8241, p8375, p8308]

private theorem row68 : 0 < a 68 ∧ a 68 < 3 * pr 68 + 9 := by
  apply witness (k := 107) (by decide)
  · rw [p68]
    decide
  · change pr 7276 + pr 7412 = 2 * pr 7344
    rw [p7276, p7412, p7344]

private theorem row69 : 0 < a 69 ∧ a 69 < 3 * pr 69 + 9 := by
  apply witness (k := 8) (by decide)
  · rw [p69]
    decide
  · change pr 552 + pr 690 = 2 * pr 621
    rw [p552, p690, p621]

private theorem row70 : 0 < a 70 ∧ a 70 < 3 * pr 70 + 9 := by
  apply witness (k := 4) (by decide)
  · rw [p70]
    decide
  · change pr 280 + pr 420 = 2 * pr 350
    rw [p280, p420, p350]

private theorem row71 : 0 < a 71 ∧ a 71 < 3 * pr 71 + 9 := by
  apply witness (k := 52) (by decide)
  · rw [p71]
    decide
  · change pr 3692 + pr 3834 = 2 * pr 3763
    rw [p3692, p3834, p3763]

private theorem row72 : 0 < a 72 ∧ a 72 < 3 * pr 72 + 9 := by
  apply witness (k := 9) (by decide)
  · rw [p72]
    decide
  · change pr 648 + pr 792 = 2 * pr 720
    rw [p648, p792, p720]

private theorem row73 : 0 < a 73 ∧ a 73 < 3 * pr 73 + 9 := by
  apply witness (k := 127) (by decide)
  · rw [p73]
    decide
  · change pr 9271 + pr 9417 = 2 * pr 9344
    rw [p9271, p9417, p9344]

private theorem row74 : 0 < a 74 ∧ a 74 < 3 * pr 74 + 9 := by
  apply witness (k := 84) (by decide)
  · rw [p74]
    decide
  · change pr 6216 + pr 6364 = 2 * pr 6290
    rw [p6216, p6364, p6290]

private theorem row75 : 0 < a 75 ∧ a 75 < 3 * pr 75 + 9 := by
  apply witness (k := 264) (by decide)
  · rw [p75]
    decide
  · change pr 19800 + pr 19950 = 2 * pr 19875
    rw [p19800, p19950, p19875]

private theorem row76 : 0 < a 76 ∧ a 76 < 3 * pr 76 + 9 := by
  apply witness (k := 33) (by decide)
  · rw [p76]
    decide
  · change pr 2508 + pr 2660 = 2 * pr 2584
    rw [p2508, p2660, p2584]

private theorem row77 : 0 < a 77 ∧ a 77 < 3 * pr 77 + 9 := by
  apply witness (k := 145) (by decide)
  · rw [p77]
    decide
  · change pr 11165 + pr 11319 = 2 * pr 11242
    rw [p11165, p11319, p11242]

private theorem row78 : 0 < a 78 ∧ a 78 < 3 * pr 78 + 9 := by
  apply witness (k := 663) (by decide)
  · rw [p78]
    decide
  · change pr 51714 + pr 51870 = 2 * pr 51792
    rw [p51714, p51870, p51792]

private theorem row79 : 0 < a 79 ∧ a 79 < 3 * pr 79 + 9 := by
  apply witness (k := 16) (by decide)
  · rw [p79]
    decide
  · change pr 1264 + pr 1422 = 2 * pr 1343
    rw [p1264, p1422, p1343]

private theorem row80 : 0 < a 80 ∧ a 80 < 3 * pr 80 + 9 := by
  apply witness (k := 285) (by decide)
  · rw [p80]
    decide
  · change pr 22800 + pr 22960 = 2 * pr 22880
    rw [p22800, p22960, p22880]

private theorem row81 : 0 < a 81 ∧ a 81 < 3 * pr 81 + 9 := by
  apply witness (k := 39) (by decide)
  · rw [p81]
    decide
  · change pr 3159 + pr 3321 = 2 * pr 3240
    rw [p3159, p3321, p3240]

private theorem row82 : 0 < a 82 ∧ a 82 < 3 * pr 82 + 9 := by
  apply witness (k := 75) (by decide)
  · rw [p82]
    decide
  · change pr 6150 + pr 6314 = 2 * pr 6232
    rw [p6150, p6314, p6232]

private theorem row83 : 0 < a 83 ∧ a 83 < 3 * pr 83 + 9 := by
  apply witness (k := 42) (by decide)
  · rw [p83]
    decide
  · change pr 3486 + pr 3652 = 2 * pr 3569
    rw [p3486, p3652, p3569]

private theorem row84 : 0 < a 84 ∧ a 84 < 3 * pr 84 + 9 := by
  apply witness (k := 193) (by decide)
  · rw [p84]
    decide
  · change pr 16212 + pr 16380 = 2 * pr 16296
    rw [p16212, p16380, p16296]

private theorem row85 : 0 < a 85 ∧ a 85 < 3 * pr 85 + 9 := by
  apply witness (k := 42) (by decide)
  · rw [p85]
    decide
  · change pr 3570 + pr 3740 = 2 * pr 3655
    rw [p3570, p3740, p3655]

private theorem row86 : 0 < a 86 ∧ a 86 < 3 * pr 86 + 9 := by
  apply witness (k := 73) (by decide)
  · rw [p86]
    decide
  · change pr 6278 + pr 6450 = 2 * pr 6364
    rw [p6278, p6450, p6364]

private theorem row87 : 0 < a 87 ∧ a 87 < 3 * pr 87 + 9 := by
  apply witness (k := 40) (by decide)
  · rw [p87]
    decide
  · change pr 3480 + pr 3654 = 2 * pr 3567
    rw [p3480, p3654, p3567]

private theorem row88 : 0 < a 88 ∧ a 88 < 3 * pr 88 + 9 := by
  apply witness (k := 158) (by decide)
  · rw [p88]
    decide
  · change pr 13904 + pr 14080 = 2 * pr 13992
    rw [p13904, p14080, p13992]

private theorem row89 : 0 < a 89 ∧ a 89 < 3 * pr 89 + 9 := by
  apply witness (k := 27) (by decide)
  · rw [p89]
    decide
  · change pr 2403 + pr 2581 = 2 * pr 2492
    rw [p2403, p2581, p2492]

private theorem row90 : 0 < a 90 ∧ a 90 < 3 * pr 90 + 9 := by
  apply witness (k := 142) (by decide)
  · rw [p90]
    decide
  · change pr 12780 + pr 12960 = 2 * pr 12870
    rw [p12780, p12960, p12870]

private theorem row91 : 0 < a 91 ∧ a 91 < 3 * pr 91 + 9 := by
  apply witness (k := 575) (by decide)
  · rw [p91]
    decide
  · change pr 52325 + pr 52507 = 2 * pr 52416
    rw [p52325, p52507, p52416]

private theorem row92 : 0 < a 92 ∧ a 92 < 3 * pr 92 + 9 := by
  apply witness (k := 351) (by decide)
  · rw [p92]
    decide
  · change pr 32292 + pr 32476 = 2 * pr 32384
    rw [p32292, p32476, p32384]

private theorem row93 : 0 < a 93 ∧ a 93 < 3 * pr 93 + 9 := by
  apply witness (k := 109) (by decide)
  · rw [p93]
    decide
  · change pr 10137 + pr 10323 = 2 * pr 10230
    rw [p10137, p10323, p10230]

private theorem row94 : 0 < a 94 ∧ a 94 < 3 * pr 94 + 9 := by
  apply witness (k := 49) (by decide)
  · rw [p94]
    decide
  · change pr 4606 + pr 4794 = 2 * pr 4700
    rw [p4606, p4794, p4700]

private theorem row95 : 0 < a 95 ∧ a 95 < 3 * pr 95 + 9 := by
  apply witness (k := 711) (by decide)
  · rw [p95]
    decide
  · change pr 67545 + pr 67735 = 2 * pr 67640
    rw [p67545, p67735, p67640]

private theorem row96 : 0 < a 96 ∧ a 96 < 3 * pr 96 + 9 := by
  apply witness (k := 13) (by decide)
  · rw [p96]
    decide
  · change pr 1248 + pr 1440 = 2 * pr 1344
    rw [p1248, p1440, p1344]

private theorem row97 : 0 < a 97 ∧ a 97 < 3 * pr 97 + 9 := by
  apply witness (k := 576) (by decide)
  · rw [p97]
    decide
  · change pr 55872 + pr 56066 = 2 * pr 55969
    rw [p55872, p56066, p55969]

private theorem row98 : 0 < a 98 ∧ a 98 < 3 * pr 98 + 9 := by
  apply witness (k := 55) (by decide)
  · rw [p98]
    decide
  · change pr 5390 + pr 5586 = 2 * pr 5488
    rw [p5390, p5586, p5488]

private theorem row99 : 0 < a 99 ∧ a 99 < 3 * pr 99 + 9 := by
  apply witness (k := 519) (by decide)
  · rw [p99]
    decide
  · change pr 51381 + pr 51579 = 2 * pr 51480
    rw [p51381, p51579, p51480]

private theorem row100 : 0 < a 100 ∧ a 100 < 3 * pr 100 + 9 := by
  apply witness (k := 29) (by decide)
  · rw [p100]
    decide
  · change pr 2900 + pr 3100 = 2 * pr 3000
    rw [p2900, p3100, p3000]

theorem OMA.solution : OMA.R_oeis_a238289_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
