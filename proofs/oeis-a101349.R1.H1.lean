import OMAReductions.R_oeis_a101349_R1

/-! For the first 3,000 gaps all cubes are below 32³. A prime separates
each pair of consecutive positive cubes in that interval. -/
-- Credit: @Cameron-Lyons

open OMA.S_oeis_a101349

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

private def block (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => block start k + if isPrimeFast (start+k) then 1 else 0

private theorem count_add (start k : ℕ) :
    Nat.count Nat.Prime (start+k) = Nat.count Nat.Prime start + block start k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih, block, Nat.add_assoc]
    simp only [isPrimeFast_sound]

private def counts : Array ℕ := #[
  0, 54, 97, 135, 172, 207, 242, 278, 309, 342, 375, 409, 439, 468, 502, 532,
  564, 594, 623, 651, 685, 708, 739, 775, 801, 834, 857, 889, 916, 941, 973, 1002,
  1028, 1057, 1084, 1113, 1142, 1173, 1199, 1229, 1254, 1283, 1310, 1336, 1362, 1389, 1409, 1440,
  1469, 1498, 1526, 1555, 1580, 1605, 1633, 1659, 1681, 1709, 1739, 1764, 1794, 1820, 1848, 1877,
  1900, 1924, 1948, 1975, 2002, 2029, 2053, 2082, 2110, 2133, 2154, 2176, 2205, 2231, 2257, 2286,
  2312, 2334, 2360, 2388, 2413, 2441, 2466, 2493, 2517, 2546, 2571, 2597, 2618, 2647, 2676, 2701,
  2725, 2745, 2769, 2795, 2818, 2845, 2870, 2896, 2918, 2948, 2975, 2993, 3016, 3045, 3070, 3092,
  3124, 3149, 3172, 3199, 3221, 3242, 3267, 3288, 3314, 3338, 3365, 3388, 3414, 3432, 3459, 3489,
  3512]
private def correct (j : ℕ) : Prop :=
  counts[j+1]! = counts[j]! + block (256*j) 256

private instance (j : ℕ) : Decidable (correct j) := by unfold correct; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block0 : ∀ t : Fin 16, correct (0+t.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block1 : ∀ t : Fin 16, correct (16+t.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block2 : ∀ t : Fin 16, correct (32+t.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block3 : ∀ t : Fin 16, correct (48+t.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block4 : ∀ t : Fin 16, correct (64+t.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block5 : ∀ t : Fin 16, correct (80+t.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block6 : ∀ t : Fin 16, correct (96+t.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block7 : ∀ t : Fin 16, correct (112+t.val) := by decide +kernel

private theorem correct_block (j : ℕ) (hj : j < 128) : correct j := by
  by_cases h : j < 16
  · have h := block0 ⟨j-0, by omega⟩
    simpa only [show 0+(j-0)=j by omega] using h
  by_cases h : j < 32
  · have h := block1 ⟨j-16, by omega⟩
    simpa only [show 16+(j-16)=j by omega] using h
  by_cases h : j < 48
  · have h := block2 ⟨j-32, by omega⟩
    simpa only [show 32+(j-32)=j by omega] using h
  by_cases h : j < 64
  · have h := block3 ⟨j-48, by omega⟩
    simpa only [show 48+(j-48)=j by omega] using h
  by_cases h : j < 80
  · have h := block4 ⟨j-64, by omega⟩
    simpa only [show 64+(j-64)=j by omega] using h
  by_cases h : j < 96
  · have h := block5 ⟨j-80, by omega⟩
    simpa only [show 80+(j-80)=j by omega] using h
  by_cases h : j < 112
  · have h := block6 ⟨j-96, by omega⟩
    simpa only [show 96+(j-96)=j by omega] using h
  have h := block7 ⟨j-112, by omega⟩
  simpa only [show 112+(j-112)=j by omega] using h

set_option maxRecDepth 8192 in
private theorem count_bound (j : ℕ) (hj : j ≤ 128) :
    Nat.count Nat.Prime (256*j) = counts[j]! := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [Nat.mul_succ, count_add, ih (by omega)]
    exact (correct_block j (by omega)).symm

private def sep : Array ℕ := #[
  0, 2, 11, 29, 67, 127, 223, 347, 521, 733, 1009, 1361, 1733, 2203, 2749, 3389, 4099, 4919, 5839, 6863, 8009, 9277, 10651, 12197, 13829, 15629, 17579, 19687, 21961, 24391, 27011, 29803]

set_option maxRecDepth 8192 in
private theorem separated : ∀ i : Fin 31, let k := i.val+1
    k^3 < sep[k]! ∧ isPrimeFast (sep[k]!) = true ∧ sep[k]! < (k+1)^3 := by decide +kernel

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a101349_R1.H1 := by
  intro n hn hle
  have cap : prime (n+1) < 32768 := by
    apply Nat.nth_lt_of_lt_count
    have hh : Nat.count Nat.Prime 32768 = 3512 := by
      calc _ = counts[128]! := count_bound 128 (by decide)
           _ = _ := by decide +kernel
    omega
  let S := {k : ℕ | prime n < k^3 ∧ k^3 < prime (n+1)}
  have bound {k : ℕ} (hk : k ∈ S) : k < 32 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    have hk' := hk.2
    omega
  have finiteS : S.Finite := (Set.finite_Iio 32).subset fun _ hk => bound hk
  apply (Set.ncard_le_one finiteS).mpr
  intro a ha b hb
  suffices h : ∀ k ∈ S, ∀ l ∈ S, ¬k < l by exact le_antisymm (by simpa using h b hb a ha) (by simpa using h a ha b hb)
  intro k hk l hl hkl
  have hs0 : 0 < k := by have hh := hk.1; by_contra! h; simp [show k=0 by omega] at hh
  have hkb := bound hk
  have hs := separated ⟨k-1, by omega⟩
  dsimp only at hs
  rw [show k-1+1=k by omega] at hs
  obtain ⟨hlow, hflag, hhi⟩ := hs
  have hprime := (isPrimeFast_sound _).mp hflag
  have left : Nat.nth Nat.Prime (n-1) < sep[k]! := lt_trans hk.1 hlow
  have right : sep[k]! < Nat.nth Nat.Prime n := by
    have cc := (hhi.trans_le (Nat.pow_le_pow_left (show k+1 ≤ l by omega) 3)).trans hl.2
    simpa [prime] using cc
  rw [← Nat.nth_count hprime] at left right
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h1 := hm.lt_iff_lt.mp left
  have h2 := hm.lt_iff_lt.mp right
  omega
