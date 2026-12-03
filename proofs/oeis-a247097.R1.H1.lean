import OMAReductions.R_oeis_a247097_R1

/-! For Seidov's A247097, Barker's OEIS table records shifts through index 10000.
Here the next marked prime bounds each consecutive-prime gap. For every even gap
up to 256, an explicit pair above 32768 supplies a positive common shift. -/

namespace ShiftedPrimes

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

private def markers : Array ℕ := #[
  131, 257, 389, 521, 641, 769, 907, 1031, 1153, 1283, 1409, 1543, 1667, 1801,
  1931, 2053, 2179, 2309, 2437, 2579, 2689, 2819, 2953, 3079, 3203, 3329, 3457, 3593,
  3719, 3847, 3989, 4099, 4229, 4357, 4481, 4621, 4751, 4871, 4993, 5147, 5261, 5381,
  5507, 5639, 5779, 5897, 6029, 6151, 6277, 6421, 6529, 6659, 6791, 6917, 7043, 7177,
  7297, 7433, 7559, 7681, 7817, 7937, 8069, 8209, 8329, 8461, 8581, 8707, 8837, 8963,
  9091, 9221, 9349, 9473, 9601, 9733, 9857, 10007, 10133, 10243, 10369, 10499, 10627, 10753,
  10883, 11027, 11149, 11273, 11393, 11527, 11657, 11777, 11909, 12037, 12161, 12289, 12421, 12547,
  12689, 12809, 12941, 13063, 13187, 13313, 13441, 13577, 13697, 13829, 13963, 14081, 14221, 14341,
  14479, 14593, 14723, 14851, 14983, 15107, 15233, 15361, 15493, 15619, 15749, 15877, 16001, 16139,
  16267, 16411, 16519, 16649, 16787, 16901, 17027, 17159, 17291, 17417, 17539, 17669, 17807, 17921,
  18049, 18181, 18307, 18433, 18583, 18691, 18839, 18947, 19073, 19207, 19333, 19457, 19597, 19717,
  19841, 19973, 20101, 20231, 20353, 20483, 20611, 20743, 20873, 21001, 21121, 21269, 21377, 21517,
  21647, 21767, 21893, 22027, 22147, 22273, 22409, 22531, 22669, 22787, 22921, 23041, 23173, 23297,
  23431, 23557, 23687, 23813, 23957, 24071, 24197, 24329, 24469, 24593, 24709, 24841, 24967, 25097,
  25219, 25349, 25523, 25601, 25733, 25867, 25997, 26113, 26249, 26371, 26497, 26627, 26759, 26881,
  27011, 27143, 27271, 27397, 27527, 27653, 27779, 27917, 28051, 28163, 28289, 28429, 28547, 28687,
  28807, 28933, 29059, 29191, 29327, 29443, 29569, 29717, 29833, 29959, 30089, 30211, 30341, 30467,
  30593, 30727, 30851, 30977, 31121, 31237, 31379, 31489, 31627, 31751, 31873, 32003, 32141, 32257,
  32401, 32531, 32647, 32771]

set_option maxRecDepth 8192 in
private theorem markers_ok : ∀ i : Fin 256,
    128*(i.val+1) ≤ markers[i.val]! ∧ markers[i.val]! < 128*(i.val+2) ∧
      isPrimeFast markers[i.val]! = true := by decide +kernel

private def bases : Array ℕ := #[
  32801, 32779, 32783, 32771, 32779, 32771, 32783, 32917, 32771, 32783, 32779, 32779, 32771, 32803,
  32771, 32771, 32797, 32797, 32801, 32803, 32789, 32789, 32797, 32783, 32783, 32779, 32779, 32783,
  32911, 32771, 32771, 32779, 32803, 32771, 32839, 32771, 32843, 32833, 32831, 32789, 32887, 32803,
  32783, 32869, 32779, 32957, 32839, 32843, 32771, 32833, 32831, 32783, 32803, 32779, 32801, 32797,
  32797, 32771, 32839, 32789, 32789, 32833, 32783, 32783, 32779, 32779, 32783, 32797, 32771, 32771,
  32797, 32789, 32771, 32839, 32783, 32789, 32779, 32783, 32783, 32779, 32771, 32909, 32803, 32771,
  32771, 32797, 32783, 33023, 32779, 32789, 32789, 32803, 32771, 32783, 32779, 32779, 32789, 32797,
  32771, 32771, 32797, 32779, 32831, 32779, 32783, 32771, 32779, 32771, 32831, 32779, 32771, 32789,
  32797, 32771, 32783, 32797, 32779, 32801, 32833, 32783, 32771, 32779, 32783, 32789, 32779, 32771,
  32783, 32797]

set_option maxRecDepth 8192 in
private theorem bases_ok : ∀ i : Fin 128,
    32768 ≤ bases[i.val]! ∧ isPrimeFast bases[i.val]! = true ∧
      isPrimeFast (bases[i.val]! + 2*(i.val+1)) = true := by decide +kernel

end ShiftedPrimes

open ShiftedPrimes

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a247097_R1.H1 := by
  intro n hn hn'
  let p := Nat.nth Nat.Prime (n-1)
  let q := Nat.nth Nat.Prime n
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : p < q := hm (by omega)
  have cap : p < 32768 := by
    apply Nat.nth_lt_of_lt_count
    have hh : Nat.count Nat.Prime 32768 = 3512 := by
      calc _ = counts[128]! := count_bound 128 (by decide)
           _ = _ := by decide +kernel
    omega
  let i : Fin 256 := ⟨p/128, by omega⟩
  obtain ⟨hlo,hhi,hw⟩ := markers_ok i
  let w := markers[i.val]!
  have hw' : w.Prime := (isPrimeFast_sound _).mp hw
  have hi : i.val = p/128 := rfl
  have hpw : p < w := by dsimp only [w]; omega
  have hqw : q ≤ w := by
    change Nat.nth Nat.Prime (n-1) < w at hpw
    rw [← Nat.nth_count hw'] at hpw
    have hidx := hm.lt_iff_lt.mp hpw
    change Nat.nth Nat.Prime n ≤ w
    rw [← Nat.nth_count hw']
    exact hm.monotone (by omega)
  have hep := (Nat.prime_nth_prime (n-1)).eq_two_or_odd
  have heq := (Nat.prime_nth_prime n).eq_two_or_odd
  change p = 2 ∨ p % 2 = 1 at hep
  change q = 2 ∨ q % 2 = 1 at heq
  have hpmin : n-1+2 ≤ p := Nat.add_two_le_nth_prime _
  have hsize : q-p ≤ 256 := by change q ≤ markers[i.val]! at hqw; omega
  let j : Fin 128 := ⟨(q-p)/2-1, by omega⟩
  have gap : q-p = 2*(j.val+1) := by dsimp [j]; omega
  obtain ⟨hc,ha,hb⟩ := bases_ok j
  have ha' := (isPrimeFast_sound _).mp ha
  have hb' := (isPrimeFast_sound _).mp hb
  change ∃ m : ℕ, 0 < m ∧ (p+m).Prime ∧ (q+m).Prime
  refine ⟨bases[j.val]! - p, by omega, ?_, ?_⟩
  · rwa [show p + (bases[j.val]! - p) = bases[j.val]! by omega]
  · rwa [show q + (bases[j.val]! - p) = bases[j.val]! + 2*(j.val+1) by omega]
