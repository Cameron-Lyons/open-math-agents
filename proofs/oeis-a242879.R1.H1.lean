import OMAReductions.R_oeis_a242879_R1

/-! OEIS A242879 records Sun's computational check through 10^8. Here the
checkpoint counts certify the indices of primes used by explicit modular inverses.
The 155 indices in this certificate are all at most 1984 and their pairwise
sums cover 4 through 3001. An earlier proof of the registered range through
3000 was submitted by @joaonevess in PR #148823. -/

namespace InverseSums

private def factorialBound : ℕ := 111824865119600430744996307607616902997562475571842633838412167568361169672820118454045730260688510087990927196104962685462595837360336094267205134948250389032461924909766607715924086489297715200000000000000000000000000000000

private theorem factorialBound_eq : factorialBound = (132 : ℕ).factorial := by decide +kernel

private def primeFlag (n : ℕ) : Bool :=
  if n ≤ 132 ∨ 17689 ≤ n then decide n.Prime else decide (n.gcd factorialBound = 1)

private theorem primeFlag_iff (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  unfold primeFlag
  split
  · simp
  · rename_i h
    rw [decide_eq_true_eq, factorialBound_eq]
    change n.Coprime (132 : ℕ).factorial ↔ n.Prime
    have hn : 132 < n := by omega
    constructor
    · intro hc
      have hmin := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
      by_contra hp
      have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hp
      nlinarith [show n.minFac ≥ 133 by omega, show n < 17689 by omega]
    · exact fun hp => hp.coprime_factorial_of_lt hn

private def countBlock (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => countBlock start t + (if primeFlag (start + t) then 1 else 0)

private theorem count_add (start len : ℕ) :
    Nat.count Nat.Prime (start + len) = Nat.count Nat.Prime start + countBlock start len := by
  induction len with
  | zero => simp [countBlock]
  | succ t ih =>
    rw [Nat.add_succ, Nat.count_succ, ih, countBlock, Nat.add_assoc]
    by_cases hp : (start + t).Prime
    · simp [hp, (primeFlag_iff _).mpr hp]
    · simp [hp, mt (primeFlag_iff _).mp hp]

private def points : Array ℕ := #[
  0, 3, 5, 7, 13, 17, 29, 31, 41, 59, 61, 73, 127, 128,
  157, 173, 179, 199, 227, 239, 241, 256, 271, 281, 311, 317, 349, 353,
  359, 379, 384, 419, 439, 487, 503, 512, 541, 557, 599, 640, 643, 653,
  709, 768, 769, 773, 809, 829, 839, 859, 896, 941, 953, 1024, 1063, 1152,
  1277, 1280, 1408, 1536, 1543, 1559, 1664, 1792, 1871, 1920, 2048, 2153, 2161, 2176,
  2179, 2203, 2213, 2287, 2293, 2304, 2432, 2551, 2560, 2657, 2677, 2688, 2689, 2791,
  2816, 2837, 2939, 2944, 3072, 3089, 3200, 3221, 3259, 3328, 3407, 3456, 3541, 3584,
  3712, 3797, 3840, 3917, 3968, 4096, 4224, 4283, 4352, 4363, 4373, 4397, 4451, 4480,
  4517, 4608, 4736, 4864, 4992, 5120, 5147, 5248, 5376, 5413, 5504, 5632, 5760, 5869,
  5888, 6016, 6029, 6133, 6144, 6229, 6272, 6389, 6400, 6528, 6563, 6571, 6656, 6719,
  6761, 6784, 6912, 6947, 6959, 7040, 7168, 7296, 7424, 7552, 7649, 7680, 7727, 7808,
  7936, 7949, 7951, 8064, 8192, 8243, 8320, 8448, 8501, 8576, 8609, 8704, 8761, 8819,
  8821, 8832, 8861, 8960, 9013, 9088, 9216, 9337, 9343, 9344, 9472, 9473, 9600, 9649,
  9689, 9728, 9787, 9803, 9833, 9856, 9871, 9967, 9984, 10112, 10177, 10223, 10240, 10368,
  10369, 10457, 10496, 10589, 10601, 10624, 10627, 10723, 10752, 10853, 10859, 10867, 10880, 10891,
  11008, 11027, 11093, 11113, 11136, 11197, 11264, 11329, 11392, 11423, 11443, 11489, 11497, 11520,
  11549, 11648, 11776, 11783, 11839, 11903, 11904, 11939, 11941, 12032, 12041, 12160, 12288, 12401,
  12416, 12544, 12647, 12659, 12672, 12800, 12928, 12953, 13007, 13056, 13159, 13177, 13183, 13184,
  13312, 13381, 13440, 13568, 13696, 13751, 13824, 13952, 14080, 14208, 14336, 14419, 14464, 14561,
  14563, 14592, 14720, 14848, 14976, 15031, 15104, 15232, 15360, 15488, 15616, 15744, 15872, 16000,
  16128, 16256, 16384, 16512, 16640, 16768, 16896, 17024, 17152, 17231]

private def counts : Array ℕ := #[
  0, 1, 2, 3, 5, 6, 9, 10, 12, 16, 17, 20, 30, 31,
  36, 39, 40, 45, 48, 51, 52, 54, 57, 59, 63, 65, 69, 70,
  71, 74, 76, 80, 84, 92, 95, 97, 99, 101, 108, 115, 116, 118,
  126, 135, 135, 136, 139, 144, 145, 148, 154, 159, 161, 172, 178, 190,
  205, 207, 222, 242, 242, 245, 261, 278, 285, 293, 309, 324, 325, 326,
  326, 327, 329, 339, 340, 342, 360, 373, 375, 383, 387, 390, 390, 405,
  409, 411, 423, 424, 439, 441, 452, 455, 460, 468, 478, 482, 495, 502,
  518, 527, 532, 541, 549, 564, 578, 587, 594, 595, 596, 598, 604, 607,
  612, 623, 639, 651, 667, 685, 685, 697, 708, 713, 727, 739, 757, 772,
  775, 785, 785, 799, 801, 810, 816, 832, 834, 843, 847, 849, 857, 866,
  869, 873, 889, 890, 892, 905, 916, 929, 941, 958, 970, 973, 980, 987,
  1002, 1003, 1004, 1013, 1028, 1034, 1044, 1057, 1059, 1068, 1071, 1084, 1092, 1097,
  1098, 1100, 1103, 1113, 1120, 1127, 1142, 1154, 1156, 1157, 1173, 1173, 1184, 1191,
  1195, 1199, 1206, 1208, 1212, 1215, 1217, 1227, 1229, 1242, 1249, 1253, 1254, 1271,
  1271, 1278, 1283, 1290, 1292, 1295, 1295, 1306, 1310, 1318, 1319, 1321, 1322, 1324,
  1336, 1336, 1344, 1345, 1349, 1355, 1362, 1369, 1374, 1377, 1379, 1384, 1386, 1389,
  1390, 1399, 1409, 1411, 1420, 1425, 1426, 1430, 1431, 1440, 1441, 1455, 1469, 1479,
  1482, 1498, 1510, 1512, 1514, 1526, 1540, 1541, 1549, 1555, 1564, 1567, 1568, 1569,
  1580, 1586, 1592, 1605, 1619, 1625, 1633, 1648, 1659, 1671, 1681, 1689, 1696, 1706,
  1707, 1709, 1722, 1739, 1753, 1756, 1764, 1777, 1794, 1808, 1820, 1836, 1848, 1862,
  1877, 1889, 1900, 1912, 1924, 1938, 1948, 1962, 1975, 1983]

private def validBlock (j : ℕ) : Prop :=
  points[j]! ≤ points[j+1]! ∧ counts[j+1]! = counts[j]! +
    countBlock points[j]! (points[j+1]! - points[j]!)

private instance (j : ℕ) : Decidable (validBlock j) := by unfold validBlock; infer_instance

private def checkBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => f start
  | depth + 1, start =>
    checkBlock f depth start && checkBlock f depth (start + 2 ^ depth)

private theorem checkBlock_sound {f : ℕ → Bool} {depth start k : ℕ}
    (h : checkBlock f depth start = true) (hlo : start ≤ k) (hhi : k < start + 2 ^ depth) :
    f k = true := by
  induction depth generalizing start with
  | zero =>
    have : k = start := by simp at hhi; omega
    simpa [this, checkBlock] using h
  | succ depth ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hl : k < start + 2 ^ depth
    · exact ih h.1 hlo hl
    · rw [pow_succ] at hhi
      exact ih h.2 (by omega) (by omega)

private def valid (j : ℕ) : Bool := if j < 289 then decide (validBlock j) else true

set_option maxRecDepth 8192 in
private theorem span0 : checkBlock valid 4 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span1 : checkBlock valid 4 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span2 : checkBlock valid 4 32 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span3 : checkBlock valid 4 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span4 : checkBlock valid 4 64 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span5 : checkBlock valid 4 80 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span6 : checkBlock valid 4 96 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span7 : checkBlock valid 4 112 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span8 : checkBlock valid 4 128 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span9 : checkBlock valid 4 144 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span10 : checkBlock valid 4 160 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span11 : checkBlock valid 4 176 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span12 : checkBlock valid 4 192 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span13 : checkBlock valid 4 208 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span14 : checkBlock valid 4 224 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span15 : checkBlock valid 4 240 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span16 : checkBlock valid 4 256 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span17 : checkBlock valid 4 272 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem span18 : checkBlock valid 4 288 = true := by decide +kernel

private theorem blockOK (j : ℕ) (hj : j < 289) : validBlock j := by
  suffices hv : valid j = true by simpa [valid, hj] using hv
  by_cases h : j < 16
  · exact checkBlock_sound span0 (by omega) (by omega)
  by_cases h : j < 32
  · exact checkBlock_sound span1 (by omega) (by omega)
  by_cases h : j < 48
  · exact checkBlock_sound span2 (by omega) (by omega)
  by_cases h : j < 64
  · exact checkBlock_sound span3 (by omega) (by omega)
  by_cases h : j < 80
  · exact checkBlock_sound span4 (by omega) (by omega)
  by_cases h : j < 96
  · exact checkBlock_sound span5 (by omega) (by omega)
  by_cases h : j < 112
  · exact checkBlock_sound span6 (by omega) (by omega)
  by_cases h : j < 128
  · exact checkBlock_sound span7 (by omega) (by omega)
  by_cases h : j < 144
  · exact checkBlock_sound span8 (by omega) (by omega)
  by_cases h : j < 160
  · exact checkBlock_sound span9 (by omega) (by omega)
  by_cases h : j < 176
  · exact checkBlock_sound span10 (by omega) (by omega)
  by_cases h : j < 192
  · exact checkBlock_sound span11 (by omega) (by omega)
  by_cases h : j < 208
  · exact checkBlock_sound span12 (by omega) (by omega)
  by_cases h : j < 224
  · exact checkBlock_sound span13 (by omega) (by omega)
  by_cases h : j < 240
  · exact checkBlock_sound span14 (by omega) (by omega)
  by_cases h : j < 256
  · exact checkBlock_sound span15 (by omega) (by omega)
  by_cases h : j < 272
  · exact checkBlock_sound span16 (by omega) (by omega)
  by_cases h : j < 288
  · exact checkBlock_sound span17 (by omega) (by omega)
  exact checkBlock_sound span18 (by omega) (by omega)

set_option maxRecDepth 8192 in
private theorem count_checkpoint (j : ℕ) (hj : j ≤ 289) :
    Nat.count Nat.Prime points[j]! = counts[j]! := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have hv := blockOK j (by omega)
    obtain ⟨hle, hv⟩ := hv
    have he := Nat.add_sub_of_le hle
    calc
      Nat.count Nat.Prime points[j+1]! =
          Nat.count Nat.Prime (points[j]! + (points[j+1]! - points[j]!)) := congrArg _ he.symm
      _ = counts[j+1]! := by rw [count_add, ih (by omega), ← hv]

private def checkPrime (index p j : ℕ) : Bool :=
  decide (j ≤ 289 ∧ points[j]! = p ∧ primeFlag p = true ∧ counts[j]! = index - 1)

private theorem primeAt {index p j : ℕ} (h : checkPrime index p j = true) :
    OMA.S_oeis_a242879.pr index = p := by
  unfold checkPrime at h
  obtain ⟨hb, he, hp, hc⟩ := of_decide_eq_true h
  rw [← count_checkpoint _ hb, he] at hc
  unfold OMA.S_oeis_a242879.pr
  rw [← hc]
  exact Nat.nth_count ((primeFlag_iff _).mp hp)


private structure Witness where
  k : ℕ
  q : ℕ
  r : ℕ
  checkpoint : ℕ

private def Witness.valid (w : Witness) : Bool :=
  checkPrime w.k w.q w.checkpoint && primeFlag w.r &&
  decide (0 < w.k ∧ w.r < w.q ∧ (w.k*w.r) % w.q = 1 % w.q)

private theorem witness_sound {w : Witness} (h : w.valid = true) :
    0 < w.k ∧ OMA.S_oeis_a242879.G w.k := by
  simp only [Witness.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, hr⟩, hk, hlt, heq⟩ := h
  refine ⟨hk, w.r, (primeFlag_iff _).mp hr, ?_, ?_⟩
  · simpa only [primeAt hq] using hlt
  · rw [primeAt hq]
    exact heq

private def ws : List Witness := [
  ⟨2, 3, 2, 1⟩, ⟨3, 5, 2, 2⟩, ⟨4, 7, 2, 3⟩, ⟨6, 13, 11, 4⟩,
  ⟨7, 17, 5, 5⟩, ⟨10, 29, 3, 6⟩, ⟨11, 31, 17, 7⟩, ⟨13, 41, 19, 8⟩,
  ⟨17, 59, 7, 9⟩, ⟨18, 61, 17, 10⟩, ⟨21, 73, 7, 11⟩, ⟨31, 127, 41, 12⟩,
  ⟨37, 157, 17, 14⟩, ⟨40, 173, 13, 15⟩, ⟨41, 179, 131, 16⟩, ⟨46, 199, 13, 17⟩,
  ⟨49, 227, 139, 18⟩, ⟨52, 239, 23, 19⟩, ⟨53, 241, 191, 20⟩, ⟨58, 271, 257, 22⟩,
  ⟨60, 281, 89, 23⟩, ⟨64, 311, 277, 24⟩, ⟨66, 317, 293, 25⟩, ⟨70, 349, 5, 26⟩,
  ⟨71, 353, 179, 27⟩, ⟨72, 359, 5, 28⟩, ⟨75, 379, 283, 29⟩, ⟨81, 419, 269, 31⟩,
  ⟨85, 439, 31, 32⟩, ⟨93, 487, 199, 33⟩, ⟨96, 503, 131, 34⟩, ⟨100, 541, 211, 36⟩,
  ⟨102, 557, 71, 37⟩, ⟨109, 599, 11, 38⟩, ⟨117, 643, 11, 40⟩, ⟨119, 653, 439, 41⟩,
  ⟨127, 709, 67, 42⟩, ⟨136, 769, 311, 44⟩, ⟨137, 773, 79, 45⟩, ⟨140, 809, 757, 46⟩,
  ⟨145, 829, 263, 47⟩, ⟨146, 839, 431, 48⟩, ⟨149, 859, 761, 49⟩, ⟨160, 941, 347, 51⟩,
  ⟨162, 953, 853, 52⟩, ⟨179, 1063, 677, 54⟩, ⟨206, 1277, 31, 56⟩, ⟨243, 1543, 127, 60⟩,
  ⟨246, 1559, 1033, 61⟩, ⟨286, 1871, 857, 64⟩, ⟨325, 2153, 53, 67⟩, ⟨326, 2161, 643, 68⟩,
  ⟨327, 2179, 733, 70⟩, ⟨328, 2203, 1753, 71⟩, ⟨330, 2213, 2099, 72⟩, ⟨340, 2287, 787, 73⟩,
  ⟨341, 2293, 1049, 74⟩, ⟨374, 2551, 457, 77⟩, ⟨384, 2657, 1543, 79⟩, ⟨388, 2677, 1373, 80⟩,
  ⟨391, 2689, 2297, 82⟩, ⟨406, 2791, 1423, 83⟩, ⟨412, 2837, 1811, 85⟩, ⟨424, 2939, 811, 86⟩,
  ⟨442, 3089, 1237, 89⟩, ⟨456, 3221, 1999, 91⟩, ⟨461, 3259, 509, 92⟩, ⟨479, 3407, 1451, 94⟩,
  ⟨496, 3541, 821, 96⟩, ⟨528, 3797, 827, 99⟩, ⟨542, 3917, 1019, 101⟩, ⟨588, 4283, 1231, 105⟩,
  ⟨596, 4363, 2467, 107⟩, ⟨597, 4373, 293, 108⟩, ⟨599, 4397, 1013, 109⟩, ⟨605, 4451, 103, 110⟩,
  ⟨613, 4517, 1459, 112⟩, ⟨686, 5147, 1283, 118⟩, ⟨714, 5413, 3313, 121⟩, ⟨773, 5869, 3037, 125⟩,
  ⟨786, 6029, 2677, 128⟩, ⟨800, 6133, 23, 129⟩, ⟨811, 6229, 2381, 131⟩, ⟨833, 6389, 2393, 133⟩,
  ⟨848, 6563, 1277, 136⟩, ⟨850, 6571, 1693, 137⟩, ⟨867, 6719, 31, 139⟩, ⟨870, 6761, 4111, 140⟩,
  ⟨891, 6947, 499, 143⟩, ⟨893, 6959, 5003, 144⟩, ⟨971, 7649, 1607, 150⟩, ⟨981, 7727, 5939, 152⟩,
  ⟨1004, 7949, 2969, 155⟩, ⟨1005, 7951, 5807, 156⟩, ⟨1035, 8243, 223, 159⟩, ⟨1060, 8501, 7691, 162⟩,
  ⟨1072, 8609, 8087, 164⟩, ⟨1093, 8761, 3607, 166⟩, ⟨1098, 8819, 6803, 167⟩, ⟨1099, 8821, 5779, 168⟩,
  ⟨1104, 8861, 4583, 170⟩, ⟨1121, 9013, 2203, 172⟩, ⟨1155, 9337, 4139, 175⟩, ⟨1157, 9343, 8269, 176⟩,
  ⟨1174, 9473, 9239, 179⟩, ⟨1192, 9649, 2647, 181⟩, ⟨1196, 9689, 7607, 182⟩, ⟨1207, 9787, 8741, 184⟩,
  ⟨1209, 9803, 6211, 185⟩, ⟨1213, 9833, 5107, 186⟩, ⟨1218, 9871, 8161, 188⟩, ⟨1228, 9967, 4391, 189⟩,
  ⟨1250, 10177, 9257, 192⟩, ⟨1254, 10223, 1231, 193⟩, ⟨1272, 10369, 9187, 196⟩, ⟨1279, 10457, 883, 197⟩,
  ⟨1291, 10589, 8317, 199⟩, ⟨1293, 10601, 9281, 200⟩, ⟨1296, 10627, 41, 202⟩, ⟨1307, 10723, 5743, 203⟩,
  ⟨1319, 10853, 3209, 205⟩, ⟨1320, 10859, 1489, 206⟩, ⟨1322, 10867, 1307, 207⟩, ⟨1325, 10891, 1759, 209⟩,
  ⟨1337, 11027, 1699, 211⟩, ⟨1345, 11093, 6829, 212⟩, ⟨1346, 11113, 2287, 213⟩, ⟨1356, 11197, 8117, 215⟩,
  ⟨1370, 11329, 8443, 217⟩, ⟨1378, 11423, 2777, 219⟩, ⟨1380, 11443, 937, 220⟩, ⟨1385, 11489, 10253, 221⟩,
  ⟨1387, 11497, 2437, 222⟩, ⟨1391, 11549, 7489, 224⟩, ⟨1412, 11783, 3847, 227⟩, ⟨1421, 11839, 1483, 228⟩,
  ⟨1426, 11903, 3631, 229⟩, ⟨1431, 11939, 8243, 231⟩, ⟨1432, 11941, 6229, 232⟩, ⟨1442, 12041, 1979, 234⟩,
  ⟨1480, 12401, 9041, 237⟩, ⟨1511, 12647, 3733, 240⟩, ⟨1513, 12659, 3581, 241⟩, ⟨1542, 12953, 12911, 245⟩,
  ⟨1550, 13007, 11807, 246⟩, ⟨1565, 13159, 10729, 248⟩, ⟨1568, 13177, 7723, 249⟩, ⟨1569, 13183, 773, 250⟩,
  ⟨1587, 13381, 8263, 253⟩, ⟨1626, 13751, 1277, 257⟩, ⟨1690, 14419, 9479, 263⟩, ⟨1707, 14561, 1979, 265⟩,
  ⟨1708, 14563, 14401, 266⟩, ⟨1757, 15031, 4517, 271⟩, ⟨1984, 17231, 2371, 289⟩]

set_option maxRecDepth 8192 in
private theorem all_valid : ws.all Witness.valid = true := by decide +kernel

private def expand (xs : List Witness) (base : ℕ) : ℕ :=
  xs.foldr (fun w acc => base <<< w.k ||| acc) 0

private theorem extract {xs : List Witness} {base n : ℕ}
    (h : (expand xs base).testBit n = true) :
    ∃ w ∈ xs, ∃ m, n = w.k + m ∧ base.testBit m = true := by
  induction xs with
  | nil => simp [expand] at h
  | cons a xs ih =>
    change ((base <<< a.k) ||| expand xs base).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | ht
    · rw [Nat.testBit_shiftLeft] at ha
      by_cases hk : a.k ≤ n
      · exact ⟨a, List.mem_cons_self, n - a.k, by omega, by simpa [hk] using ha⟩
      · simp [hk] at ha
    · obtain ⟨w, hw, m, hm⟩ := ih ht
      exact ⟨w, List.mem_cons_of_mem a hw, m, hm⟩

private def sums := expand ws (expand ws 1)

set_option maxRecDepth 8192 in
private theorem coverage : (sums >>> 4) &&& (2^2998 - 1) = 2^2998 - 1 := by decide +kernel

set_option maxRecDepth 8192 in
/-- A single set of 155 indices, each at most 1984, covers the finite interval. -/
theorem bounded_index_cover : ∃ S : Finset ℕ, S.card = 155 ∧
    (∀ k ∈ S, 0 < k ∧ k ≤ 1984 ∧ OMA.S_oeis_a242879.G k) ∧
    ∀ n : ℕ, 4 ≤ n → n ≤ 3001 → ∃ x ∈ S, ∃ y ∈ S, n = x+y := by
  let S := (ws.map Witness.k).toFinset
  refine ⟨S,by decide +kernel,?_,?_⟩
  · intro k hk
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    have hw' := witness_sound ((List.all_eq_true.mp all_valid) w hw)
    have bounds : ws.all (fun w => decide (w.k ≤ 1984)) = true := by decide +kernel
    exact ⟨hw'.1, of_decide_eq_true ((List.all_eq_true.mp bounds) w hw), hw'.2⟩
  · intro n h₀ h₁
    have hn : n-4 < 2998 := by omega
    have h := congrArg (fun x : ℕ => x.testBit (n-4)) coverage
    have hb : sums.testBit n = true := by
      simpa [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hn,
        show 4+(n-4) = n by omega, show n-4+4 = n by omega] using h
    obtain ⟨x, hx, m, hxm, hmb⟩ := extract (base := expand ws 1) (xs := ws) hb
    obtain ⟨y, hy, z, hyz, hz⟩ := extract (base := 1) (xs := ws) hmb
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨x.k, List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩),
      y.k, List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩), by omega⟩

end InverseSums

theorem OMA.solution : OMA.R_oeis_a242879_R1.H1 := by
  intro n h₀ h₁
  obtain ⟨S,_,valid,cover⟩ := InverseSums.bounded_index_cover
  obtain ⟨x,hx,y,hy,h⟩ := cover n (by omega) (by omega)
  obtain ⟨hx₀,_,hxG⟩ := valid x hx
  obtain ⟨hy₀,_,hyG⟩ := valid y hy
  exact ⟨x,hx₀,by omega,hxG,by simpa only [show n-x=y by omega] using hyG⟩
