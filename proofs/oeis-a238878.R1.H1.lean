import OMAReductions.R_oeis_a238878_R1

/-! The checkpoint table includes every prime queried by the witnesses and subdivides
the gaps into intervals of at most 512 integers. Certify the count at consecutive
checkpoints with a gcd test. Above 412, every composite in the table has a prime
factor at most 412, so taking the gcd with 412! detects it. -/

namespace IndexedPrimes

private def factorialBound : ℕ := 1303025294645626774336120594441737096457833717157022220796676038119183649432204897233133677039654222867656817396189364862334483062495667259499765901888012959817347276661514689865039391516991187169355032042114946945206114324986492176524591305023668477067129425893759393936224134731326916548718777734647719298396491036386040737553413477582794541752516926488050995633970276991422490245231049403019047622620509200205764850239253484118133454948492764000156251693600505672805211784639754977835218372458790578535061530984670945874737590029836473193797674912469701557391977744486297990705110797157918283168422739324650320656025226014932807876411714374168593586967528317431778278701146824899636002954892859328187833682248195460652296856715813712693823922850454230114967907940958232309564035771023481035869388800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem factorialBound_eq : factorialBound = (412 : ℕ).factorial := by decide +kernel

private def primeFlag (n : ℕ) : Bool :=
  if n ≤ 412 ∨ 169472 ≤ n then decide n.Prime else decide (n.gcd factorialBound = 1)

private theorem primeFlag_iff (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  unfold primeFlag
  split
  · simp
  · rename_i h
    rw [decide_eq_true_eq, factorialBound_eq]
    change n.Coprime (412 : ℕ).factorial ↔ n.Prime
    have hn : 412 < n := by omega
    constructor
    · intro hc
      have hmin := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
      by_contra hp
      have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hp
      nlinarith [show n.minFac ≥ 413 by omega, show n < 169472 by omega]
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
  0, 2, 3, 5, 7, 11, 13, 17, 23, 31, 41, 43, 59, 61,
  71, 83, 89, 103, 109, 127, 139, 151, 173, 179, 181, 191, 199, 211,
  223, 271, 281, 283, 293, 307, 311, 317, 337, 349, 353, 431, 461, 463,
  512, 541, 563, 571, 599, 719, 743, 751, 797, 811, 823, 827, 877, 911,
  953, 971, 1024, 1031, 1087, 1217, 1297, 1409, 1536, 1741, 1753, 1777, 1801, 1823,
  1913, 2027, 2048, 2063, 2099, 2239, 2269, 2309, 2351, 2521, 2560, 2713, 3072, 3299,
  3359, 3433, 3533, 3584, 3727, 3833, 3911, 4051, 4057, 4096, 4153, 4261, 4608, 4789,
  5120, 5441, 5632, 5651, 5701, 5743, 6144, 6229, 6323, 6353, 6656, 7109, 7168, 7523,
  7649, 7680, 7723, 8192, 8704, 9216, 9728, 10240, 10752, 11264, 11776, 12288, 12800, 13312,
  13824, 14336, 14848, 14969, 15227, 15360, 15401, 15413, 15872, 16384, 16896, 17408, 17920, 18432,
  18944, 19456, 19777, 19968, 20441, 20480, 20992, 21504, 22016, 22528, 22549, 23040, 23552, 24064,
  24439, 24576, 25088, 25600, 26112, 26624, 27136, 27648, 28160, 28672, 29184, 29696, 30208, 30720,
  31181, 31232, 31744, 32003, 32256, 32768, 32969, 33280, 33792, 34304, 34816, 34919, 35328, 35840,
  36083, 36352, 36864, 37376, 37888, 38377, 38400, 38459, 38912, 39424, 39936, 40448, 40693, 40960,
  41472, 41984, 42496, 43008, 43520, 44032, 44544, 45056, 45568, 46080, 46307, 46592, 47104, 47616,
  48128, 48640, 49152, 49664, 50176, 50688, 51200, 51712, 52224, 52736, 53248, 53760, 54272, 54784,
  55296, 55808, 56320, 56633, 56832, 57344, 57856, 58368, 58880, 59392, 59904, 60416, 60928, 61440,
  61952, 62464, 62976, 63488, 64000, 64512, 65024, 65536, 66048, 66560, 67072, 67584, 68096, 68608,
  69120, 69632, 70144, 70656, 71168, 71680, 72192, 72704, 73216, 73728, 74240, 74752, 75264, 75776,
  76288, 76800, 77312, 77824, 78336, 78721, 78848, 79360, 79872, 80384, 80896, 81408, 81920, 82432,
  82944, 83456, 83968, 84480, 84992, 85504, 86016, 86528, 87040, 87552, 88064, 88576, 89088, 89600,
  90112, 90624, 91136, 91648, 92160, 92672, 93184, 93696, 94208, 94720, 95232, 95744, 96256, 96768,
  97280, 97792, 98304, 98816, 99328, 99840, 100352, 100864, 101376, 101888, 102400, 102912, 103424, 103936,
  104448, 104960, 105472, 105984, 106496, 107008, 107520, 108032, 108544, 109056, 109568, 110080, 110592, 111104,
  111616, 112128, 112640, 113152, 113664, 114176, 114688, 115200, 115712, 116224, 116736, 117248, 117760, 118272,
  118784, 119296, 119808, 120320, 120832, 121344, 121856, 122368, 122880, 123392, 123904, 124416, 124928, 125440,
  125952, 126464, 126976, 127488, 128000, 128512, 129024, 129536, 130048, 130560, 131072, 131584, 132096, 132608,
  133120, 133632, 134144, 134656, 135168, 135680, 136192, 136704, 137216, 137728, 138240, 138752, 139264, 139776,
  140288, 140800, 141312, 141824, 142336, 142848, 143360, 143872, 144384, 144896, 145408, 145920, 146432, 146944,
  147456, 147968, 148480, 148992, 149504, 150016, 150528, 151040, 151552, 152064, 152576, 153088, 153600, 154112,
  154624, 155136, 155648, 156160, 156672, 157184, 157696, 158208, 158720, 159232, 159744, 160256, 160768, 161280,
  161792, 162304, 162816, 163328, 163840, 164352, 164864, 165376, 165888, 166400, 166912, 167424, 167936, 168448,
  168869, 168960]

private def counts : Array ℕ := #[
  0, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 16, 17,
  19, 22, 23, 26, 28, 30, 33, 35, 39, 40, 41, 42, 45, 46,
  47, 57, 59, 60, 61, 62, 63, 65, 67, 69, 70, 82, 88, 89,
  97, 99, 102, 104, 108, 127, 131, 132, 138, 140, 142, 143, 150, 155,
  161, 163, 172, 172, 180, 198, 210, 222, 242, 270, 272, 274, 278, 280,
  292, 306, 309, 310, 316, 332, 336, 342, 348, 368, 375, 395, 439, 462,
  472, 480, 493, 502, 519, 531, 540, 558, 559, 564, 570, 584, 623, 643,
  685, 718, 739, 742, 750, 755, 801, 810, 822, 826, 857, 910, 916, 952,
  970, 973, 979, 1028, 1084, 1142, 1199, 1254, 1310, 1362, 1409, 1469, 1526, 1580,
  1633, 1681, 1739, 1752, 1776, 1794, 1799, 1800, 1848, 1900, 1948, 2002, 2053, 2110,
  2154, 2205, 2238, 2257, 2308, 2312, 2360, 2413, 2466, 2517, 2520, 2571, 2618, 2676,
  2712, 2725, 2769, 2818, 2870, 2918, 2975, 3016, 3070, 3124, 3172, 3221, 3267, 3314,
  3358, 3365, 3414, 3432, 3459, 3512, 3532, 3562, 3619, 3666, 3716, 3726, 3764, 3808,
  3832, 3857, 3908, 3958, 4006, 4050, 4052, 4056, 4098, 4150, 4197, 4240, 4260, 4288,
  4337, 4391, 4446, 4495, 4535, 4583, 4631, 4678, 4723, 4767, 4788, 4815, 4858, 4908,
  4956, 5002, 5051, 5100, 5152, 5196, 5239, 5291, 5339, 5384, 5432, 5477, 5520, 5573,
  5616, 5662, 5711, 5742, 5763, 5814, 5862, 5908, 5949, 6003, 6050, 6094, 6141, 6179,
  6226, 6270, 6316, 6363, 6413, 6453, 6495, 6542, 6595, 6636, 6682, 6734, 6780, 6820,
  6864, 6906, 6951, 6999, 7047, 7095, 7145, 7190, 7234, 7281, 7325, 7371, 7416, 7465,
  7508, 7550, 7595, 7649, 7691, 7722, 7733, 7777, 7824, 7870, 7915, 7965, 8009, 8057,
  8103, 8148, 8187, 8235, 8277, 8321, 8363, 8413, 8453, 8499, 8548, 8580, 8630, 8677,
  8727, 8771, 8812, 8859, 8899, 8951, 9000, 9043, 9087, 9132, 9180, 9228, 9271, 9315,
  9357, 9399, 9439, 9485, 9533, 9580, 9618, 9663, 9708, 9756, 9805, 9847, 9886, 9924,
  9971, 10021, 10062, 10105, 10151, 10198, 10236, 10278, 10324, 10369, 10416, 10460, 10499, 10543,
  10585, 10630, 10674, 10721, 10761, 10804, 10846, 10888, 10930, 10981, 11021, 11066, 11110, 11156,
  11196, 11240, 11282, 11328, 11371, 11419, 11462, 11510, 11554, 11593, 11641, 11684, 11729, 11772,
  11816, 11859, 11900, 11939, 11987, 12033, 12079, 12125, 12163, 12211, 12251, 12291, 12333, 12376,
  12425, 12466, 12507, 12549, 12589, 12641, 12680, 12732, 12777, 12819, 12861, 12907, 12941, 12990,
  13032, 13080, 13125, 13169, 13212, 13252, 13289, 13333, 13372, 13414, 13452, 13499, 13546, 13586,
  13631, 13672, 13712, 13756, 13807, 13850, 13894, 13937, 13982, 14030, 14072, 14117, 14159, 14200,
  14242, 14282, 14327, 14372, 14407, 14450, 14497, 14535, 14577, 14618, 14662, 14707, 14750, 14790,
  14835, 14873, 14915, 14959, 14999, 15045, 15086, 15121, 15167, 15204, 15247, 15294, 15334, 15368,
  15400, 15408]
private def validBlock (j : ℕ) : Prop :=
  points[j]! ≤ points[j+1]! ∧ counts[j+1]! = counts[j]! +
    countBlock points[j]! (points[j+1]! - points[j]!)

private instance (j : ℕ) : Decidable (validBlock j) := by unfold validBlock; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block0 : ∀ i : Fin 8, validBlock (0 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block1 : ∀ i : Fin 8, validBlock (8 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block2 : ∀ i : Fin 8, validBlock (16 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block3 : ∀ i : Fin 8, validBlock (24 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block4 : ∀ i : Fin 8, validBlock (32 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block5 : ∀ i : Fin 8, validBlock (40 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block6 : ∀ i : Fin 8, validBlock (48 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block7 : ∀ i : Fin 8, validBlock (56 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block8 : ∀ i : Fin 8, validBlock (64 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block9 : ∀ i : Fin 8, validBlock (72 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block10 : ∀ i : Fin 8, validBlock (80 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block11 : ∀ i : Fin 8, validBlock (88 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block12 : ∀ i : Fin 8, validBlock (96 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block13 : ∀ i : Fin 8, validBlock (104 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block14 : ∀ i : Fin 8, validBlock (112 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block15 : ∀ i : Fin 8, validBlock (120 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block16 : ∀ i : Fin 8, validBlock (128 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block17 : ∀ i : Fin 8, validBlock (136 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block18 : ∀ i : Fin 8, validBlock (144 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block19 : ∀ i : Fin 8, validBlock (152 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block20 : ∀ i : Fin 8, validBlock (160 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block21 : ∀ i : Fin 8, validBlock (168 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block22 : ∀ i : Fin 8, validBlock (176 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block23 : ∀ i : Fin 8, validBlock (184 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block24 : ∀ i : Fin 8, validBlock (192 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block25 : ∀ i : Fin 8, validBlock (200 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block26 : ∀ i : Fin 8, validBlock (208 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block27 : ∀ i : Fin 8, validBlock (216 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block28 : ∀ i : Fin 8, validBlock (224 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block29 : ∀ i : Fin 8, validBlock (232 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block30 : ∀ i : Fin 8, validBlock (240 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block31 : ∀ i : Fin 8, validBlock (248 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block32 : ∀ i : Fin 8, validBlock (256 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block33 : ∀ i : Fin 8, validBlock (264 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block34 : ∀ i : Fin 8, validBlock (272 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block35 : ∀ i : Fin 8, validBlock (280 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block36 : ∀ i : Fin 8, validBlock (288 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block37 : ∀ i : Fin 8, validBlock (296 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block38 : ∀ i : Fin 8, validBlock (304 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block39 : ∀ i : Fin 8, validBlock (312 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block40 : ∀ i : Fin 8, validBlock (320 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block41 : ∀ i : Fin 8, validBlock (328 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block42 : ∀ i : Fin 8, validBlock (336 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block43 : ∀ i : Fin 8, validBlock (344 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block44 : ∀ i : Fin 8, validBlock (352 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block45 : ∀ i : Fin 8, validBlock (360 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block46 : ∀ i : Fin 8, validBlock (368 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block47 : ∀ i : Fin 8, validBlock (376 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block48 : ∀ i : Fin 8, validBlock (384 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block49 : ∀ i : Fin 8, validBlock (392 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block50 : ∀ i : Fin 8, validBlock (400 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block51 : ∀ i : Fin 8, validBlock (408 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block52 : ∀ i : Fin 8, validBlock (416 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block53 : ∀ i : Fin 8, validBlock (424 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block54 : ∀ i : Fin 8, validBlock (432 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block55 : ∀ i : Fin 8, validBlock (440 + i.val) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem block56 : ∀ i : Fin 1, validBlock (448 + i.val) := by decide +kernel

private theorem blockOK (j : ℕ) (hj : j < 449) : validBlock j := by
  by_cases h : j < 224
  · by_cases h : j < 112
    · by_cases h : j < 56
      · by_cases h : j < 24
        · by_cases h : j < 8
          · have := block0 ⟨j - 0, by omega⟩
            simpa only [show 0 + (j - 0) = j by omega] using this
          · by_cases h : j < 16
            · have := block1 ⟨j - 8, by omega⟩
              simpa only [show 8 + (j - 8) = j by omega] using this
            · have := block2 ⟨j - 16, by omega⟩
              simpa only [show 16 + (j - 16) = j by omega] using this
        · by_cases h : j < 40
          · by_cases h : j < 32
            · have := block3 ⟨j - 24, by omega⟩
              simpa only [show 24 + (j - 24) = j by omega] using this
            · have := block4 ⟨j - 32, by omega⟩
              simpa only [show 32 + (j - 32) = j by omega] using this
          · by_cases h : j < 48
            · have := block5 ⟨j - 40, by omega⟩
              simpa only [show 40 + (j - 40) = j by omega] using this
            · have := block6 ⟨j - 48, by omega⟩
              simpa only [show 48 + (j - 48) = j by omega] using this
      · by_cases h : j < 80
        · by_cases h : j < 64
          · have := block7 ⟨j - 56, by omega⟩
            simpa only [show 56 + (j - 56) = j by omega] using this
          · by_cases h : j < 72
            · have := block8 ⟨j - 64, by omega⟩
              simpa only [show 64 + (j - 64) = j by omega] using this
            · have := block9 ⟨j - 72, by omega⟩
              simpa only [show 72 + (j - 72) = j by omega] using this
        · by_cases h : j < 96
          · by_cases h : j < 88
            · have := block10 ⟨j - 80, by omega⟩
              simpa only [show 80 + (j - 80) = j by omega] using this
            · have := block11 ⟨j - 88, by omega⟩
              simpa only [show 88 + (j - 88) = j by omega] using this
          · by_cases h : j < 104
            · have := block12 ⟨j - 96, by omega⟩
              simpa only [show 96 + (j - 96) = j by omega] using this
            · have := block13 ⟨j - 104, by omega⟩
              simpa only [show 104 + (j - 104) = j by omega] using this
    · by_cases h : j < 168
      · by_cases h : j < 136
        · by_cases h : j < 120
          · have := block14 ⟨j - 112, by omega⟩
            simpa only [show 112 + (j - 112) = j by omega] using this
          · by_cases h : j < 128
            · have := block15 ⟨j - 120, by omega⟩
              simpa only [show 120 + (j - 120) = j by omega] using this
            · have := block16 ⟨j - 128, by omega⟩
              simpa only [show 128 + (j - 128) = j by omega] using this
        · by_cases h : j < 152
          · by_cases h : j < 144
            · have := block17 ⟨j - 136, by omega⟩
              simpa only [show 136 + (j - 136) = j by omega] using this
            · have := block18 ⟨j - 144, by omega⟩
              simpa only [show 144 + (j - 144) = j by omega] using this
          · by_cases h : j < 160
            · have := block19 ⟨j - 152, by omega⟩
              simpa only [show 152 + (j - 152) = j by omega] using this
            · have := block20 ⟨j - 160, by omega⟩
              simpa only [show 160 + (j - 160) = j by omega] using this
      · by_cases h : j < 192
        · by_cases h : j < 176
          · have := block21 ⟨j - 168, by omega⟩
            simpa only [show 168 + (j - 168) = j by omega] using this
          · by_cases h : j < 184
            · have := block22 ⟨j - 176, by omega⟩
              simpa only [show 176 + (j - 176) = j by omega] using this
            · have := block23 ⟨j - 184, by omega⟩
              simpa only [show 184 + (j - 184) = j by omega] using this
        · by_cases h : j < 208
          · by_cases h : j < 200
            · have := block24 ⟨j - 192, by omega⟩
              simpa only [show 192 + (j - 192) = j by omega] using this
            · have := block25 ⟨j - 200, by omega⟩
              simpa only [show 200 + (j - 200) = j by omega] using this
          · by_cases h : j < 216
            · have := block26 ⟨j - 208, by omega⟩
              simpa only [show 208 + (j - 208) = j by omega] using this
            · have := block27 ⟨j - 216, by omega⟩
              simpa only [show 216 + (j - 216) = j by omega] using this
  · by_cases h : j < 336
    · by_cases h : j < 280
      · by_cases h : j < 248
        · by_cases h : j < 232
          · have := block28 ⟨j - 224, by omega⟩
            simpa only [show 224 + (j - 224) = j by omega] using this
          · by_cases h : j < 240
            · have := block29 ⟨j - 232, by omega⟩
              simpa only [show 232 + (j - 232) = j by omega] using this
            · have := block30 ⟨j - 240, by omega⟩
              simpa only [show 240 + (j - 240) = j by omega] using this
        · by_cases h : j < 264
          · by_cases h : j < 256
            · have := block31 ⟨j - 248, by omega⟩
              simpa only [show 248 + (j - 248) = j by omega] using this
            · have := block32 ⟨j - 256, by omega⟩
              simpa only [show 256 + (j - 256) = j by omega] using this
          · by_cases h : j < 272
            · have := block33 ⟨j - 264, by omega⟩
              simpa only [show 264 + (j - 264) = j by omega] using this
            · have := block34 ⟨j - 272, by omega⟩
              simpa only [show 272 + (j - 272) = j by omega] using this
      · by_cases h : j < 304
        · by_cases h : j < 288
          · have := block35 ⟨j - 280, by omega⟩
            simpa only [show 280 + (j - 280) = j by omega] using this
          · by_cases h : j < 296
            · have := block36 ⟨j - 288, by omega⟩
              simpa only [show 288 + (j - 288) = j by omega] using this
            · have := block37 ⟨j - 296, by omega⟩
              simpa only [show 296 + (j - 296) = j by omega] using this
        · by_cases h : j < 320
          · by_cases h : j < 312
            · have := block38 ⟨j - 304, by omega⟩
              simpa only [show 304 + (j - 304) = j by omega] using this
            · have := block39 ⟨j - 312, by omega⟩
              simpa only [show 312 + (j - 312) = j by omega] using this
          · by_cases h : j < 328
            · have := block40 ⟨j - 320, by omega⟩
              simpa only [show 320 + (j - 320) = j by omega] using this
            · have := block41 ⟨j - 328, by omega⟩
              simpa only [show 328 + (j - 328) = j by omega] using this
    · by_cases h : j < 392
      · by_cases h : j < 360
        · by_cases h : j < 344
          · have := block42 ⟨j - 336, by omega⟩
            simpa only [show 336 + (j - 336) = j by omega] using this
          · by_cases h : j < 352
            · have := block43 ⟨j - 344, by omega⟩
              simpa only [show 344 + (j - 344) = j by omega] using this
            · have := block44 ⟨j - 352, by omega⟩
              simpa only [show 352 + (j - 352) = j by omega] using this
        · by_cases h : j < 376
          · by_cases h : j < 368
            · have := block45 ⟨j - 360, by omega⟩
              simpa only [show 360 + (j - 360) = j by omega] using this
            · have := block46 ⟨j - 368, by omega⟩
              simpa only [show 368 + (j - 368) = j by omega] using this
          · by_cases h : j < 384
            · have := block47 ⟨j - 376, by omega⟩
              simpa only [show 376 + (j - 376) = j by omega] using this
            · have := block48 ⟨j - 384, by omega⟩
              simpa only [show 384 + (j - 384) = j by omega] using this
      · by_cases h : j < 424
        · by_cases h : j < 408
          · by_cases h : j < 400
            · have := block49 ⟨j - 392, by omega⟩
              simpa only [show 392 + (j - 392) = j by omega] using this
            · have := block50 ⟨j - 400, by omega⟩
              simpa only [show 400 + (j - 400) = j by omega] using this
          · by_cases h : j < 416
            · have := block51 ⟨j - 408, by omega⟩
              simpa only [show 408 + (j - 408) = j by omega] using this
            · have := block52 ⟨j - 416, by omega⟩
              simpa only [show 416 + (j - 416) = j by omega] using this
        · by_cases h : j < 440
          · by_cases h : j < 432
            · have := block53 ⟨j - 424, by omega⟩
              simpa only [show 424 + (j - 424) = j by omega] using this
            · have := block54 ⟨j - 432, by omega⟩
              simpa only [show 432 + (j - 432) = j by omega] using this
          · by_cases h : j < 448
            · have := block55 ⟨j - 440, by omega⟩
              simpa only [show 440 + (j - 440) = j by omega] using this
            · have := block56 ⟨j - 448, by omega⟩
              simpa only [show 448 + (j - 448) = j by omega] using this

set_option maxRecDepth 8192 in
private theorem count_checkpoint (j : ℕ) (hj : j ≤ 449) :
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
  decide (j ≤ 449 ∧ points[j]! = p ∧ primeFlag p = true ∧ counts[j]! = index - 1)

private theorem primeAt {index p j : ℕ} (h : checkPrime index p j = true) :
    OMA.S_oeis_a238878.pr index = p := by
  unfold checkPrime at h
  obtain ⟨hb, he, hp, hc⟩ := of_decide_eq_true h
  rw [← count_checkpoint _ hb, he] at hc
  unfold OMA.S_oeis_a238878.pr
  rw [← hc]
  exact Nat.nth_count ((primeFlag_iff _).mp hp)

private structure Witness where
  k : ℕ
  p : ℕ
  pp : ℕ
  q : ℕ
  qq : ℕ
  i₁ : ℕ
  i₂ : ℕ
  i₃ : ℕ
  i₄ : ℕ
  deriving Inhabited

private def good (n : ℕ) (w : Witness) : Bool :=
  decide (0 < w.k ∧ w.k ≤ n) &&
    checkPrime w.k w.p w.i₁ && checkPrime w.p w.pp w.i₂ &&
    checkPrime (w.k*n) w.q w.i₃ && checkPrime w.q w.qq w.i₄ &&
    decide (primeFlag (w.pp-w.p+1) = true ∧ primeFlag (w.qq-w.q+1) = true)

private theorem good_sound {n : ℕ} {w : Witness} (h : good n w = true) :
    OMA.S_oeis_a238878.P n w.k := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hk, hkn⟩, hp⟩, hpp⟩, hq⟩, hqq⟩, hab⟩
  refine ⟨hk, hkn, ?_⟩
  rw [primeAt hp, primeAt hpp, primeAt hq, primeAt hqq]
  exact ⟨(primeFlag_iff _).mp hab.1, (primeFlag_iff _).mp hab.2⟩

private def samples : Array (Witness × Witness) := #[
  (⟨1, 2, 3, 2, 3, 1, 2, 1, 2⟩, ⟨1, 2, 3, 2, 3, 1, 2, 1, 2⟩),
  (⟨1, 2, 3, 3, 5, 1, 2, 2, 3⟩, ⟨2, 3, 5, 7, 17, 2, 3, 4, 7⟩),
  (⟨1, 2, 3, 5, 11, 1, 2, 3, 5⟩, ⟨2, 3, 5, 13, 41, 2, 3, 6, 10⟩),
  (⟨1, 2, 3, 7, 17, 1, 2, 4, 7⟩, ⟨1, 2, 3, 7, 17, 1, 2, 4, 7⟩),
  (⟨4, 7, 17, 71, 353, 4, 7, 14, 38⟩, ⟨4, 7, 17, 71, 353, 4, 7, 14, 38⟩),
  (⟨1, 2, 3, 13, 41, 1, 2, 6, 10⟩, ⟨3, 5, 11, 61, 283, 3, 5, 13, 31⟩),
  (⟨1, 2, 3, 17, 59, 1, 2, 7, 12⟩, ⟨2, 3, 5, 43, 191, 2, 3, 11, 25⟩),
  (⟨3, 5, 11, 89, 461, 3, 5, 16, 40⟩, ⟨6, 13, 41, 223, 1409, 6, 10, 28, 63⟩),
  (⟨1, 2, 3, 23, 83, 1, 2, 8, 15⟩, ⟨2, 3, 5, 61, 283, 2, 3, 13, 31⟩),
  (⟨2, 3, 5, 71, 353, 2, 3, 14, 38⟩, ⟨4, 7, 17, 173, 1031, 4, 7, 22, 59⟩),
  (⟨1, 2, 3, 31, 127, 1, 2, 9, 19⟩, ⟨6, 13, 41, 317, 2099, 6, 10, 35, 74⟩),
  (⟨2, 3, 5, 89, 461, 2, 3, 16, 40⟩, ⟨3, 5, 11, 151, 877, 3, 5, 21, 54⟩),
  (⟨1, 2, 3, 41, 179, 1, 2, 10, 23⟩, ⟨11, 31, 127, 823, 6323, 9, 19, 52, 106⟩),
  (⟨1, 2, 3, 43, 191, 1, 2, 11, 25⟩, ⟨3, 5, 11, 181, 1087, 3, 5, 24, 60⟩),
  (⟨4, 7, 17, 281, 1823, 4, 7, 30, 69⟩, ⟨6, 13, 41, 463, 3299, 6, 10, 41, 83⟩),
  (⟨3, 5, 11, 223, 1409, 3, 5, 28, 63⟩, ⟨4, 7, 17, 311, 2063, 4, 7, 34, 73⟩),
  (⟨2, 3, 5, 139, 797, 2, 3, 20, 50⟩, ⟨4, 7, 17, 337, 2269, 4, 7, 36, 76⟩),
  (⟨1, 2, 3, 61, 283, 1, 2, 13, 31⟩, ⟨2, 3, 5, 151, 877, 2, 3, 21, 54⟩),
  (⟨7, 17, 59, 751, 5701, 7, 12, 49, 102⟩, ⟨7, 17, 59, 751, 5701, 7, 12, 49, 102⟩),
  (⟨1, 2, 3, 71, 353, 1, 2, 14, 38⟩, ⟨2, 3, 5, 173, 1031, 2, 3, 22, 59⟩),
  (⟨2, 3, 5, 181, 1087, 2, 3, 24, 60⟩, ⟨3, 5, 11, 307, 2027, 3, 5, 33, 71⟩),
  (⟨3, 5, 11, 317, 2099, 3, 5, 35, 74⟩, ⟨6, 13, 41, 743, 5651, 6, 10, 48, 101⟩),
  (⟨1, 2, 3, 83, 431, 1, 2, 15, 39⟩, ⟨2, 3, 5, 199, 1217, 2, 3, 26, 61⟩),
  (⟨1, 2, 3, 89, 461, 1, 2, 16, 40⟩, ⟨2, 3, 5, 223, 1409, 2, 3, 28, 63⟩),
  (⟨4, 7, 17, 541, 3911, 4, 7, 43, 90⟩, ⟨11, 31, 127, 1777, 15227, 9, 19, 67, 130⟩),
  (⟨6, 13, 41, 911, 7109, 6, 10, 55, 109⟩, ⟨20, 71, 353, 3727, 34919, 14, 38, 88, 179⟩),
  (⟨1, 2, 3, 103, 563, 1, 2, 17, 44⟩, ⟨6, 13, 41, 953, 7523, 6, 10, 56, 111⟩),
  (⟨20, 71, 353, 4057, 38459, 14, 38, 92, 189⟩, ⟨23, 83, 431, 4789, 46307, 15, 39, 97, 206⟩),
  (⟨1, 2, 3, 109, 599, 1, 2, 18, 46⟩, ⟨2, 3, 5, 271, 1741, 2, 3, 29, 65⟩),
  (⟨2, 3, 5, 281, 1823, 2, 3, 30, 69⟩, ⟨3, 5, 11, 463, 3299, 3, 5, 41, 83⟩),
  (⟨2, 3, 5, 293, 1913, 2, 3, 32, 70⟩, ⟨9, 23, 83, 1801, 15413, 8, 15, 68, 133⟩),
  (⟨2, 3, 5, 311, 2063, 2, 3, 34, 73⟩, ⟨4, 7, 17, 719, 5441, 4, 7, 47, 99⟩),
  (⟨2, 3, 5, 317, 2099, 2, 3, 35, 74⟩, ⟨4, 7, 17, 743, 5651, 4, 7, 48, 101⟩),
  (⟨1, 2, 3, 139, 797, 1, 2, 20, 50⟩, ⟨2, 3, 5, 337, 2269, 2, 3, 36, 76⟩),
  (⟨2, 3, 5, 349, 2351, 2, 3, 37, 78⟩, ⟨3, 5, 11, 571, 4153, 3, 5, 45, 94⟩),
  (⟨1, 2, 3, 151, 877, 1, 2, 21, 54⟩, ⟨4, 7, 17, 827, 6353, 4, 7, 53, 107⟩),
  (⟨9, 23, 83, 2239, 19777, 8, 15, 75, 142⟩, ⟨13, 41, 179, 3433, 32003, 10, 23, 85, 171⟩),
  (⟨13, 41, 179, 3533, 32969, 10, 23, 86, 174⟩, ⟨14, 43, 191, 3833, 36083, 11, 25, 89, 182⟩),
  (⟨4, 7, 17, 911, 7109, 4, 7, 55, 109⟩, ⟨7, 17, 59, 1753, 14969, 7, 12, 66, 129⟩),
  (⟨1, 2, 3, 173, 1031, 1, 2, 22, 59⟩, ⟨13, 41, 179, 3727, 34919, 10, 23, 88, 179⟩),
  (⟨4, 7, 17, 971, 7649, 4, 7, 57, 112⟩, ⟨9, 23, 83, 2521, 22549, 8, 15, 79, 150⟩),
  (⟨1, 2, 3, 181, 1087, 1, 2, 24, 60⟩, ⟨18, 61, 283, 5743, 56633, 13, 31, 103, 227⟩),
  (⟨11, 31, 127, 3359, 31181, 9, 19, 84, 168⟩, ⟨13, 41, 179, 4051, 38377, 10, 23, 91, 187⟩),
  (⟨3, 5, 11, 743, 5651, 3, 5, 48, 101⟩, ⟨9, 23, 83, 2713, 24439, 8, 15, 81, 154⟩),
  (⟨2, 3, 5, 463, 3299, 2, 3, 41, 83⟩, ⟨13, 41, 179, 4261, 40693, 10, 23, 95, 194⟩),
  (⟨1, 2, 3, 199, 1217, 1, 2, 26, 61⟩, ⟨14, 43, 191, 4789, 46307, 11, 25, 97, 206⟩),
  (⟨1, 2, 3, 211, 1297, 1, 2, 27, 62⟩, ⟨3, 5, 11, 811, 6229, 3, 5, 51, 105⟩),
  (⟨1, 2, 3, 223, 1409, 1, 2, 28, 63⟩, ⟨3, 5, 11, 827, 6353, 3, 5, 53, 107⟩),
  (⟨7, 17, 59, 2309, 20441, 7, 12, 77, 144⟩, ⟨20, 71, 353, 7723, 78721, 14, 38, 114, 271⟩),
  (⟨2, 3, 5, 541, 3911, 2, 3, 43, 90⟩, ⟨36, 151, 877, 15401, 168869, 21, 54, 132, 448⟩)]

private def witnessesOK (i : ℕ) : Bool :=
  let n := i + 1
  let u := (samples[i]!).1
  let v := (samples[i]!).2
  good n u && good n v && decide (n ∈ ({1,4,5,19,77} : Finset ℕ) ∨ u.k ≠ v.k)

set_option maxRecDepth 8192 in
private theorem row0 : witnessesOK 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row1 : witnessesOK 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row2 : witnessesOK 2 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row3 : witnessesOK 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row4 : witnessesOK 4 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row5 : witnessesOK 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row6 : witnessesOK 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row7 : witnessesOK 7 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row8 : witnessesOK 8 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row9 : witnessesOK 9 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row10 : witnessesOK 10 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row11 : witnessesOK 11 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row12 : witnessesOK 12 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row13 : witnessesOK 13 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row14 : witnessesOK 14 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row15 : witnessesOK 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row16 : witnessesOK 16 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row17 : witnessesOK 17 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row18 : witnessesOK 18 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row19 : witnessesOK 19 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row20 : witnessesOK 20 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row21 : witnessesOK 21 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row22 : witnessesOK 22 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row23 : witnessesOK 23 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row24 : witnessesOK 24 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row25 : witnessesOK 25 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row26 : witnessesOK 26 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row27 : witnessesOK 27 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row28 : witnessesOK 28 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row29 : witnessesOK 29 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row30 : witnessesOK 30 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row31 : witnessesOK 31 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row32 : witnessesOK 32 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row33 : witnessesOK 33 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row34 : witnessesOK 34 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row35 : witnessesOK 35 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row36 : witnessesOK 36 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row37 : witnessesOK 37 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row38 : witnessesOK 38 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row39 : witnessesOK 39 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row40 : witnessesOK 40 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row41 : witnessesOK 41 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row42 : witnessesOK 42 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row43 : witnessesOK 43 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row44 : witnessesOK 44 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row45 : witnessesOK 45 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row46 : witnessesOK 46 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row47 : witnessesOK 47 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row48 : witnessesOK 48 = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem row49 : witnessesOK 49 = true := by decide +kernel

private theorem tableOK (i : Fin 50) : witnessesOK i.val = true := by
  fin_cases i
  · exact row0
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

end IndexedPrimes

open IndexedPrimes

theorem OMA.solution : OMA.R_oeis_a238878_R1.H1 := by
  classical
  intro n hn hn50
  let i : Fin 50 := ⟨n-1, by omega⟩
  have he : i.val + 1 = n := by dsimp [i]; omega
  have h := tableOK i
  simp only [witnessesOK, he, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩, hs⟩ := h
  have f : Set.Finite {k | OMA.S_oeis_a238878.P n k} :=
    (Set.finite_Iic n).subset (fun k hk => hk.2.1)
  have h₁' := good_sound h₁
  have h₂' := good_sound h₂
  constructor
  · intro _
    exact (Set.ncard_pos f).mpr ⟨_, h₁'⟩
  · intro hc
    rcases hs with hm | hne
    · exact hm
    · exfalso
      let u := (samples[i.val]!).1.k
      let v := (samples[i.val]!).2.k
      have sub : ({u, v} : Set ℕ) ⊆ {k | OMA.S_oeis_a238878.P n k} := by
        intro k hk
        rcases hk with rfl | hk
        · exact h₁'
        · exact (Set.mem_singleton_iff.mp hk).symm ▸ h₂'
      have hle := Set.ncard_le_ncard sub f
      rw [Set.ncard_pair hne] at hle
      change ({k | OMA.S_oeis_a238878.P n k} : Set ℕ).ncard = 1 at hc
      omega

