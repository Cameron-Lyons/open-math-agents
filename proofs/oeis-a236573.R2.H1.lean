import OMAReductions.R_oeis_a236573_R2
import Mathlib

/-! For each n from 713 to 2453, an explicit m gives the summands n-m and m.
Sun's A236573 data table extends to 10000, and the author of the R2 reduction
reported checking the range to 100000. We independently certify each totient,
all three primality conditions and the rank of each required indexed prime.
Prime counts use checkpoints spaced 256 apart and a factorial coprimality test.
Source: https://oeis.org/A236573 -/

namespace MixedPrimeWitness

open OMA.S_oeis_a236573

private def primeFlagFactorial : ℕ := 2174434113582705391286180135953604532547074113841280120966134941338127751629996882750252826548685075220319214067349484135380654467787270451742678423326570265620157366737288992163349171048688798463267664859364875790185551813894632412980205208366671935782165194373264746274299962531422140746241331327245578338344158437780432087037897823778356347516601795918870609920000000000000000000000000000000000000000000000000000

set_option maxRecDepth 8192 in
private theorem primeFlagFactorial_eq : primeFlagFactorial = (217 : ℕ).factorial := by decide +kernel

private def primeFlag (n : ℕ) : Bool :=
  if n ≤ 217 ∨ 47524 ≤ n then decide n.Prime else decide (n.gcd primeFlagFactorial = 1)

private theorem primeFlag_iff (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  unfold primeFlag
  split
  · simp
  · rename_i h
    rw [decide_eq_true_eq, primeFlagFactorial_eq]
    change n.Coprime (217 : ℕ).factorial ↔ n.Prime
    have hn : 217 < n := by omega
    constructor
    · intro hc
      have hmin := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
      by_contra hp
      have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hp
      nlinarith [show n.minFac ≥ 218 by omega, show n < 47524 by omega]
    · exact fun hp => hp.coprime_factorial_of_lt hn

private def countBlock (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => countBlock start t + if primeFlag (start+t) then 1 else 0

private theorem count_add (start k : ℕ) :
    Nat.count Nat.Prime (start+k) = Nat.count Nat.Prime start + countBlock start k := by
  induction k with
  | zero => simp [countBlock]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih, countBlock, Nat.add_assoc]
    simp only [primeFlag_iff]

private def checkpoints : Array ℕ := #[
  0, 54, 97, 135, 172, 207, 242, 278, 309, 342, 375, 409,
  439, 468, 502, 532, 564, 594, 623, 651, 685, 708, 739, 775,
  801, 834, 857, 889, 916, 941, 973, 1002, 1028, 1057, 1084, 1113,
  1142, 1173, 1199, 1229, 1254, 1283, 1310, 1336, 1362, 1389, 1409, 1440,
  1469, 1498, 1526, 1555, 1580, 1605, 1633, 1659, 1681, 1709, 1739, 1764,
  1794, 1820, 1848, 1877, 1900, 1924, 1948, 1975, 2002, 2029, 2053, 2082,
  2110, 2133, 2154, 2176, 2205, 2231, 2257, 2286, 2312, 2334, 2360, 2388,
  2413, 2441, 2466, 2493, 2517, 2546, 2571, 2597, 2618, 2647, 2676, 2701,
  2725, 2745, 2769, 2795, 2818, 2845, 2870, 2896, 2918, 2948, 2975, 2993,
  3016, 3045, 3070, 3092, 3124, 3149, 3172, 3199, 3221, 3242, 3267, 3288,
  3314, 3338, 3365, 3388, 3414, 3432, 3459, 3489, 3512, 3540, 3562, 3590,
  3619, 3642, 3666, 3692, 3716, 3738, 3764, 3788, 3808, 3833, 3857, 3882,
  3908, 3934, 3958, 3985, 4006, 4025, 4052, 4072, 4098, 4124, 4150, 4172,
  4197, 4222, 4240, 4263, 4288, 4314, 4337, 4363, 4391, 4417, 4446, 4471,
  4495, 4515, 4535, 4557, 4583, 4611, 4631, 4656, 4678, 4700, 4723, 4746,
  4767, 4791, 4815, 4840]

private def rankWords : Array ℕ := #[
  46342887, 58385295, 59073431, 59859873, 77161611, 78881955, 85665021, 87729431, 97805717, 98051481, 99181991, 112059981,
  112305747, 112404053, 113682021, 125232887, 125576957, 128182047, 128870183, 131622731, 132605783, 142436301, 144844781, 145729527,
  149514281, 167749893, 170453285, 171878709, 173599053, 176941431, 178907535, 180529571, 184904153, 186280427, 198077057, 207317733,
  212970281, 222063515, 232729617, 238627931, 243051665, 247966919, 256568621, 262368617, 266743203, 281538135, 287141525, 295792377,
  298741527, 305622891, 308768661, 311226285, 322285611, 340865277, 344650029, 371438175, 373453427, 379056815, 379351731, 383136479]

private def totientWords : Array ℕ := #[
  4099, 4100, 4102, 8200, 8202, 12302, 32785, 12306, 16408, 36891, 16414, 40993,
  24612, 36902, 81961, 24618, 49197, 45102, 49208, 73785, 65600, 98369, 41026, 110673,
  131157, 86102, 82008, 49242, 122973, 122979, 204901, 65638, 98409, 73836, 147567, 73842,
  118902, 163963, 147591, 90250, 188557, 98448, 172179, 159902, 131232, 110754, 164005, 131242,
  114862, 180402, 98484, 180408, 295097, 123078, 209102, 270543, 98514, 344279, 196832, 245985,
  463075, 147690, 205050, 147708, 258302, 164104, 360715, 282902, 368919, 557345, 164140, 295227,
  434497, 221508, 332102, 442695, 340302, 196944, 708955, 237922, 393573, 590189, 246126, 491889,
  377208, 295292, 262528, 639371, 246156, 405902, 328090, 856483, 565671, 491949, 459187, 295350,
  516537, 614853, 463302, 295368, 942541, 491985, 475602, 377302, 393692, 639453, 487902, 786917,
  332262, 442862, 492015, 442886, 344586, 426514, 541208, 860699, 295452, 737823, 737829, 361000,
  590379, 574008, 295482, 590409, 344652, 1225303, 516698, 410206, 655975, 639602, 295542, 860799,
  492170, 443022, 1229471, 737955, 1114797, 934575, 393930, 393936, 701138, 983763, 590564, 885477,
  1303277, 443124, 1049347, 885513, 721678, 1032975, 1278737, 443166, 1106733, 836402, 656180, 557878,
  1692475, 394056, 885591, 1180521, 897902, 721786, 1033095, 1475465, 1254297, 492444, 492450, 541638,
  984015, 1606617, 820200, 1229823, 705550, 713766, 820300, 1852527, 590964, 1590415, 812250, 2458913,
  787758, 976282, 2131669]

private def witnesses : Array ℕ := #[
  0x2414a012800904201890324088032404900200480010c471c188852b, 0x282090a282480a242ca07202c9082038a0518a0a06281006a280ca02, 0x283ca112454a10244c6272830a0d244480f28285362040a0b243480c, 0x558a1e18b491628508162460817284862c207891418b8a1314d4912, 0x28684432088a190d78a1c247491a207481a24642692858633285ca18, 0x1cc89212490a20209091f286c81f2494a222480448208091b18d881b, 0x3808a263804e003418d043010d033408c023404d0030008232c04b00, 0x3030e081ce0e093028829381cb0a3438d083814d093818e04341ce03, 0x20dce0f384482f3840b12344ce0c3834d0f303ce0a3440b0f382cd0c, 0x38608322c703721cfce143058d17305ce123478b173854d14384c933, 0x306ce1a3488b1b386483538704593474d1a3068a453464e163470e17, 0x401900438950034008c244005000307cf013c00b1f3480c202c94d1b,
  0x44112014801102403910144010093c20473401ce213890f074014e1f, 0x4c0110b482510e44212074424c2b3c3d205309d2064811105480d202, 0x4c2540530cd4065011111500d40238b9401500110d4c0d3024429301, 0x445931050291184c3140b2cd940e5020e33502530b44494074c21115, 0x5048b3a4c5141544694134c49119503d41138d9410485837f503140d, 0x40a9319447d31c5059125505d41811bd41e4c58c42505131830e921d, 0x2d0d320541c94f4c6d126541541d54195044885503540941c5405500, 0x5441705581d7065c10f2d5c0d70258197015c0160358095085805600, 0x60058005c2960c583570b359160a5c214265c2512e58397075445609, 0x5c498095471715601d61244c1237601571160198045461803600970d, 0x6044e46604151b5c5980c60357184cbd80a3119617602d51a6039808, 0x607972254a181448e914258898125c693456055719604d61a549580f,
  0x54d1623606572460712405c7d62158917254cd58162dad8176060968, 0x609552c608172a54b981b456d143608972654acd525c8d527607581a, 0x609962c397982360a172b50f552f5c9d82160915314cf581f54e563c, 0x640983c640590058dd72d5cc562f551573960a96315cb0d5858e572e, 0x68099086805a004519632641ce665915535641582964199043d25903, 0x6839a086c15a096c19b04681db036c0982f6c05b006819a04642da03, 0x6c35a0f701db0a68419147015a0c7019c046115c0370093507005c00, 0x7041d056879d067411a14740dd0241a5d0174018357039c08684dc09, 0x7c0df027429f017c01e056871e067811838780de025135e017801a17, 0x7449f0e7c21e0d7c25d137829f07743de0b6889f057821f067c11d0d, 0x8401927801a004784a0038009e1580060006c95a217c29e11591df0b, 0x842600a70a2107802d92c803a105785a1068411e18840e1027096101,
  0x6cba1108055d24843210d747e00f8429d25804210b786a00c8421e19, 0x7c7de28845201670ba0178449e247c6e115787e113748de25843e111, 0x808a1196cda11c74a5d2b807601a749da328459b30845e11870e611e, 0x78b22038809e2e880620074c61228095e2b8081938789e01b8469d2e, 0x882dd36883a20878ce2097cb1762881e12474c20238815e39881a204, 0x884e134710220f8845e368842027654620c88345b17cbe20a78c2126, 0x8c0a2178c06300887a12e6d2221478d5c3e84a621274e9a3f885556d, 0x8c3a308887630974fa1378c1d56f88720308c1612d8c1a3047cd6303, 0x90064008c460358c41d48888230c8c3621b78f630a88896728c2e032, 0x8c624098c79e51901e31471322239016312901a4048c564039009e43, 0x904631a90422278c6640c9035d4a84e240a6565f4b902e316903a408, 0x907a2318c964148c81e4c6986412751a05b9055e4a904de472e8240f,
  0x75525069411796940e5028ca25019401c4f88de4168c92417906231f, 0x942a327908250b8cd250e9421966942557c6d7a5078ca9c559076505, 0x909a5158ce651390a232c943e5118cba5109091e6b943250d8cae235, 0x795a43c945a330945e5186daa51e8cde333945232f7956238944a331, 0x981db68853642c981651d981a6044e2a603980a51c98066008172427, 0x948660c9836161947e60a90de525982e520983a608946e609759a522, 0x75a27069c126129c0e70298567019c01e6a948e60f984615d9841c6d, 0x9c29b7994a670b8d0e70e9c226169c266179862707987a33e90ee705, 0xa01e71575be713a016341a01a8048d46803a00a61aa0068009865f6e, 0x98a2901a401e889c5e80a989271ea02e61fa03a80898968099c49981, 0xa422346a42681279e6907a055b81a04e9058d32906a411b77a40e902, 0xa43e91198ba9109c7dc7ea43290d98ae817a42a6279c6e90b98d290e,
  0x8dae81b98de633a45262f7606726a44a631a07691598e6913a06662c, 0xa46a355a81e91998da91ca815c7fa81aa048d66a03a80a630a806a00, 0xac06b008d7aa0ca836356a46ea0a46aa922a82db84a83aa086632a09, 0x9902b09a0b97b3ac1ea1279fe829ac15d92ac1ab04990ab03ac0a63a, 0xb00ec02ac42c01b002b0cac3663ea0b6b0a7612a17ac2de92ac3ab08, 0xac7ac0eb022b14b025d8ca88ac07992245aac56c05ac4ec06b012b0f, 0x995ea23b03ec11ac72c1046b2a21b032c0da4beb16b02ab17ac62c0b, 0xb05ec18ac82c1e9932b1bb051b99ac8a936b04a945a10ac15ac76c13, 0xac9ac1db06ab23aca2c19a53ac1c8e22b21ac92646a4d6b1fb05a93b, 0xb07eb3cacd2c25a8dec208e42a2fb06e379acaac227a3a85ba8e5ea9, 0xace6d05a56ed06b412a32b40ed02a916d01b402b29b086c24a4f6b27, 0x959eb30b42aa4eb0f2d0bacded0eb422b2fb426655acb6d078e02575,
  0xb44a947b816d15b81ae04b0b2e03b80ad11b806e00997a75cb432d0d, 0xb836666a172e0ab45ab4eb82ed18b83ae08b0cee09b451ea0b81ec2d, 0x9d6ae128e4a87db855eafb84ed1db46ae0fb846d19b842d1c766ee0c, 0xbc16b5bbc1af04a536f03bc0ae17bc06f00b87ad209a1ae14b46c9b5, 0xb0f7005b88b006c01285ac00f002b877001c002b3fbc1ed28b872856, 0xad1e95ec02ae21bc4f00ba19700ec022960c026d34b883007bc36e1b, 0xc402a4db4bf015b8ab013bc6228bc03f011b89b010b4b2e23c03300d, 0xc426d36a987107c05ae29c05f105a1bb106c412e3cc40f102ad43101, 0xb8df110c816e2fc81b204b8b7203c80a975c807200a97710ec422a52, 0xc836e32cc1f20ab91686fcc16a5acc1b304a59f303cc0a96ecc07300, 0xcc43212ada730ccc36e35c84f30ab8ef20fcc2e598cc3b308ad77309, 0xb913314b156e38c46f3129dd3217cc56b5acc4ef2c960b30fcc46e4e,
  0xd002a63cc73128a22702dc0c6e3dc877316ad97317cc622a1c873125, 0xd027134b92f407c892e3fcc8b405add7406d012e5bd00f402a5c3401, 0xa5d3410cca2b63d03340db993321d02ab67c89b40ba9b340ed02249a, 0xc8ba98dd052f3eb94f229d04aa71ccab415b91f413c4c687ad03f411, 0xc8df419a5eb41cccba987c8b7231b943329d05aa70d05f418adb341e, 0xb973420c8da2a5d06f333ae0f422b556b71ccb7230a5f341dd06ae49, 0xbd32e7dd08f42892a3332ccda98fd087424adeed69d07ee4da28f425, 0xd41b504b983503d40a998d407500b97742ac4fae52ccef23ab987426, 0x9e2ad75d42ee5ad43b508a60b509c11aa7cd41f42bb9a6f49d416b74, 0xd456b7ad81ef4fb99750fd8165abd81b6049e2f603d80ae58d807600, 0xd843516b9d760cd83688ad47b60aa293514d82eb7cd83b608aa57609, 0xaa4f614d0eae67d477612b9bb05dd8564a6d84ef56b9db60fd846e5f,
  0xd866b85d87351fa62f444d496891d483616a62b617d862e63d87b442, 0xd883443b9e361bbdaab82d88b159b9b3523d4a289ad87761a86c3521, 0xba0f623d8a2e71cd735279697621d8929a2d0ff61fa64724dd896e9c, 0xd8d2a8bd4b7531b9ef06ed4e6e70d8ab52cae7f252d4ba897d89b15e, 0xd51762cba2725ad8bab94cd83530969f629d8ae7a8d4df62786cb52f, 0xa2a3535c1beb8bd8df633aa8b62fc98ae74d8b7631ae93532d4da4ae, 0xdc129abdc0f702ae7b701dc0289dd91753aba3754ecd8aa9abe0f630, 0xd14b70b96b7805dc23806e013459e00f802d503801e003705ba1f706, 0xe03380dd9022b2e02b7119e9780bd50f80ee02370de02745ddc2b807, 0xdc5b907e04ba0586d3905e813906e80fa02e40fa01e803901e403715, 0xec13a0dec0fb02e82bb01ec03a0be05f90be82390ee423462e427a07, 0xe453b0be84bb0eec23a15ec27a13b63bb07e83fa11e43fb05d533b06,
  0x1eb6ec3fb11e85bb10e45ba18ec33b0dd92b91eec2b724]


private def checkpoint (i : ℕ) := checkpoints[i]!
private def pval (i : ℕ) := rankWords[i]! % 8192
private def indexedPrime (i : ℕ) := rankWords[i]! / 8192
private def mval (i : ℕ) := totientWords[i]! % 2048
private def phi (i : ℕ) := totientWords[i]! / 2048
private def word (i : ℕ) := (witnesses[i/16]! >>> (14*(i%16))) % 16384
private def mslot (i : ℕ) := word i % 256
private def pslot (i : ℕ) := word i / 256

private def checkRank (i : ℕ) : Bool :=
  let v := indexedPrime i
  primeFlag v && primeFlag (v+2) && primeFlag (pval i) &&
    decide (v/256 ≤ 183 ∧ checkpoint (v/256) + countBlock (v/256*256) (v%256) = pval i+1)

private def checkRow (i : ℕ) : Bool :=
  let n := i + 713
  let m := mval (mslot i)
  let p := pval (pslot i)
  primeFlag (2*n-p) && decide (mslot i < 183 ∧ pslot i < 60 ∧ 0 < m ∧ m < n ∧
    2*(n-m) + phi (mslot i) - 1 = p)

private def valid (i : ℕ) : Bool :=
  (if i < 183 then decide (checkpoint (i+1) = checkpoint i + countBlock (i*256) 256) else true) &&
  (if i < 183 then decide ((mval i).totient = phi i) else true) &&
  (if i < 60 then checkRank i else true) &&
  (if i < 1741 then checkRow i else true)

private theorem block0 : ∀ j : Fin 64, valid (0*64+j.val) = true := by decide +kernel
private theorem block1 : ∀ j : Fin 64, valid (1*64+j.val) = true := by decide +kernel
private theorem block2 : ∀ j : Fin 64, valid (2*64+j.val) = true := by decide +kernel
private theorem block3 : ∀ j : Fin 64, valid (3*64+j.val) = true := by decide +kernel
private theorem block4 : ∀ j : Fin 64, valid (4*64+j.val) = true := by decide +kernel
private theorem block5 : ∀ j : Fin 64, valid (5*64+j.val) = true := by decide +kernel
private theorem block6 : ∀ j : Fin 64, valid (6*64+j.val) = true := by decide +kernel
private theorem block7 : ∀ j : Fin 64, valid (7*64+j.val) = true := by decide +kernel
private theorem block8 : ∀ j : Fin 64, valid (8*64+j.val) = true := by decide +kernel
private theorem block9 : ∀ j : Fin 64, valid (9*64+j.val) = true := by decide +kernel
private theorem block10 : ∀ j : Fin 64, valid (10*64+j.val) = true := by decide +kernel
private theorem block11 : ∀ j : Fin 64, valid (11*64+j.val) = true := by decide +kernel
private theorem block12 : ∀ j : Fin 64, valid (12*64+j.val) = true := by decide +kernel
private theorem block13 : ∀ j : Fin 64, valid (13*64+j.val) = true := by decide +kernel
private theorem block14 : ∀ j : Fin 64, valid (14*64+j.val) = true := by decide +kernel
private theorem block15 : ∀ j : Fin 64, valid (15*64+j.val) = true := by decide +kernel
private theorem block16 : ∀ j : Fin 64, valid (16*64+j.val) = true := by decide +kernel
private theorem block17 : ∀ j : Fin 64, valid (17*64+j.val) = true := by decide +kernel
private theorem block18 : ∀ j : Fin 64, valid (18*64+j.val) = true := by decide +kernel
private theorem block19 : ∀ j : Fin 64, valid (19*64+j.val) = true := by decide +kernel
private theorem block20 : ∀ j : Fin 64, valid (20*64+j.val) = true := by decide +kernel
private theorem block21 : ∀ j : Fin 64, valid (21*64+j.val) = true := by decide +kernel
private theorem block22 : ∀ j : Fin 64, valid (22*64+j.val) = true := by decide +kernel
private theorem block23 : ∀ j : Fin 64, valid (23*64+j.val) = true := by decide +kernel
private theorem block24 : ∀ j : Fin 64, valid (24*64+j.val) = true := by decide +kernel
private theorem block25 : ∀ j : Fin 64, valid (25*64+j.val) = true := by decide +kernel
private theorem block26 : ∀ j : Fin 64, valid (26*64+j.val) = true := by decide +kernel
private theorem block27 : ∀ j : Fin 64, valid (27*64+j.val) = true := by decide +kernel

private theorem blocks : ∀ a : Fin 28, ∀ j : Fin 64, valid (a.val*64+j.val) = true := by
  intro a
  fin_cases a
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
private theorem valid_at (n : ℕ) (hn : n < 1741) : valid n = true := by
  have h := blocks (⟨n/64, by omega⟩ : Fin 28) (⟨n%64, by omega⟩ : Fin 64)
  simpa only [show n / 64 * 64 + n % 64 = n by omega] using h

private theorem checkpoint_exact (i : ℕ) (hi : i ≤ 183) :
    Nat.count Nat.Prime (i*256) = checkpoint i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have h := valid_at i (by omega)
    simp only [valid, Bool.and_eq_true, if_pos (show i < 183 by omega), decide_eq_true_eq] at h
    rw [Nat.succ_mul, count_add, ih (by omega)]
    exact h.1.1.1.symm

private theorem primes_exact (i : ℕ) (hi : i < 60) :
    (pval i).Prime ∧ prime (pval i + 2) = indexedPrime i ∧ (indexedPrime i + 2).Prime := by
  have h := valid_at i (by omega)
  simp only [valid, Bool.and_eq_true, if_pos hi] at h
  have hr := h.1.2
  simp only [checkRank, Bool.and_eq_true, primeFlag_iff, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hv, hv2⟩, hp⟩, hb, hc⟩ := hr
  refine ⟨hp, ?_, hv2⟩
  have hcnt := count_add (indexedPrime i / 256 * 256) (indexedPrime i % 256)
  rw [show indexedPrime i / 256 * 256 + indexedPrime i % 256 = indexedPrime i by omega,
    checkpoint_exact _ hb, hc] at hcnt
  unfold prime
  rw [show pval i + 2 - 1 = Nat.count Nat.Prime (indexedPrime i) by omega]
  exact Nat.nth_count hv

end MixedPrimeWitness
open MixedPrimeWitness OMA.S_oeis_a236573

theorem OMA.solution : OMA.R_oeis_a236573_R2.H1 := by
  intro n hn hmax
  let i := n - 713
  have hi : i < 1741 := by dsimp [i]; omega
  have hn' : i + 713 = n := by dsimp [i]; omega
  have h := valid_at i hi
  simp only [valid, Bool.and_eq_true, if_pos hi] at h
  have row := h.2
  simp only [checkRow, Bool.and_eq_true, primeFlag_iff, decide_eq_true_eq, hn'] at row
  obtain ⟨hq, hmIndex, hpIndex, hm, hmLt, he⟩ := row
  have hphi := valid_at (mslot i) (by omega)
  simp only [valid, Bool.and_eq_true, if_pos hmIndex, decide_eq_true_eq] at hphi
  obtain ⟨hp, hindex, htwin⟩ := primes_exact (pslot i) hpIndex
  refine ⟨n - mval (mslot i), mval (mslot i), by omega, hm, by omega, ?_⟩
  dsimp only
  rw [hphi.1.1.2, he, hindex]
  exact ⟨hp, htwin, hq⟩
