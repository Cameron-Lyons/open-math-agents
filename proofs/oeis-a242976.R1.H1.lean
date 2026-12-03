import OMAReductions.R_oeis_a242976_R1

/-!
For 41 indices up to 553 the indexed prime leaves a triangular residue.
Counting the primes between successive rows certifies their indices.
Adding three members of this set covers every total from 3 through 1000.
-/
-- Credit: @Cameron-Lyons

open OMA.S_oeis_a242976

private structure Row where
  i : ℕ
  p : ℕ
  t : ℕ

private def rows : List Row := [
  ⟨1, 2, 0⟩, ⟨2, 3, 1⟩, ⟨4, 7, 2⟩, ⟨5, 11, 1⟩, ⟨6, 13, 1⟩,
  ⟨7, 17, 2⟩, ⟨8, 19, 2⟩, ⟨12, 37, 1⟩, ⟨14, 43, 1⟩, ⟨19, 67, 4⟩,
  ⟨21, 73, 4⟩, ⟨31, 127, 2⟩, ⟨32, 131, 2⟩, ⟨34, 139, 2⟩, ⟨41, 179, 5⟩,
  ⟨46, 199, 5⟩, ⟨62, 293, 9⟩, ⟨63, 307, 10⟩, ⟨64, 311, 10⟩, ⟨74, 373, 2⟩,
  ⟨76, 383, 2⟩, ⟨79, 401, 3⟩, ⟨94, 491, 6⟩, ⟨99, 523, 7⟩, ⟨125, 691, 11⟩,
  ⟨166, 983, 17⟩, ⟨178, 1061, 18⟩, ⟨181, 1087, 1⟩, ⟨221, 1381, 10⟩, ⟨251, 1597, 13⟩,
  ⟨263, 1669, 13⟩, ⟨378, 2593, 25⟩, ⟨445, 3121, 3⟩, ⟨446, 3137, 5⟩, ⟨458, 3251, 9⟩,
  ⟨478, 3391, 9⟩, ⟨481, 3433, 11⟩, ⟨493, 3529, 12⟩, ⟨499, 3559, 11⟩, ⟨505, 3613, 12⟩,
  ⟨553, 4007, 16⟩
]

private def factorialBound : ℕ := 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000

private theorem factorialBound_eq : factorialBound = (64 : ℕ).factorial := by decide +kernel

private def primeFlag (n : ℕ) : Bool :=
  if n ≤ 64 ∨ 4096 ≤ n then decide n.Prime else decide (n.gcd factorialBound = 1)

private theorem primeFlag_iff (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  unfold primeFlag
  split
  · simp
  · rename_i h
    rw [decide_eq_true_eq, factorialBound_eq]
    change n.Coprime (64 : ℕ).factorial ↔ n.Prime
    have hn : 64 < n := by omega
    constructor
    · intro hc
      have hmin := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
      by_contra hp
      have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hp
      nlinarith [show n.minFac ≥ 65 by omega, show n < 4096 by omega]
    · exact fun hp => hp.coprime_factorial_of_lt hn

private def countFrom (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => countFrom start t + (if primeFlag (start + t) then 1 else 0)

private theorem count_from (start len : ℕ) :
    Nat.count Nat.Prime (start + len) = Nat.count Nat.Prime start + countFrom start len := by
  induction len with
  | zero => simp [countFrom]
  | succ t ih =>
    rw [Nat.add_succ, Nat.count_succ, ih, countFrom, Nat.add_assoc]
    by_cases hp : (start + t).Prime
    · simp [hp, (primeFlag_iff _).mpr hp]
    · simp [hp, mt (primeFlag_iff _).mp hp]

private theorem countAt2 : Nat.count Nat.Prime 2 = 0 := by
  calc
    _ = Nat.count Nat.Prime 0 + countFrom 0 2 := count_from 0 2
    _ = _ := by rw [(by decide : Nat.count Nat.Prime 0 = 0)]; decide +kernel

private theorem triAt1 : T 1 := by
  refine ⟨0, ?_⟩
  change 2 * (Nat.nth Nat.Prime 0 % 1) = 0 * (0 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt2.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 2 = true)))
  rw [hi]

private theorem countAt3 : Nat.count Nat.Prime 3 = 1 := by
  calc
    _ = Nat.count Nat.Prime 2 + countFrom 2 1 := count_from 2 1
    _ = _ := by rw [countAt2]; decide +kernel

private theorem triAt2 : T 2 := by
  refine ⟨1, ?_⟩
  change 2 * (Nat.nth Nat.Prime 1 % 2) = 1 * (1 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt3.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 3 = true)))
  rw [hi]

private theorem countAt7 : Nat.count Nat.Prime 7 = 3 := by
  calc
    _ = Nat.count Nat.Prime 3 + countFrom 3 4 := count_from 3 4
    _ = _ := by rw [countAt3]; decide +kernel

private theorem triAt4 : T 4 := by
  refine ⟨2, ?_⟩
  change 2 * (Nat.nth Nat.Prime 3 % 4) = 2 * (2 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt7.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 7 = true)))
  rw [hi]

private theorem countAt11 : Nat.count Nat.Prime 11 = 4 := by
  calc
    _ = Nat.count Nat.Prime 7 + countFrom 7 4 := count_from 7 4
    _ = _ := by rw [countAt7]; decide +kernel

private theorem triAt5 : T 5 := by
  refine ⟨1, ?_⟩
  change 2 * (Nat.nth Nat.Prime 4 % 5) = 1 * (1 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt11.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 11 = true)))
  rw [hi]

private theorem countAt13 : Nat.count Nat.Prime 13 = 5 := by
  calc
    _ = Nat.count Nat.Prime 11 + countFrom 11 2 := count_from 11 2
    _ = _ := by rw [countAt11]; decide +kernel

private theorem triAt6 : T 6 := by
  refine ⟨1, ?_⟩
  change 2 * (Nat.nth Nat.Prime 5 % 6) = 1 * (1 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt13.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 13 = true)))
  rw [hi]

private theorem countAt17 : Nat.count Nat.Prime 17 = 6 := by
  calc
    _ = Nat.count Nat.Prime 13 + countFrom 13 4 := count_from 13 4
    _ = _ := by rw [countAt13]; decide +kernel

private theorem triAt7 : T 7 := by
  refine ⟨2, ?_⟩
  change 2 * (Nat.nth Nat.Prime 6 % 7) = 2 * (2 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt17.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 17 = true)))
  rw [hi]

private theorem countAt19 : Nat.count Nat.Prime 19 = 7 := by
  calc
    _ = Nat.count Nat.Prime 17 + countFrom 17 2 := count_from 17 2
    _ = _ := by rw [countAt17]; decide +kernel

private theorem triAt8 : T 8 := by
  refine ⟨2, ?_⟩
  change 2 * (Nat.nth Nat.Prime 7 % 8) = 2 * (2 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt19.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 19 = true)))
  rw [hi]

private theorem countAt37 : Nat.count Nat.Prime 37 = 11 := by
  calc
    _ = Nat.count Nat.Prime 19 + countFrom 19 18 := count_from 19 18
    _ = _ := by rw [countAt19]; decide +kernel

private theorem triAt12 : T 12 := by
  refine ⟨1, ?_⟩
  change 2 * (Nat.nth Nat.Prime 11 % 12) = 1 * (1 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt37.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 37 = true)))
  rw [hi]

private theorem countAt43 : Nat.count Nat.Prime 43 = 13 := by
  calc
    _ = Nat.count Nat.Prime 37 + countFrom 37 6 := count_from 37 6
    _ = _ := by rw [countAt37]; decide +kernel

private theorem triAt14 : T 14 := by
  refine ⟨1, ?_⟩
  change 2 * (Nat.nth Nat.Prime 13 % 14) = 1 * (1 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt43.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 43 = true)))
  rw [hi]

private theorem countAt67 : Nat.count Nat.Prime 67 = 18 := by
  calc
    _ = Nat.count Nat.Prime 43 + countFrom 43 24 := count_from 43 24
    _ = _ := by rw [countAt43]; decide +kernel

private theorem triAt19 : T 19 := by
  refine ⟨4, ?_⟩
  change 2 * (Nat.nth Nat.Prime 18 % 19) = 4 * (4 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt67.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 67 = true)))
  rw [hi]

private theorem countAt73 : Nat.count Nat.Prime 73 = 20 := by
  calc
    _ = Nat.count Nat.Prime 67 + countFrom 67 6 := count_from 67 6
    _ = _ := by rw [countAt67]; decide +kernel

private theorem triAt21 : T 21 := by
  refine ⟨4, ?_⟩
  change 2 * (Nat.nth Nat.Prime 20 % 21) = 4 * (4 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt73.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 73 = true)))
  rw [hi]

private theorem countAt127 : Nat.count Nat.Prime 127 = 30 := by
  calc
    _ = Nat.count Nat.Prime 73 + countFrom 73 54 := count_from 73 54
    _ = _ := by rw [countAt73]; decide +kernel

private theorem triAt31 : T 31 := by
  refine ⟨2, ?_⟩
  change 2 * (Nat.nth Nat.Prime 30 % 31) = 2 * (2 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt127.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 127 = true)))
  rw [hi]

private theorem countAt131 : Nat.count Nat.Prime 131 = 31 := by
  calc
    _ = Nat.count Nat.Prime 127 + countFrom 127 4 := count_from 127 4
    _ = _ := by rw [countAt127]; decide +kernel

private theorem triAt32 : T 32 := by
  refine ⟨2, ?_⟩
  change 2 * (Nat.nth Nat.Prime 31 % 32) = 2 * (2 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt131.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 131 = true)))
  rw [hi]

private theorem countAt139 : Nat.count Nat.Prime 139 = 33 := by
  calc
    _ = Nat.count Nat.Prime 131 + countFrom 131 8 := count_from 131 8
    _ = _ := by rw [countAt131]; decide +kernel

private theorem triAt34 : T 34 := by
  refine ⟨2, ?_⟩
  change 2 * (Nat.nth Nat.Prime 33 % 34) = 2 * (2 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt139.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 139 = true)))
  rw [hi]

private theorem countAt179 : Nat.count Nat.Prime 179 = 40 := by
  calc
    _ = Nat.count Nat.Prime 139 + countFrom 139 40 := count_from 139 40
    _ = _ := by rw [countAt139]; decide +kernel

private theorem triAt41 : T 41 := by
  refine ⟨5, ?_⟩
  change 2 * (Nat.nth Nat.Prime 40 % 41) = 5 * (5 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt179.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 179 = true)))
  rw [hi]

private theorem countAt199 : Nat.count Nat.Prime 199 = 45 := by
  calc
    _ = Nat.count Nat.Prime 179 + countFrom 179 20 := count_from 179 20
    _ = _ := by rw [countAt179]; decide +kernel

private theorem triAt46 : T 46 := by
  refine ⟨5, ?_⟩
  change 2 * (Nat.nth Nat.Prime 45 % 46) = 5 * (5 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt199.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 199 = true)))
  rw [hi]

private theorem countAt293 : Nat.count Nat.Prime 293 = 61 := by
  calc
    _ = Nat.count Nat.Prime 199 + countFrom 199 94 := count_from 199 94
    _ = _ := by rw [countAt199]; decide +kernel

private theorem triAt62 : T 62 := by
  refine ⟨9, ?_⟩
  change 2 * (Nat.nth Nat.Prime 61 % 62) = 9 * (9 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt293.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 293 = true)))
  rw [hi]

private theorem countAt307 : Nat.count Nat.Prime 307 = 62 := by
  calc
    _ = Nat.count Nat.Prime 293 + countFrom 293 14 := count_from 293 14
    _ = _ := by rw [countAt293]; decide +kernel

private theorem triAt63 : T 63 := by
  refine ⟨10, ?_⟩
  change 2 * (Nat.nth Nat.Prime 62 % 63) = 10 * (10 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt307.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 307 = true)))
  rw [hi]

private theorem countAt311 : Nat.count Nat.Prime 311 = 63 := by
  calc
    _ = Nat.count Nat.Prime 307 + countFrom 307 4 := count_from 307 4
    _ = _ := by rw [countAt307]; decide +kernel

private theorem triAt64 : T 64 := by
  refine ⟨10, ?_⟩
  change 2 * (Nat.nth Nat.Prime 63 % 64) = 10 * (10 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt311.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 311 = true)))
  rw [hi]

private theorem countAt373 : Nat.count Nat.Prime 373 = 73 := by
  calc
    _ = Nat.count Nat.Prime 311 + countFrom 311 62 := count_from 311 62
    _ = _ := by rw [countAt311]; decide +kernel

private theorem triAt74 : T 74 := by
  refine ⟨2, ?_⟩
  change 2 * (Nat.nth Nat.Prime 73 % 74) = 2 * (2 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt373.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 373 = true)))
  rw [hi]

private theorem countAt383 : Nat.count Nat.Prime 383 = 75 := by
  calc
    _ = Nat.count Nat.Prime 373 + countFrom 373 10 := count_from 373 10
    _ = _ := by rw [countAt373]; decide +kernel

private theorem triAt76 : T 76 := by
  refine ⟨2, ?_⟩
  change 2 * (Nat.nth Nat.Prime 75 % 76) = 2 * (2 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt383.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 383 = true)))
  rw [hi]

private theorem countAt401 : Nat.count Nat.Prime 401 = 78 := by
  calc
    _ = Nat.count Nat.Prime 383 + countFrom 383 18 := count_from 383 18
    _ = _ := by rw [countAt383]; decide +kernel

private theorem triAt79 : T 79 := by
  refine ⟨3, ?_⟩
  change 2 * (Nat.nth Nat.Prime 78 % 79) = 3 * (3 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt401.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 401 = true)))
  rw [hi]

private theorem countAt491 : Nat.count Nat.Prime 491 = 93 := by
  calc
    _ = Nat.count Nat.Prime 401 + countFrom 401 90 := count_from 401 90
    _ = _ := by rw [countAt401]; decide +kernel

private theorem triAt94 : T 94 := by
  refine ⟨6, ?_⟩
  change 2 * (Nat.nth Nat.Prime 93 % 94) = 6 * (6 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt491.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 491 = true)))
  rw [hi]

private theorem countAt523 : Nat.count Nat.Prime 523 = 98 := by
  calc
    _ = Nat.count Nat.Prime 491 + countFrom 491 32 := count_from 491 32
    _ = _ := by rw [countAt491]; decide +kernel

private theorem triAt99 : T 99 := by
  refine ⟨7, ?_⟩
  change 2 * (Nat.nth Nat.Prime 98 % 99) = 7 * (7 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt523.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 523 = true)))
  rw [hi]

private theorem countAt691 : Nat.count Nat.Prime 691 = 124 := by
  calc
    _ = Nat.count Nat.Prime 523 + countFrom 523 168 := count_from 523 168
    _ = _ := by rw [countAt523]; decide +kernel

private theorem triAt125 : T 125 := by
  refine ⟨11, ?_⟩
  change 2 * (Nat.nth Nat.Prime 124 % 125) = 11 * (11 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt691.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 691 = true)))
  rw [hi]

private theorem countAt983 : Nat.count Nat.Prime 983 = 165 := by
  calc
    _ = Nat.count Nat.Prime 691 + countFrom 691 292 := count_from 691 292
    _ = _ := by rw [countAt691]; decide +kernel

private theorem triAt166 : T 166 := by
  refine ⟨17, ?_⟩
  change 2 * (Nat.nth Nat.Prime 165 % 166) = 17 * (17 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt983.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 983 = true)))
  rw [hi]

private theorem countAt1061 : Nat.count Nat.Prime 1061 = 177 := by
  calc
    _ = Nat.count Nat.Prime 983 + countFrom 983 78 := count_from 983 78
    _ = _ := by rw [countAt983]; decide +kernel

private theorem triAt178 : T 178 := by
  refine ⟨18, ?_⟩
  change 2 * (Nat.nth Nat.Prime 177 % 178) = 18 * (18 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt1061.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 1061 = true)))
  rw [hi]

private theorem countAt1087 : Nat.count Nat.Prime 1087 = 180 := by
  calc
    _ = Nat.count Nat.Prime 1061 + countFrom 1061 26 := count_from 1061 26
    _ = _ := by rw [countAt1061]; decide +kernel

private theorem triAt181 : T 181 := by
  refine ⟨1, ?_⟩
  change 2 * (Nat.nth Nat.Prime 180 % 181) = 1 * (1 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt1087.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 1087 = true)))
  rw [hi]

private theorem countAt1381 : Nat.count Nat.Prime 1381 = 220 := by
  calc
    _ = Nat.count Nat.Prime 1087 + countFrom 1087 294 := count_from 1087 294
    _ = _ := by rw [countAt1087]; decide +kernel

private theorem triAt221 : T 221 := by
  refine ⟨10, ?_⟩
  change 2 * (Nat.nth Nat.Prime 220 % 221) = 10 * (10 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt1381.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 1381 = true)))
  rw [hi]

private theorem countAt1597 : Nat.count Nat.Prime 1597 = 250 := by
  calc
    _ = Nat.count Nat.Prime 1381 + countFrom 1381 216 := count_from 1381 216
    _ = _ := by rw [countAt1381]; decide +kernel

private theorem triAt251 : T 251 := by
  refine ⟨13, ?_⟩
  change 2 * (Nat.nth Nat.Prime 250 % 251) = 13 * (13 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt1597.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 1597 = true)))
  rw [hi]

private theorem countAt1669 : Nat.count Nat.Prime 1669 = 262 := by
  calc
    _ = Nat.count Nat.Prime 1597 + countFrom 1597 72 := count_from 1597 72
    _ = _ := by rw [countAt1597]; decide +kernel

private theorem triAt263 : T 263 := by
  refine ⟨13, ?_⟩
  change 2 * (Nat.nth Nat.Prime 262 % 263) = 13 * (13 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt1669.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 1669 = true)))
  rw [hi]

private theorem countAt2593 : Nat.count Nat.Prime 2593 = 377 := by
  calc
    _ = Nat.count Nat.Prime 1669 + countFrom 1669 924 := count_from 1669 924
    _ = _ := by rw [countAt1669]; decide +kernel

private theorem triAt378 : T 378 := by
  refine ⟨25, ?_⟩
  change 2 * (Nat.nth Nat.Prime 377 % 378) = 25 * (25 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt2593.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 2593 = true)))
  rw [hi]

private theorem countAt3121 : Nat.count Nat.Prime 3121 = 444 := by
  calc
    _ = Nat.count Nat.Prime 2593 + countFrom 2593 528 := count_from 2593 528
    _ = _ := by rw [countAt2593]; decide +kernel

private theorem triAt445 : T 445 := by
  refine ⟨3, ?_⟩
  change 2 * (Nat.nth Nat.Prime 444 % 445) = 3 * (3 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt3121.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 3121 = true)))
  rw [hi]

private theorem countAt3137 : Nat.count Nat.Prime 3137 = 445 := by
  calc
    _ = Nat.count Nat.Prime 3121 + countFrom 3121 16 := count_from 3121 16
    _ = _ := by rw [countAt3121]; decide +kernel

private theorem triAt446 : T 446 := by
  refine ⟨5, ?_⟩
  change 2 * (Nat.nth Nat.Prime 445 % 446) = 5 * (5 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt3137.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 3137 = true)))
  rw [hi]

private theorem countAt3251 : Nat.count Nat.Prime 3251 = 457 := by
  calc
    _ = Nat.count Nat.Prime 3137 + countFrom 3137 114 := count_from 3137 114
    _ = _ := by rw [countAt3137]; decide +kernel

private theorem triAt458 : T 458 := by
  refine ⟨9, ?_⟩
  change 2 * (Nat.nth Nat.Prime 457 % 458) = 9 * (9 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt3251.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 3251 = true)))
  rw [hi]

private theorem countAt3391 : Nat.count Nat.Prime 3391 = 477 := by
  calc
    _ = Nat.count Nat.Prime 3251 + countFrom 3251 140 := count_from 3251 140
    _ = _ := by rw [countAt3251]; decide +kernel

private theorem triAt478 : T 478 := by
  refine ⟨9, ?_⟩
  change 2 * (Nat.nth Nat.Prime 477 % 478) = 9 * (9 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt3391.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 3391 = true)))
  rw [hi]

private theorem countAt3433 : Nat.count Nat.Prime 3433 = 480 := by
  calc
    _ = Nat.count Nat.Prime 3391 + countFrom 3391 42 := count_from 3391 42
    _ = _ := by rw [countAt3391]; decide +kernel

private theorem triAt481 : T 481 := by
  refine ⟨11, ?_⟩
  change 2 * (Nat.nth Nat.Prime 480 % 481) = 11 * (11 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt3433.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 3433 = true)))
  rw [hi]

private theorem countAt3529 : Nat.count Nat.Prime 3529 = 492 := by
  calc
    _ = Nat.count Nat.Prime 3433 + countFrom 3433 96 := count_from 3433 96
    _ = _ := by rw [countAt3433]; decide +kernel

private theorem triAt493 : T 493 := by
  refine ⟨12, ?_⟩
  change 2 * (Nat.nth Nat.Prime 492 % 493) = 12 * (12 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt3529.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 3529 = true)))
  rw [hi]

private theorem countAt3559 : Nat.count Nat.Prime 3559 = 498 := by
  calc
    _ = Nat.count Nat.Prime 3529 + countFrom 3529 30 := count_from 3529 30
    _ = _ := by rw [countAt3529]; decide +kernel

private theorem triAt499 : T 499 := by
  refine ⟨11, ?_⟩
  change 2 * (Nat.nth Nat.Prime 498 % 499) = 11 * (11 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt3559.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 3559 = true)))
  rw [hi]

private theorem countAt3613 : Nat.count Nat.Prime 3613 = 504 := by
  calc
    _ = Nat.count Nat.Prime 3559 + countFrom 3559 54 := count_from 3559 54
    _ = _ := by rw [countAt3559]; decide +kernel

private theorem triAt505 : T 505 := by
  refine ⟨12, ?_⟩
  change 2 * (Nat.nth Nat.Prime 504 % 505) = 12 * (12 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt3613.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 3613 = true)))
  rw [hi]

private theorem countAt4007 : Nat.count Nat.Prime 4007 = 552 := by
  calc
    _ = Nat.count Nat.Prime 3613 + countFrom 3613 394 := count_from 3613 394
    _ = _ := by rw [countAt3613]; decide +kernel

private theorem triAt553 : T 553 := by
  refine ⟨16, ?_⟩
  change 2 * (Nat.nth Nat.Prime 552 % 553) = 16 * (16 + 1)
  have hi := (congrArg (Nat.nth Nat.Prime) countAt4007.symm).trans (Nat.nth_count ((primeFlag_iff _).mp (by decide +kernel : primeFlag 4007 = true)))
  rw [hi]

private theorem valid (r : Row) (hr : r ∈ rows) : 0 < r.i ∧ T r.i := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, triAt1⟩
  · exact ⟨by decide, triAt2⟩
  · exact ⟨by decide, triAt4⟩
  · exact ⟨by decide, triAt5⟩
  · exact ⟨by decide, triAt6⟩
  · exact ⟨by decide, triAt7⟩
  · exact ⟨by decide, triAt8⟩
  · exact ⟨by decide, triAt12⟩
  · exact ⟨by decide, triAt14⟩
  · exact ⟨by decide, triAt19⟩
  · exact ⟨by decide, triAt21⟩
  · exact ⟨by decide, triAt31⟩
  · exact ⟨by decide, triAt32⟩
  · exact ⟨by decide, triAt34⟩
  · exact ⟨by decide, triAt41⟩
  · exact ⟨by decide, triAt46⟩
  · exact ⟨by decide, triAt62⟩
  · exact ⟨by decide, triAt63⟩
  · exact ⟨by decide, triAt64⟩
  · exact ⟨by decide, triAt74⟩
  · exact ⟨by decide, triAt76⟩
  · exact ⟨by decide, triAt79⟩
  · exact ⟨by decide, triAt94⟩
  · exact ⟨by decide, triAt99⟩
  · exact ⟨by decide, triAt125⟩
  · exact ⟨by decide, triAt166⟩
  · exact ⟨by decide, triAt178⟩
  · exact ⟨by decide, triAt181⟩
  · exact ⟨by decide, triAt221⟩
  · exact ⟨by decide, triAt251⟩
  · exact ⟨by decide, triAt263⟩
  · exact ⟨by decide, triAt378⟩
  · exact ⟨by decide, triAt445⟩
  · exact ⟨by decide, triAt446⟩
  · exact ⟨by decide, triAt458⟩
  · exact ⟨by decide, triAt478⟩
  · exact ⟨by decide, triAt481⟩
  · exact ⟨by decide, triAt493⟩
  · exact ⟨by decide, triAt499⟩
  · exact ⟨by decide, triAt505⟩
  · exact ⟨by decide, triAt553⟩

private def addIndices (xs : List Row) (mask : ℕ) : ℕ :=
  xs.foldr (fun r acc => (mask <<< r.i) ||| acc) 0

private theorem extractIndex {xs : List Row} {mask n : ℕ}
    (h : (addIndices xs mask).testBit n = true) :
    ∃ r ∈ xs, ∃ k, n = r.i + k ∧ mask.testBit k = true := by
  induction xs with
  | nil => simp [addIndices] at h
  | cons x xs ih =>
    change ((mask <<< x.i) ||| addIndices xs mask).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft] at h
      by_cases hx : x.i ≤ n
      · exact ⟨x, by simp, n-x.i, by omega, by simpa [hx] using h⟩
      · simp [hx] at h
    · obtain ⟨r, hr, k, hk⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem x hr, k, hk⟩

private def oneSum : ℕ := 29484081443918398225162289847753000899152559340215005079797679914349285889299845950426282615359875900659445398710273002097550164582209772445853236416825042810111021558

private def twoSums : ℕ := 869311058591610080961465790493959645816527649191259279446341894270743416261584771024357257685650235895024725443543207318366898736926417354198684572647819242409961405777007232601422585648161487182498114317233801484184830026767356431246257070203281549654895102971661513464130865464794755879875206867287153892167071211018147892052361212

private theorem mask_one : addIndices rows 1 = oneSum := by decide +kernel
private theorem mask_two : addIndices rows oneSum = twoSums := by decide +kernel

private def mask := addIndices rows (addIndices rows (addIndices rows 1))

private theorem covered : (mask >>> 3) &&& (2^998 - 1) = 2^998 - 1 := by
  rw [mask, mask_one, mask_two]
  decide +kernel

private theorem order_triple {a b c n : ℕ} (ha : 0 < a ∧ T a) (hb : 0 < b ∧ T b)
    (hc : 0 < c ∧ T c) (hs : a + b + c = n) :
    ∃ x : ℕ × ℕ × ℕ, 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧
      x.1 + x.2.1 + x.2.2 = n ∧ T x.1 ∧ T x.2.1 ∧ T x.2.2 := by

  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨(a,b,c), ha.1, hab, hbc, hs, ha.2, hb.2, hc.2⟩
    · rcases le_total a c with hac | hca
      · exact ⟨(a,c,b), ha.1, hac, hcb, by dsimp; omega, ha.2, hc.2, hb.2⟩
      · exact ⟨(c,a,b), hc.1, hca, hab, by dsimp; omega, hc.2, ha.2, hb.2⟩
  · rcases le_total a c with hac | hca
    · exact ⟨(b,a,c), hb.1, hba, hac, by dsimp; omega, hb.2, ha.2, hc.2⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨(b,c,a), hb.1, hbc, hca, by dsimp; omega, hb.2, hc.2, ha.2⟩
      · exact ⟨(c,b,a), hc.1, hcb, hba, by dsimp; omega, hc.2, hb.2, ha.2⟩

theorem OMA.solution : OMA.R_oeis_a242976_R1.H1 := by
  intro n hn hmax
  have hfin : Set.Finite {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧
      x.1 + x.2.1 + x.2.2 = n ∧ T x.1 ∧ T x.2.1 ∧ T x.2.2} := by
    apply (Set.finite_Iic (n, n, n)).subset
    rintro ⟨a,b,c⟩ ⟨_, _, _, h, _⟩
    change a + b + c = n at h
    exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  apply (Set.ncard_pos hfin).mpr
  have hk : n-3 < 998 := by omega
  have h := congrArg (fun v : ℕ => v.testBit (n-3)) covered
  have hbit : mask.testBit n = true := by
    simpa [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hk, show 3 + (n-3) = n by omega] using h
  obtain ⟨r, hr, k, h₁, hb₁⟩ := extractIndex (xs := rows)
    (mask := addIndices rows (addIndices rows 1)) hbit
  obtain ⟨s, hs, m, h₂, hb₂⟩ := extractIndex (xs := rows) (mask := addIndices rows 1) hb₁
  obtain ⟨u, hu, z, h₃, hb₃⟩ := extractIndex (xs := rows) (mask := 1) hb₂
  have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb₃
  exact order_triple (valid r hr) (valid s hs) (valid u hu) (by omega)
