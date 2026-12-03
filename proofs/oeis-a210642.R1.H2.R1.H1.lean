import OMAReductions.R_oeis_a210642_R1_H2_R1

/-! For each odd n from 7 to 301, record a modulus and the residue of n!.
Check the residues of 1!, ..., n! by successive modular multiplications. -/

private def checkRun (m target : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, value => value == target
  | left + 1, j, value =>
    decide (value ≠ target) && checkRun m target left (j + 1) (value * (j + 1) % m)

private theorem checkRun_sound {m target : ℕ} (len j : ℕ)
    (h : checkRun m target len j (j.factorial % m) = true) :
    (j + len).factorial % m = target ∧
    ∀ k, j ≤ k → k < j + len → k.factorial % m ≠ target := by
  induction len generalizing j with
  | zero => exact ⟨by simpa [checkRun] using h, by intro k h₁ h₂; omega⟩
  | succ len ih =>
    obtain ⟨hfirst, hrest⟩ := Bool.and_eq_true_iff.mp h
    have nextStep := ih (j + 1) (by
      simpa [Nat.factorial_succ, Nat.mul_comm, Nat.mod_mul_mod] using hrest)
    constructor
    · simpa only [Nat.add_right_comm j 1, Nat.add_assoc, Nat.add_comm 1] using nextStep.1
    · intro k hj hend
      rcases hj.eq_or_lt with rfl | hj
      · exact of_decide_eq_true hfirst
      · exact nextStep.2 k (by omega) (by omega)

private def table : Array (ℕ × ℕ) := #[
  (7, 0), (17, 15), (11, 0), (13, 0), (23, 8), (17, 0), (19, 0),
  (31, 5), (23, 0), (31, 23), (31, 26), (29, 0), (31, 0), (41, 27),
  (59, 14), (37, 0), (43, 36), (41, 0), (43, 0), (53, 32), (47, 0),
  (67, 49), (61, 27), (53, 0), (59, 10), (67, 42), (59, 0), (61, 0),
  (79, 64), (79, 10), (67, 0), (79, 12), (71, 0), (73, 0), (83, 18),
  (83, 9), (79, 0), (89, 62), (83, 0), (97, 5), (101, 7), (89, 0),
  (97, 38), (97, 81), (139, 83), (97, 0), (113, 46), (101, 0), (103, 0),
  (109, 91), (107, 0), (109, 0), (131, 7), (113, 0), (127, 43), (137, 121),
  (131, 63), (157, 34), (157, 111), (131, 119), (127, 0), (137, 85), (131, 0),
  (137, 23), (139, 116), (137, 0), (139, 0), (167, 109), (149, 113), (167, 14),
  (157, 80), (149, 0), (151, 0), (157, 131), (179, 26), (157, 0), (163, 136),
  (173, 96), (163, 0), (181, 150), (167, 0), (193, 146), (181, 152), (173, 0),
  (179, 30), (199, 165), (179, 0), (181, 0), (197, 86), (191, 78), (199, 153),
  (193, 161), (191, 0), (193, 0), (211, 149), (197, 0), (199, 0), (229, 164),
  (211, 167), (211, 51), (211, 176), (229, 73), (211, 0), (227, 107), (229, 37),
  (223, 210), (227, 153), (227, 70), (223, 0), (233, 149), (227, 0), (229, 0),
  (239, 148), (233, 0), (257, 180), (241, 201), (239, 0), (241, 0), (257, 208),
  (269, 72), (251, 42), (271, 143), (251, 0), (257, 43), (281, 67), (257, 0),
  (271, 114), (271, 74), (263, 0), (269, 45), (271, 226), (269, 0), (271, 0),
  (277, 231), (307, 168), (277, 0), (293, 60), (281, 0), (283, 0), (313, 5),
  (311, 236), (293, 49), (313, 269), (293, 0), (307, 287), (353, 283), (311, 255),
  (307, 197)]

private def valid (i : ℕ) : Bool :=
  let n := 7 + 2*i
  let (m,r) := table[i]!
  decide (1 < m ∧ m < 2*n) && checkRun m r (n - 1) 1 (1 % m)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block0 : ∀ i : Fin 32, valid (0 + i.val) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block1 : ∀ i : Fin 32, valid (32 + i.val) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block2 : ∀ i : Fin 32, valid (64 + i.val) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block3 : ∀ i : Fin 32, valid (96 + i.val) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
private theorem block4 : ∀ i : Fin 20, valid (128 + i.val) = true := by decide +kernel

private theorem checked (i : ℕ) (hi : i < 148) : valid i = true := by
  by_cases h : i < 32
  · have := block0 ⟨i - 0, by omega⟩
    simpa only [show 0 + (i - 0) = i by omega] using this
  by_cases h : i < 64
  · have := block1 ⟨i - 32, by omega⟩
    simpa only [show 32 + (i - 32) = i by omega] using this
  by_cases h : i < 96
  · have := block2 ⟨i - 64, by omega⟩
    simpa only [show 64 + (i - 64) = i by omega] using this
  by_cases h : i < 128
  · have := block3 ⟨i - 96, by omega⟩
    simpa only [show 96 + (i - 96) = i by omega] using this
  have := block4 ⟨i - 128, by omega⟩
  simpa only [show 128 + (i - 128) = i by omega] using this

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a210642_R1_H2_R1.H1 := by
  intro n hlo hhi hodd _
  let i := (n-7) / 2
  obtain ⟨k, hk⟩ := hodd
  have hn : 7 + 2 * i = n := by dsimp [i]; omega
  let w := table[i]!
  have cert : decide (1 < w.1 ∧ w.1 < 2 * n) &&
      checkRun w.1 w.2 (n-1) 1 (1 % w.1) = true := by
    simpa [valid, w, hn] using checked i (by dsimp [i]; omega)
  obtain ⟨bounds, test⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨hm, hlt⟩ := of_decide_eq_true bounds
  have result := checkRun_sound (m := w.1) (target := w.2) (n-1) 1 (by simpa using test)
  rw [show 1 + (n - 1) = n by omega] at result
  refine ⟨w.1, hm, hlt, ?_⟩
  intro k hk hk' heq
  change k.factorial % w.1 = n.factorial % w.1 at heq
  exact result.2 k hk hk' (heq.trans result.1)
