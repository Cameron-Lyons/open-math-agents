import OMAReductions.R_oeis_a237839_R1

/-
For each sampling step n, the table supplies one good multiplier, and
two distinct good multipliers whenever n is outside the exceptional set.
-/
-- Credit: @Cameron-Lyons

open OMA.S_oeis_a237839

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

private def witnesses : Array (ℕ × ℕ) := #[
  (3, 4), (3, 3), (2, 5), (2, 5), (2, 4), (4, 4), (3, 4), (1, 3), (1, 3),
  (1, 3), (1, 10), (1, 2), (1, 2), (2, 15), (2, 8), (2, 13), (2, 7), (7, 12),
  (11, 12), (6, 11), (6, 10), (10, 10), (10, 25), (9, 24), (5, 9), (1, 5), (1, 8),
  (1, 8), (1, 8), (1, 8), (1, 19), (1, 4), (1, 4), (1, 4), (1, 7), (1, 30),
  (1, 6), (6, 16), (6, 28), (6, 15), (6, 27), (26, 27), (3, 14), (3, 14), (3, 5),
  (3, 5), (5, 13), (5, 23), (5, 23), (5, 22), (12, 22), (21, 22), (21, 42), (21, 34),
  (20, 21), (11, 20), (4, 20), (4, 19), (4, 19), (4, 19), (4, 18), (4, 10), (4, 18),
  (4, 18), (17, 18), (2, 17), (2, 17), (2, 17), (2, 9), (2, 9), (2, 16), (16, 52),
  (16, 31), (15, 15), (15, 30), (15, 30), (3, 15), (3, 8), (3, 8), (3, 14), (3, 14),
  (3, 14), (3, 14), (3, 14), (3, 22), (3, 13), (13, 26), (13, 26), (7, 13), (7, 13),
  (7, 13), (25, 41), (12, 67), (12, 20), (12, 24), (12, 24), (12, 39), (12, 63), (12, 19),
  (23, 38), (62, 62)]

private def good (n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ (T (k*n)).Prime ∧ (T (k*n)+2).Prime

private instance (n k : ℕ) : Decidable (good n k) := by unfold good; infer_instance

private abbrev exceptions : Finset ℕ := {5, 9, 25, 77, 104}


private def sampled : ℕ := 0x100010000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040010800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018640110010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014596d13053952455b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f35b7fd00000000000000000000001f74000000000000000000000001ffe001f800

private def twin (m : ℕ) : Prop := m.Prime ∧ (m+2).Prime
private instance (m : ℕ) : Decidable (twin m) := decidable_of_iff (isPrimeFast m = true ∧ isPrimeFast (m+2) = true) (by simp [isPrimeFast_sound, twin])

/-- The third argument is the number of twin-prime starts at most x. -/
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | r+1, x, c => (!sampled.testBit x || decide (twin c)) &&
      scan r (x+1) (if twin (x+1) then c+1 else c)

private theorem T_succ (x : ℕ) :
    T (x+1) = if twin (x+1) then T x + 1 else T x := by
  unfold T
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : twin (x+1)
  · have hh : (x+1).Prime ∧ (x+1+2).Prime := h
    simp [h, hh]
  · have hh : ¬ ((x+1).Prime ∧ (x+1+2).Prime) := h
    simp [h, hh]

private theorem scan_sound (r x : ℕ) (ok : scan r x (T x) = true) :
    ∀ j, x ≤ j → j < x+r → sampled.testBit j = true → twin (T j) := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    rw [scan, Bool.and_eq_true] at ok
    intro j hj hupper hbit
    rcases eq_or_lt_of_le hj with rfl | h
    · simpa [hbit] using ok.1
    · apply ih (x+1) _ j (by omega) (by omega) hbit
      simpa [T_succ] using ok.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem sampled_good : ∀ k, k < 6449 → sampled.testBit k = true → twin (T k) := by
  have h : scan 6449 0 0 = true := by decide +kernel
  exact fun k hk hb => scan_sound 6449 0 (by simpa [show T 0 = 0 by decide] using h) k (by omega) hk hb

private def mark (n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ k*n < 6449 ∧ sampled.testBit (k*n) = true
private instance (n k : ℕ) : Decidable (mark n k) := by unfold mark; infer_instance

private theorem checked_marks : ∀ t : Fin 101,
    let n := t.val + 4
    let w := witnesses[t.val]!
    mark n w.1 ∧ mark n w.2 ∧ (w.1 ≠ w.2 ∨ n ∈ exceptions) := by
  decide +kernel

private theorem checked (t : Fin 101) :
    let n := t.val + 4
    let w := witnesses[t.val]!
    good n w.1 ∧ good n w.2 ∧ (w.1 ≠ w.2 ∨ n ∈ exceptions) := by
  have sound (n k : ℕ) (h : mark n k) : good n k :=
    ⟨h.1, h.2.1, sampled_good _ h.2.2.1 h.2.2.2⟩
  exact ⟨sound _ _ (checked_marks t).1, sound _ _ (checked_marks t).2.1, (checked_marks t).2.2⟩

theorem OMA.solution : OMA.R_oeis_a237839_R1.H1 := by
  intro n hn hle
  have hc := checked ⟨n-4, by omega⟩
  dsimp only at hc
  rw [show n-4+4 = n by omega] at hc
  obtain ⟨hi, hj, h⟩ := hc
  let S := (Finset.Icc 1 n).filter (fun k => (T (k*n)).Prime ∧ (T (k*n)+2).Prime)
  have memS (k : ℕ) (hk : good n k) : k ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1,hk.2.1⟩, hk.2.2⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, memS _ hi⟩
  refine ⟨hpos, fun hone => ?_⟩
  rcases h with hne | hexc
  · change S.card = 1 at hone
    exact False.elim (hne (Finset.card_le_one.mp hone.le _ (memS _ hi) _ (memS _ hj)))
  · exact hexc
