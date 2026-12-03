import OMAReductions.R_mo_194216_R1_H2_R1

/-!
The two divisor hypotheses and primality force the residue 25 modulo 48.
On this progression each candidate below 200000 either violates a hypothesis
or belongs to one of the explicit factorization families in the certificate.
-/
-- Credit: @Cameron-Lyons

private inductive Certificate where
  | composite (r : ℕ)
  | divQ (q : ℕ)
  | divD (d : ℕ)
  | factor (b u e : ℕ)

private def Certificate.check (p : ℕ) : Certificate → Bool
  | .composite r => decide (1 < r ∧ r < p ∧ r ∣ p)
  | .divQ q => decide (q % 3 = 2 ∧ q ∣ (p + 3) / 4)
  | .divD d => decide (d % 4 = 3 ∧ d ∣ p + 1)
  | .factor b u e => decide (b % 4 = 3 ∧ 0 < u ∧ 0 < e ∧ e < 2 * b * u ∧
      e * (2 * b * u - e) ∣ p + b)

private def certificates : List Certificate := [
  .composite 5, .factor 7 1 4, .divQ 5, .composite 7, .divD 7, .factor 11 1 1, .factor 23 1 4,
  .composite 11, .divQ 11, .divD 11, .composite 13, .factor 15 1 4, .factor 7 1 1,
  .composite 17, .divQ 17, .factor 7 3 8, .factor 23 1 12, .factor 11 1 3, .composite 19,
  .divD 19, .factor 23 1 8, .factor 7 3 4, .factor 71 1 12, .factor 31 5 2, .composite 29,
  .divQ 29, .factor 35 1 1, .factor 11 3 1, .composite 23, .divD 23, .factor 71 1 4, .divQ 23,
  .factor 11 4 1, .factor 15 1 1, .factor 31 3 4, .factor 39 2 1, .factor 47 17 2,
  .composite 37, .composite 61, .factor 103 3 2, .composite 43, .composite 53, .composite 59,
  .divQ 47, .divD 31, .factor 15 2 1, .factor 19 3 1, .factor 31 1 4, .factor 39 1 4,
  .factor 39 3 2, .factor 215 3 2, .composite 71, .composite 107, .composite 163,
  .composite 181, .composite 269, .composite 331, .factor 7 3 1, .factor 27 1 1,
  .factor 31 3 1, .factor 51 1 1, .factor 63 3 4, .factor 95 1 3, .composite 41, .composite 67,
  .composite 79, .composite 83, .composite 101, .composite 109, .composite 131, .composite 139,
  .composite 149, .composite 157, .composite 173, .composite 179, .composite 191,
  .composite 197, .composite 211, .composite 227, .composite 229, .composite 251,
  .composite 277, .composite 283, .composite 293, .composite 307, .composite 317,
  .composite 347, .composite 349, .composite 373, .composite 379, .composite 389,
  .composite 397, .composite 419, .composite 421, .composite 443, .divQ 59, .divQ 71, .divQ 89,
  .divD 59, .divD 131, .factor 7 9 8, .factor 11 8 3, .factor 11 14 3, .factor 11 25 3,
  .factor 11 66 1, .factor 15 11 4, .factor 19 7 1, .factor 31 21 2, .factor 35 2 3,
  .factor 39 19 8, .factor 47 1 1
]

private def coveredIndex (k : ℕ) : Bool :=
  let p := 48 * k + 25
  decide (200000 ≤ p) || certificates.any (Certificate.check p)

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

private theorem all_blocks : checkBlock coveredIndex 13 0 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_194216_R1_H2_R1.H1 := by
  intro p hp hp4 hp48 hbound hq hd _
  have h3 : ¬ 3 ∣ p := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 h
    omega
  have hodd : ¬ 2 ∣ (p + 3) / 4 := fun h => hq 2 h (by decide)
  have hnot := hq ((p + 3) / 4) (dvd_refl _)
  have hquot : (p + 3) / 4 = 12 * (p / 48) + (p % 48 + 3) / 4 := by omega
  have q2 : (p % 48 + 3) / 4 % 2 ≠ 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, hquot, Nat.add_mod, Nat.mul_mod] at hodd
    simpa using hodd
  have q3 : (p % 48 + 3) / 4 % 3 ≠ 2 := by
    rw [hquot, Nat.add_mod, Nat.mul_mod] at hnot
    simpa using hnot
  have hr3 : p % 48 % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 48)]
    simpa [Nat.dvd_iff_mod_eq_zero] using h3
  have hr4 : p % 48 % 4 = 1 := by
    rwa [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 48)]
  have residues : ∀ r : Fin 48, r.val % 4 = 1 → r.val ≠ 1 → r.val % 3 ≠ 0 →
      (r.val + 3) / 4 % 2 ≠ 0 → (r.val + 3) / 4 % 3 ≠ 2 → r.val = 25 := by decide
  have hpmod : p % 48 = 25 := residues ⟨p % 48, Nat.mod_lt _ (by decide)⟩ hr4 hp48 hr3 q2 q3
  have hpform := Nat.div_add_mod p 48
  rw [hpmod] at hpform
  have hk := checkBlock_sound (k := p / 48) all_blocks (Nat.zero_le _) (by norm_num; omega)
  have hc : certificates.any (Certificate.check p) = true := by
    simpa [coveredIndex, hpform, Nat.not_le.mpr hbound] using hk
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hc
  cases c with
  | composite r =>
    obtain ⟨hlo, hhi, hdiv⟩ := of_decide_eq_true hc
    have := hp.eq_one_or_self_of_dvd r hdiv
    omega
  | divQ q =>
    obtain ⟨hmod, hdiv⟩ := of_decide_eq_true hc
    exact False.elim (hq q hdiv hmod)
  | divD d =>
    obtain ⟨hmod, hdiv⟩ := of_decide_eq_true hc
    exact False.elim (hd d hdiv hmod)
  | factor b u e =>
    exact ⟨b, u, e, of_decide_eq_true hc⟩
