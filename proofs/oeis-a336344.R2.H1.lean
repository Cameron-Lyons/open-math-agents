import OMAReductions.R_oeis_a336344_R2
import Mathlib

/-!
# Seven affine continued-fraction witnesses for OEIS A336344 (`R2.H1`)

We prove `OMA.R_oeis_a336344_R2.H1`: every integer `n >= 71` satisfying one of the
seven congruences `n % 108 = 18`, `n % 54 = 26`, `n % 54 = 12`, `n % 54 = 36`,
`n % 54 = 6`, `n % 108 = 30`, or `n % 108 = 102` admits a coprime witness `1 <= k <= n`
with `cfLen (n^2) (k^2) = 2 * cfLen n k`.

Each congruence class is handled by an explicit affine family `k = a * u + k0` for
`n = M * u + n0` whose continued fractions for `n / k` and `n^2 / k^2` have constant
lengths `L` and `2 * L` with linear partial quotients in `u`, built step-by-step from
the parent reduction's `terminal` and `prepend` lemmas, together with direct witnesses
for the few smaller concrete values `n >= 71`.
-/

namespace OMA.P_oeis_a336344_R2_H1

open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R2 (terminal prepend)

private lemma prepend_eq (q : ℕ) (hq : 0 < q) {a b l a' : ℕ} (ha' : a' = q * a + b)
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < a' ∧ Nat.gcd a' a = 1 ∧ cfLen a' a = l + 1 :=
  ha' ▸ prepend q hq h

private lemma witness_126 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 126 ∧ Nat.gcd 126 k = 1 ∧ cfLen (126 ^ 2) (k ^ 2) = 2 * cfLen 126 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 7 (by omega) (a' := 15) rfl s0
  have s2 := prepend_eq 2 (by omega) (a' := 32) rfl s1
  have s3 := prepend_eq 1 (by omega) (a' := 47) rfl s2
  have s4 := prepend_eq 2 (by omega) (a' := 126) rfl s3
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 3) rfl q0
  have q2 := prepend_eq 2 (by omega) (a' := 8) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 11) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 19) rfl q3
  have q5 := prepend_eq 6 (by omega) (a' := 125) rfl q4
  have q6 := prepend_eq 1 (by omega) (a' := 144) rfl q5
  have q7 := prepend_eq 2 (by omega) (a' := 413) rfl q6
  have q8 := prepend_eq 5 (by omega) (a' := 47 ^ 2) rfl q7
  have q9 := prepend_eq 7 (by omega) (a' := 126 ^ 2) rfl q8
  exact ⟨47, by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma witness_80 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 80 ∧ Nat.gcd 80 k = 1 ∧ cfLen (80 ^ 2) (k ^ 2) = 2 * cfLen 80 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 6 (by omega) (a' := 13) rfl s0
  have s2 := prepend_eq 6 (by omega) (a' := 80) rfl s1
  have q0 := terminal 7 (by omega)
  have q1 := prepend_eq 2 (by omega) (a' := 15) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 22) rfl q1
  have q3 := prepend_eq 6 (by omega) (a' := 147) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 13 ^ 2) rfl q3
  have q5 := prepend_eq 37 (by omega) (a' := 80 ^ 2) rfl q4
  exact ⟨13, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_138 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 138 ∧ Nat.gcd 138 k = 1 ∧ cfLen (138 ^ 2) (k ^ 2) = 2 * cfLen 138 k := by
  have s0 := terminal 8 (by omega)
  have s1 := prepend_eq 8 (by omega) (a' := 65) rfl s0
  have s2 := prepend_eq 2 (by omega) (a' := 138) rfl s1
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 31 (by omega) (a' := 63) rfl q0
  have q2 := prepend_eq 33 (by omega) (a' := 2081) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 2144) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 65 ^ 2) rfl q3
  have q5 := prepend_eq 4 (by omega) (a' := 138 ^ 2) rfl q4
  exact ⟨65, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_102 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 102 ∧ Nat.gcd 102 k = 1 ∧ cfLen (102 ^ 2) (k ^ 2) = 2 * cfLen 102 k := by
  have s0 := terminal 14 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 15) rfl s0
  have s2 := prepend_eq 1 (by omega) (a' := 29) rfl s1
  have s3 := prepend_eq 3 (by omega) (a' := 102) rfl s2
  have q0 := terminal 13 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 14) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 27) rfl q1
  have q3 := prepend_eq 3 (by omega) (a' := 95) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 217) rfl q3
  have q5 := prepend_eq 1 (by omega) (a' := 312) rfl q4
  have q6 := prepend_eq 2 (by omega) (a' := 29 ^ 2) rfl q5
  have q7 := prepend_eq 12 (by omega) (a' := 102 ^ 2) rfl q6
  exact ⟨29, by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma family_108_18 (u : ℕ) :
    1 ≤ (72 * u + 155) ∧ (72 * u + 155) ≤ (108 * u + 234) ∧
    Nat.gcd (108 * u + 234) (72 * u + 155) = 1 ∧
    cfLen ((108 * u + 234) ^ 2) ((72 * u + 155) ^ 2) = 2 * cfLen (108 * u + 234) (72 * u + 155) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend_eq (12 * u + 25) (by omega) (a' := 36 * u + 76) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 36 * u + 79) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 72 * u + 155) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 108 * u + 234) (by ring) s3
  have q0 := terminal (3) (by omega)
  have q1 := prepend_eq (9 * u + 19) (by omega) (a' := 27 * u + 58) (by ring) q0
  have q2 := prepend_eq (9) (by omega) (a' := 243 * u + 525) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 270 * u + 583) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 513 * u + 1108) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 1296 * u + 2799) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := 1296 * u ^ 2 + 4608 * u + 3907) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 1296 * u ^ 2 + 5904 * u + 6706) (by ring) q6
  have q8 := prepend_eq (3) (by omega) (a' := (72 * u + 155) ^ 2) (by ring) q7
  have q9 := prepend_eq (2) (by omega) (a' := (108 * u + 234) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_54_26 (u : ℕ) :
    1 ≤ (54 * u + 131) ∧ (54 * u + 131) ≤ (54 * u + 134) ∧
    Nat.gcd (54 * u + 134) (54 * u + 131) = 1 ∧
    cfLen ((54 * u + 134) ^ 2) ((54 * u + 131) ^ 2) = 2 * cfLen (54 * u + 134) (54 * u + 131) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (18 * u + 43) (by omega) (a' := 54 * u + 131) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 54 * u + 134) (by ring) s2
  have q0 := terminal (27) (by omega)
  have q1 := prepend_eq (u + 2) (by omega) (a' := 27 * u + 55) (by ring) q0
  have q2 := prepend_eq (2) (by omega) (a' := 54 * u + 137) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 135 * u + 329) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 189 * u + 466) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 324 * u + 795) (by ring) q4
  have q6 := prepend_eq (9 * u + 21) (by omega) (a' := (54 * u + 131) ^ 2) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := (54 * u + 134) ^ 2) (by ring) q6
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma family_54_12 (u : ℕ) :
    1 ≤ (18 * u + 41) ∧ (18 * u + 41) ≤ (54 * u + 120) ∧
    Nat.gcd (54 * u + 120) (18 * u + 41) = 1 ∧
    cfLen ((54 * u + 120) ^ 2) ((18 * u + 41) ^ 2) = 2 * cfLen (54 * u + 120) (18 * u + 41) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (6 * u + 12) (by omega) (a' := 18 * u + 38) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 18 * u + 41) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 54 * u + 120) (by ring) s3
  have q0 := terminal (8) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 9) (by ring) q0
  have q2 := prepend_eq (u + 1) (by omega) (a' := 9 * u + 17) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 18 * u + 43) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 27 * u + 60) (by ring) q3
  have q5 := prepend_eq (3) (by omega) (a' := 99 * u + 223) (by ring) q4
  have q6 := prepend_eq (3) (by omega) (a' := 324 * u + 729) (by ring) q5
  have q7 := prepend_eq (u + 1) (by omega) (a' := 324 * u ^ 2 + 1152 * u + 952) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := (18 * u + 41) ^ 2) (by ring) q7
  have q9 := prepend_eq (8) (by omega) (a' := (54 * u + 120) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_54_36 (u : ℕ) :
    1 ≤ (18 * u + 29) ∧ (18 * u + 29) ≤ (54 * u + 90) ∧
    Nat.gcd (54 * u + 90) (18 * u + 29) = 1 ∧
    cfLen ((54 * u + 90) ^ 2) ((18 * u + 29) ^ 2) = 2 * cfLen (54 * u + 90) (18 * u + 29) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (6 * u + 9) (by omega) (a' := 18 * u + 29) (by ring) s1
  have s3 := prepend_eq (3) (by omega) (a' := 54 * u + 90) (by ring) s2
  have q0 := terminal (3) (by omega)
  have q1 := prepend_eq (9 * u + 14) (by omega) (a' := 27 * u + 43) (by ring) q0
  have q2 := prepend_eq (2) (by omega) (a' := 54 * u + 89) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 135 * u + 221) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 189 * u + 310) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 324 * u + 531) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := (18 * u + 29) ^ 2) (by ring) q5
  have q7 := prepend_eq (9) (by omega) (a' := (54 * u + 90) ^ 2) (by ring) q6
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma family_54_6 (u : ℕ) :
    1 ≤ (18 * u + 37) ∧ (18 * u + 37) ≤ (54 * u + 114) ∧
    Nat.gcd (54 * u + 114) (18 * u + 37) = 1 ∧
    cfLen ((54 * u + 114) ^ 2) ((18 * u + 37) ^ 2) = 2 * cfLen (54 * u + 114) (18 * u + 37) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend_eq (6 * u + 12) (by omega) (a' := 18 * u + 37) (by ring) s0
  have s2 := prepend_eq (3) (by omega) (a' := 54 * u + 114) (by ring) s1
  have q0 := terminal (9) (by omega)
  have q1 := prepend_eq (u + 1) (by omega) (a' := 9 * u + 10) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 9 * u + 19) (by ring) q1
  have q3 := prepend_eq (35) (by omega) (a' := 324 * u + 675) (by ring) q2
  have q4 := prepend_eq (u + 2) (by omega) (a' := (18 * u + 37) ^ 2) (by ring) q3
  have q5 := prepend_eq (9) (by omega) (a' := (54 * u + 114) ^ 2) (by ring) q4
  exact ⟨by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma family_108_30 (u : ℕ) :
    1 ≤ (72 * u + 163) ∧ (72 * u + 163) ≤ (108 * u + 246) ∧
    Nat.gcd (108 * u + 246) (72 * u + 163) = 1 ∧
    cfLen ((108 * u + 246) ^ 2) ((72 * u + 163) ^ 2) = 2 * cfLen (108 * u + 246) (72 * u + 163) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (12 * u + 26) (by omega) (a' := 36 * u + 80) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 36 * u + 83) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 72 * u + 163) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 108 * u + 246) (by ring) s4
  have q0 := terminal (2) (by omega)
  have q1 := prepend_eq (3) (by omega) (a' := 7) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 9) (by ring) q1
  have q3 := prepend_eq (u + 1) (by omega) (a' := 9 * u + 16) (by ring) q2
  have q4 := prepend_eq (2) (by omega) (a' := 18 * u + 41) (by ring) q3
  have q5 := prepend_eq (35) (by omega) (a' := 639 * u + 1451) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 657 * u + 1492) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 1296 * u + 2943) (by ring) q6
  have q8 := prepend_eq (u + 1) (by omega) (a' := 1296 * u ^ 2 + 4896 * u + 4435) (by ring) q7
  have q9 := prepend_eq (1) (by omega) (a' := 1296 * u ^ 2 + 6192 * u + 7378) (by ring) q8
  have q10 := prepend_eq (3) (by omega) (a' := (72 * u + 163) ^ 2) (by ring) q9
  have q11 := prepend_eq (2) (by omega) (a' := (108 * u + 246) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_108_102 (u : ℕ) :
    1 ≤ (72 * u + 139) ∧ (72 * u + 139) ≤ (108 * u + 210) ∧
    Nat.gcd (108 * u + 210) (72 * u + 139) = 1 ∧
    cfLen ((108 * u + 210) ^ 2) ((72 * u + 139) ^ 2) = 2 * cfLen (108 * u + 210) (72 * u + 139) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (1) (by omega) (a' := 3) (by ring) s0
  have s2 := prepend_eq (12 * u + 22) (by omega) (a' := 36 * u + 68) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 36 * u + 71) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 72 * u + 139) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 108 * u + 210) (by ring) s4
  have q0 := terminal (2) (by omega)
  have q1 := prepend_eq (3) (by omega) (a' := 7) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 9) (by ring) q1
  have q3 := prepend_eq (u + 1) (by omega) (a' := 9 * u + 16) (by ring) q2
  have q4 := prepend_eq (6) (by omega) (a' := 54 * u + 105) (by ring) q3
  have q5 := prepend_eq (3) (by omega) (a' := 171 * u + 331) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 225 * u + 436) (by ring) q5
  have q7 := prepend_eq (5) (by omega) (a' := 1296 * u + 2511) (by ring) q6
  have q8 := prepend_eq (u + 1) (by omega) (a' := 1296 * u ^ 2 + 4032 * u + 2947) (by ring) q7
  have q9 := prepend_eq (1) (by omega) (a' := 1296 * u ^ 2 + 5328 * u + 5458) (by ring) q8
  have q10 := prepend_eq (3) (by omega) (a' := (72 * u + 139) ^ 2) (by ring) q9
  have q11 := prepend_eq (2) (by omega) (a' := (108 * u + 210) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma solve_108_18 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 108 = 18) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h126 : n = 126
  · subst h126; exact witness_126
  have heq : n = 108 * ((n - 234) / 108) + 234 := by omega
  rw [heq]
  exact ⟨72 * ((n - 234) / 108) + 155, family_108_18 ((n - 234) / 108)⟩

private lemma solve_54_26 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 54 = 26) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h80 : n = 80
  · subst h80; exact witness_80
  have heq : n = 54 * ((n - 134) / 54) + 134 := by omega
  rw [heq]
  exact ⟨54 * ((n - 134) / 54) + 131, family_54_26 ((n - 134) / 54)⟩

private lemma solve_54_12 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 54 = 12) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have heq : n = 54 * ((n - 120) / 54) + 120 := by omega
  rw [heq]
  exact ⟨18 * ((n - 120) / 54) + 41, family_54_12 ((n - 120) / 54)⟩

private lemma solve_54_36 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 54 = 36) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have heq : n = 54 * ((n - 90) / 54) + 90 := by omega
  rw [heq]
  exact ⟨18 * ((n - 90) / 54) + 29, family_54_36 ((n - 90) / 54)⟩

private lemma solve_54_6 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 54 = 6) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have heq : n = 54 * ((n - 114) / 54) + 114 := by omega
  rw [heq]
  exact ⟨18 * ((n - 114) / 54) + 37, family_54_6 ((n - 114) / 54)⟩

private lemma solve_108_30 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 108 = 30) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h138 : n = 138
  · subst h138; exact witness_138
  have heq : n = 108 * ((n - 246) / 108) + 246 := by omega
  rw [heq]
  exact ⟨72 * ((n - 246) / 108) + 163, family_108_30 ((n - 246) / 108)⟩

private lemma solve_108_102 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 108 = 102) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h102 : n = 102
  · subst h102; exact witness_102
  have heq : n = 108 * ((n - 210) / 108) + 210 := by omega
  rw [heq]
  exact ⟨72 * ((n - 210) / 108) + 139, family_108_102 ((n - 210) / 108)⟩

theorem main : OMA.R_oeis_a336344_R2.H1 := by
  intro n hn hclass
  rcases hclass with h | h | h | h | h | h | h
  · exact solve_108_18 hn h
  · exact solve_54_26 hn h
  · exact solve_54_12 hn h
  · exact solve_54_36 hn h
  · exact solve_54_6 hn h
  · exact solve_108_30 hn h
  · exact solve_108_102 hn h

end OMA.P_oeis_a336344_R2_H1

theorem OMA.solution : OMA.R_oeis_a336344_R2.H1 :=
  OMA.P_oeis_a336344_R2_H1.main
