import OMAReductions.R_oeis_a336344_R1_H2_R2_H2_R1
import Mathlib

/-!
# Affine continued-fraction witnesses for the forty mod-2048 classes in A336344

We prove `OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H2`: every integer `n >= 71` in one of the
forty listed residue classes modulo `2048` admits a coprime witness `1 <= k <= n` with
`cfLen (n^2) (k^2) = 2 * cfLen n k`.

Each residue class is covered for all `n = 2048 * u + n0` by an explicit affine family
`k = 1024 * u + k0` whose continued fractions for `n / k` and `n^2 / k^2` have constant
lengths `L` and `2 * L` with linear partial quotients in `u`, verified step-by-step via
`terminal` and `prepend`. The finite set of smaller concrete values `n >= 71` in these
classes is verified directly by the same continued-fraction builder.
-/

namespace OMA.P_oeis_a336344_R1_H2_R2_H2_R1_H2

open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

private lemma prepend_eq (q : ℕ) (hq : 0 < q) {a b l a' : ℕ} (ha' : a' = q * a + b)
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < a' ∧ Nat.gcd a' a = 1 ∧ cfLen a' a = l + 1 :=
  ha' ▸ prepend q hq h

private lemma witness_2058 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2058 ∧ Nat.gcd 2058 k = 1 ∧ cfLen (2058 ^ 2) (k ^ 2) = 2 * cfLen 2058 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 228 (by omega) (a' := 685) rfl s0
  have s2 := prepend_eq 3 (by omega) (a' := 2058) rfl s1
  have q0 := terminal 9 (by omega)
  have q1 := prepend_eq 37 (by omega) (a' := 334) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 343) rfl q1
  have q3 := prepend_eq 35 (by omega) (a' := 12339) rfl q2
  have q4 := prepend_eq 38 (by omega) (a' := 685 ^ 2) rfl q3
  have q5 := prepend_eq 9 (by omega) (a' := 2058 ^ 2) rfl q4
  exact ⟨685, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_2074 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2074 ∧ Nat.gcd 2074 k = 1 ∧ cfLen (2074 ^ 2) (k ^ 2) = 2 * cfLen 2074 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 691 (by omega) (a' := 2074) rfl s0
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 7) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 3 ^ 2) rfl q1
  have q3 := prepend_eq 477941 (by omega) (a' := 2074 ^ 2) rfl q2
  exact ⟨3, by omega, by omega, s1.2.2.1, by rw [s1.2.2.2, q3.2.2.2]⟩

private lemma witness_274 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 274 ∧ Nat.gcd 274 k = 1 ∧ cfLen (274 ^ 2) (k ^ 2) = 2 * cfLen 274 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 91 (by omega) (a' := 274) rfl s0
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 7) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 3 ^ 2) rfl q1
  have q3 := prepend_eq 8341 (by omega) (a' := 274 ^ 2) rfl q2
  exact ⟨3, by omega, by omega, s1.2.2.1, by rw [s1.2.2.2, q3.2.2.2]⟩

private lemma witness_322 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 322 ∧ Nat.gcd 322 k = 1 ∧ cfLen (322 ^ 2) (k ^ 2) = 2 * cfLen 322 k := by
  have s0 := terminal 16 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 17) rfl s0
  have s2 := prepend_eq 18 (by omega) (a' := 322) rfl s1
  have q0 := terminal 4 (by omega)
  have q1 := prepend_eq 5 (by omega) (a' := 21) rfl q0
  have q2 := prepend_eq 3 (by omega) (a' := 67) rfl q1
  have q3 := prepend_eq 3 (by omega) (a' := 222) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 17 ^ 2) rfl q3
  have q5 := prepend_eq 358 (by omega) (a' := 322 ^ 2) rfl q4
  exact ⟨17, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_354 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 354 ∧ Nat.gcd 354 k = 1 ∧ cfLen (354 ^ 2) (k ^ 2) = 2 * cfLen 354 k := by
  have s0 := terminal 4 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 5) rfl s0
  have s2 := prepend_eq 70 (by omega) (a' := 354) rfl s1
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 7) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 9) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 16) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 5 ^ 2) rfl q3
  have q5 := prepend_eq 5012 (by omega) (a' := 354 ^ 2) rfl q4
  exact ⟨5, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_2402 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2402 ∧ Nat.gcd 2402 k = 1 ∧ cfLen (2402 ^ 2) (k ^ 2) = 2 * cfLen 2402 k := by
  have s0 := terminal 8 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 9) rfl s0
  have s2 := prepend_eq 266 (by omega) (a' := 2402) rfl s1
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 3) rfl q0
  have q2 := prepend_eq 8 (by omega) (a' := 26) rfl q1
  have q3 := prepend_eq 2 (by omega) (a' := 55) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 9 ^ 2) rfl q3
  have q5 := prepend_eq 71229 (by omega) (a' := 2402 ^ 2) rfl q4
  exact ⟨9, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_610 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 610 ∧ Nat.gcd 610 k = 1 ∧ cfLen (610 ^ 2) (k ^ 2) = 2 * cfLen 610 k := by
  have s0 := terminal 7 (by omega)
  have s1 := prepend_eq 87 (by omega) (a' := 610) rfl s0
  have q0 := terminal 6 (by omega)
  have q1 := prepend_eq 7 (by omega) (a' := 43) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 7 ^ 2) rfl q1
  have q3 := prepend_eq 7593 (by omega) (a' := 610 ^ 2) rfl q2
  exact ⟨7, by omega, by omega, s1.2.2.1, by rw [s1.2.2.2, q3.2.2.2]⟩

private lemma witness_2658 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2658 ∧ Nat.gcd 2658 k = 1 ∧ cfLen (2658 ^ 2) (k ^ 2) = 2 * cfLen 2658 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 16 (by omega) (a' := 33) rfl s0
  have s2 := prepend_eq 1 (by omega) (a' := 35) rfl s1
  have s3 := prepend_eq 75 (by omega) (a' := 2658) rfl s2
  have q0 := terminal 3 (by omega)
  have q1 := prepend_eq 2 (by omega) (a' := 7) rfl q0
  have q2 := prepend_eq 2 (by omega) (a' := 17) rfl q1
  have q3 := prepend_eq 2 (by omega) (a' := 41) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 58) rfl q3
  have q5 := prepend_eq 6 (by omega) (a' := 389) rfl q4
  have q6 := prepend_eq 3 (by omega) (a' := 35 ^ 2) rfl q5
  have q7 := prepend_eq 5767 (by omega) (a' := 2658 ^ 2) rfl q6
  exact ⟨35, by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma witness_650 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 650 ∧ Nat.gcd 650 k = 1 ∧ cfLen (650 ^ 2) (k ^ 2) = 2 * cfLen 650 k := by
  have s0 := terminal 216 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 217) rfl s0
  have s2 := prepend_eq 2 (by omega) (a' := 650) rfl s1
  have q0 := terminal 36 (by omega)
  have q1 := prepend_eq 7 (by omega) (a' := 253) rfl q0
  have q2 := prepend_eq 5 (by omega) (a' := 1301) rfl q1
  have q3 := prepend_eq 35 (by omega) (a' := 45788) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 217 ^ 2) rfl q3
  have q5 := prepend_eq 8 (by omega) (a' := 650 ^ 2) rfl q4
  exact ⟨217, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_674 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 674 ∧ Nat.gcd 674 k = 1 ∧ cfLen (674 ^ 2) (k ^ 2) = 2 * cfLen 674 k := by
  have s0 := terminal 24 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 25) rfl s0
  have s2 := prepend_eq 26 (by omega) (a' := 674) rfl s1
  have q0 := terminal 6 (by omega)
  have q1 := prepend_eq 5 (by omega) (a' := 31) rfl q0
  have q2 := prepend_eq 3 (by omega) (a' := 99) rfl q1
  have q3 := prepend_eq 5 (by omega) (a' := 526) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 25 ^ 2) rfl q3
  have q5 := prepend_eq 726 (by omega) (a' := 674 ^ 2) rfl q4
  exact ⟨25, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_762 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 762 ∧ Nat.gcd 762 k = 1 ∧ cfLen (762 ^ 2) (k ^ 2) = 2 * cfLen 762 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 9 (by omega) (a' := 19) rfl s0
  have s2 := prepend_eq 40 (by omega) (a' := 762) rfl s1
  have q0 := terminal 4 (by omega)
  have q1 := prepend_eq 2 (by omega) (a' := 9) rfl q0
  have q2 := prepend_eq 5 (by omega) (a' := 49) rfl q1
  have q3 := prepend_eq 3 (by omega) (a' := 156) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 19 ^ 2) rfl q3
  have q5 := prepend_eq 1608 (by omega) (a' := 762 ^ 2) rfl q4
  exact ⟨19, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_770 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 770 ∧ Nat.gcd 770 k = 1 ∧ cfLen (770 ^ 2) (k ^ 2) = 2 * cfLen 770 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 4 (by omega) (a' := 13) rfl s0
  have s2 := prepend_eq 59 (by omega) (a' := 770) rfl s1
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 11 (by omega) (a' := 23) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 25) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 48) rfl q2
  have q4 := prepend_eq 3 (by omega) (a' := 13 ^ 2) rfl q3
  have q5 := prepend_eq 3508 (by omega) (a' := 770 ^ 2) rfl q4
  exact ⟨13, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_2818 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2818 ∧ Nat.gcd 2818 k = 1 ∧ cfLen (2818 ^ 2) (k ^ 2) = 2 * cfLen 2818 k := by
  have s0 := terminal 6 (by omega)
  have s1 := prepend_eq 6 (by omega) (a' := 37) rfl s0
  have s2 := prepend_eq 76 (by omega) (a' := 2818) rfl s1
  have q0 := terminal 3 (by omega)
  have q1 := prepend_eq 11 (by omega) (a' := 34) rfl q0
  have q2 := prepend_eq 13 (by omega) (a' := 445) rfl q1
  have q3 := prepend_eq 2 (by omega) (a' := 924) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 37 ^ 2) rfl q3
  have q5 := prepend_eq 5800 (by omega) (a' := 2818 ^ 2) rfl q4
  exact ⟨37, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_890 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 890 ∧ Nat.gcd 890 k = 1 ∧ cfLen (890 ^ 2) (k ^ 2) = 2 * cfLen 890 k := by
  have s0 := terminal 7 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 8) rfl s0
  have s2 := prepend_eq 7 (by omega) (a' := 63) rfl s1
  have s3 := prepend_eq 14 (by omega) (a' := 890) rfl s2
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 7) rfl q0
  have q2 := prepend_eq 80 (by omega) (a' := 562) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 569) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 1700) rfl q3
  have q5 := prepend_eq 1 (by omega) (a' := 2269) rfl q4
  have q6 := prepend_eq 1 (by omega) (a' := 63 ^ 2) rfl q5
  have q7 := prepend_eq 199 (by omega) (a' := 890 ^ 2) rfl q6
  exact ⟨63, by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma witness_962 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 962 ∧ Nat.gcd 962 k = 1 ∧ cfLen (962 ^ 2) (k ^ 2) = 2 * cfLen 962 k := by
  have s0 := terminal 5 (by omega)
  have s1 := prepend_eq 2 (by omega) (a' := 11) rfl s0
  have s2 := prepend_eq 87 (by omega) (a' := 962) rfl s1
  have q0 := terminal 3 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 10) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 13) rfl q1
  have q3 := prepend_eq 2 (by omega) (a' := 36) rfl q2
  have q4 := prepend_eq 3 (by omega) (a' := 11 ^ 2) rfl q3
  have q5 := prepend_eq 7648 (by omega) (a' := 962 ^ 2) rfl q4
  exact ⟨11, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1090 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1090 ∧ Nat.gcd 1090 k = 1 ∧ cfLen (1090 ^ 2) (k ^ 2) = 2 * cfLen 1090 k := by
  have s0 := terminal 9 (by omega)
  have s1 := prepend_eq 121 (by omega) (a' := 1090) rfl s0
  have q0 := terminal 8 (by omega)
  have q1 := prepend_eq 9 (by omega) (a' := 73) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 9 ^ 2) rfl q1
  have q3 := prepend_eq 14667 (by omega) (a' := 1090 ^ 2) rfl q2
  exact ⟨9, by omega, by omega, s1.2.2.1, by rw [s1.2.2.2, q3.2.2.2]⟩

private lemma witness_1122 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1122 ∧ Nat.gcd 1122 k = 1 ∧ cfLen (1122 ^ 2) (k ^ 2) = 2 * cfLen 1122 k := by
  have s0 := terminal 30 (by omega)
  have s1 := prepend_eq 3 (by omega) (a' := 91) rfl s0
  have s2 := prepend_eq 12 (by omega) (a' := 1122) rfl s1
  have q0 := terminal 3 (by omega)
  have q1 := prepend_eq 7 (by omega) (a' := 22) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 25) rfl q1
  have q3 := prepend_eq 6 (by omega) (a' := 172) rfl q2
  have q4 := prepend_eq 48 (by omega) (a' := 91 ^ 2) rfl q3
  have q5 := prepend_eq 152 (by omega) (a' := 1122 ^ 2) rfl q4
  exact ⟨91, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1186 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1186 ∧ Nat.gcd 1186 k = 1 ∧ cfLen (1186 ^ 2) (k ^ 2) = 2 * cfLen 1186 k := by
  have s0 := terminal 5 (by omega)
  have s1 := prepend_eq 237 (by omega) (a' := 1186) rfl s0
  have q0 := terminal 4 (by omega)
  have q1 := prepend_eq 5 (by omega) (a' := 21) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 5 ^ 2) rfl q1
  have q3 := prepend_eq 56263 (by omega) (a' := 1186 ^ 2) rfl q2
  exact ⟨5, by omega, by omega, s1.2.2.1, by rw [s1.2.2.2, q3.2.2.2]⟩

private lemma witness_1194 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1194 ∧ Nat.gcd 1194 k = 1 ∧ cfLen (1194 ^ 2) (k ^ 2) = 2 * cfLen 1194 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 132 (by omega) (a' := 397) rfl s0
  have s2 := prepend_eq 3 (by omega) (a' := 1194) rfl s1
  have q0 := terminal 9 (by omega)
  have q1 := prepend_eq 21 (by omega) (a' := 190) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 199) rfl q1
  have q3 := prepend_eq 35 (by omega) (a' := 7155) rfl q2
  have q4 := prepend_eq 22 (by omega) (a' := 397 ^ 2) rfl q3
  have q5 := prepend_eq 9 (by omega) (a' := 1194 ^ 2) rfl q4
  exact ⟨397, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1218 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1218 ∧ Nat.gcd 1218 k = 1 ∧ cfLen (1218 ^ 2) (k ^ 2) = 2 * cfLen 1218 k := by
  have s0 := terminal 28 (by omega)
  have s1 := prepend_eq 3 (by omega) (a' := 85) rfl s0
  have s2 := prepend_eq 14 (by omega) (a' := 1218) rfl s1
  have q0 := terminal 9 (by omega)
  have q1 := prepend_eq 2 (by omega) (a' := 19) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 28) rfl q1
  have q3 := prepend_eq 85 (by omega) (a' := 2399) rfl q2
  have q4 := prepend_eq 3 (by omega) (a' := 85 ^ 2) rfl q3
  have q5 := prepend_eq 205 (by omega) (a' := 1218 ^ 2) rfl q4
  exact ⟨85, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1322 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1322 ∧ Nat.gcd 1322 k = 1 ∧ cfLen (1322 ^ 2) (k ^ 2) = 2 * cfLen 1322 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 7 (by omega) (a' := 15) rfl s0
  have s2 := prepend_eq 88 (by omega) (a' := 1322) rfl s1
  have q0 := terminal 3 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 4) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 7) rfl q1
  have q3 := prepend_eq 15 (by omega) (a' := 109) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 15 ^ 2) rfl q3
  have q5 := prepend_eq 7767 (by omega) (a' := 1322 ^ 2) rfl q4
  exact ⟨15, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1514 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1514 ∧ Nat.gcd 1514 k = 1 ∧ cfLen (1514 ^ 2) (k ^ 2) = 2 * cfLen 1514 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 4 (by omega) (a' := 9) rfl s0
  have s2 := prepend_eq 168 (by omega) (a' := 1514) rfl s1
  have q0 := terminal 11 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 12) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 23) rfl q1
  have q3 := prepend_eq 2 (by omega) (a' := 58) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 9 ^ 2) rfl q3
  have q5 := prepend_eq 28298 (by omega) (a' := 1514 ^ 2) rfl q4
  exact ⟨9, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_3562 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3562 ∧ Nat.gcd 3562 k = 1 ∧ cfLen (3562 ^ 2) (k ^ 2) = 2 * cfLen 3562 k := by
  have s0 := terminal 6 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 7) rfl s0
  have s2 := prepend_eq 508 (by omega) (a' := 3562) rfl s1
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 4 (by omega) (a' := 9) rfl q0
  have q2 := prepend_eq 2 (by omega) (a' := 20) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 29) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 7 ^ 2) rfl q3
  have q5 := prepend_eq 258935 (by omega) (a' := 3562 ^ 2) rfl q4
  exact ⟨7, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1538 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1538 ∧ Nat.gcd 1538 k = 1 ∧ cfLen (1538 ^ 2) (k ^ 2) = 2 * cfLen 1538 k := by
  have s0 := terminal 8 (by omega)
  have s1 := prepend_eq 2 (by omega) (a' := 17) rfl s0
  have s2 := prepend_eq 90 (by omega) (a' := 1538) rfl s1
  have q0 := terminal 5 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 16) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 21) rfl q1
  have q3 := prepend_eq 12 (by omega) (a' := 268) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 17 ^ 2) rfl q3
  have q5 := prepend_eq 8184 (by omega) (a' := 1538 ^ 2) rfl q4
  exact ⟨17, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1730 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1730 ∧ Nat.gcd 1730 k = 1 ∧ cfLen (1730 ^ 2) (k ^ 2) = 2 * cfLen 1730 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 13 (by omega) (a' := 27) rfl s0
  have s2 := prepend_eq 64 (by omega) (a' := 1730) rfl s1
  have q0 := terminal 6 (by omega)
  have q1 := prepend_eq 2 (by omega) (a' := 13) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 19) rfl q1
  have q3 := prepend_eq 18 (by omega) (a' := 355) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 27 ^ 2) rfl q3
  have q5 := prepend_eq 4105 (by omega) (a' := 1730 ^ 2) rfl q4
  exact ⟨27, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1802 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1802 ∧ Nat.gcd 1802 k = 1 ∧ cfLen (1802 ^ 2) (k ^ 2) = 2 * cfLen 1802 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 12 (by omega) (a' := 25) rfl s0
  have s2 := prepend_eq 72 (by omega) (a' := 1802) rfl s1
  have q0 := terminal 32 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 33) rfl q0
  have q2 := prepend_eq 8 (by omega) (a' := 296) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 329) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 25 ^ 2) rfl q3
  have q5 := prepend_eq 5195 (by omega) (a' := 1802 ^ 2) rfl q4
  exact ⟨25, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_2086 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2086 ∧ Nat.gcd 2086 k = 1 ∧ cfLen (2086 ^ 2) (k ^ 2) = 2 * cfLen 2086 k := by
  have s0 := terminal 5 (by omega)
  have s1 := prepend_eq 417 (by omega) (a' := 2086) rfl s0
  have q0 := terminal 4 (by omega)
  have q1 := prepend_eq 5 (by omega) (a' := 21) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 5 ^ 2) rfl q1
  have q3 := prepend_eq 174055 (by omega) (a' := 2086 ^ 2) rfl q2
  exact ⟨5, by omega, by omega, s1.2.2.1, by rw [s1.2.2.2, q3.2.2.2]⟩

private lemma witness_166 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 166 ∧ Nat.gcd 166 k = 1 ∧ cfLen (166 ^ 2) (k ^ 2) = 2 * cfLen 166 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 55 (by omega) (a' := 166) rfl s0
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 7) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 3 ^ 2) rfl q1
  have q3 := prepend_eq 3061 (by omega) (a' := 166 ^ 2) rfl q2
  exact ⟨3, by omega, by omega, s1.2.2.1, by rw [s1.2.2.2, q3.2.2.2]⟩

private lemma witness_2214 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2214 ∧ Nat.gcd 2214 k = 1 ∧ cfLen (2214 ^ 2) (k ^ 2) = 2 * cfLen 2214 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 3 (by omega) (a' := 7) rfl s0
  have s2 := prepend_eq 316 (by omega) (a' := 2214) rfl s1
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 7 (by omega) (a' := 15) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 17) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 32) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 7 ^ 2) rfl q3
  have q5 := prepend_eq 100036 (by omega) (a' := 2214 ^ 2) rfl q4
  exact ⟨7, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_358 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 358 ∧ Nat.gcd 358 k = 1 ∧ cfLen (358 ^ 2) (k ^ 2) = 2 * cfLen 358 k := by
  have s0 := terminal 6 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 7) rfl s0
  have s2 := prepend_eq 1 (by omega) (a' := 13) rfl s1
  have s3 := prepend_eq 27 (by omega) (a' := 358) rfl s2
  have q0 := terminal 5 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 6) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 11) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 17) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 45) rfl q3
  have q5 := prepend_eq 1 (by omega) (a' := 62) rfl q4
  have q6 := prepend_eq 2 (by omega) (a' := 13 ^ 2) rfl q5
  have q7 := prepend_eq 758 (by omega) (a' := 358 ^ 2) rfl q6
  exact ⟨13, by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma witness_390 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 390 ∧ Nat.gcd 390 k = 1 ∧ cfLen (390 ^ 2) (k ^ 2) = 2 * cfLen 390 k := by
  have s0 := terminal 22 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 23) rfl s0
  have s2 := prepend_eq 16 (by omega) (a' := 390) rfl s1
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 12 (by omega) (a' := 25) rfl q0
  have q2 := prepend_eq 10 (by omega) (a' := 252) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 277) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 23 ^ 2) rfl q3
  have q5 := prepend_eq 287 (by omega) (a' := 390 ^ 2) rfl q4
  exact ⟨23, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_2438 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2438 ∧ Nat.gcd 2438 k = 1 ∧ cfLen (2438 ^ 2) (k ^ 2) = 2 * cfLen 2438 k := by
  have s0 := terminal 8 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 9) rfl s0
  have s2 := prepend_eq 270 (by omega) (a' := 2438) rfl s1
  have q0 := terminal 4 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 13) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 17) rfl q1
  have q3 := prepend_eq 3 (by omega) (a' := 64) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 9 ^ 2) rfl q3
  have q5 := prepend_eq 73380 (by omega) (a' := 2438 ^ 2) rfl q4
  exact ⟨9, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_486 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 486 ∧ Nat.gcd 486 k = 1 ∧ cfLen (486 ^ 2) (k ^ 2) = 2 * cfLen 486 k := by
  have s0 := terminal 5 (by omega)
  have s1 := prepend_eq 97 (by omega) (a' := 486) rfl s0
  have q0 := terminal 4 (by omega)
  have q1 := prepend_eq 5 (by omega) (a' := 21) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 5 ^ 2) rfl q1
  have q3 := prepend_eq 9447 (by omega) (a' := 486 ^ 2) rfl q2
  exact ⟨5, by omega, by omega, s1.2.2.1, by rw [s1.2.2.2, q3.2.2.2]⟩

private lemma witness_614 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 614 ∧ Nat.gcd 614 k = 1 ∧ cfLen (614 ^ 2) (k ^ 2) = 2 * cfLen 614 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 4 (by omega) (a' := 13) rfl s0
  have s2 := prepend_eq 47 (by omega) (a' := 614) rfl s1
  have q0 := terminal 3 (by omega)
  have q1 := prepend_eq 13 (by omega) (a' := 40) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 43) rfl q1
  have q3 := prepend_eq 2 (by omega) (a' := 126) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 13 ^ 2) rfl q3
  have q5 := prepend_eq 2230 (by omega) (a' := 614 ^ 2) rfl q4
  exact ⟨13, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1542 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1542 ∧ Nat.gcd 1542 k = 1 ∧ cfLen (1542 ^ 2) (k ^ 2) = 2 * cfLen 1542 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 2 (by omega) (a' := 5) rfl s0
  have s2 := prepend_eq 308 (by omega) (a' := 1542) rfl s1
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 3) rfl q0
  have q2 := prepend_eq 3 (by omega) (a' := 11) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 14) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 5 ^ 2) rfl q3
  have q5 := prepend_eq 95110 (by omega) (a' := 1542 ^ 2) rfl q4
  exact ⟨5, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1830 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1830 ∧ Nat.gcd 1830 k = 1 ∧ cfLen (1830 ^ 2) (k ^ 2) = 2 * cfLen 1830 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 3 (by omega) (a' := 10) rfl s0
  have s2 := prepend_eq 1 (by omega) (a' := 13) rfl s1
  have s3 := prepend_eq 1 (by omega) (a' := 23) rfl s2
  have s4 := prepend_eq 79 (by omega) (a' := 1830) rfl s3
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 3) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 5) rfl q1
  have q3 := prepend_eq 12 (by omega) (a' := 63) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 68) rfl q3
  have q5 := prepend_eq 1 (by omega) (a' := 131) rfl q4
  have q6 := prepend_eq 1 (by omega) (a' := 199) rfl q5
  have q7 := prepend_eq 1 (by omega) (a' := 330) rfl q6
  have q8 := prepend_eq 1 (by omega) (a' := 23 ^ 2) rfl q7
  have q9 := prepend_eq 6330 (by omega) (a' := 1830 ^ 2) rfl q8
  exact ⟨23, by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma witness_1958 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1958 ∧ Nat.gcd 1958 k = 1 ∧ cfLen (1958 ^ 2) (k ^ 2) = 2 * cfLen 1958 k := by
  have s0 := terminal 8 (by omega)
  have s1 := prepend_eq 3 (by omega) (a' := 25) rfl s0
  have s2 := prepend_eq 78 (by omega) (a' := 1958) rfl s1
  have q0 := terminal 4 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 5) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 9) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 14) rfl q2
  have q4 := prepend_eq 44 (by omega) (a' := 25 ^ 2) rfl q3
  have q5 := prepend_eq 6134 (by omega) (a' := 1958 ^ 2) rfl q4
  exact ⟨25, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_158 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 158 ∧ Nat.gcd 158 k = 1 ∧ cfLen (158 ^ 2) (k ^ 2) = 2 * cfLen 158 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 10 (by omega) (a' := 31) rfl s0
  have s2 := prepend_eq 5 (by omega) (a' := 158) rfl s1
  have q0 := terminal 7 (by omega)
  have q1 := prepend_eq 2 (by omega) (a' := 15) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 22) rfl q1
  have q3 := prepend_eq 42 (by omega) (a' := 939) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 31 ^ 2) rfl q3
  have q5 := prepend_eq 25 (by omega) (a' := 158 ^ 2) rfl q4
  exact ⟨31, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_2206 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2206 ∧ Nat.gcd 2206 k = 1 ∧ cfLen (2206 ^ 2) (k ^ 2) = 2 * cfLen 2206 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 9 (by omega) (a' := 19) rfl s0
  have s2 := prepend_eq 116 (by omega) (a' := 2206) rfl s1
  have q0 := terminal 4 (by omega)
  have q1 := prepend_eq 2 (by omega) (a' := 9) rfl q0
  have q2 := prepend_eq 5 (by omega) (a' := 49) rfl q1
  have q3 := prepend_eq 3 (by omega) (a' := 156) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 19 ^ 2) rfl q3
  have q5 := prepend_eq 13480 (by omega) (a' := 2206 ^ 2) rfl q4
  exact ⟨19, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_478 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 478 ∧ Nat.gcd 478 k = 1 ∧ cfLen (478 ^ 2) (k ^ 2) = 2 * cfLen 478 k := by
  have s0 := terminal 5 (by omega)
  have s1 := prepend_eq 2 (by omega) (a' := 11) rfl s0
  have s2 := prepend_eq 43 (by omega) (a' := 478) rfl s1
  have q0 := terminal 3 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 10) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 13) rfl q1
  have q3 := prepend_eq 2 (by omega) (a' := 36) rfl q2
  have q4 := prepend_eq 3 (by omega) (a' := 11 ^ 2) rfl q3
  have q5 := prepend_eq 1888 (by omega) (a' := 478 ^ 2) rfl q4
  exact ⟨11, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_510 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 510 ∧ Nat.gcd 510 k = 1 ∧ cfLen (510 ^ 2) (k ^ 2) = 2 * cfLen 510 k := by
  have s0 := terminal 5 (by omega)
  have s1 := prepend_eq 20 (by omega) (a' := 101) rfl s0
  have s2 := prepend_eq 5 (by omega) (a' := 510) rfl s1
  have q0 := terminal 25 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 26) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 51) rfl q1
  have q3 := prepend_eq 99 (by omega) (a' := 5075) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 101 ^ 2) rfl q3
  have q5 := prepend_eq 25 (by omega) (a' := 510 ^ 2) rfl q4
  exact ⟨101, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_2558 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2558 ∧ Nat.gcd 2558 k = 1 ∧ cfLen (2558 ^ 2) (k ^ 2) = 2 * cfLen 2558 k := by
  have s0 := terminal 21 (by omega)
  have s1 := prepend_eq 2 (by omega) (a' := 43) rfl s0
  have s2 := prepend_eq 59 (by omega) (a' := 2558) rfl s1
  have q0 := terminal 7 (by omega)
  have q1 := prepend_eq 17 (by omega) (a' := 120) rfl q0
  have q2 := prepend_eq 2 (by omega) (a' := 247) rfl q1
  have q3 := prepend_eq 6 (by omega) (a' := 1602) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 43 ^ 2) rfl q3
  have q5 := prepend_eq 3538 (by omega) (a' := 2558 ^ 2) rfl q4
  exact ⟨43, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1022 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1022 ∧ Nat.gcd 1022 k = 1 ∧ cfLen (1022 ^ 2) (k ^ 2) = 2 * cfLen 1022 k := by
  have s0 := terminal 7 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 8) rfl s0
  have s2 := prepend_eq 4 (by omega) (a' := 39) rfl s1
  have s3 := prepend_eq 26 (by omega) (a' := 1022) rfl s2
  have q0 := terminal 14 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 15) rfl q0
  have q2 := prepend_eq 3 (by omega) (a' := 59) rfl q1
  have q3 := prepend_eq 3 (by omega) (a' := 192) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 443) rfl q3
  have q5 := prepend_eq 2 (by omega) (a' := 1078) rfl q4
  have q6 := prepend_eq 1 (by omega) (a' := 39 ^ 2) rfl q5
  have q7 := prepend_eq 686 (by omega) (a' := 1022 ^ 2) rfl q6
  exact ⟨39, by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma witness_1374 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1374 ∧ Nat.gcd 1374 k = 1 ∧ cfLen (1374 ^ 2) (k ^ 2) = 2 * cfLen 1374 k := by
  have s0 := terminal 10 (by omega)
  have s1 := prepend_eq 3 (by omega) (a' := 31) rfl s0
  have s2 := prepend_eq 44 (by omega) (a' := 1374) rfl s1
  have q0 := terminal 4 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 13) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 17) rfl q1
  have q3 := prepend_eq 27 (by omega) (a' := 472) rfl q2
  have q4 := prepend_eq 2 (by omega) (a' := 31 ^ 2) rfl q3
  have q5 := prepend_eq 1964 (by omega) (a' := 1374 ^ 2) rfl q4
  exact ⟨31, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1438 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1438 ∧ Nat.gcd 1438 k = 1 ∧ cfLen (1438 ^ 2) (k ^ 2) = 2 * cfLen 1438 k := by
  have s0 := terminal 2 (by omega)
  have s1 := prepend_eq 6 (by omega) (a' := 13) rfl s0
  have s2 := prepend_eq 1 (by omega) (a' := 15) rfl s1
  have s3 := prepend_eq 95 (by omega) (a' := 1438) rfl s2
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 1 (by omega) (a' := 3) rfl q0
  have q2 := prepend_eq 5 (by omega) (a' := 17) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 20) rfl q2
  have q4 := prepend_eq 1 (by omega) (a' := 37) rfl q3
  have q5 := prepend_eq 2 (by omega) (a' := 94) rfl q4
  have q6 := prepend_eq 2 (by omega) (a' := 15 ^ 2) rfl q5
  have q7 := prepend_eq 9190 (by omega) (a' := 1438 ^ 2) rfl q6
  exact ⟨15, by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma witness_1534 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1534 ∧ Nat.gcd 1534 k = 1 ∧ cfLen (1534 ^ 2) (k ^ 2) = 2 * cfLen 1534 k := by
  have s0 := terminal 3 (by omega)
  have s1 := prepend_eq 511 (by omega) (a' := 1534) rfl s0
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 7) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 3 ^ 2) rfl q1
  have q3 := prepend_eq 261461 (by omega) (a' := 1534 ^ 2) rfl q2
  exact ⟨3, by omega, by omega, s1.2.2.1, by rw [s1.2.2.2, q3.2.2.2]⟩

private lemma witness_1694 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1694 ∧ Nat.gcd 1694 k = 1 ∧ cfLen (1694 ^ 2) (k ^ 2) = 2 * cfLen 1694 k := by
  have s0 := terminal 4 (by omega)
  have s1 := prepend_eq 3 (by omega) (a' := 13) rfl s0
  have s2 := prepend_eq 130 (by omega) (a' := 1694) rfl s1
  have q0 := terminal 2 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 7) rfl q0
  have q2 := prepend_eq 1 (by omega) (a' := 9) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 16) rfl q2
  have q4 := prepend_eq 10 (by omega) (a' := 13 ^ 2) rfl q3
  have q5 := prepend_eq 16980 (by omega) (a' := 1694 ^ 2) rfl q4
  exact ⟨13, by omega, by omega, s2.2.2.1, by rw [s2.2.2.2, q5.2.2.2]⟩

private lemma witness_1918 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1918 ∧ Nat.gcd 1918 k = 1 ∧ cfLen (1918 ^ 2) (k ^ 2) = 2 * cfLen 1918 k := by
  have s0 := terminal 5 (by omega)
  have s1 := prepend_eq 1 (by omega) (a' := 6) rfl s0
  have s2 := prepend_eq 39 (by omega) (a' := 239) rfl s1
  have s3 := prepend_eq 8 (by omega) (a' := 1918) rfl s2
  have q0 := terminal 8 (by omega)
  have q1 := prepend_eq 3 (by omega) (a' := 25) rfl q0
  have q2 := prepend_eq 25 (by omega) (a' := 633) rfl q1
  have q3 := prepend_eq 1 (by omega) (a' := 658) rfl q2
  have q4 := prepend_eq 16 (by omega) (a' := 11161) rfl q3
  have q5 := prepend_eq 2 (by omega) (a' := 22980) rfl q4
  have q6 := prepend_eq 2 (by omega) (a' := 239 ^ 2) rfl q5
  have q7 := prepend_eq 64 (by omega) (a' := 1918 ^ 2) rfl q6
  exact ⟨239, by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma family_10 (u : ℕ) :
    1 ≤ (1024 * u + 2045) ∧ (1024 * u + 2045) ≤ (2048 * u + 4106) ∧
    Nat.gcd (2048 * u + 4106) (1024 * u + 2045) = 1 ∧
    cfLen ((2048 * u + 4106) ^ 2) ((1024 * u + 2045) ^ 2) = 2 * cfLen (2048 * u + 4106) (1024 * u + 2045) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend_eq (4) (by omega) (a' := 13) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 127) (by omega) (a' := 1024 * u + 2045) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 2048 * u + 4106) (by ring) s3
  have q0 := terminal (9) (by omega)
  have q1 := prepend_eq (16) (by omega) (a' := 145) (by ring) q0
  have q2 := prepend_eq (7) (by omega) (a' := 1024) (by ring) q1
  have q3 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1169) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 1024 * u + 2193) (by ring) q3
  have q5 := prepend_eq (6) (by omega) (a' := 7168 * u + 14327) (by ring) q4
  have q6 := prepend_eq (8) (by omega) (a' := 58368 * u + 116809) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 65536 * u + 131136) (by ring) q6
  have q8 := prepend_eq (16 * u + 31) (by omega) (a' := (1024 * u + 2045) ^ 2) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := (2048 * u + 4106) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_26 (u : ℕ) :
    1 ≤ (1024 * u + 2053) ∧ (1024 * u + 2053) ≤ (2048 * u + 4122) ∧
    Nat.gcd (2048 * u + 4122) (1024 * u + 2053) = 1 ∧
    cfLen ((2048 * u + 4122) ^ 2) ((1024 * u + 2053) ^ 2) = 2 * cfLen (2048 * u + 4122) (1024 * u + 2053) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 16) (by ring) s0
  have s2 := prepend_eq (64 * u + 128) (by omega) (a' := 1024 * u + 2053) (by ring) s1
  have s3 := prepend_eq (2) (by omega) (a' := 2048 * u + 4122) (by ring) s2
  have q0 := terminal (24) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 25) (by ring) q0
  have q2 := prepend_eq (40) (by omega) (a' := 1024) (by ring) q1
  have q3 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1049) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 1024 * u + 2073) (by ring) q3
  have q5 := prepend_eq (63) (by omega) (a' := 65536 * u + 131648) (by ring) q4
  have q6 := prepend_eq (16 * u + 32) (by omega) (a' := (1024 * u + 2053) ^ 2) (by ring) q5
  have q7 := prepend_eq (4) (by omega) (a' := (2048 * u + 4122) ^ 2) (by ring) q6
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma family_274 (u : ℕ) :
    1 ≤ (1024 * u + 1169) ∧ (1024 * u + 1169) ≤ (2048 * u + 2322) ∧
    Nat.gcd (2048 * u + 2322) (1024 * u + 1169) = 1 ∧
    cfLen ((2048 * u + 2322) ^ 2) ((1024 * u + 1169) ^ 2) = 2 * cfLen (2048 * u + 2322) (1024 * u + 1169) := by
  have s0 := terminal (16) (by omega)
  have s1 := prepend_eq (64 * u + 72) (by omega) (a' := 1024 * u + 1153) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 1024 * u + 1169) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 2048 * u + 2322) (by ring) s2
  have q0 := terminal (93) (by omega)
  have q1 := prepend_eq (11) (by omega) (a' := 1024) (by ring) q0
  have q2 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1117) (by ring) q1
  have q3 := prepend_eq (21) (by omega) (a' := 21504 * u + 24481) (by ring) q2
  have q4 := prepend_eq (3) (by omega) (a' := 65536 * u + 74560) (by ring) q3
  have q5 := prepend_eq (16 * u + 17) (by omega) (a' := 1048576 * u ^ 2 + 2328576 * u + 1292001) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := (1024 * u + 1169) ^ 2) (by ring) q5
  have q7 := prepend_eq (3) (by omega) (a' := (2048 * u + 2322) ^ 2) (by ring) q6
  exact ⟨by omega, by omega, s3.2.2.1, by rw [s3.2.2.2, q7.2.2.2]⟩

private lemma family_322 (u : ℕ) :
    1 ≤ (1024 * u + 1177) ∧ (1024 * u + 1177) ≤ (2048 * u + 2370) ∧
    Nat.gcd (2048 * u + 2370) (1024 * u + 1177) = 1 ∧
    cfLen ((2048 * u + 2370) ^ 2) ((1024 * u + 1177) ^ 2) = 2 * cfLen (2048 * u + 2370) (1024 * u + 1177) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 73) (by omega) (a' := 1024 * u + 1177) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 2048 * u + 2370) (by ring) s4
  have q0 := terminal (2) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 3) (by ring) q0
  have q2 := prepend_eq (6) (by omega) (a' := 20) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 23) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 43) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 109) (by ring) q4
  have q6 := prepend_eq (9) (by omega) (a' := 1024) (by ring) q5
  have q7 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1133) (by ring) q6
  have q8 := prepend_eq (21) (by omega) (a' := 21504 * u + 24817) (by ring) q7
  have q9 := prepend_eq (3) (by omega) (a' := 65536 * u + 75584) (by ring) q8
  have q10 := prepend_eq (16 * u + 18) (by omega) (a' := (1024 * u + 1177) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (2048 * u + 2370) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_354 (u : ℕ) :
    1 ≤ (1024 * u + 2233) ∧ (1024 * u + 2233) ≤ (2048 * u + 4450) ∧
    Nat.gcd (2048 * u + 4450) (1024 * u + 2233) = 1 ∧
    cfLen ((2048 * u + 4450) ^ 2) ((1024 * u + 2233) ^ 2) = 2 * cfLen (2048 * u + 4450) (1024 * u + 2233) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 138) (by omega) (a' := 1024 * u + 2217) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 1024 * u + 2233) (by ring) s4
  have s6 := prepend_eq (1) (by omega) (a' := 2048 * u + 4450) (by ring) s5
  have q0 := terminal (3) (by omega)
  have q1 := prepend_eq (2) (by omega) (a' := 7) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 10) (by ring) q1
  have q3 := prepend_eq (50) (by omega) (a' := 507) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 517) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1541) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 1024 * u + 2565) (by ring) q6
  have q8 := prepend_eq (2) (by omega) (a' := 3072 * u + 6671) (by ring) q7
  have q9 := prepend_eq (20) (by omega) (a' := 62464 * u + 135985) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := 65536 * u + 142656) (by ring) q9
  have q11 := prepend_eq (16 * u + 33) (by omega) (a' := 1048576 * u ^ 2 + 4507648 * u + 4843633) (by ring) q10
  have q12 := prepend_eq (1) (by omega) (a' := (1024 * u + 2233) ^ 2) (by ring) q11
  have q13 := prepend_eq (3) (by omega) (a' := (2048 * u + 4450) ^ 2) (by ring) q12
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

private lemma family_610 (u : ℕ) :
    1 ≤ (1024 * u + 2345) ∧ (1024 * u + 2345) ≤ (2048 * u + 4706) ∧
    Nat.gcd (2048 * u + 4706) (1024 * u + 2345) = 1 ∧
    cfLen ((2048 * u + 4706) ^ 2) ((1024 * u + 2345) ^ 2) = 2 * cfLen (2048 * u + 4706) (1024 * u + 2345) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 146) (by omega) (a' := 1024 * u + 2345) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 2048 * u + 4706) (by ring) s4
  have q0 := terminal (3) (by omega)
  have q1 := prepend_eq (340) (by omega) (a' := 1021) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q1
  have q3 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 2045) (by ring) q2
  have q4 := prepend_eq (3) (by omega) (a' := 3072 * u + 7159) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 7168 * u + 16363) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 10240 * u + 23522) (by ring) q5
  have q7 := prepend_eq (2) (by omega) (a' := 27648 * u + 63407) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 37888 * u + 86929) (by ring) q7
  have q9 := prepend_eq (1) (by omega) (a' := 65536 * u + 150336) (by ring) q8
  have q10 := prepend_eq (16 * u + 36) (by omega) (a' := (1024 * u + 2345) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (2048 * u + 4706) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_650 (u : ℕ) :
    1 ≤ (1024 * u + 1357) ∧ (1024 * u + 1357) ≤ (2048 * u + 2698) ∧
    Nat.gcd (2048 * u + 2698) (1024 * u + 1357) = 1 ∧
    cfLen ((2048 * u + 2698) ^ 2) ((1024 * u + 1357) ^ 2) = 2 * cfLen (2048 * u + 2698) (1024 * u + 1357) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend_eq (4) (by omega) (a' := 13) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 83) (by omega) (a' := 1024 * u + 1341) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1357) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 2698) (by ring) s4
  have q0 := terminal (44) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 45) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 89) (by ring) q1
  have q3 := prepend_eq (11) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1113) (by ring) q3
  have q5 := prepend_eq (4) (by omega) (a' := 4096 * u + 5476) (by ring) q4
  have q6 := prepend_eq (3) (by omega) (a' := 13312 * u + 17541) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 17408 * u + 23017) (by ring) q6
  have q8 := prepend_eq (3) (by omega) (a' := 65536 * u + 86592) (by ring) q7
  have q9 := prepend_eq (16 * u + 20) (by omega) (a' := 1048576 * u ^ 2 + 2713600 * u + 1754857) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1357) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 2698) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_674 (u : ℕ) :
    1 ≤ (1024 * u + 1369) ∧ (1024 * u + 1369) ≤ (2048 * u + 2722) ∧
    Nat.gcd (2048 * u + 2722) (1024 * u + 1369) = 1 ∧
    cfLen ((2048 * u + 2722) ^ 2) ((1024 * u + 1369) ^ 2) = 2 * cfLen (2048 * u + 2722) (1024 * u + 1369) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 84) (by omega) (a' := 1024 * u + 1353) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 1024 * u + 1369) (by ring) s4
  have s6 := prepend_eq (1) (by omega) (a' := 2048 * u + 2722) (by ring) s5
  have q0 := terminal (4) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 5) (by ring) q0
  have q2 := prepend_eq (5) (by omega) (a' := 29) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 34) (by ring) q2
  have q4 := prepend_eq (4) (by omega) (a' := 165) (by ring) q3
  have q5 := prepend_eq (6) (by omega) (a' := 1024) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1189) (by ring) q5
  have q7 := prepend_eq (5) (by omega) (a' := 5120 * u + 6969) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 6144 * u + 8158) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := 29696 * u + 39601) (by ring) q8
  have q10 := prepend_eq (2) (by omega) (a' := 65536 * u + 87360) (by ring) q9
  have q11 := prepend_eq (16 * u + 20) (by omega) (a' := 1048576 * u ^ 2 + 2738176 * u + 1786801) (by ring) q10
  have q12 := prepend_eq (1) (by omega) (a' := (1024 * u + 1369) ^ 2) (by ring) q11
  have q13 := prepend_eq (3) (by omega) (a' := (2048 * u + 2722) ^ 2) (by ring) q12
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

private lemma family_762 (u : ℕ) :
    1 ≤ (1024 * u + 1413) ∧ (1024 * u + 1413) ≤ (2048 * u + 2810) ∧
    Nat.gcd (2048 * u + 2810) (1024 * u + 1413) = 1 ∧
    cfLen ((2048 * u + 2810) ^ 2) ((1024 * u + 1413) ^ 2) = 2 * cfLen (2048 * u + 2810) (1024 * u + 1413) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 16) (by ring) s0
  have s2 := prepend_eq (64 * u + 87) (by omega) (a' := 1024 * u + 1397) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 1024 * u + 1413) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 2048 * u + 2810) (by ring) s3
  have q0 := terminal (68) (by omega)
  have q1 := prepend_eq (3) (by omega) (a' := 205) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 273) (by ring) q1
  have q3 := prepend_eq (3) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1297) (by ring) q3
  have q5 := prepend_eq (9) (by omega) (a' := 9216 * u + 12697) (by ring) q4
  have q6 := prepend_eq (7) (by omega) (a' := 65536 * u + 90176) (by ring) q5
  have q7 := prepend_eq (16 * u + 21) (by omega) (a' := 1048576 * u ^ 2 + 2828288 * u + 1906393) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := (1024 * u + 1413) ^ 2) (by ring) q7
  have q9 := prepend_eq (3) (by omega) (a' := (2048 * u + 2810) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_770 (u : ℕ) :
    1 ≤ (1024 * u + 2441) ∧ (1024 * u + 2441) ≤ (2048 * u + 4866) ∧
    Nat.gcd (2048 * u + 4866) (1024 * u + 2441) = 1 ∧
    cfLen ((2048 * u + 4866) ^ 2) ((1024 * u + 2441) ^ 2) = 2 * cfLen (2048 * u + 4866) (1024 * u + 2441) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 151) (by omega) (a' := 1024 * u + 2425) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 1024 * u + 2441) (by ring) s4
  have s6 := prepend_eq (1) (by omega) (a' := 2048 * u + 4866) (by ring) s5
  have q0 := terminal (7) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 8) (by ring) q0
  have q2 := prepend_eq (4) (by omega) (a' := 39) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 86) (by ring) q2
  have q4 := prepend_eq (5) (by omega) (a' := 469) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 1024) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1493) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 1024 * u + 2517) (by ring) q6
  have q8 := prepend_eq (11) (by omega) (a' := 12288 * u + 29180) (by ring) q7
  have q9 := prepend_eq (1) (by omega) (a' := 13312 * u + 31697) (by ring) q8
  have q10 := prepend_eq (4) (by omega) (a' := 65536 * u + 155968) (by ring) q9
  have q11 := prepend_eq (16 * u + 37) (by omega) (a' := 1048576 * u ^ 2 + 4933632 * u + 5802513) (by ring) q10
  have q12 := prepend_eq (1) (by omega) (a' := (1024 * u + 2441) ^ 2) (by ring) q11
  have q13 := prepend_eq (3) (by omega) (a' := (2048 * u + 4866) ^ 2) (by ring) q12
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

private lemma family_890 (u : ℕ) :
    1 ≤ (1024 * u + 1477) ∧ (1024 * u + 1477) ≤ (2048 * u + 2938) ∧
    Nat.gcd (2048 * u + 2938) (1024 * u + 1477) = 1 ∧
    cfLen ((2048 * u + 2938) ^ 2) ((1024 * u + 1477) ^ 2) = 2 * cfLen (2048 * u + 2938) (1024 * u + 1477) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 16) (by ring) s0
  have s2 := prepend_eq (64 * u + 91) (by omega) (a' := 1024 * u + 1461) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 1024 * u + 1477) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 2048 * u + 2938) (by ring) s3
  have q0 := terminal (12) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 13) (by ring) q0
  have q2 := prepend_eq (25) (by omega) (a' := 337) (by ring) q1
  have q3 := prepend_eq (3) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1361) (by ring) q3
  have q5 := prepend_eq (9) (by omega) (a' := 9216 * u + 13273) (by ring) q4
  have q6 := prepend_eq (7) (by omega) (a' := 65536 * u + 94272) (by ring) q5
  have q7 := prepend_eq (16 * u + 22) (by omega) (a' := 1048576 * u ^ 2 + 2959360 * u + 2087257) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := (1024 * u + 1477) ^ 2) (by ring) q7
  have q9 := prepend_eq (3) (by omega) (a' := (2048 * u + 2938) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_962 (u : ℕ) :
    1 ≤ (1024 * u + 1513) ∧ (1024 * u + 1513) ≤ (2048 * u + 3010) ∧
    Nat.gcd (2048 * u + 3010) (1024 * u + 1513) = 1 ∧
    cfLen ((2048 * u + 3010) ^ 2) ((1024 * u + 1513) ^ 2) = 2 * cfLen (2048 * u + 3010) (1024 * u + 1513) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 93) (by omega) (a' := 1024 * u + 1497) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 1024 * u + 1513) (by ring) s4
  have s6 := prepend_eq (1) (by omega) (a' := 2048 * u + 3010) (by ring) s5
  have q0 := terminal (2) (by omega)
  have q1 := prepend_eq (8) (by omega) (a' := 17) (by ring) q0
  have q2 := prepend_eq (3) (by omega) (a' := 53) (by ring) q1
  have q3 := prepend_eq (19) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1077) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 2048 * u + 3178) (by ring) q4
  have q6 := prepend_eq (2) (by omega) (a' := 5120 * u + 7433) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 7168 * u + 10611) (by ring) q6
  have q8 := prepend_eq (2) (by omega) (a' := 19456 * u + 28655) (by ring) q7
  have q9 := prepend_eq (2) (by omega) (a' := 46080 * u + 67921) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := 65536 * u + 96576) (by ring) q9
  have q11 := prepend_eq (16 * u + 22) (by omega) (a' := 1048576 * u ^ 2 + 3033088 * u + 2192593) (by ring) q10
  have q12 := prepend_eq (1) (by omega) (a' := (1024 * u + 1513) ^ 2) (by ring) q11
  have q13 := prepend_eq (3) (by omega) (a' := (2048 * u + 3010) ^ 2) (by ring) q12
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

private lemma family_1090 (u : ℕ) :
    1 ≤ (1024 * u + 1577) ∧ (1024 * u + 1577) ≤ (2048 * u + 3138) ∧
    Nat.gcd (2048 * u + 3138) (1024 * u + 1577) = 1 ∧
    cfLen ((2048 * u + 3138) ^ 2) ((1024 * u + 1577) ^ 2) = 2 * cfLen (2048 * u + 3138) (1024 * u + 1577) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 97) (by omega) (a' := 1024 * u + 1561) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 1024 * u + 1577) (by ring) s4
  have s6 := prepend_eq (1) (by omega) (a' := 2048 * u + 3138) (by ring) s5
  have q0 := terminal (29) (by omega)
  have q1 := prepend_eq (3) (by omega) (a' := 88) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 117) (by ring) q1
  have q3 := prepend_eq (8) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1141) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 2048 * u + 3306) (by ring) q4
  have q6 := prepend_eq (2) (by omega) (a' := 5120 * u + 7753) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 7168 * u + 11059) (by ring) q6
  have q8 := prepend_eq (2) (by omega) (a' := 19456 * u + 29871) (by ring) q7
  have q9 := prepend_eq (2) (by omega) (a' := 46080 * u + 70801) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := 65536 * u + 100672) (by ring) q9
  have q11 := prepend_eq (16 * u + 23) (by omega) (a' := 1048576 * u ^ 2 + 3164160 * u + 2386257) (by ring) q10
  have q12 := prepend_eq (1) (by omega) (a' := (1024 * u + 1577) ^ 2) (by ring) q11
  have q13 := prepend_eq (3) (by omega) (a' := (2048 * u + 3138) ^ 2) (by ring) q12
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

private lemma family_1122 (u : ℕ) :
    1 ≤ (1024 * u + 1577) ∧ (1024 * u + 1577) ≤ (2048 * u + 3170) ∧
    Nat.gcd (2048 * u + 3170) (1024 * u + 1577) = 1 ∧
    cfLen ((2048 * u + 3170) ^ 2) ((1024 * u + 1577) ^ 2) = 2 * cfLen (2048 * u + 3170) (1024 * u + 1577) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 98) (by omega) (a' := 1024 * u + 1577) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 2048 * u + 3170) (by ring) s4
  have q0 := terminal (12) (by omega)
  have q1 := prepend_eq (21) (by omega) (a' := 253) (by ring) q0
  have q2 := prepend_eq (4) (by omega) (a' := 1024) (by ring) q1
  have q3 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1277) (by ring) q2
  have q4 := prepend_eq (3) (by omega) (a' := 3072 * u + 4855) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 7168 * u + 10987) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 10240 * u + 15842) (by ring) q5
  have q7 := prepend_eq (2) (by omega) (a' := 27648 * u + 42671) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 37888 * u + 58513) (by ring) q7
  have q9 := prepend_eq (1) (by omega) (a' := 65536 * u + 101184) (by ring) q8
  have q10 := prepend_eq (16 * u + 24) (by omega) (a' := (1024 * u + 1577) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (2048 * u + 3170) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1186 (u : ℕ) :
    1 ≤ (1024 * u + 1625) ∧ (1024 * u + 1625) ≤ (2048 * u + 3234) ∧
    Nat.gcd (2048 * u + 3234) (1024 * u + 1625) = 1 ∧
    cfLen ((2048 * u + 3234) ^ 2) ((1024 * u + 1625) ^ 2) = 2 * cfLen (2048 * u + 3234) (1024 * u + 1625) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 100) (by omega) (a' := 1024 * u + 1609) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 1024 * u + 1625) (by ring) s4
  have s6 := prepend_eq (1) (by omega) (a' := 2048 * u + 3234) (by ring) s5
  have q0 := terminal (2) (by omega)
  have q1 := prepend_eq (5) (by omega) (a' := 11) (by ring) q0
  have q2 := prepend_eq (5) (by omega) (a' := 57) (by ring) q1
  have q3 := prepend_eq (3) (by omega) (a' := 182) (by ring) q2
  have q4 := prepend_eq (2) (by omega) (a' := 421) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 1024) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1445) (by ring) q5
  have q7 := prepend_eq (5) (by omega) (a' := 5120 * u + 8249) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 6144 * u + 9694) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := 29696 * u + 47025) (by ring) q8
  have q10 := prepend_eq (2) (by omega) (a' := 65536 * u + 103744) (by ring) q9
  have q11 := prepend_eq (16 * u + 24) (by omega) (a' := 1048576 * u ^ 2 + 3262464 * u + 2536881) (by ring) q10
  have q12 := prepend_eq (1) (by omega) (a' := (1024 * u + 1625) ^ 2) (by ring) q11
  have q13 := prepend_eq (3) (by omega) (a' := (2048 * u + 3234) ^ 2) (by ring) q12
  exact ⟨by omega, by omega, s6.2.2.1, by rw [s6.2.2.2, q13.2.2.2]⟩

private lemma family_1194 (u : ℕ) :
    1 ≤ (1024 * u + 1629) ∧ (1024 * u + 1629) ≤ (2048 * u + 3242) ∧
    Nat.gcd (2048 * u + 3242) (1024 * u + 1629) = 1 ∧
    cfLen ((2048 * u + 3242) ^ 2) ((1024 * u + 1629) ^ 2) = 2 * cfLen (2048 * u + 3242) (1024 * u + 1629) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend_eq (4) (by omega) (a' := 13) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 100) (by omega) (a' := 1024 * u + 1613) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1629) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 3242) (by ring) s4
  have q0 := terminal (26) (by omega)
  have q1 := prepend_eq (3) (by omega) (a' := 79) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 105) (by ring) q1
  have q3 := prepend_eq (9) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1129) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 2048 * u + 3282) (by ring) q4
  have q6 := prepend_eq (15) (by omega) (a' := 31744 * u + 50359) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 33792 * u + 53641) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 65536 * u + 104000) (by ring) q7
  have q9 := prepend_eq (16 * u + 24) (by omega) (a' := 1048576 * u ^ 2 + 3270656 * u + 2549641) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1629) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 3242) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1218 (u : ℕ) :
    1 ≤ (1024 * u + 1625) ∧ (1024 * u + 1625) ≤ (2048 * u + 3266) ∧
    Nat.gcd (2048 * u + 3266) (1024 * u + 1625) = 1 ∧
    cfLen ((2048 * u + 3266) ^ 2) ((1024 * u + 1625) ^ 2) = 2 * cfLen (2048 * u + 3266) (1024 * u + 1625) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 101) (by omega) (a' := 1024 * u + 1625) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 2048 * u + 3266) (by ring) s4
  have q0 := terminal (2) (by omega)
  have q1 := prepend_eq (2) (by omega) (a' := 5) (by ring) q0
  have q2 := prepend_eq (3) (by omega) (a' := 17) (by ring) q1
  have q3 := prepend_eq (5) (by omega) (a' := 90) (by ring) q2
  have q4 := prepend_eq (5) (by omega) (a' := 467) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 557) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q5
  have q7 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1581) (by ring) q6
  have q8 := prepend_eq (21) (by omega) (a' := 21504 * u + 34225) (by ring) q7
  have q9 := prepend_eq (3) (by omega) (a' := 65536 * u + 104256) (by ring) q8
  have q10 := prepend_eq (16 * u + 25) (by omega) (a' := (1024 * u + 1625) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (2048 * u + 3266) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1322 (u : ℕ) :
    1 ≤ (1024 * u + 1693) ∧ (1024 * u + 1693) ≤ (2048 * u + 3370) ∧
    Nat.gcd (2048 * u + 3370) (1024 * u + 1693) = 1 ∧
    cfLen ((2048 * u + 3370) ^ 2) ((1024 * u + 1693) ^ 2) = 2 * cfLen (2048 * u + 3370) (1024 * u + 1693) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend_eq (4) (by omega) (a' := 13) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 104) (by omega) (a' := 1024 * u + 1677) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1693) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 3370) (by ring) s4
  have q0 := terminal (9) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 10) (by ring) q0
  have q2 := prepend_eq (16) (by omega) (a' := 169) (by ring) q1
  have q3 := prepend_eq (6) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1193) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 2048 * u + 3410) (by ring) q4
  have q6 := prepend_eq (15) (by omega) (a' := 31744 * u + 52343) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 33792 * u + 55753) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 65536 * u + 108096) (by ring) q7
  have q9 := prepend_eq (16 * u + 25) (by omega) (a' := 1048576 * u ^ 2 + 3401728 * u + 2758153) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1693) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 3370) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1514 (u : ℕ) :
    1 ≤ (1024 * u + 2813) ∧ (1024 * u + 2813) ≤ (2048 * u + 5610) ∧
    Nat.gcd (2048 * u + 5610) (1024 * u + 2813) = 1 ∧
    cfLen ((2048 * u + 5610) ^ 2) ((1024 * u + 2813) ^ 2) = 2 * cfLen (2048 * u + 5610) (1024 * u + 2813) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend_eq (4) (by omega) (a' := 13) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 174) (by omega) (a' := 1024 * u + 2797) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 2813) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 5610) (by ring) s4
  have q0 := terminal (5) (by omega)
  have q1 := prepend_eq (6) (by omega) (a' := 31) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 36) (by ring) q1
  have q3 := prepend_eq (6) (by omega) (a' := 247) (by ring) q2
  have q4 := prepend_eq (3) (by omega) (a' := 777) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1801) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 1024 * u + 2825) (by ring) q6
  have q8 := prepend_eq (63) (by omega) (a' := 65536 * u + 179776) (by ring) q7
  have q9 := prepend_eq (16 * u + 43) (by omega) (a' := 1048576 * u ^ 2 + 5695488 * u + 7733193) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 2813) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 5610) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1538 (u : ℕ) :
    1 ≤ (1024 * u + 1785) ∧ (1024 * u + 1785) ≤ (2048 * u + 3586) ∧
    Nat.gcd (2048 * u + 3586) (1024 * u + 1785) = 1 ∧
    cfLen ((2048 * u + 3586) ^ 2) ((1024 * u + 1785) ^ 2) = 2 * cfLen (2048 * u + 3586) (1024 * u + 1785) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 111) (by omega) (a' := 1024 * u + 1785) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 2048 * u + 3586) (by ring) s4
  have q0 := terminal (204) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 205) (by ring) q0
  have q2 := prepend_eq (4) (by omega) (a' := 1024) (by ring) q1
  have q3 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1229) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 1024 * u + 2253) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 2048 * u + 3482) (by ring) q4
  have q6 := prepend_eq (4) (by omega) (a' := 9216 * u + 16181) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 11264 * u + 19663) (by ring) q6
  have q8 := prepend_eq (4) (by omega) (a' := 54272 * u + 94833) (by ring) q7
  have q9 := prepend_eq (1) (by omega) (a' := 65536 * u + 114496) (by ring) q8
  have q10 := prepend_eq (16 * u + 27) (by omega) (a' := (1024 * u + 1785) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (2048 * u + 3586) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1730 (u : ℕ) :
    1 ≤ (1024 * u + 1881) ∧ (1024 * u + 1881) ≤ (2048 * u + 3778) ∧
    Nat.gcd (2048 * u + 3778) (1024 * u + 1881) = 1 ∧
    cfLen ((2048 * u + 3778) ^ 2) ((1024 * u + 1881) ^ 2) = 2 * cfLen (2048 * u + 3778) (1024 * u + 1881) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 9) (by ring) s1
  have s3 := prepend_eq (1) (by omega) (a' := 16) (by ring) s2
  have s4 := prepend_eq (64 * u + 117) (by omega) (a' := 1024 * u + 1881) (by ring) s3
  have s5 := prepend_eq (2) (by omega) (a' := 2048 * u + 3778) (by ring) s4
  have q0 := terminal (6) (by omega)
  have q1 := prepend_eq (4) (by omega) (a' := 25) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 31) (by ring) q1
  have q3 := prepend_eq (5) (by omega) (a' := 180) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 211) (by ring) q3
  have q5 := prepend_eq (3) (by omega) (a' := 813) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q5
  have q7 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1837) (by ring) q6
  have q8 := prepend_eq (21) (by omega) (a' := 21504 * u + 39601) (by ring) q7
  have q9 := prepend_eq (3) (by omega) (a' := 65536 * u + 120640) (by ring) q8
  have q10 := prepend_eq (16 * u + 29) (by omega) (a' := (1024 * u + 1881) ^ 2) (by ring) q9
  have q11 := prepend_eq (4) (by omega) (a' := (2048 * u + 3778) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1802 (u : ℕ) :
    1 ≤ (1024 * u + 1917) ∧ (1024 * u + 1917) ≤ (2048 * u + 3850) ∧
    Nat.gcd (2048 * u + 3850) (1024 * u + 1917) = 1 ∧
    cfLen ((2048 * u + 3850) ^ 2) ((1024 * u + 1917) ^ 2) = 2 * cfLen (2048 * u + 3850) (1024 * u + 1917) := by
  have s0 := terminal (3) (by omega)
  have s1 := prepend_eq (4) (by omega) (a' := 13) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 119) (by omega) (a' := 1024 * u + 1917) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 2048 * u + 3850) (by ring) s3
  have q0 := terminal (4) (by omega)
  have q1 := prepend_eq (4) (by omega) (a' := 17) (by ring) q0
  have q2 := prepend_eq (60) (by omega) (a' := 1024) (by ring) q1
  have q3 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1041) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 1024 * u + 2065) (by ring) q3
  have q5 := prepend_eq (6) (by omega) (a' := 7168 * u + 13431) (by ring) q4
  have q6 := prepend_eq (8) (by omega) (a' := 58368 * u + 109513) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 65536 * u + 122944) (by ring) q6
  have q8 := prepend_eq (16 * u + 29) (by omega) (a' := (1024 * u + 1917) ^ 2) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := (2048 * u + 3850) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_38 (u : ℕ) :
    1 ≤ (1024 * u + 2059) ∧ (1024 * u + 2059) ≤ (2048 * u + 4134) ∧
    Nat.gcd (2048 * u + 4134) (1024 * u + 2059) = 1 ∧
    cfLen ((2048 * u + 4134) ^ 2) ((1024 * u + 2059) ^ 2) = 2 * cfLen (2048 * u + 4134) (1024 * u + 2059) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (2) (by omega) (a' := 11) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 128) (by omega) (a' := 1024 * u + 2059) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 2048 * u + 4134) (by ring) s3
  have q0 := terminal (8) (by omega)
  have q1 := prepend_eq (15) (by omega) (a' := 121) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 129) (by ring) q1
  have q3 := prepend_eq (6) (by omega) (a' := 895) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1919) (by ring) q4
  have q6 := prepend_eq (7) (by omega) (a' := 7168 * u + 14457) (by ring) q5
  have q7 := prepend_eq (9) (by omega) (a' := 65536 * u + 132032) (by ring) q6
  have q8 := prepend_eq (16 * u + 32) (by omega) (a' := (1024 * u + 2059) ^ 2) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := (2048 * u + 4134) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_166 (u : ℕ) :
    1 ≤ (1024 * u + 2123) ∧ (1024 * u + 2123) ≤ (2048 * u + 4262) ∧
    Nat.gcd (2048 * u + 4262) (1024 * u + 2123) = 1 ∧
    cfLen ((2048 * u + 4262) ^ 2) ((1024 * u + 2123) ^ 2) = 2 * cfLen (2048 * u + 4262) (1024 * u + 2123) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (2) (by omega) (a' := 11) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 132) (by omega) (a' := 1024 * u + 2123) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 2048 * u + 4262) (by ring) s3
  have q0 := terminal (16) (by omega)
  have q1 := prepend_eq (3) (by omega) (a' := 49) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 65) (by ring) q1
  have q3 := prepend_eq (14) (by omega) (a' := 959) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1983) (by ring) q4
  have q6 := prepend_eq (7) (by omega) (a' := 7168 * u + 14905) (by ring) q5
  have q7 := prepend_eq (9) (by omega) (a' := 65536 * u + 136128) (by ring) q6
  have q8 := prepend_eq (16 * u + 33) (by omega) (a' := (1024 * u + 2123) ^ 2) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := (2048 * u + 4262) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_358 (u : ℕ) :
    1 ≤ (1024 * u + 1211) ∧ (1024 * u + 1211) ≤ (2048 * u + 2406) ∧
    Nat.gcd (2048 * u + 2406) (1024 * u + 1211) = 1 ∧
    cfLen ((2048 * u + 2406) ^ 2) ((1024 * u + 1211) ^ 2) = 2 * cfLen (2048 * u + 2406) (1024 * u + 1211) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (2) (by omega) (a' := 11) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 74) (by omega) (a' := 1024 * u + 1195) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1211) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 2406) (by ring) s4
  have q0 := terminal (4) (by omega)
  have q1 := prepend_eq (2) (by omega) (a' := 9) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 13) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 22) (by ring) q2
  have q4 := prepend_eq (7) (by omega) (a' := 167) (by ring) q3
  have q5 := prepend_eq (6) (by omega) (a' := 1024) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1191) (by ring) q5
  have q7 := prepend_eq (63) (by omega) (a' := 64512 * u + 76057) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 65536 * u + 77248) (by ring) q7
  have q9 := prepend_eq (16 * u + 17) (by omega) (a' := 1048576 * u ^ 2 + 2414592 * u + 1389273) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1211) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 2406) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_390 (u : ℕ) :
    1 ≤ (1024 * u + 2251) ∧ (1024 * u + 2251) ≤ (2048 * u + 4486) ∧
    Nat.gcd (2048 * u + 4486) (1024 * u + 2251) = 1 ∧
    cfLen ((2048 * u + 4486) ^ 2) ((1024 * u + 2251) ^ 2) = 2 * cfLen (2048 * u + 4486) (1024 * u + 2251) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (2) (by omega) (a' := 11) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 139) (by omega) (a' := 1024 * u + 2235) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 2251) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 4486) (by ring) s4
  have q0 := terminal (2) (by omega)
  have q1 := prepend_eq (36) (by omega) (a' := 73) (by ring) q0
  have q2 := prepend_eq (13) (by omega) (a' := 951) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1975) (by ring) q3
  have q5 := prepend_eq (3) (by omega) (a' := 3072 * u + 6949) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 4096 * u + 8924) (by ring) q5
  have q7 := prepend_eq (3) (by omega) (a' := 15360 * u + 33721) (by ring) q6
  have q8 := prepend_eq (4) (by omega) (a' := 65536 * u + 143808) (by ring) q7
  have q9 := prepend_eq (16 * u + 34) (by omega) (a' := 1048576 * u ^ 2 + 4544512 * u + 4923193) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 2251) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 4486) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_486 (u : ℕ) :
    1 ≤ (1024 * u + 1275) ∧ (1024 * u + 1275) ≤ (2048 * u + 2534) ∧
    Nat.gcd (2048 * u + 2534) (1024 * u + 1275) = 1 ∧
    cfLen ((2048 * u + 2534) ^ 2) ((1024 * u + 1275) ^ 2) = 2 * cfLen (2048 * u + 2534) (1024 * u + 1275) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (2) (by omega) (a' := 11) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 78) (by omega) (a' := 1024 * u + 1259) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1275) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 2534) (by ring) s4
  have q0 := terminal (3) (by omega)
  have q1 := prepend_eq (2) (by omega) (a' := 7) (by ring) q0
  have q2 := prepend_eq (4) (by omega) (a' := 31) (by ring) q1
  have q3 := prepend_eq (3) (by omega) (a' := 100) (by ring) q2
  have q4 := prepend_eq (2) (by omega) (a' := 231) (by ring) q3
  have q5 := prepend_eq (4) (by omega) (a' := 1024) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1255) (by ring) q5
  have q7 := prepend_eq (63) (by omega) (a' := 64512 * u + 80089) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 65536 * u + 81344) (by ring) q7
  have q9 := prepend_eq (16 * u + 18) (by omega) (a' := 1048576 * u ^ 2 + 2545664 * u + 1544281) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1275) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 2534) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_614 (u : ℕ) :
    1 ≤ (1024 * u + 1339) ∧ (1024 * u + 1339) ≤ (2048 * u + 2662) ∧
    Nat.gcd (2048 * u + 2662) (1024 * u + 1339) = 1 ∧
    cfLen ((2048 * u + 2662) ^ 2) ((1024 * u + 1339) ^ 2) = 2 * cfLen (2048 * u + 2662) (1024 * u + 1339) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (2) (by omega) (a' := 11) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 82) (by omega) (a' := 1024 * u + 1323) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1339) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 2662) (by ring) s4
  have q0 := terminal (2) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 3) (by ring) q0
  have q2 := prepend_eq (5) (by omega) (a' := 17) (by ring) q1
  have q3 := prepend_eq (8) (by omega) (a' := 139) (by ring) q2
  have q4 := prepend_eq (2) (by omega) (a' := 295) (by ring) q3
  have q5 := prepend_eq (3) (by omega) (a' := 1024) (by ring) q4
  have q6 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1319) (by ring) q5
  have q7 := prepend_eq (63) (by omega) (a' := 64512 * u + 84121) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 65536 * u + 85440) (by ring) q7
  have q9 := prepend_eq (16 * u + 19) (by omega) (a' := 1048576 * u ^ 2 + 2676736 * u + 1707481) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1339) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 2662) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1542 (u : ℕ) :
    1 ≤ (1024 * u + 1803) ∧ (1024 * u + 1803) ≤ (2048 * u + 3590) ∧
    Nat.gcd (2048 * u + 3590) (1024 * u + 1803) = 1 ∧
    cfLen ((2048 * u + 3590) ^ 2) ((1024 * u + 1803) ^ 2) = 2 * cfLen (2048 * u + 3590) (1024 * u + 1803) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (2) (by omega) (a' := 11) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 111) (by omega) (a' := 1024 * u + 1787) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1803) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 3590) (by ring) s4
  have q0 := terminal (17) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 18) (by ring) q0
  have q2 := prepend_eq (27) (by omega) (a' := 503) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1527) (by ring) q3
  have q5 := prepend_eq (3) (by omega) (a' := 3072 * u + 5605) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 4096 * u + 7132) (by ring) q5
  have q7 := prepend_eq (3) (by omega) (a' := 15360 * u + 27001) (by ring) q6
  have q8 := prepend_eq (4) (by omega) (a' := 65536 * u + 115136) (by ring) q7
  have q9 := prepend_eq (16 * u + 27) (by omega) (a' := 1048576 * u ^ 2 + 3627008 * u + 3135673) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1803) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 3590) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1830 (u : ℕ) :
    1 ≤ (1024 * u + 1931) ∧ (1024 * u + 1931) ≤ (2048 * u + 3878) ∧
    Nat.gcd (2048 * u + 3878) (1024 * u + 1931) = 1 ∧
    cfLen ((2048 * u + 3878) ^ 2) ((1024 * u + 1931) ^ 2) = 2 * cfLen (2048 * u + 3878) (1024 * u + 1931) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (2) (by omega) (a' := 11) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 120) (by omega) (a' := 1024 * u + 1931) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 2048 * u + 3878) (by ring) s3
  have q0 := terminal (4) (by omega)
  have q1 := prepend_eq (63) (by omega) (a' := 253) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 257) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 767) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1791) (by ring) q4
  have q6 := prepend_eq (7) (by omega) (a' := 7168 * u + 13561) (by ring) q5
  have q7 := prepend_eq (9) (by omega) (a' := 65536 * u + 123840) (by ring) q6
  have q8 := prepend_eq (16 * u + 30) (by omega) (a' := (1024 * u + 1931) ^ 2) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := (2048 * u + 3878) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_1958 (u : ℕ) :
    1 ≤ (1024 * u + 2011) ∧ (1024 * u + 2011) ≤ (2048 * u + 4006) ∧
    Nat.gcd (2048 * u + 4006) (1024 * u + 2011) = 1 ∧
    cfLen ((2048 * u + 4006) ^ 2) ((1024 * u + 2011) ^ 2) = 2 * cfLen (2048 * u + 4006) (1024 * u + 2011) := by
  have s0 := terminal (5) (by omega)
  have s1 := prepend_eq (2) (by omega) (a' := 11) (by ring) s0
  have s2 := prepend_eq (1) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 124) (by omega) (a' := 1024 * u + 1995) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 2011) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 4006) (by ring) s4
  have q0 := terminal (113) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 114) (by ring) q0
  have q2 := prepend_eq (3) (by omega) (a' := 455) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1479) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 1024 * u + 2503) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 2048 * u + 3982) (by ring) q5
  have q7 := prepend_eq (15) (by omega) (a' := 31744 * u + 62233) (by ring) q6
  have q8 := prepend_eq (2) (by omega) (a' := 65536 * u + 128448) (by ring) q7
  have q9 := prepend_eq (16 * u + 30) (by omega) (a' := 1048576 * u ^ 2 + 4052992 * u + 3915673) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 2011) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 4006) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_158 (u : ℕ) :
    1 ≤ (1024 * u + 2119) ∧ (1024 * u + 2119) ≤ (2048 * u + 4254) ∧
    Nat.gcd (2048 * u + 4254) (1024 * u + 2119) = 1 ∧
    cfLen ((2048 * u + 4254) ^ 2) ((1024 * u + 2119) ^ 2) = 2 * cfLen (2048 * u + 4254) (1024 * u + 2119) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 132) (by omega) (a' := 1024 * u + 2119) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 2048 * u + 4254) (by ring) s3
  have q0 := terminal (20) (by omega)
  have q1 := prepend_eq (12) (by omega) (a' := 241) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 261) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 763) (by ring) q2
  have q4 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1787) (by ring) q4
  have q6 := prepend_eq (3) (by omega) (a' := 3072 * u + 6385) (by ring) q5
  have q7 := prepend_eq (21) (by omega) (a' := 65536 * u + 135872) (by ring) q6
  have q8 := prepend_eq (16 * u + 33) (by omega) (a' := (1024 * u + 2119) ^ 2) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := (2048 * u + 4254) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_478 (u : ℕ) :
    1 ≤ (1024 * u + 1271) ∧ (1024 * u + 1271) ≤ (2048 * u + 2526) ∧
    Nat.gcd (2048 * u + 2526) (1024 * u + 1271) = 1 ∧
    cfLen ((2048 * u + 2526) ^ 2) ((1024 * u + 1271) ^ 2) = 2 * cfLen (2048 * u + 2526) (1024 * u + 1271) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 78) (by omega) (a' := 1024 * u + 1255) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1271) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 2526) (by ring) s4
  have q0 := terminal (8) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 9) (by ring) q0
  have q2 := prepend_eq (3) (by omega) (a' := 35) (by ring) q1
  have q3 := prepend_eq (29) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1059) (by ring) q3
  have q5 := prepend_eq (4) (by omega) (a' := 4096 * u + 5260) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 5120 * u + 6319) (by ring) q5
  have q7 := prepend_eq (11) (by omega) (a' := 60416 * u + 74769) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 65536 * u + 81088) (by ring) q7
  have q9 := prepend_eq (16 * u + 18) (by omega) (a' := 1048576 * u ^ 2 + 2537472 * u + 1534353) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1271) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 2526) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_510 (u : ℕ) :
    1 ≤ (1024 * u + 2311) ∧ (1024 * u + 2311) ≤ (2048 * u + 4606) ∧
    Nat.gcd (2048 * u + 4606) (1024 * u + 2311) = 1 ∧
    cfLen ((2048 * u + 4606) ^ 2) ((1024 * u + 2311) ^ 2) = 2 * cfLen (2048 * u + 4606) (1024 * u + 2311) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 143) (by omega) (a' := 1024 * u + 2295) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 2311) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 4606) (by ring) s4
  have q0 := terminal (204) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 205) (by ring) q0
  have q2 := prepend_eq (3) (by omega) (a' := 819) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1843) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 2048 * u + 4710) (by ring) q4
  have q6 := prepend_eq (4) (by omega) (a' := 9216 * u + 20683) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 11264 * u + 25393) (by ring) q6
  have q8 := prepend_eq (5) (by omega) (a' := 65536 * u + 147648) (by ring) q7
  have q9 := prepend_eq (16 * u + 35) (by omega) (a' := 1048576 * u ^ 2 + 4667392 * u + 5193073) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 2311) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 4606) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1022 (u : ℕ) :
    1 ≤ (1024 * u + 1543) ∧ (1024 * u + 1543) ≤ (2048 * u + 3070) ∧
    Nat.gcd (2048 * u + 3070) (1024 * u + 1543) = 1 ∧
    cfLen ((2048 * u + 3070) ^ 2) ((1024 * u + 1543) ^ 2) = 2 * cfLen (2048 * u + 3070) (1024 * u + 1543) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 95) (by omega) (a' := 1024 * u + 1527) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1543) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 3070) (by ring) s4
  have q0 := terminal (3) (by omega)
  have q1 := prepend_eq (1) (by omega) (a' := 4) (by ring) q0
  have q2 := prepend_eq (12) (by omega) (a' := 51) (by ring) q1
  have q3 := prepend_eq (20) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1075) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 2048 * u + 3174) (by ring) q4
  have q6 := prepend_eq (4) (by omega) (a' := 9216 * u + 13771) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 11264 * u + 16945) (by ring) q6
  have q8 := prepend_eq (5) (by omega) (a' := 65536 * u + 98496) (by ring) q7
  have q9 := prepend_eq (16 * u + 23) (by omega) (a' := 1048576 * u ^ 2 + 3094528 * u + 2282353) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1543) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 3070) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1374 (u : ℕ) :
    1 ≤ (1024 * u + 1719) ∧ (1024 * u + 1719) ≤ (2048 * u + 3422) ∧
    Nat.gcd (2048 * u + 3422) (1024 * u + 1719) = 1 ∧
    cfLen ((2048 * u + 3422) ^ 2) ((1024 * u + 1719) ^ 2) = 2 * cfLen (2048 * u + 3422) (1024 * u + 1719) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 106) (by omega) (a' := 1024 * u + 1703) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1719) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 3422) (by ring) s4
  have q0 := terminal (19) (by omega)
  have q1 := prepend_eq (3) (by omega) (a' := 58) (by ring) q0
  have q2 := prepend_eq (8) (by omega) (a' := 483) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1507) (by ring) q3
  have q5 := prepend_eq (4) (by omega) (a' := 4096 * u + 7052) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 5120 * u + 8559) (by ring) q5
  have q7 := prepend_eq (11) (by omega) (a' := 60416 * u + 101201) (by ring) q6
  have q8 := prepend_eq (1) (by omega) (a' := 65536 * u + 109760) (by ring) q7
  have q9 := prepend_eq (16 * u + 25) (by omega) (a' := 1048576 * u ^ 2 + 3454976 * u + 2845201) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1719) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 3422) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1438 (u : ℕ) :
    1 ≤ (1024 * u + 1751) ∧ (1024 * u + 1751) ≤ (2048 * u + 3486) ∧
    Nat.gcd (2048 * u + 3486) (1024 * u + 1751) = 1 ∧
    cfLen ((2048 * u + 3486) ^ 2) ((1024 * u + 1751) ^ 2) = 2 * cfLen (2048 * u + 3486) (1024 * u + 1751) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 108) (by omega) (a' := 1024 * u + 1735) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1751) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 3486) (by ring) s4
  have q0 := terminal (3) (by omega)
  have q1 := prepend_eq (341) (by omega) (a' := 1024) (by ring) q0
  have q2 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1027) (by ring) q1
  have q3 := prepend_eq (1) (by omega) (a' := 1024 * u + 2051) (by ring) q2
  have q4 := prepend_eq (2) (by omega) (a' := 3072 * u + 5129) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 7168 * u + 12309) (by ring) q4
  have q6 := prepend_eq (1) (by omega) (a' := 10240 * u + 17438) (by ring) q5
  have q7 := prepend_eq (2) (by omega) (a' := 27648 * u + 47185) (by ring) q6
  have q8 := prepend_eq (2) (by omega) (a' := 65536 * u + 111808) (by ring) q7
  have q9 := prepend_eq (16 * u + 26) (by omega) (a' := 1048576 * u ^ 2 + 3520512 * u + 2954193) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1751) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 3486) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma family_1534 (u : ℕ) :
    1 ≤ (1024 * u + 1783) ∧ (1024 * u + 1783) ≤ (2048 * u + 3582) ∧
    Nat.gcd (2048 * u + 3582) (1024 * u + 1783) = 1 ∧
    cfLen ((2048 * u + 3582) ^ 2) ((1024 * u + 1783) ^ 2) = 2 * cfLen (2048 * u + 3582) (1024 * u + 1783) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 111) (by omega) (a' := 1024 * u + 1783) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 2048 * u + 3582) (by ring) s3
  have q0 := terminal (341) (by omega)
  have q1 := prepend_eq (2) (by omega) (a' := 683) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 1024) (by ring) q1
  have q3 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1707) (by ring) q2
  have q4 := prepend_eq (12) (by omega) (a' := 12288 * u + 21508) (by ring) q3
  have q5 := prepend_eq (1) (by omega) (a' := 13312 * u + 23215) (by ring) q4
  have q6 := prepend_eq (3) (by omega) (a' := 52224 * u + 91153) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 65536 * u + 114368) (by ring) q6
  have q8 := prepend_eq (16 * u + 27) (by omega) (a' := (1024 * u + 1783) ^ 2) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := (2048 * u + 3582) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_1694 (u : ℕ) :
    1 ≤ (1024 * u + 1863) ∧ (1024 * u + 1863) ≤ (2048 * u + 3742) ∧
    Nat.gcd (2048 * u + 3742) (1024 * u + 1863) = 1 ∧
    cfLen ((2048 * u + 3742) ^ 2) ((1024 * u + 1863) ^ 2) = 2 * cfLen (2048 * u + 3742) (1024 * u + 1863) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 116) (by omega) (a' := 1024 * u + 1863) (by ring) s2
  have s4 := prepend_eq (2) (by omega) (a' := 2048 * u + 3742) (by ring) s3
  have q0 := terminal (3) (by omega)
  have q1 := prepend_eq (2) (by omega) (a' := 7) (by ring) q0
  have q2 := prepend_eq (1) (by omega) (a' := 10) (by ring) q1
  have q3 := prepend_eq (50) (by omega) (a' := 507) (by ring) q2
  have q4 := prepend_eq (2) (by omega) (a' := 1024) (by ring) q3
  have q5 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1531) (by ring) q4
  have q6 := prepend_eq (3) (by omega) (a' := 3072 * u + 5617) (by ring) q5
  have q7 := prepend_eq (21) (by omega) (a' := 65536 * u + 119488) (by ring) q6
  have q8 := prepend_eq (16 * u + 29) (by omega) (a' := (1024 * u + 1863) ^ 2) (by ring) q7
  have q9 := prepend_eq (4) (by omega) (a' := (2048 * u + 3742) ^ 2) (by ring) q8
  exact ⟨by omega, by omega, s4.2.2.1, by rw [s4.2.2.2, q9.2.2.2]⟩

private lemma family_1918 (u : ℕ) :
    1 ≤ (1024 * u + 1991) ∧ (1024 * u + 1991) ≤ (2048 * u + 3966) ∧
    Nat.gcd (2048 * u + 3966) (1024 * u + 1991) = 1 ∧
    cfLen ((2048 * u + 3966) ^ 2) ((1024 * u + 1991) ^ 2) = 2 * cfLen (2048 * u + 3966) (1024 * u + 1991) := by
  have s0 := terminal (2) (by omega)
  have s1 := prepend_eq (3) (by omega) (a' := 7) (by ring) s0
  have s2 := prepend_eq (2) (by omega) (a' := 16) (by ring) s1
  have s3 := prepend_eq (64 * u + 123) (by omega) (a' := 1024 * u + 1975) (by ring) s2
  have s4 := prepend_eq (1) (by omega) (a' := 1024 * u + 1991) (by ring) s3
  have s5 := prepend_eq (1) (by omega) (a' := 2048 * u + 3966) (by ring) s4
  have q0 := terminal (5) (by omega)
  have q1 := prepend_eq (5) (by omega) (a' := 26) (by ring) q0
  have q2 := prepend_eq (19) (by omega) (a' := 499) (by ring) q1
  have q3 := prepend_eq (2) (by omega) (a' := 1024) (by ring) q2
  have q4 := prepend_eq (u + 1) (by omega) (a' := 1024 * u + 1523) (by ring) q3
  have q5 := prepend_eq (2) (by omega) (a' := 2048 * u + 4070) (by ring) q4
  have q6 := prepend_eq (4) (by omega) (a' := 9216 * u + 17803) (by ring) q5
  have q7 := prepend_eq (1) (by omega) (a' := 11264 * u + 21873) (by ring) q6
  have q8 := prepend_eq (5) (by omega) (a' := 65536 * u + 127168) (by ring) q7
  have q9 := prepend_eq (16 * u + 30) (by omega) (a' := 1048576 * u ^ 2 + 4012032 * u + 3836913) (by ring) q8
  have q10 := prepend_eq (1) (by omega) (a' := (1024 * u + 1991) ^ 2) (by ring) q9
  have q11 := prepend_eq (3) (by omega) (a' := (2048 * u + 3966) ^ 2) (by ring) q10
  exact ⟨by omega, by omega, s5.2.2.1, by rw [s5.2.2.2, q11.2.2.2]⟩

private lemma solve_10 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 10) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h2058 : n = 2058
  · subst h2058; exact witness_2058
  have heq : n = 2048 * ((n - 4106) / 2048) + 4106 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4106) / 2048) + 2045, family_10 ((n - 4106) / 2048)⟩

private lemma solve_26 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 26) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h2074 : n = 2074
  · subst h2074; exact witness_2074
  have heq : n = 2048 * ((n - 4122) / 2048) + 4122 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4122) / 2048) + 2053, family_26 ((n - 4122) / 2048)⟩

private lemma solve_274 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 274) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h274 : n = 274
  · subst h274; exact witness_274
  have heq : n = 2048 * ((n - 2322) / 2048) + 2322 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2322) / 2048) + 1169, family_274 ((n - 2322) / 2048)⟩

private lemma solve_322 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 322) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h322 : n = 322
  · subst h322; exact witness_322
  have heq : n = 2048 * ((n - 2370) / 2048) + 2370 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2370) / 2048) + 1177, family_322 ((n - 2370) / 2048)⟩

private lemma solve_354 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 354) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h354 : n = 354
  · subst h354; exact witness_354
  by_cases h2402 : n = 2402
  · subst h2402; exact witness_2402
  have heq : n = 2048 * ((n - 4450) / 2048) + 4450 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4450) / 2048) + 2233, family_354 ((n - 4450) / 2048)⟩

private lemma solve_610 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 610) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h610 : n = 610
  · subst h610; exact witness_610
  by_cases h2658 : n = 2658
  · subst h2658; exact witness_2658
  have heq : n = 2048 * ((n - 4706) / 2048) + 4706 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4706) / 2048) + 2345, family_610 ((n - 4706) / 2048)⟩

private lemma solve_650 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 650) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h650 : n = 650
  · subst h650; exact witness_650
  have heq : n = 2048 * ((n - 2698) / 2048) + 2698 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2698) / 2048) + 1357, family_650 ((n - 2698) / 2048)⟩

private lemma solve_674 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 674) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h674 : n = 674
  · subst h674; exact witness_674
  have heq : n = 2048 * ((n - 2722) / 2048) + 2722 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2722) / 2048) + 1369, family_674 ((n - 2722) / 2048)⟩

private lemma solve_762 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 762) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h762 : n = 762
  · subst h762; exact witness_762
  have heq : n = 2048 * ((n - 2810) / 2048) + 2810 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2810) / 2048) + 1413, family_762 ((n - 2810) / 2048)⟩

private lemma solve_770 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 770) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h770 : n = 770
  · subst h770; exact witness_770
  by_cases h2818 : n = 2818
  · subst h2818; exact witness_2818
  have heq : n = 2048 * ((n - 4866) / 2048) + 4866 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4866) / 2048) + 2441, family_770 ((n - 4866) / 2048)⟩

private lemma solve_890 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 890) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h890 : n = 890
  · subst h890; exact witness_890
  have heq : n = 2048 * ((n - 2938) / 2048) + 2938 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2938) / 2048) + 1477, family_890 ((n - 2938) / 2048)⟩

private lemma solve_962 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 962) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h962 : n = 962
  · subst h962; exact witness_962
  have heq : n = 2048 * ((n - 3010) / 2048) + 3010 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3010) / 2048) + 1513, family_962 ((n - 3010) / 2048)⟩

private lemma solve_1090 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1090) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1090 : n = 1090
  · subst h1090; exact witness_1090
  have heq : n = 2048 * ((n - 3138) / 2048) + 3138 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3138) / 2048) + 1577, family_1090 ((n - 3138) / 2048)⟩

private lemma solve_1122 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1122) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1122 : n = 1122
  · subst h1122; exact witness_1122
  have heq : n = 2048 * ((n - 3170) / 2048) + 3170 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3170) / 2048) + 1577, family_1122 ((n - 3170) / 2048)⟩

private lemma solve_1186 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1186) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1186 : n = 1186
  · subst h1186; exact witness_1186
  have heq : n = 2048 * ((n - 3234) / 2048) + 3234 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3234) / 2048) + 1625, family_1186 ((n - 3234) / 2048)⟩

private lemma solve_1194 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1194) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1194 : n = 1194
  · subst h1194; exact witness_1194
  have heq : n = 2048 * ((n - 3242) / 2048) + 3242 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3242) / 2048) + 1629, family_1194 ((n - 3242) / 2048)⟩

private lemma solve_1218 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1218) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1218 : n = 1218
  · subst h1218; exact witness_1218
  have heq : n = 2048 * ((n - 3266) / 2048) + 3266 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3266) / 2048) + 1625, family_1218 ((n - 3266) / 2048)⟩

private lemma solve_1322 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1322) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1322 : n = 1322
  · subst h1322; exact witness_1322
  have heq : n = 2048 * ((n - 3370) / 2048) + 3370 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3370) / 2048) + 1693, family_1322 ((n - 3370) / 2048)⟩

private lemma solve_1514 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1514) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1514 : n = 1514
  · subst h1514; exact witness_1514
  by_cases h3562 : n = 3562
  · subst h3562; exact witness_3562
  have heq : n = 2048 * ((n - 5610) / 2048) + 5610 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 5610) / 2048) + 2813, family_1514 ((n - 5610) / 2048)⟩

private lemma solve_1538 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1538) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1538 : n = 1538
  · subst h1538; exact witness_1538
  have heq : n = 2048 * ((n - 3586) / 2048) + 3586 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3586) / 2048) + 1785, family_1538 ((n - 3586) / 2048)⟩

private lemma solve_1730 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1730) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1730 : n = 1730
  · subst h1730; exact witness_1730
  have heq : n = 2048 * ((n - 3778) / 2048) + 3778 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3778) / 2048) + 1881, family_1730 ((n - 3778) / 2048)⟩

private lemma solve_1802 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1802) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1802 : n = 1802
  · subst h1802; exact witness_1802
  have heq : n = 2048 * ((n - 3850) / 2048) + 3850 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3850) / 2048) + 1917, family_1802 ((n - 3850) / 2048)⟩

private lemma solve_38 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 38) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h2086 : n = 2086
  · subst h2086; exact witness_2086
  have heq : n = 2048 * ((n - 4134) / 2048) + 4134 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4134) / 2048) + 2059, family_38 ((n - 4134) / 2048)⟩

private lemma solve_166 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 166) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h166 : n = 166
  · subst h166; exact witness_166
  by_cases h2214 : n = 2214
  · subst h2214; exact witness_2214
  have heq : n = 2048 * ((n - 4262) / 2048) + 4262 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4262) / 2048) + 2123, family_166 ((n - 4262) / 2048)⟩

private lemma solve_358 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 358) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h358 : n = 358
  · subst h358; exact witness_358
  have heq : n = 2048 * ((n - 2406) / 2048) + 2406 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2406) / 2048) + 1211, family_358 ((n - 2406) / 2048)⟩

private lemma solve_390 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 390) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h390 : n = 390
  · subst h390; exact witness_390
  by_cases h2438 : n = 2438
  · subst h2438; exact witness_2438
  have heq : n = 2048 * ((n - 4486) / 2048) + 4486 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4486) / 2048) + 2251, family_390 ((n - 4486) / 2048)⟩

private lemma solve_486 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 486) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h486 : n = 486
  · subst h486; exact witness_486
  have heq : n = 2048 * ((n - 2534) / 2048) + 2534 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2534) / 2048) + 1275, family_486 ((n - 2534) / 2048)⟩

private lemma solve_614 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 614) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h614 : n = 614
  · subst h614; exact witness_614
  have heq : n = 2048 * ((n - 2662) / 2048) + 2662 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2662) / 2048) + 1339, family_614 ((n - 2662) / 2048)⟩

private lemma solve_1542 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1542) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1542 : n = 1542
  · subst h1542; exact witness_1542
  have heq : n = 2048 * ((n - 3590) / 2048) + 3590 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3590) / 2048) + 1803, family_1542 ((n - 3590) / 2048)⟩

private lemma solve_1830 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1830) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1830 : n = 1830
  · subst h1830; exact witness_1830
  have heq : n = 2048 * ((n - 3878) / 2048) + 3878 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3878) / 2048) + 1931, family_1830 ((n - 3878) / 2048)⟩

private lemma solve_1958 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1958) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1958 : n = 1958
  · subst h1958; exact witness_1958
  have heq : n = 2048 * ((n - 4006) / 2048) + 4006 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4006) / 2048) + 2011, family_1958 ((n - 4006) / 2048)⟩

private lemma solve_158 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 158) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h158 : n = 158
  · subst h158; exact witness_158
  by_cases h2206 : n = 2206
  · subst h2206; exact witness_2206
  have heq : n = 2048 * ((n - 4254) / 2048) + 4254 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4254) / 2048) + 2119, family_158 ((n - 4254) / 2048)⟩

private lemma solve_478 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 478) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h478 : n = 478
  · subst h478; exact witness_478
  have heq : n = 2048 * ((n - 2526) / 2048) + 2526 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 2526) / 2048) + 1271, family_478 ((n - 2526) / 2048)⟩

private lemma solve_510 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 510) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h510 : n = 510
  · subst h510; exact witness_510
  by_cases h2558 : n = 2558
  · subst h2558; exact witness_2558
  have heq : n = 2048 * ((n - 4606) / 2048) + 4606 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 4606) / 2048) + 2311, family_510 ((n - 4606) / 2048)⟩

private lemma solve_1022 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1022) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1022 : n = 1022
  · subst h1022; exact witness_1022
  have heq : n = 2048 * ((n - 3070) / 2048) + 3070 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3070) / 2048) + 1543, family_1022 ((n - 3070) / 2048)⟩

private lemma solve_1374 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1374) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1374 : n = 1374
  · subst h1374; exact witness_1374
  have heq : n = 2048 * ((n - 3422) / 2048) + 3422 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3422) / 2048) + 1719, family_1374 ((n - 3422) / 2048)⟩

private lemma solve_1438 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1438) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1438 : n = 1438
  · subst h1438; exact witness_1438
  have heq : n = 2048 * ((n - 3486) / 2048) + 3486 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3486) / 2048) + 1751, family_1438 ((n - 3486) / 2048)⟩

private lemma solve_1534 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1534) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1534 : n = 1534
  · subst h1534; exact witness_1534
  have heq : n = 2048 * ((n - 3582) / 2048) + 3582 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3582) / 2048) + 1783, family_1534 ((n - 3582) / 2048)⟩

private lemma solve_1694 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1694) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1694 : n = 1694
  · subst h1694; exact witness_1694
  have heq : n = 2048 * ((n - 3742) / 2048) + 3742 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3742) / 2048) + 1863, family_1694 ((n - 3742) / 2048)⟩

private lemma solve_1918 {n : ℕ} (hn : 71 ≤ n) (hmod : n % 2048 = 1918) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  by_cases h1918 : n = 1918
  · subst h1918; exact witness_1918
  have heq : n = 2048 * ((n - 3966) / 2048) + 3966 := by omega
  rw [heq]
  exact ⟨1024 * ((n - 3966) / 2048) + 1991, family_1918 ((n - 3966) / 2048)⟩

theorem main : OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H2 := by
  intro n hn hclass
  rcases hclass with ⟨w, hw, hnw⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_10 hn hnw
  · exact solve_26 hn hnw
  · exact solve_274 hn hnw
  · exact solve_322 hn hnw
  · exact solve_354 hn hnw
  · exact solve_610 hn hnw
  · exact solve_650 hn hnw
  · exact solve_674 hn hnw
  · exact solve_762 hn hnw
  · exact solve_770 hn hnw
  · exact solve_890 hn hnw
  · exact solve_962 hn hnw
  · exact solve_1090 hn hnw
  · exact solve_1122 hn hnw
  · exact solve_1186 hn hnw
  · exact solve_1194 hn hnw
  · exact solve_1218 hn hnw
  · exact solve_1322 hn hnw
  · exact solve_1514 hn hnw
  · exact solve_1538 hn hnw
  · exact solve_1730 hn hnw
  · exact solve_1802 hn hnw
  · exact solve_38 hn hnw
  · exact solve_166 hn hnw
  · exact solve_358 hn hnw
  · exact solve_390 hn hnw
  · exact solve_486 hn hnw
  · exact solve_614 hn hnw
  · exact solve_1542 hn hnw
  · exact solve_1830 hn hnw
  · exact solve_1958 hn hnw
  · exact solve_158 hn hnw
  · exact solve_478 hn hnw
  · exact solve_510 hn hnw
  · exact solve_1022 hn hnw
  · exact solve_1374 hn hnw
  · exact solve_1438 hn hnw
  · exact solve_1534 hn hnw
  · exact solve_1694 hn hnw
  · exact solve_1918 hn hnw

end OMA.P_oeis_a336344_R1_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a336344_R1_H2_R2_H2_R1.H2 :=
  OMA.P_oeis_a336344_R1_H2_R2_H2_R1_H2.main
