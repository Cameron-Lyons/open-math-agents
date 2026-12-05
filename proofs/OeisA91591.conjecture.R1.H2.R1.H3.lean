import OMAReductions.R_OeisA91591_conjecture_R1_H2_R1

/-!
# Proof of `OeisA91591.conjecture.R1.H2.R1.H3`

For every `400 < n ≤ 450`, there exists a twin prime pair `(p, p + 2)` strictly between `n ^ 2`
and `(n + 1) ^ 2`.

We construct a kernel-checked primality criterion `isPrimeB` valid for all `m < 457 ^ 2 = 208849`
using the 87 primes below `457` (themselves certified against the 8 primes below `23`, since
`23 ^ 2 = 529 > 457`), and verify 50 explicit twin-prime witnesses for `n = 401, ..., 450`.
-/

namespace OMA.Proof_OeisA91591_conjecture_R1_H2_R1_H3

private def tinyPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
   379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449]

private def twinWitnesses : List ℕ :=
  [160877, 161639, 162527, 163307, 164147, 164837, 165701, 166601, 167309, 168449,
   169007, 169751, 170759, 171401, 172421, 173189, 174017, 174761, 175631, 176417,
   177431, 178091, 178931, 179819, 180749, 181499, 182339, 183299, 184187, 184901,
   185819, 186647, 187631, 188831, 189251, 190367, 191141, 192191, 192887, 193601,
   194681, 195539, 196277, 197159, 198221, 198941, 199811, 200867, 201767, 202637]

private lemma twinWitnesses_length : twinWitnesses.length = 50 := rfl

private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))

private lemma prime_lt_457_mem {p : ℕ} (hp : p.Prime) (hlt : p < 457) : p ∈ smallPrimes := by
  have hcheck : ∀ k : Fin 457, 2 ≤ k.val →
      (∀ d ∈ tinyPrimes, d < k.val → k.val % d ≠ 0) → k.val ∈ smallPrimes := by decide +kernel
  refine hcheck ⟨p, hlt⟩ hp.two_le (fun d hd hlt' hmod => ?_)
  have hd2 : 2 ≤ d := by
    have hall : ∀ x ∈ tinyPrimes, 2 ≤ x := by decide
    exact hall d hd
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
  · omega
  · dsimp at hlt'; omega

private lemma isPrimeB_sound {m : ℕ} (hlt : m < 208849) (h : isPrimeB m = true) : m.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnot
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hle : m.minFac ≤ m := Nat.minFac_le (by omega)
  have hlt_m : m.minFac < m := lt_of_le_of_ne hle (fun heq => hnot (heq ▸ hp))
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnot
  have hlt457 : m.minFac < 457 := by nlinarith
  have hmem : m.minFac ∈ smallPrimes := prime_lt_457_mem hp hlt457
  rcases hall m.minFac hmem with hge | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

end OMA.Proof_OeisA91591_conjecture_R1_H2_R1_H3

open OMA.Proof_OeisA91591_conjecture_R1_H2_R1_H3

theorem OMA.solution : OMA.R_OeisA91591_conjecture_R1_H2_R1.H3 := by
  intro n hlo hhi
  have hcert : ∀ j : Fin 50,
      let m := 401 + j.val
      let p := twinWitnesses[j.val]'(by rw [twinWitnesses_length]; exact j.isLt)
      m ^ 2 < p ∧ p + 2 < (m + 1) ^ 2 ∧ p + 2 < 208849 ∧
      isPrimeB p = true ∧ isPrimeB (p + 2) = true := by decide +kernel
  let j : Fin 50 := ⟨n - 401, by omega⟩
  have hm_eq : 401 + j.val = n := by dsimp [j]; omega
  obtain ⟨h1, h2, h3, hp1, hp2⟩ := hcert j
  rw [hm_eq] at h1 h2
  refine ⟨twinWitnesses[j.val]'(by rw [twinWitnesses_length]; exact j.isLt), h1,
    ⟨isPrimeB_sound (by omega) hp1, isPrimeB_sound h3 hp2⟩, h2⟩
