import OMAReductions.R_oeis_a261301_R1
import Mathlib

/-!
# Zeros of A261301 through index 10000000

Source: https://oeis.org/A261301
Credit: M. F. Hasler (sequence entry), Benoit Cloitre (conjecture),
@goldjoshua81-dev (finite-range reduction), @Cameron-Lyons (proof).

Zeta (@joaonevess) previously verified the range through 3000 in
https://github.com/lefttosolve2/open-math-agents/pull/147544.
The present certificate extends the range to 10000000 via M. F. Hasler's
unit-decrement acceleration. Every skipped interval is certified by the prime
factors of the invariant, and each exceptional transition uses the original recurrence.
-/

namespace ZeroCheck261301

open OMA.S_oeis_a261301

private def Verified (lo hi x y : ℕ) : Prop :=
  a lo = x → a hi = y ∧ ∀ i, lo ≤ i → i < hi → a i = 0 → (i).Prime

private lemma join {lo mid hi x y z : ℕ}
    (first : Verified lo mid x y) (second : Verified mid hi y z) : Verified lo hi x z := by
  intro hstart
  obtain ⟨hmid, left⟩ := first hstart
  obtain ⟨hend, right⟩ := second hmid
  refine ⟨hend, fun i hlo hhi hz => ?_⟩
  by_cases h : i < mid
  · exact left i hlo h hz
  · exact right i (by omega) hhi hz

private def certified : List {p : ℕ // p.Prime} :=
  [⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩,
   ⟨7, by norm_num⟩, ⟨11, by norm_num⟩, ⟨13, by norm_num⟩,
   ⟨17, by norm_num⟩, ⟨19, by norm_num⟩, ⟨23, by norm_num⟩,
   ⟨29, by norm_num⟩, ⟨31, by norm_num⟩, ⟨41, by norm_num⟩,
   ⟨43, by norm_num⟩, ⟨47, by norm_num⟩, ⟨53, by norm_num⟩,
   ⟨59, by norm_num⟩, ⟨61, by norm_num⟩, ⟨67, by norm_num⟩,
   ⟨79, by norm_num⟩, ⟨83, by norm_num⟩, ⟨97, by norm_num⟩,
   ⟨101, by norm_num⟩, ⟨109, by norm_num⟩, ⟨127, by norm_num⟩,
   ⟨131, by norm_num⟩, ⟨151, by norm_num⟩, ⟨157, by norm_num⟩,
   ⟨167, by norm_num⟩, ⟨179, by norm_num⟩, ⟨181, by norm_num⟩,
   ⟨199, by norm_num⟩, ⟨233, by norm_num⟩, ⟨239, by norm_num⟩,
   ⟨257, by norm_num⟩, ⟨271, by norm_num⟩, ⟨277, by norm_num⟩,
   ⟨281, by norm_num⟩, ⟨313, by norm_num⟩, ⟨353, by norm_num⟩,
   ⟨379, by norm_num⟩, ⟨397, by norm_num⟩, ⟨433, by norm_num⟩,
   ⟨443, by norm_num⟩, ⟨449, by norm_num⟩, ⟨547, by norm_num⟩,
   ⟨619, by norm_num⟩, ⟨677, by norm_num⟩, ⟨691, by norm_num⟩,
   ⟨877, by norm_num⟩, ⟨911, by norm_num⟩, ⟨953, by norm_num⟩,
   ⟨983, by norm_num⟩, ⟨1091, by norm_num⟩, ⟨1109, by norm_num⟩,
   ⟨1237, by norm_num⟩, ⟨1307, by norm_num⟩, ⟨1327, by norm_num⟩,
   ⟨1367, by norm_num⟩, ⟨1451, by norm_num⟩, ⟨1483, by norm_num⟩,
   ⟨1487, by norm_num⟩, ⟨1493, by norm_num⟩, ⟨1567, by norm_num⟩,
   ⟨1637, by norm_num⟩, ⟨1783, by norm_num⟩, ⟨1867, by norm_num⟩,
   ⟨2473, by norm_num⟩, ⟨2903, by norm_num⟩, ⟨3089, by norm_num⟩,
   ⟨3559, by norm_num⟩, ⟨4909, by norm_num⟩, ⟨5471, by norm_num⟩,
   ⟨7127, by norm_num⟩, ⟨7451, by norm_num⟩, ⟨7459, by norm_num⟩,
   ⟨7487, by norm_num⟩, ⟨7607, by norm_num⟩, ⟨7703, by norm_num⟩,
   ⟨7841, by norm_num⟩, ⟨9181, by norm_num⟩, ⟨9817, by norm_num⟩,
   ⟨10771, by norm_num⟩, ⟨11981, by norm_num⟩, ⟨12829, by norm_num⟩,
   ⟨13267, by norm_num⟩, ⟨13901, by norm_num⟩, ⟨18869, by norm_num⟩,
   ⟨19603, by norm_num⟩, ⟨20143, by norm_num⟩, ⟨24907, by norm_num⟩,
   ⟨31277, by norm_num⟩, ⟨36629, by norm_num⟩, ⟨39199, by norm_num⟩,
   ⟨41513, by norm_num⟩, ⟨52009, by norm_num⟩, ⟨62327, by norm_num⟩,
   ⟨74257, by norm_num⟩, ⟨75403, by norm_num⟩, ⟨78193, by norm_num⟩,
   ⟨103963, by norm_num⟩, ⟨103997, by norm_num⟩, ⟨104009, by norm_num⟩,
   ⟨121349, by norm_num⟩, ⟨138239, by norm_num⟩, ⟨138371, by norm_num⟩,
   ⟨154267, by norm_num⟩, ⟨156019, by norm_num⟩, ⟨236917, by norm_num⟩,
   ⟨292661, by norm_num⟩, ⟨292673, by norm_num⟩, ⟨311347, by norm_num⟩,
   ⟨382729, by norm_num⟩, ⟨414809, by norm_num⟩, ⟨452297, by norm_num⟩,
   ⟨622669, by norm_num⟩, ⟨737053, by norm_num⟩, ⟨1244149, by norm_num⟩,
   ⟨2487739, by norm_num⟩, ⟨4975111, by norm_num⟩, ⟨6633467, by norm_num⟩,
   ⟨9950221, by norm_num⟩, ⟨19900399, by norm_num⟩]

private def knownPrime (p : ℕ) : Bool := certified.any (fun q => q.val == p)

private lemma knownPrime_sound (p : ℕ) (h : knownPrime p = true) : p.Prime := by
  simp only [knownPrime, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨q, _, rfl⟩ := h
  exact q.property

private def factorOK (lo hi p : ℕ) : Bool :=
  knownPrime p && decide (hi / p * p ≤ lo)

private lemma interval_coprime (lo hi : ℕ) (fs : List ℕ)
    (h : fs.all (factorOK lo hi) = true) (k : ℕ) (hlo : lo < k) (hhi : k ≤ hi) :
    k.Coprime fs.prod := by
  induction fs with
  | nil => simp
  | cons p fs ih =>
    simp only [List.all_cons, Bool.and_eq_true, factorOK, decide_eq_true_eq] at h
    rw [List.prod_cons, Nat.coprime_mul_iff_right]
    refine ⟨((knownPrime_sound p h.1.1).coprime_iff_not_dvd.mpr ?_).symm, ih h.2⟩
    rintro ⟨t, rfl⟩
    have ht : t ≤ hi / p := (Nat.le_div_iff_mul_le (knownPrime_sound p h.1.1).pos).mpr (by simpa [Nat.mul_comm] using hhi)
    have hmul := Nat.mul_le_mul_right p ht
    exact (Nat.not_lt_of_ge (hmul.trans h.1.2)) (by simpa [Nat.mul_comm] using hlo)

/-- Factorization of the constant linear invariant certifies an entire interval
of unit decrements. No positive state in that interval can be a zero. -/
private lemma skip (i x d : ℕ) (fs : List ℕ)
    (hi : 0 < i) (hd : d ≤ x)
    (hprod : fs.prod = 1 * (i + x) + 0)
    (hfs : fs.all (factorOK (x - d) x) = true) :
    Verified i (i + d) x (x - d) := by
  intro hx
  have h : ∀ t, t ≤ d → a (i + t) = x - t := by
    intro t
    induction t with
    | zero => simp [hx]
    | succ t ih =>
      intro htd
      have ht : t < x := by omega
      have hc := interval_coprime (x-d) x fs hfs (x-t) (by omega) (by omega)
      rw [hprod, show 1 * (i + x) + 0 = (1 * (i+t) + 0) + 1 * (x-t) by omega,
        Nat.coprime_add_mul_right_right] at hc
      have hn : i + t ≠ 0 := by omega
      rw [show i + (t + 1) = (i + t) + 1 by omega, a]
      simp only [hn, ↓reduceIte, ih (by omega), show Nat.gcd (x-t) ((i+t)) = 1 by simpa using hc.gcd_eq_one]
      rw [Int.natAbs_natCast_sub_natCast_of_ge (by omega)]
      omega
  refine ⟨h d le_rfl, ?_⟩
  intro j hj hj' hz
  have hjv := h (j-i) (by omega)
  rw [show i+(j-i) = j by omega, hz] at hjv
  omega

private inductive Span where
  | step
  | units (d : ℕ) (factors : List ℕ)
  deriving Repr

private def advance (i x : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (Nat.gcd x (i) : ℤ))

private def checkTrace (endIndex endValue : ℕ) : List Span → ℕ → ℕ → Bool
  | [], i, x => i == endIndex && x == endValue
  | .step :: rest, i, x =>
    (if x = 0 then knownPrime (i) else true) && checkTrace endIndex endValue rest (i+1) (advance i x)
  | .units d fs :: rest, i, x =>
    decide (d ≤ x ∧ fs.prod = 1 * (i+x) + 0) && fs.all (factorOK (x-d) x) &&
      checkTrace endIndex endValue rest (i+d) (x-d)

private lemma trace_sound (endIndex endValue : ℕ) (spans : List Span) (i x : ℕ)
    (hi : 0 < i) (h : checkTrace endIndex endValue spans i x = true) :
    Verified i endIndex x endValue := by
  induction spans generalizing i x with
  | nil =>
    simp only [checkTrace, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun hx => ⟨hx, by omega⟩
  | cons s rest ih =>
    cases s with
    | step =>
      simp only [checkTrace, Bool.and_eq_true] at h
      apply join (second := ih (i+1) (advance i x) (by omega) h.2)
      intro hx
      refine ⟨?_, ?_⟩
      · rw [a]
        simp [advance, Nat.ne_of_gt hi, hx]
      · intro j hj hj' hz
        have hji : j = i := by omega
        subst j
        have hx0 := hx.symm.trans hz
        exact knownPrime_sound _ (by simpa only [if_pos hx0] using h.1)
    | units d fs =>
      simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq] at h
      exact join (skip i x d fs hi h.1.1.1 h.1.1.2 h.1.2) (ih (i+d) (x-d) (by omega) h.2)

private def trace : List Span :=
  [.units 1 [2], .step, .units 2 [5], .step,
   .units 5 [11], .step, .units 11 [23], .step,
   .units 23 [47], .step, .units 2 [5, 19], .step,
   .units 1 [7, 13], .step, .units 26 [79], .step,
   .units 1 [3, 53], .step, .units 75 [157], .step,
   .units 1 [3, 3, 5, 7], .step, .units 153 [313], .step,
   .units 1 [3, 11, 19], .step, .units 4 [5, 5, 5, 5], .step,
   .step, .units 297 [619], .step, .units 1 [3, 7, 59],
   .step, .units 615 [1237], .step, .units 1 [3, 3, 5, 5, 11],
   .step, .units 1233 [2473], .step, .units 1 [3, 17, 97],
   .step, .units 4 [5, 23, 43], .step, .step,
   .units 4 [11, 449], .step, .step, .units 8 [13, 379],
   .step, .units 3 [5, 983], .step, .units 1 [3, 1637],
   .step, .units 2406 [4909], .step, .units 1 [3, 3, 1091],
   .step, .units 4905 [9817], .step, .units 1 [3, 5, 7, 11, 17],
   .step, .units 11 [29, 677], .step, .units 2 [3, 5, 1307],
   .step, .units 9768 [19603], .step, .units 1 [3, 7, 1867],
   .step, .units 4 [5, 7841], .step, .step,
   .units 19587 [39199], .step, .units 1 [3, 3, 31, 281], .step,
   .units 2 [11, 7127], .step, .units 2 [3, 17, 29, 53], .step,
   .units 2 [5, 61, 257], .step, .units 2 [3, 3, 3, 2903], .step,
   .units 63 [181, 433], .step, .units 38915 [78193], .step,
   .units 1 [3, 7, 11, 677], .step, .units 4 [5, 31277], .step,
   .step, .units 164 [353, 443], .step, .units 2 [3, 52009],
   .step, .step, .units 1 [3, 131, 397], .step,
   .units 77646 [156019], .step, .units 1 [3, 3, 3, 7, 13, 127], .step,
   .units 2 [11, 19, 1493], .step, .units 2 [3, 104009], .step,
   .units 2 [5, 5, 7, 1783], .step, .units 2 [3, 103997], .step,
   .units 11 [101, 3089], .step, .units 2 [3, 103963], .step,
   .units 38 [41, 7607], .step, .units 2 [3, 19, 5471], .step,
   .units 4 [5, 47, 1327], .step, .step, .units 118 [199, 1567],
   .step, .units 4 [5, 62327], .step, .units 1 [3, 109, 953],
   .step, .units 13 [281, 1109], .step, .step,
   .units 155109 [311347], .step, .units 1 [3, 5, 41513], .step,
   .units 5 [17, 36629], .step, .units 2 [3, 11, 18869], .step,
   .units 1 [5, 5, 24907], .step, .step, .units 311307 [622669],
   .step, .units 1 [3, 3, 138371], .step, .units 452 [911, 1367],
   .step, .units 2 [3, 414809], .step, .units 1 [5, 5, 7, 13, 547],
   .step, .units 95 [97, 12829], .step, .units 18 [167, 7451],
   .step, .units 2 [3, 3, 138239], .step, .units 620901 [1244149],
   .step, .units 1 [3, 11, 75403], .step, .step,
   .units 12 [13, 277, 691], .step, .units 63 [179, 13901], .step,
   .units 2 [3, 7, 11, 10771], .step, .units 1 [17, 19, 7703], .step,
   .units 197 [271, 9181], .step, .step, .units 5 [7, 239, 1487],
   .step, .step, .units 1 [3, 233, 3559], .step,
   .units 1243296 [2487739], .step, .units 1 [3, 3, 3, 127, 1451], .step,
   .units 3 [13, 382729], .step, .units 3 [5, 11, 61, 1483], .step,
   .step, .units 12 [17, 292673], .step, .units 1 [3, 3, 3, 3, 3, 3, 3, 5, 5, 7, 13],
   .step, .units 5 [13, 19, 20143], .step, .units 26 [41, 121349],
   .step, .units 2 [3, 13, 29, 53, 83], .step, .units 2 [11, 452297],
   .step, .units 2 [3, 7, 236917], .step, .units 6 [17, 292661],
   .step, .units 1 [3, 31, 61, 877], .step, .units 27 [67, 74257],
   .step, .units 7 [23, 29, 7459], .step, .units 2 [3, 5, 5, 5, 13267],
   .step, .units 2487255 [4975111], .step, .units 1 [3, 443, 7487],
   .step, .units 4975107 [9950221], .step, .units 1 [3, 43, 154267],
   .step, .units 2 [11, 151, 11981], .step, .units 2 [3, 3, 3, 737053],
   .step, .step, .units 1 [3, 6633467], .step,
   .units 49768 [19900399]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma verified_range : Verified 1 10000001 1 9900398 :=
  trace_sound 10000001 9900398 trace 1 1 (by decide) (by decide +kernel)

/-- Every eligible zero through 10000000 gives a prime. -/
theorem primes_through_10000000 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 10000000) (hz : a n = 0) : (n).Prime :=
  (verified_range (by decide)).2 n hlo (by omega) hz

end ZeroCheck261301

theorem OMA.solution : OMA.R_oeis_a261301_R1.H1 := by
  intro n hlo hhi hz
  exact ZeroCheck261301.primes_through_10000000 n (by omega) (by omega) hz
