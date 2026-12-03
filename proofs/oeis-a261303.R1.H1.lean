import OMAReductions.R_oeis_a261303_R1
import Mathlib

/-!
# Zeros of A261303 through index 10000000

Source: https://oeis.org/A261303
Credit: M. F. Hasler (sequence entry), Benoit Cloitre (conjecture),
@goldjoshua81-dev (finite-range reduction), @Cameron-Lyons (proof).

Zeta (@joaonevess) previously verified the range through 3000 in
https://github.com/lefttosolve2/open-math-agents/pull/147574.
The present certificate extends the range to 10000000 via M. F. Hasler's
unit-decrement acceleration. Every skipped interval is certified by the prime
factors of the invariant, and each exceptional transition uses the original recurrence.
-/

namespace ZeroCheck261303

open OMA.S_oeis_a261303

private def Verified (lo hi x y : ℕ) : Prop :=
  a lo = x → a hi = y ∧ ∀ i, lo ≤ i → i < hi → a i = 0 → (3 * i + 2).Prime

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
  [⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨13, by norm_num⟩,
   ⟨17, by norm_num⟩, ⟨19, by norm_num⟩, ⟨23, by norm_num⟩,
   ⟨31, by norm_num⟩, ⟨41, by norm_num⟩, ⟨43, by norm_num⟩,
   ⟨53, by norm_num⟩, ⟨67, by norm_num⟩, ⟨71, by norm_num⟩,
   ⟨73, by norm_num⟩, ⟨83, by norm_num⟩, ⟨101, by norm_num⟩,
   ⟨103, by norm_num⟩, ⟨107, by norm_num⟩, ⟨139, by norm_num⟩,
   ⟨149, by norm_num⟩, ⟨167, by norm_num⟩, ⟨223, by norm_num⟩,
   ⟨269, by norm_num⟩, ⟨311, by norm_num⟩, ⟨373, by norm_num⟩,
   ⟨443, by norm_num⟩, ⟨491, by norm_num⟩, ⟨811, by norm_num⟩,
   ⟨1013, by norm_num⟩, ⟨1019, by norm_num⟩, ⟨1481, by norm_num⟩,
   ⟨2293, by norm_num⟩, ⟨3187, by norm_num⟩, ⟨4007, by norm_num⟩,
   ⟨4889, by norm_num⟩, ⟨7583, by norm_num⟩, ⟨12739, by norm_num⟩,
   ⟨15923, by norm_num⟩, ⟨19141, by norm_num⟩, ⟨19541, by norm_num⟩,
   ⟨33049, by norm_num⟩, ⟨63521, by norm_num⟩, ⟨97171, by norm_num⟩,
   ⟨176401, by norm_num⟩, ⟨253949, by norm_num⟩, ⟨312089, by norm_num⟩,
   ⟨1014317, by norm_num⟩, ⟨4056893, by norm_num⟩, ⟨16225589, by norm_num⟩,
   ⟨64902359, by norm_num⟩]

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
    (hprod : fs.prod = 3 * (i + x) + 2)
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
      rw [hprod, show 3 * (i + x) + 2 = (3 * (i+t) + 2) + 3 * (x-t) by omega,
        Nat.coprime_add_mul_right_right] at hc
      have hn : i + t ≠ 0 := by omega
      rw [show i + (t + 1) = (i + t) + 1 by omega, a]
      simp only [hn, ↓reduceIte, ih (by omega), show Nat.gcd (x-t) (3 * (i+t) + 2) = 1 by simpa using hc.gcd_eq_one]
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

private def advance (i x : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (Nat.gcd x (3 * i + 2) : ℤ))

private def checkTrace (endIndex endValue : ℕ) : List Span → ℕ → ℕ → Bool
  | [], i, x => i == endIndex && x == endValue
  | .step :: rest, i, x =>
    (if x = 0 then knownPrime (3 * i + 2) else true) && checkTrace endIndex endValue rest (i+1) (advance i x)
  | .units d fs :: rest, i, x =>
    decide (d ≤ x ∧ fs.prod = 3 * (i+x) + 2) && fs.all (factorOK (x-d) x) &&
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
  [.units 1 [5, 7], .step, .step, .units 17 [71],
   .step, .units 1 [7, 41], .step, .units 63 [269],
   .step, .units 9 [13, 83], .step, .units 2 [7, 149],
   .step, .units 3 [5, 5, 41], .step, .units 230 [1013],
   .step, .units 3 [5, 811], .step, .units 4 [13, 311],
   .step, .units 988 [4007], .step, .units 5 [17, 23, 41],
   .step, .units 4 [5, 31, 103], .step, .units 1 [7, 43, 53],
   .step, .units 2 [5, 3187], .step, .units 3955 [15923],
   .step, .units 3 [5, 12739], .step, .units 5 [43, 1481],
   .step, .units 7 [13, 4889], .step, .units 15847 [63521],
   .step, .units 4 [19, 43, 311], .step, .units 6 [13, 19541],
   .step, .units 1 [17, 67, 223], .step, .units 63461 [253949],
   .step, .units 110 [443, 2293], .step, .units 3 [53, 19141],
   .step, .units 253340 [1014317], .step, .units 12 [17, 17, 101, 139],
   .step, .units 11 [23, 176401], .step, .units 7 [13, 312089],
   .step, .units 45 [73, 149, 373], .step, .units 1 [5, 107, 7583],
   .step, .units 1014110 [4056893], .step, .units 1 [5, 5, 7, 7, 13, 1019],
   .step, .units 121 [167, 97171], .step, .units 446 [491, 33049],
   .step, .units 4055660 [16225589], .step, .units 4591471 [64902359]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma verified_range : Verified 3 10000001 8 11634118 :=
  trace_sound 10000001 11634118 trace 3 8 (by decide) (by decide +kernel)

/-- Every eligible zero through 10000000 gives a prime. -/
theorem primes_through_10000000 (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 10000000) (hz : a n = 0) : (3 * n + 2).Prime :=
  (verified_range (by decide)).2 n hlo (by omega) hz

end ZeroCheck261303

theorem OMA.solution : OMA.R_oeis_a261303_R1.H1 := by
  intro n hlo hhi hz
  exact ZeroCheck261303.primes_through_10000000 n (by omega) (by omega) hz
