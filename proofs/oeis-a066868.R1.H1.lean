import OMAReductions.R_oeis_a066868_R1

/-!
# Proof of `oeis-a066868.R1.H1`

For every `n ≤ 60`, there exists `1 ≤ k ≤ 17` such that `n + ∑ i < k, q_i` is prime, where `q_i`
is the `i`-th safe prime (`Nat.nth IsSafePrime i`).

We construct a fast kernel-checked primality test `isPrimeB` valid for all `n < 59 ^ 2 = 3481`
(covering all safe primes up to `479` and all witness sums up to `3253`), identify the first 17
safe primes `[5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479]` via
`Nat.nth_count`, and certify an explicit witness `k ∈ {1, ..., 17}` for every `n ≤ 60`.
-/

namespace OMA.Proof_oeis_a066868_R1_H1

open OMA.S_oeis_a066868

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun d => decide (n ≤ d) || decide (n % d ≠ 0))

private def isSafePrimeB (p : ℕ) : Bool :=
  isPrimeB p && decide (p % 2 = 1) && isPrimeB ((p - 1) / 2)

private def safeList : List ℕ :=
  [5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479]

private def witnessList : List ℕ :=
  [1, 2, 1, 10, 5, 2, 1, 2, 1, 12, 5, 2, 1, 4, 1, 4, 5, 2, 1, 2, 3, 4, 7, 12,
   1, 2, 1, 4, 7, 2, 3, 2, 1, 4, 5, 2, 1, 4, 1, 6, 17, 2, 1, 4, 3, 6, 5, 2,
   1, 2, 3, 4, 11, 12, 1, 2, 1, 4, 5, 2, 3]

private lemma prime_lt_59_mem {p : ℕ} (hp : p.Prime) (hlt : p < 59) : p ∈ smallPrimes := by
  have hcheck : ∀ k : Fin 59, 2 ≤ k.val →
      (∀ d ∈ [2, 3, 5, 7], d < k.val → k.val % d ≠ 0) → k.val ∈ smallPrimes := by decide
  refine hcheck ⟨p, hlt⟩ hp.two_le (fun d hd hlt' hmod => ?_)
  have hd1 : d ≠ 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
  · exact hd1 h1
  · dsimp at hlt'; omega

private lemma isPrimeB_sound {n : ℕ} (hlt : n < 3481) (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  rcases h with ⟨h2, hall⟩
  by_contra hnot
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hlt_n : n.minFac < n := lt_of_le_of_ne hle (fun heq => hnot (heq ▸ hp))
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have hlt59 : n.minFac < 59 := by nlinarith
  have hmem : n.minFac ∈ smallPrimes := prime_lt_59_mem hp hlt59
  rcases hall n.minFac hmem with hge | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private lemma isPrimeB_complete {n : ℕ} (hn : n.Prime) : isPrimeB n = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hn.two_le, fun d hd => ?_⟩
  by_cases hle : n ≤ d
  · exact Or.inl hle
  · right
    intro hmod
    have hd1 : d ≠ 1 := by
      have hge2 : ∀ x ∈ smallPrimes, 2 ≤ x := by decide
      have := hge2 d hd
      omega
    rcases hn.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · exact hd1 h1
    · omega

private lemma isPrimeB_iff {n : ℕ} (hlt : n < 3481) : n.Prime ↔ isPrimeB n = true :=
  ⟨isPrimeB_complete, isPrimeB_sound hlt⟩

private lemma isSafePrime_iff_b {p : ℕ} (hlt : p < 3481) :
    IsSafePrime p ↔ isSafePrimeB p = true := by
  simp only [IsSafePrime, isSafePrimeB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, r, hr, hEq⟩
    have hr_eq : (p - 1) / 2 = r := by omega
    exact ⟨⟨isPrimeB_complete hp, by omega⟩, hr_eq ▸ isPrimeB_complete hr⟩
  · rintro ⟨⟨hp, hodd⟩, hr⟩
    exact ⟨isPrimeB_sound hlt hp, (p - 1) / 2, isPrimeB_sound (by omega) hr, by omega⟩

private lemma count_isSafePrime_eq [DecidablePred IsSafePrime] (m : ℕ) (hm : m ≤ 480) :
    Nat.count IsSafePrime m = ((List.range m).filter isSafePrimeB).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.count_succ, List.range_succ, List.filter_append, List.length_append, ih (by omega)]
    simp only [List.filter_cons, List.filter_nil]
    by_cases h : IsSafePrime m
    · have hb : isSafePrimeB m = true := (isSafePrime_iff_b (by omega)).mp h
      simp [h, hb]
    · have hb : isSafePrimeB m = false := by
        cases hval : isSafePrimeB m
        · rfl
        · exact False.elim (h ((isSafePrime_iff_b (by omega)).mpr hval))
      simp [h, hb]

private lemma filter_range_480 : (List.range 480).filter isSafePrimeB = safeList := by
  decide

private lemma filter_range_lt {f : ℕ → Bool} {N m : ℕ} (hm : m ≤ N) :
    ((List.range N).filter f).filter (fun x => decide (x < m)) = (List.range m).filter f := by
  induction N generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this; simp
  | succ N ih =>
    by_cases hlt : m ≤ N
    · rw [List.range_succ, List.filter_append, List.filter_append, ih hlt]
      simp only [List.filter_cons, List.filter_nil]
      cases f N with
      | false => simp
      | true =>
        have hnot : decide (N < m) = false := decide_eq_false (by omega)
        simp [hnot]
    · have heq : m = N + 1 := by omega
      subst heq
      rw [List.filter_eq_self]
      intro x hx
      have hmem := (List.mem_filter.mp hx).1
      rw [List.mem_range] at hmem
      exact decide_eq_true hmem

private lemma filter_lt_getElem_length {l : List ℕ} (hnd : l.Pairwise (· < ·))
    (i : ℕ) (hi : i < l.length) :
    (l.filter (fun x => decide (x < l[i]))).length = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.pairwise_cons] at hnd
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, decide_eq_false (lt_irrefl a)]
      have hnil : t.filter (fun x => decide (x < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [not_lt.mpr (le_of_lt (hnd.1 x hx))]
      simp [hnil]
    | succ i =>
      have hi' : i < t.length := by simpa using hi
      have ha_lt : a < t[i]'hi' := hnd.1 (t[i]'hi') (List.getElem_mem hi')
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true ha_lt, ite_true,
        List.length_cons]
      rw [ih hnd.2 i hi']

private lemma safeList_length : safeList.length = 17 := rfl
private lemma witnessList_length : witnessList.length = 61 := rfl

private lemma nth_isSafePrime_eq (i : ℕ) (hi : i < 17) :
    Nat.nth IsSafePrime i = safeList[i]'(by rw [safeList_length]; exact hi) := by
  classical
  have hlt480 : safeList[i]'(by rw [safeList_length]; exact hi) < 480 := by
    have hall : ∀ j : Fin 17, safeList[j.val]'(by rw [safeList_length]; exact j.isLt) < 480 := by decide
    exact hall ⟨i, hi⟩
  have hsafe : IsSafePrime (safeList[i]'(by rw [safeList_length]; exact hi)) := by
    have hall : ∀ j : Fin 17,
        isSafePrimeB (safeList[j.val]'(by rw [safeList_length]; exact j.isLt)) = true := by decide
    exact (isSafePrime_iff_b (by omega)).mpr (hall ⟨i, hi⟩)
  have hcount : Nat.count IsSafePrime (safeList[i]'(by rw [safeList_length]; exact hi)) = i := by
    rw [count_isSafePrime_eq _ (le_of_lt hlt480)]
    rw [← filter_range_lt (f := isSafePrimeB) (N := 480) (le_of_lt hlt480)]
    rw [filter_range_480]
    have hpw : safeList.Pairwise (· < ·) := by decide
    exact filter_lt_getElem_length hpw i (by rw [safeList_length]; exact hi)
  have hnth := Nat.nth_count hsafe
  rwa [hcount] at hnth

private lemma sum_nth_eq_take_sum (k : ℕ) (hk : k ≤ 17) :
    (∑ i ∈ Finset.range k, Nat.nth IsSafePrime i) = (safeList.take k).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega), nth_isSafePrime_eq k (by omega)]
    rw [List.take_succ_eq_append_getElem (by rw [safeList_length]; omega), List.sum_append,
      List.sum_singleton]

end OMA.Proof_oeis_a066868_R1_H1

open OMA.S_oeis_a066868 OMA.Proof_oeis_a066868_R1_H1

theorem OMA.solution : OMA.R_oeis_a066868_R1.H1 := by
  intro n hn
  have hwit : ∀ m : Fin 61,
      let k := witnessList[m.val]'(by rw [witnessList_length]; exact m.isLt)
      1 ≤ k ∧ k ≤ 17 ∧ m.val + (safeList.take k).sum < 3481 ∧
      isPrimeB (m.val + (safeList.take k).sum) = true := by decide
  obtain ⟨hk1, hk17, hlt, hprimeB⟩ := hwit ⟨n, by omega⟩
  refine ⟨witnessList[n]'(by rw [witnessList_length]; omega), hk1, ?_⟩
  rw [sum_nth_eq_take_sum _ hk17]
  exact isPrimeB_sound hlt hprimeB
