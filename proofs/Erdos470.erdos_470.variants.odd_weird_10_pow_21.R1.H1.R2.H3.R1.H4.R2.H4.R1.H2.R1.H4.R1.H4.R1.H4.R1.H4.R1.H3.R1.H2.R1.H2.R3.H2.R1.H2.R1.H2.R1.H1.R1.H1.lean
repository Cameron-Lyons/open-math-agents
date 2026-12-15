import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Fang, Theorem 1.1. Six exclusions imply the result for 3³·7ⁱ·11ᵃ with six primes ≥ 21.
The given exclusions leave seven pairs of possible next primes.
Two pairs also have a cutoff when 7 occurs exactly once.

Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of four small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 2079.
namespace WeirdSevenPairs

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


/- ### Subset sums grow along a coprime prime power (threshold 27) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 26]

private def bad (b : ℕ) : Bool := holes.contains b
private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [1, 11]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [7, 11]
  | 19 => [1, 7, 11]
  | 20 => [9, 11]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 9, 11]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 26 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2079 % x = 0 ∧ x < 2079 := by decide

private lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma small_rep {B b : ℕ} (hP0 : 2079 ∣ B) (hB : 2079 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 27 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 27) q
  have hml := Nat.mod_lt (t - 27) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 27 ≤ a ∧ a ≤ 3 * q + 26 ∧
      (b < 27 → bad b = false) ∧ q * b + 27 ≤ t := by
    by_cases hbad : (t - 27) / q < 27 ∧ bad ((t - 27) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 27) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 27) / q) ≤ q * ((t - 27) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 27) / q - shf ((t - 27) / q)) =
          q * ((t - 27) / q) - q * shf ((t - 27) / q) := Nat.mul_sub _ _ _
      exact ⟨27 + (t - 27) % q + q * shf ((t - 27) / q), (t - 27) / q - shf ((t - 27) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨27 + (t - 27) % q, (t - 27) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 27) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 27 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 27 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1800/1000 -/

private lemma grow' {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1800 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 19 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 2079 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1800 * A) = 1800 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1800 * (A * q ^ e) = (1800 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 54) ||
    containedB [(27, S - P - 27)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1800 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1800 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
private structure Covered (A S : ℕ) : Prop where
  lower : 2079 ≤ A
  factor : 2079 ∣ A
  total : ∑ d ∈ A.divisors, d = S
  interval : PP A
  ratio : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma extend {A S p : ℕ} (h : Covered A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 19 ≤ p) (hsize : 4*p+61 ≤ A) (e : ℕ) :
    Covered (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {n : ℕ} (hn : 2079 ≤ n) (hd : 2079 ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes, ∑ d ∈ n.divisors, d = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 27 with h | h
    · apply small_rep hd hn h
      by_contra he
      have hb : e ∈ holes := List.contains_iff_mem.mp (show bad e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hU hsum

private def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29

-- Euclidean coefficient, checked by the congruence in residueTest.
private def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

private lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 31 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 31 → ¬ q ∣ i := by
    intro i hi hi' hm
    have := Nat.le_of_dvd hi hm
    omega
  simp only [nd 2 (by decide) (by decide), nd 3 (by decide) (by decide),
    nd 5 (by decide) (by decide), nd 7 (by decide) (by decide),
    nd 11 (by decide) (by decide), nd 13 (by decide) (by decide),
    nd 17 (by decide) (by decide), nd 19 (by decide) (by decide),
    nd 23 (by decide) (by decide), nd 29 (by decide) (by decide),
    or_self, not_false_eq_true]

private def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

private lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private def reject (A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || Nat.gcd wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0)

private def residueTest (A S t : ℕ) : Bool :=
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  t % g != 0 || ((2*A*w % S == t % S) && decide (t * (10^21 / A) < 2*S) &&
    reject A S t (S-m) && reject A S t (2*S-m))

private def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

private lemma clean_mul {R T U V : ℕ} (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [Nat.mul_mod, h1, h2]
    · right; rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
  · right; rw [Nat.mul_mod, h1, zero_mul, Nat.zero_mod]

private lemma clean_power {p : ℕ} (hp : p.Prime) (h : 31 ≤ p) (i : ℕ) :
    Clean (p^i) (sigmaPE p i) := by
  refine ⟨(wheel_ok hp h).pow_right i, ?_⟩
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with he | he <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · left; rw [Nat.pow_mod, hp4, one_pow]; decide
  · have aux : (p^i % 4 = 1 ∧ sigmaPE p i % 4 = 1) ∨
        (p^i % 4 = 3 ∧ sigmaPE p i % 4 = 0) := by
      induction i with
      | zero => simp [sigmaPE]
      | succ i ih =>
        rw [pow_succ, sigmaPE_succ_eq]
        rcases ih with ⟨hi, hs⟩ | ⟨hi, hs⟩
        · right
          rw [Nat.mul_mod, hi, hp4, Nat.add_mod, Nat.mul_mod p, hp4, hs]
          decide
        · left
          rw [Nat.mul_mod, hi, hp4, Nat.add_mod, Nat.mul_mod p, hp4, hs]
          decide
    exact aux.imp And.left And.right

private lemma residue_false {A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) : residueTest A S t = false := by
  let w := coeff S 90 (2*A) S 1 0 * (t / Nat.gcd (2*A) S)
  let m := t*w % S
  have hg : Nat.gcd (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject A S t (t * R) = false := by
    have hcop : Nat.gcd wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (Nat.mul_le_mul_left t hcap)
    simp only [reject, Nat.mul_div_cancel_left _ ht, hcop, bne_self_eq_false,
      decide_eq_false H, Bool.false_or, ← h, Nat.mul_div_cancel_left _ hs]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest A S t = true := by simpa using he
  simp only [residueTest, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨hco, hc2⟩, h1⟩, h2⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  change reject A S t (S-m) = true at h1
  change reject A S t (2*S-m) = true at h2
  have hm0 := Nat.mul_pos ht hr
  have hlim := Nat.mul_le_mul_left t hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk3 : k < 3 := by
    by_contra! hk'
    have := Nat.mul_le_mul_left S hk'
    omega
  have hcases : k = 1 ∨ k = 2 := by
    have : k ≠ 0 := by rintro rfl; simp at hk; omega
    omega
  rcases hcases with rfl | rfl
  · rw [show S - m = t * R by omega, hre] at h1
    contradiction
  · rw [show 2 * S - m = t * R by omega, hre] at h2
    contradiction

private def first (i a w b k c : ℕ) := 27 * 7^i * 11^a * w^b * k^c
private def firstSum (i a w b k c : ℕ) :=
  40 * sigmaPE 7 i * sigmaPE 11 a * sigmaPE w b * sigmaPE k c

private def pairs : List (ℕ × ℕ) :=
  [(23,29),(23,31),(23,37),(31,37),(31,41),(31,43),(31,47)]

private def miss (A S t : ℕ) : Bool := decide (2*A ≤ S) || residueTest A S t

private def below (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

private def outside (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || below A S m n

-- The guess is used only if the bound itself is certified.
private def guess (A S m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel+1, x =>
    if outside A S m (x/2) then guess A S m fuel (x/2) else x

private def expand (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := guess A S m 9 8192
  outside A S m cap && scan (fun j =>
    let p := lo+j
    Nat.gcd wheel p != 1 || outside A S m p ||
      scan (fun d => f p (A * p^(d+1)) (S * sigmaPE p (d+1))) 6) (cap-lo)


private def afterP (i w k t p A S : ℕ) : Bool :=
  decide (w = 31 ∧ i = 1 ∧ (k = 37 ∧ 53 ≤ p ∨ k = 47 ∧ 61 ≤ p)) ||
    decide (10^21 ≤ A * (p+2)^3) || miss A S t || expand A S 3 (p+2)
      (fun q X Y => decide (10^21 ≤ X * (q+2)^2) || miss X Y t)

private def prefixTest (i a w b k c : ℕ) : Bool :=
  let A := first i a w b k c
  let S := firstSum i a w b k c
  decide (10^21 ≤ A * (k+2)^4) ||
    holes.all (fun t => miss A S t || expand A S 4 (k+2) (afterP i w k t))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private lemma allPrefix :
    pairs.all (fun z => scan (fun i => scan (fun a => scan (fun b =>
      scan (fun c => prefixTest (i+1) (a+1) z.1 (b+1) z.2 (c+1)) 7) 7) 9) 11) = true :=
  by decide +kernel

private def seed (i j : ℕ) := 27 * 7^i * 11^j
private def seedSum (i j : ℕ) := 40 * sigmaPE 7 i * sigmaPE 11 j

private def trial (i j : ℕ) := baseOK (seed i j) (seedSum i j) [(3,3),(7,i),(11,j)]

private lemma seed_sum (i j : ℕ) : ∑ d ∈ (seed i j).divisors, d = seedSum i j := by
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h11' : ¬11 ∣ 27 * 7^i := ndvd_mul2 h11 (by decide) (ndvd_pow h11 h7 (by decide))
  have h27 : ∑ d ∈ (27 : ℕ).divisors, d = 40 := by
    rw [show (27 : ℕ) = 3^3 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
    decide
  rw [seed, seedSum, sig_mul_pow h11 h11' j, sig_mul_pow (A := 27) h7 (by decide) i, h27]

private lemma seed_free {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (i j : ℕ) :
    ¬ p ∣ seed i j := by
  unfold seed
  rw [show (27 : ℕ) = 3^3 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 7) (by omega)))
    (ndvd_pow hp (by decide : Nat.Prime 11) (by omega))

private lemma start_covered {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ht : trial i j = true) :
    Covered (seed i j) (seedSum i j) := by
  have hs := seed_sum i j
  have hp := pp_of_baseOK hs ht
  have hd : 2079 ∣ seed i j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self 11 (by omega : j ≠ 0))
  have hpos : 0 < seed i j := by unfold seed; positivity
  exact ⟨Nat.le_of_dvd hpos hd,hd,hs,hp.1,hp.2⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
private lemma allSeeds :
    scan (fun i => scan (fun a =>
      decide (10^21 ≤ seed (i+1) (a+1) * 23 * 29 * 31^4) || trial (i+1) (a+1)) 9) 11 = true :=
  by decide +kernel

private lemma first_free {w k p : ℕ} (hw : w.Prime) (hk : k.Prime) (hp : p.Prime)
    (hw0 : 23 ≤ w) (hkw : w < k) (hl : k < p) (i a b c : ℕ) :
    ¬ p ∣ first i a w b k c :=
  ndvd_mul2 hp (ndvd_mul2 hp (seed_free hp (by omega) i a)
    (ndvd_pow hp hw (by omega))) (ndvd_pow hp hk (by omega))

private lemma first_covered {i a w k : ℕ} (hw : w.Prime) (hk : k.Prime)
    (hw0 : 23 ≤ w) (hkw : w < k) (hk1 : k ≤ 47)
    (hi : 1 ≤ i) (ha : 1 ≤ a) (ht : trial i a = true) (b c : ℕ) :
    Covered (first i a w b k c) (firstSum i a w b k c) := by
  have h := start_covered hi ha ht
  have h1 := extend h hw (seed_free hw (by omega) i a) (by omega)
    (le_trans (show 4*w+61 ≤ 2079 by omega) h.lower) b
  exact extend h1 hk (ndvd_mul2 hk (seed_free hk (by omega) i a)
    (ndvd_pow hk hw (by omega))) (by omega)
    (le_trans (show 4*k+61 ≤ 2079 by omega) h1.lower) c

private lemma first_mono {i a w b k c i' a' b' c' : ℕ}
    (hw : 23 ≤ w) (hk : 29 ≤ k) (hi : i' ≤ i) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) :
    first i' a' 23 b' 29 c' ≤ first i a w b k c :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27
    (Nat.pow_le_pow_right (by decide : 0 < 7) hi))
    (Nat.pow_le_pow_right (by decide : 0 < 11) ha))
    ((Nat.pow_le_pow_left hw _).trans (Nat.pow_le_pow_right (by omega) hb)))
    ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (by omega) hc))

private lemma prefix_checked {i a w b k c : ℕ} (hmem : (w,k) ∈ pairs)
    (hw : 23 ≤ w) (hk : 29 ≤ k) (hi : 1 ≤ i) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : first i a w b k c * (k+2)^4 < 10^21) :
    trial i a = true ∧ prefixTest i a w b k c = true := by
  have hl : 31^4 ≤ (k+2)^4 := Nat.pow_le_pow_left (by omega) _
  have hi' : i < 12 := by
    by_contra! h
    exact (by decide : ¬ first 12 1 23 1 29 1 * 31^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (first_mono hw hk h ha hb hc) hl) hlt)
  have ha' : a < 10 := by
    by_contra! h
    exact (by decide : ¬ first 1 10 23 1 29 1 * 31^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (first_mono hw hk hi h hb hc) hl) hlt)
  have hb' : b < 8 := by
    by_contra! h
    exact (by decide : ¬ first 1 1 23 8 29 1 * 31^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (first_mono hw hk hi ha h hc) hl) hlt)
  have hc' : c < 8 := by
    by_contra! h
    exact (by decide : ¬ first 1 1 23 1 29 8 * 31^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (first_mono hw hk hi ha hb h) hl) hlt)
  have h0 := scan_ok (List.all_eq_true.mp allPrefix (w,k) hmem) (i := i-1) (by omega)
  have h1 := scan_ok h0 (i := a-1) (by omega)
  have h2 := scan_ok h1 (i := b-1) (by omega)
  have h := scan_ok h2 (i := c-1) (by omega)
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb,
    Nat.sub_add_cancel hc] at h
  have hs := scan_ok (scan_ok allSeeds (i := i-1) (by omega)) (i := a-1) (by omega)
  have hs' : seed i a * 23 * 29 * 31^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (first_mono hw hk (le_refl i) (le_refl a) hb hc) hl) hlt
  simp only [Nat.sub_add_cancel hi, Nat.sub_add_cancel ha,
    decide_eq_false (Nat.not_le.mpr hs'), Bool.false_or] at hs
  exact ⟨hs,h⟩

private lemma miss_false {A S t R T : ℕ} (hA : Covered A S) (ht : 0 < t) (hR : 1 < R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : miss A S t = false := by
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 2079) hA.lower
  have hdef := hd A (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h
  simp only [miss, decide_eq_false (by omega : ¬ 2 * A ≤ S), hn, Bool.or_self]

private lemma geom_bound {u p : ℕ} (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
    (u-1) * sigmaPE p e + 1 ≤ u * p^e := by
  induction e with
  | zero => simp only [sigmaPE, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [sigmaPE_succ_eq, pow_succ]
    have he : u - 1 + 1 = u := by omega
    calc
      _ = (u-1+1) + ((u-1) * sigmaPE p e) * p := by ring
      _ ≤ p + ((u-1) * sigmaPE p e) * p := Nat.add_le_add_right (by omega) _
      _ = ((u-1) * sigmaPE p e + 1) * p := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right p ih


private lemma possible2 {A S s u g h v t : ℕ}
    (hv : 2 ≤ v) (hs : v ≤ s) (hu : v ≤ u) (ht : 0 < t)
    (heq : S * (sigmaPE s g * sigmaPE u h) = 2 * A * (s^g * u^h) + t) :
    below A S 2 v = false := by
  let N := (s^g * u^h)
  let T := (sigmaPE s g * sigmaPE u h)
  have ws := Nat.le_of_succ_le (geom_bound hv hs g)
  have wu := Nat.le_of_succ_le (geom_bound hv hu h)
  have hprod := (Nat.mul_le_mul ws wu)
  have hh' : 2*A*N < S*T := by
    change S*T = 2*A*N+t at heq
    omega
  have hgt : (2*A*(v-1)^2)*N < (S*v^2)*N := by
    calc
      _ = 2*A*N * (v-1)^2 := by ring
      _ < S*T * (v-1)^2 := Nat.mul_lt_mul_of_pos_right hh' (pow_pos (by omega) _)
      _ ≤ _ := by
        unfold N T
        convert Nat.mul_le_mul_left S hprod using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (Nat.lt_of_mul_lt_mul_right hgt))

private lemma possible3 {A S r s u f g h v t : ℕ}
    (hv : 2 ≤ v) (hr : v ≤ r) (hs : v ≤ s) (hu : v ≤ u) (ht : 0 < t)
    (heq : S * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)) = 2 * A * (r^f * (s^g * u^h)) + t) :
    below A S 3 v = false := by
  let N := (r^f * (s^g * u^h))
  let T := (sigmaPE r f * (sigmaPE s g * sigmaPE u h))
  have wr := Nat.le_of_succ_le (geom_bound hv hr f)
  have ws := Nat.le_of_succ_le (geom_bound hv hs g)
  have wu := Nat.le_of_succ_le (geom_bound hv hu h)
  have hprod := (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))
  have hh' : 2*A*N < S*T := by
    change S*T = 2*A*N+t at heq
    omega
  have hgt : (2*A*(v-1)^3)*N < (S*v^3)*N := by
    calc
      _ = 2*A*N * (v-1)^3 := by ring
      _ < S*T * (v-1)^3 := Nat.mul_lt_mul_of_pos_right hh' (pow_pos (by omega) _)
      _ ≤ _ := by
        unfold N T
        convert Nat.mul_le_mul_left S hprod using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (Nat.lt_of_mul_lt_mul_right hgt))

private lemma possible4 {A S q r s u e f g h v t : ℕ}
    (hv : 2 ≤ v) (hq : v ≤ q) (hr : v ≤ r) (hs : v ≤ s) (hu : v ≤ u) (ht : 0 < t)
    (heq : S * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h))) = 2 * A * (q^e * (r^f * (s^g * u^h))) + t) :
    below A S 4 v = false := by
  let N := (q^e * (r^f * (s^g * u^h)))
  let T := (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)))
  have wq := Nat.le_of_succ_le (geom_bound hv hq e)
  have wr := Nat.le_of_succ_le (geom_bound hv hr f)
  have ws := Nat.le_of_succ_le (geom_bound hv hs g)
  have wu := Nat.le_of_succ_le (geom_bound hv hu h)
  have hprod := (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu)))
  have hh' : 2*A*N < S*T := by
    change S*T = 2*A*N+t at heq
    omega
  have hgt : (2*A*(v-1)^4)*N < (S*v^4)*N := by
    calc
      _ = 2*A*N * (v-1)^4 := by ring
      _ < S*T * (v-1)^4 := Nat.mul_lt_mul_of_pos_right hh' (pow_pos (by omega) _)
      _ ≤ _ := by
        unfold N T
        convert Nat.mul_le_mul_left S hprod using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (Nat.lt_of_mul_lt_mul_right hgt))

private lemma expand_ok {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 31 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 6) : f p (A * p^e) (S * sigmaPE p e) = true := by
  let cap := guess A S m 9 8192
  have hcap2 : 2 ≤ cap := by
    have aux : ∀ n x : ℕ, 2^(n+1) ≤ x → 2 ≤ guess A S m n x := by
      intro n
      induction n with
      | zero => intro x hx; exact hx
      | succ n ih =>
        intro x hx
        rw [pow_succ] at hx
        rw [guess]
        split
        · exact ih _ (by omega)
        · have : 0 < (2:ℕ)^(n+1) := by positivity
          omega
    exact aux 9 8192 (by decide)
  simp only [expand, Bool.and_eq_true] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hvp m)) hs
    simp only [outside, decide_eq_false (Nat.not_le.mpr hsm), hgeo v hv hvp, Bool.or_self]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scan_ok ht.2 (i := p-lo) (show p-lo < cap-lo by omega)
  have hw : Nat.gcd wheel p = 1 := wheel_ok hp hl
  simp only [Nat.add_sub_of_le hlo, hout p (by omega) le_rfl,
    hw, bne_self_eq_false, Bool.false_or] at hx
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [Nat.sub_add_cancel he] at hd

set_option maxHeartbeats 2000000 in
private lemma no_tail {i a w b k c p q r s d e f g t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hk0 : 29 ≤ k)
    (hskip : ¬ (w = 31 ∧ i = 1 ∧ (k = 37 ∧ 53 ≤ p ∨ k = 47 ∧ 61 ≤ p))) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hd' : d ≤ 6) (he' : e ≤ 6)
    (h0 : Covered (first i a w b k c) (firstSum i a w b k c))
    (h1 : Covered (first i a w b k c * p^d) (firstSum i a w b k c * sigmaPE p d))
    (h2 : Covered (first i a w b k c * p^d * q^e) (firstSum i a w b k c * sigmaPE p d * sigmaPE q e))
    (hsmall : first i a w b k c * (k+2)^4 < 10^21) (hprefix : prefixTest i a w b k c = true)
    (hc : first i a w b k c * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hdef : ∀ x ∈ (first i a w b k c * (p^d * (q^e * (r^f * s^g)))).properDivisors, x.Deficient)
    (ht : t ∈ holes)
    (h : firstSum i a w b k c * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * sigmaPE s g))) =
      2 * first i a w b k c * (p^d * (q^e * (r^f * s^g))) + t) : False := by
  have htp : 0 < t := by
    simp only [holes, List.mem_cons, List.not_mem_nil, or_false] at ht
    omega
  have wrs := clean_mul (clean_power hr (by omega) f) (clean_power hs (by omega) g)
  have wqrs := clean_mul (clean_power hq (by omega) e) wrs
  have hrf : 1 < r^f := lt_of_lt_of_le hr.one_lt (Nat.le_self_pow (by omega) _)
  have hrs : 1 < r^f * s^g := lt_of_lt_of_le hrf (Nat.le_mul_of_pos_right _ (pow_pos hs.pos _))
  have hqrs : 1 < q^e * (r^f * s^g) :=
    lt_of_lt_of_le hrs (Nat.le_mul_of_pos_left _ (pow_pos hq.pos _))
  have hall : 1 < p^d * (q^e * (r^f * s^g)) :=
    lt_of_lt_of_le hqrs (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
  have hh : firstSum i a w b k c * sigmaPE p d * (sigmaPE q e * (sigmaPE r f * sigmaPE s g)) =
      2 * (first i a w b k c * p^d) * (q^e * (r^f * s^g)) + t := by
    simpa only [mul_assoc] using h
  have low4 : p^4 ≤ p^d * (q^e * (r^f * s^g)) := by
    rw [show p^4 = p * (p * (p * p)) by ring]
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
      (Nat.mul_le_mul ((show p ≤ q by omega).trans (Nat.le_self_pow (by omega) _))
        (Nat.mul_le_mul ((show p ≤ r by omega).trans (Nat.le_self_pow (by omega) _))
          ((show p ≤ s by omega).trans (Nat.le_self_pow (by omega) _))))
  have low3 : q^3 ≤ q^e * (r^f * s^g) := by
    rw [show q^3 = q * (q * q) by ring]
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
      (Nat.mul_le_mul ((show q ≤ r by omega).trans (Nat.le_self_pow (by omega) _))
        ((show q ≤ s by omega).trans (Nat.le_self_pow (by omega) _)))
  have hcap4 := lt_of_le_of_lt (Nat.mul_le_mul_left (first i a w b k c) low4) hc
  have hcap3 : first i a w b k c * p^d * q^3 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ low3) (by simpa only [mul_assoc] using hc)
  have hlim3 := lt_of_le_of_lt (Nat.mul_le_mul_left (first i a w b k c * p^d)
    (Nat.pow_le_pow_left hq0 3)) hcap3
  have low2 : (q+2)^2 ≤ r^f * s^g := by
    rw [pow_two]
    exact Nat.mul_le_mul (hr0.trans (Nat.le_self_pow (by omega) _))
      ((show q+2 ≤ s by omega).trans (Nat.le_self_pow (by omega) _))
  have hlim2 : first i a w b k c * p^d * q^e * (q+2)^2 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ low2) (by simpa only [mul_assoc] using hc)
  have m0 := miss_false h0 htp hall hc (clean_mul (clean_power hp (by omega) d) wqrs) h hdef
  have m1 := miss_false h1 htp hqrs (by simpa only [mul_assoc] using hc) wqrs hh
    (by simpa only [mul_assoc] using hdef)
  have m2 := miss_false h2 htp hrs (by simpa only [mul_assoc] using hc) wrs
    (by simpa only [mul_assoc] using h) (by simpa only [mul_assoc] using hdef)
  simp only [prefixTest, decide_eq_false (Nat.not_le.mpr hsmall), Bool.false_or] at hprefix
  have hrow := List.all_eq_true.mp hprefix t ht
  rw [m0, Bool.false_or] at hrow
  have gp : ∀ v, 2 ≤ v → v ≤ p →
      below (first i a w b k c) (firstSum i a w b k c) 4 v = false := by
    intro v hv hvp
    exact possible4 hv hvp (by omega) (by omega) (by omega) htp h
  have gq : ∀ v, 2 ≤ v → v ≤ q →
      below (first i a w b k c * p^d) (firstSum i a w b k c * sigmaPE p d) 3 v = false := by
    intro v hv hvq
    exact possible3 hv hvq (by omega) (by omega) htp hh
  have hpc := expand_ok hrow hp (by omega) hp0 hcap4 gp hd hd'
  simp only [afterP, decide_eq_false hskip, decide_eq_false (Nat.not_le.mpr hlim3), m1, Bool.false_or] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 hcap3 gq he he'
  simp only [decide_eq_false (Nat.not_le.mpr hlim2), m2, Bool.false_or, Bool.false_eq_true] at hqc

set_option maxHeartbeats 2000000 in
private lemma ruled_out {i a w b k c p q r s d e f g : ℕ}
    (hi : 1 ≤ i) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : k.Prime)
    (hw' : w.Prime) (hw0 : 23 ≤ w) (hkw : w < k) (hmem : (w,k) ∈ pairs)
    (hk0 : 29 ≤ k) (hk1 : k ≤ 47)
    (hskip : ¬ (w = 31 ∧ i = 1 ∧ (k = 37 ∧ 53 ≤ p ∨ k = 47 ∧ 61 ≤ p)))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpk : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hlt : first i a w b k c * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first i a w b k c * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ x ∈ (first i a w b k c * (p^d * (q^e * (r^f * s^g)))).properDivisors,
      x.Deficient) : False := by
  have hp0 : 31 ≤ p := by omega
  let A := first i a w b k c
  have hA : 1386693 ≤ A := first_mono hw0 hk0 hi ha hb hc
  have hpd : 31 ≤ p ^ d := hp0.trans (Nat.le_self_pow (by omega) _)
  have hqe : p ≤ q ^ e := (show p ≤ q by omega).trans (Nat.le_self_pow (by omega) _)
  have hrf : p ≤ r ^ f := (show p ≤ r by omega).trans (Nat.le_self_pow (by omega) _)
  have hsg : s ≤ s ^ g := Nat.le_self_pow (by omega) _
  have hrest := Nat.mul_le_mul hqe (Nat.mul_le_mul hrf ((show p ≤ s by omega).trans hsg))
  have hmin : A * (k+2)^4 < 10^21 := by
    have hpz : k+2 ≤ p^d := hpk.trans (Nat.le_self_pow (by omega) _)
    have low4 := Nat.mul_le_mul hpz ((Nat.mul_le_mul hpk (Nat.mul_le_mul hpk hpk)).trans hrest)
    rw [show (k+2)^4 = (k+2) * ((k+2) * ((k+2) * (k+2))) by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ low4) hlt
  have hpn : p < 100000 := by
    by_contra! h
    have hh := lt_of_le_of_lt (Nat.mul_le_mul hA (Nat.mul_le_mul
      (h.trans (Nat.le_self_pow (by omega : d ≠ 0) p))
      ((Nat.mul_le_mul h (Nat.mul_le_mul h h)).trans hrest))) hlt
    exact absurd hh (by decide)
  have hd6 : d ≤ 6 := by
    by_contra! h
    have h4 : 31^7 ≤ p^d :=
      (Nat.pow_le_pow_left hp0 _).trans (Nat.pow_le_pow_right hp.pos h)
    have hh := lt_of_le_of_lt (Nat.mul_le_mul hA (Nat.mul_le_mul h4
      ((Nat.mul_le_mul hp0 (Nat.mul_le_mul hp0 hp0)).trans hrest))) hlt
    exact absurd hh (by decide)
  have he6 : e ≤ 6 := by
    by_contra! h
    have h4 : 31^7 ≤ q^e :=
      (Nat.pow_le_pow_left (by omega : 31 ≤ q) _).trans (Nat.pow_le_pow_right hq.pos h)
    have hh := lt_of_le_of_lt (Nat.mul_le_mul hA (Nat.mul_le_mul hpd
      (Nat.mul_le_mul h4 (Nat.mul_le_mul (hp0.trans hrf) ((show 31 ≤ s by omega).trans hsg))))) hlt
    exact absurd hh (by decide)
  have hrn : r < 10000000 := by
    by_contra! h
    have hR := h.trans (Nat.le_self_pow (by omega : f ≠ 0) r)
    have hS := (show 10000000 ≤ s by omega).trans hsg
    have hh := lt_of_le_of_lt (Nat.mul_le_mul hA (Nat.mul_le_mul hpd
      (Nat.mul_le_mul (hp0.trans hqe) (Nat.mul_le_mul hR hS)))) hlt
    exact absurd hh (by decide)
  have hq37 : 37 ≤ q := by
    by_contra! heq
    exact (by decide +kernel : ∀ j, j < 37 → 33 ≤ j → ¬ Nat.Prime j) q heq (by omega) hq
  have hr41 : 41 ≤ r := by
    by_contra! her
    exact (by decide +kernel : ∀ j, j < 41 → 39 ≤ j → ¬ Nat.Prime j) r her (by omega) hr
  have hq37' := hq37.trans (Nat.le_self_pow (by omega : e ≠ 0) q)
  have hr41' := hr41.trans (Nat.le_self_pow (by omega : f ≠ 0) r)
  have hsn : s < 16000000000 := by
    by_contra! h
    have hh := lt_of_le_of_lt (Nat.mul_le_mul hA (Nat.mul_le_mul hpd
      (Nat.mul_le_mul hq37' (Nat.mul_le_mul hr41' (h.trans hsg))))) hlt
    exact absurd hh (by decide)
  obtain ⟨htrial,hprefix⟩ := prefix_checked hmem hw0 hk0 hi ha hb hc hmin
  have h0 := first_covered hw' hk hw0 hkw hk1 hi ha htrial b c
  have h1 := extend h0 hp (first_free hw' hk hp hw0 hkw (by omega) i a b c)
    (by omega) (show 4*p+61 ≤ A by omega) d
  have hA1 := Nat.mul_le_mul hA hpd
  have h2 := extend h1 hq (ndvd_mul2 hq (first_free hw' hk hq hw0 hkw (by omega) i a b c)
    (ndvd_pow hq hp (by omega))) (by omega) (show 4*q+61 ≤ A * p^d by omega) e
  have hA2 := Nat.mul_le_mul hA1 hq37'
  have h3 := extend h2 hr (ndvd_mul2 hr (ndvd_mul2 hr (first_free hw' hk hr hw0 hkw (by omega) i a b c)
    (ndvd_pow hr hp (by omega))) (ndvd_pow hr hq (by omega)))
    (by omega) (show 4*r+61 ≤ A * p^d * q^e by omega) f
  have hA3 := Nat.mul_le_mul hA2 hr41'
  have h4 := extend h3 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs
    (first_free hw' hk hs hw0 hkw (by omega) i a b c) (ndvd_pow hs hp (by omega))) (ndvd_pow hs hq (by omega)))
    (ndvd_pow hs hr (by omega))) (by omega) (show 4*s+61 ≤ A * p^d * q^e * r^f by omega) g
  obtain ⟨t, ht, hh⟩ := small_gap h4.lower h4.factor
    (by simpa only [mul_assoc] using hw) h4.interval
  apply no_tail hp hq hr hs hk0 hskip hpk hq0 hr0 hs0 hd he hf hg hd6 he6
    h0 h1 h2 hmin hprefix hlt hdef ht
  simpa only [mul_assoc] using h4.total.symm.trans hh

set_option synthInstance.maxSize 2048 in
private lemma small_order : ∀ w, w < 33 → Nat.Prime w → 21 ≤ w → w ≠ 29 →
    ∀ k, k < 49 → Nat.Prime k → w+2 ≤ k → (w = 23 → k < 39) →
      23 ≤ w ∧ 29 ≤ k ∧ k ≤ 47 ∧ (w,k) ∈ pairs := by
  intro w hl hp hg hn
  have hw : w = 23 ∨ w = 31 :=
    (by decide +kernel : ∀ j, j < 33 → Nat.Prime j → 21 ≤ j → j ≠ 29 → j = 23 ∨ j = 31)
      w hl hp hg hn
  rcases hw with rfl | rfl <;> decide +kernel

end WeirdSevenPairs

open WeirdSevenPairs

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1]
  rintro ⟨case29, case33, case49, case61, case53, case39⟩ xs ys hm hpw
  obtain ⟨hx, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,i⟩, _ | ⟨⟨a3,a⟩, _ | ⟨_,_⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨u3, rfl, -, h1⟩, ⟨u7, rfl, hi⟩, ⟨u11, rfl, ha⟩⟩ := hx
  subst h1
  rcases ys with _ | ⟨⟨w,b⟩, _ | ⟨⟨k,c⟩, _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩,
    _ | ⟨⟨s,g⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hw0, hw2, hw, how, hb, ht1⟩ := ht
  have hb1 : 1 ≤ b := hb
  by_cases hw33 : 33 ≤ w
  · refine case33 [(3,3),(7,i),(11,a)] [(w,b),(k,c),(p,d),(q,e),(r,f),(s,g)]
      ⟨?_, ⟨hw33, hw2, hw, how, hb, ht1⟩, rfl⟩ hpw
    simp [u3, u7, u11, hi, ha]
  by_cases hw29 : w = 29
  · subst w
    refine case29 [(3,3),(7,i),(11,a),(29,b)] [(k,c),(p,d),(q,e),(r,f),(s,g)]
      ⟨?_, ht1, rfl⟩ hpw
    simp [u3, u7, u11, hi, ha, hw, hb1]
  obtain ⟨hk0, hk2, hk, hok, hc, ht2⟩ := ht1
  have hc1 : 1 ≤ c := hc
  by_cases h39 : w = 23 ∧ 39 ≤ k
  · obtain ⟨rfl,hk39⟩ := h39
    refine case39 [(3,3),(7,i),(11,a),(23,b)] [(k,c),(p,d),(q,e),(r,f),(s,g)]
      ⟨?_, ⟨hk39, hk2, hk, hok, hc, ht2⟩, rfl⟩ hpw
    simp [u3, u7, u11, hi, ha, hw, hb1]
  by_cases h49 : 49 ≤ k
  · have h31 : w = 31 :=
      (by decide +kernel : ∀ x, x < 33 → Nat.Prime x → 21 ≤ x → x ≠ 23 → x ≠ 29 → x = 31)
        w (by omega) hw hw0 (by omega) hw29
    subst w
    refine case49 [(3,3),(7,i),(11,a),(31,b)] [(k,c),(p,d),(q,e),(r,f),(s,g)]
      ⟨?_, ⟨h49, hk2, hk, hok, hc, ht2⟩, rfl⟩ hpw
    simp [u3, u7, u11, hi, ha, hw, hb1]
  obtain ⟨hw23,hk29,hk47,hmem⟩ := small_order w (by omega) hw hw0 hw29
    k (by omega) hk hk0 (by omega)
  obtain ⟨hp0,hp2,hp,op,hd,ht3⟩ := ht2
  by_cases hskip : w = 31 ∧ i = 1 ∧ (k = 37 ∧ 53 ≤ p ∨ k = 47 ∧ 61 ≤ p)
  · obtain ⟨rfl,rfl,hcase⟩ := hskip
    rcases hcase with ⟨rfl,h53⟩ | ⟨rfl,h61⟩
    · refine case53 [(3,3),(7,1),(11,a),(31,b),(37,c)] [(p,d),(q,e),(r,f),(s,g)]
        ⟨?_, ⟨h53,hp2,hp,op,hd,ht3⟩,rfl⟩ hpw
      simp [u3,u7,u11,ha,hw,hb1,hk,hc1]
    · refine case61 [(3,3),(7,1),(11,a),(31,b),(47,c)] [(p,d),(q,e),(r,f),(s,g)]
        ⟨?_, ⟨h61,hp2,hp,op,hd,ht3⟩,rfl⟩ hpw
      simp [u3,u7,u11,ha,hw,hb1,hk,hc1]
  obtain ⟨hq0,-,hq,-,he,hr0,-,hr,-,hf,hs0,-,hs,-,hg,-⟩ := ht3
  suffices H : ∀ n : ℕ, n = first i a w b k c * (p^d * (q^e * (r^f * s^g))) →
      n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False by
    apply H
    simp only [first,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil]
    ring
  rintro n rfl hlt hn hdef
  exact ruled_out hi ha hb1 hc1 hk hw hw23 (by omega) hmem hk29 hk47 hskip
    hp hq hr hs hp0 hq0 hr0 hs0 hd he hf hg hlt hn hdef
