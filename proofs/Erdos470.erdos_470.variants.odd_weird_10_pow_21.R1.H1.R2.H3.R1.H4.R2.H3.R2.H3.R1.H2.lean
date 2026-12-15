import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1

/-!
Fang, Theorem 1.1. Nine distinct primes with exponent one at 3, divisible by 5 and coprime to 7.

Order the nine prime powers as 3, 5^i, x^j, k^b and five larger powers.
The geometric bounds leave 34 possibilities for (x,k), of which 16 can
arise when 5 occurs only once. In the latter case include also the fifth
prime in the initial product. Short subset sums represent all residues
needed to reach higher powers. Complementation and deficiency extend
the coverage from half of the product to the central interval.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the fixed prime prefix.
namespace SingleThreeFiveNine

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


/- ### Subset sums grow along a coprime prime power (threshold 210) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 210 ≤ t → t + 210 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

-- Short divisors of the common factor 3 * 5^min(i,2) * x * k.
private def choices : List ℕ := [2145,2805,3135,3795,4785,5115,6105,3315,3705,4485,5655,6045,4845,5865,7395,6555,10725,14025,15675,18975,23925,25575,30525,33825,35475,38775,43725,48675,16575,18525,22425,28275,30225,36075,39975,41925,45825,24225,29325,36975,39525,47175,52275,32775,41325,44175,52725,50025,53475,67425]

private def holes (w : ℕ) : List ℕ :=
  if w = 2145 then [2,7,10] else
  if w = 2805 then [2,7,10,13] else
  if w = 3135 then [2,7,10,13] else
  if w = 3795 then [2,7,10,13,22,25] else
  if w = 4785 then [2,7,10,13,22,25,28] else
  if w = 5115 then [2,7,10,13,22,25,28,77] else
  if w = 6105 then [2,7,10,13,22,25,28,77,80,83] else
  if w = 3315 then [2,7,10,11,12,27] else
  if w = 3705 then [2,7,10,11,12,26,30,46,49] else
  if w = 4485 then [2,7,10,11,12,25,30,35,49,50,64] else
  if w = 5655 then [2,7,10,11,12,25,26,27,41,64] else
  if w = 6045 then [2,7,10,11,12,25,26,27,30,38,41,77,95,131,134] else
  if w = 4845 then [2,7,10,11,12,13,14,29,30,31,46,47,48,49,50,53,64] else
  if w = 5865 then [2,7,10,11,12,13,14,30,34,50,53,62,65,81] else
  if w = 7395 then [2,7,10,11,12,13,14,27,28,31,39,42,43,58,63,78,79,82] else
  if w = 6555 then [2,7,10,11,12,13,14,17,30,33,36,49,52,53,54,55,56,59,64,67,68,71,125,128] else
  if w = 10725 then [2,7,10] else
  if w = 14025 then [2,7,10,13] else
  if w = 15675 then [2,7,10,13] else
  if w = 18975 then [2,7,10,13,22] else
  if w = 23925 then [2,7,10,13,22] else
  if w = 25575 then [2,7,10,13,22] else
  if w = 30525 then [2,7,10,13,22] else
  if w = 33825 then [2,7,10,13,22] else
  if w = 35475 then [2,7,10,13,22] else
  if w = 38775 then [2,7,10,13,22] else
  if w = 43725 then [2,7,10,13,22] else
  if w = 48675 then [2,7,10,13,22] else
  if w = 16575 then [2,7,10,11,12,27] else
  if w = 18525 then [2,7,10,11,12] else
  if w = 22425 then [2,7,10,11,12,35,50] else
  if w = 28275 then [2,7,10,11,12,27] else
  if w = 30225 then [2,7,10,11,12,27] else
  if w = 36075 then [2,7,10,11,12,27,35] else
  if w = 39975 then [2,7,10,11,12,27,35,51] else
  if w = 41925 then [2,7,10,11,12,27,35,50] else
  if w = 45825 then [2,7,10,11,12,27,35] else
  if w = 24225 then [2,7,10,11,12,13,14] else
  if w = 29325 then [2,7,10,11,12,13,14] else
  if w = 36975 then [2,7,10,11,12,13,14,27,39] else
  if w = 39525 then [2,7,10,11,12,13,14,27] else
  if w = 47175 then [2,7,10,11,12,13,14,27,39,64] else
  if w = 52275 then [2,7,10,11,12,13,14,27,39,53] else
  if w = 32775 then [2,7,10,11,12,13,14,17,36,55] else
  if w = 41325 then [2,7,10,11,12,13,14,17,36] else
  if w = 44175 then [2,7,10,11,12,13,14,17] else
  if w = 52725 then [2,7,10,11,12,13,14,17,32,36,51,54,69] else
  if w = 50025 then [2,7,10,11,12,13,14,17,22,36,65] else
  if w = 53475 then [2,7,10,11,12,13,14,17,22,86] else
  [2,7,10,11,12,13,14,17,22,27,42,67,82]

private def short (w : ℕ) : List ℕ :=
  if w = 2145 then [1,3,5,11,13,15,33,39,55,65,143,165,195] else
  if w = 2805 then [1,3,5,11,15,17,33,51,55,85,165,187] else
  if w = 3135 then [1,3,5,11,15,19,33,55,57,95,165,209] else
  if w = 3795 then [1,3,5,11,15,23,33,55,69,115,165] else
  if w = 4785 then [1,3,5,11,15,29,33,55,87,145,165] else
  if w = 5115 then [1,3,5,11,15,31,33,55,93,155,165] else
  if w = 6105 then [1,3,5,11,15,33,37,55,111,165,185] else
  if w = 3315 then [1,3,5,13,15,17,39,51,65,85,195] else
  if w = 3705 then [1,3,5,13,15,19,39,57,65,95,195] else
  if w = 4485 then [1,3,5,13,15,23,39,65,69,115,195] else
  if w = 5655 then [1,3,5,13,15,29,39,65,87,145,195] else
  if w = 6045 then [1,3,5,13,15,31,39,65,93,155,195] else
  if w = 4845 then [1,3,5,15,17,19,51,57,85,95] else
  if w = 5865 then [1,3,5,15,17,23,51,69,85,115] else
  if w = 7395 then [1,3,5,15,17,29,51,85,87,145] else
  if w = 6555 then [1,3,5,15,19,23,57,69,95,115] else
  if w = 10725 then [1,3,5,11,13,15,25,33,39,55,65,75,143,165,195] else
  if w = 14025 then [1,3,5,11,15,17,25,33,51,55,75,85,165,187] else
  if w = 15675 then [1,3,5,11,15,19,25,33,55,57,75,95,165,209] else
  if w = 18975 then [1,3,5,11,15,23,25,33,55,69,75,115,165] else
  if w = 23925 then [1,3,5,11,15,25,29,33,55,75,87,145,165] else
  if w = 25575 then [1,3,5,11,15,25,31,33,55,75,93,155,165] else
  if w = 30525 then [1,3,5,11,15,25,33,37,55,75,111,165,185] else
  if w = 33825 then [1,3,5,11,15,25,33,41,55,75,123,165,205] else
  if w = 35475 then [1,3,5,11,15,25,33,43,55,75,129,165] else
  if w = 38775 then [1,3,5,11,15,25,33,47,55,75,141,165] else
  if w = 43725 then [1,3,5,11,15,25,33,53,55,75,159,165] else
  if w = 48675 then [1,3,5,11,15,25,33,55,59,75,165,177] else
  if w = 16575 then [1,3,5,13,15,17,25,39,51,65,75,85,195] else
  if w = 18525 then [1,3,5,13,15,19,25,39,57,65,75,95,195] else
  if w = 22425 then [1,3,5,13,15,23,25,39,65,69,75,115,195] else
  if w = 28275 then [1,3,5,13,15,25,29,39,65,75,87,145,195] else
  if w = 30225 then [1,3,5,13,15,25,31,39,65,75,93,155,195] else
  if w = 36075 then [1,3,5,13,15,25,37,39,65,75,111,185,195] else
  if w = 39975 then [1,3,5,13,15,25,39,41,65,75,123,195,205] else
  if w = 41925 then [1,3,5,13,15,25,39,43,65,75,129,195] else
  if w = 45825 then [1,3,5,13,15,25,39,47,65,75,141,195] else
  if w = 24225 then [1,3,5,15,17,19,25,51,57,75,85,95] else
  if w = 29325 then [1,3,5,15,17,23,25,51,69,75,85,115] else
  if w = 36975 then [1,3,5,15,17,25,29,51,75,85,87,145] else
  if w = 39525 then [1,3,5,15,17,25,31,51,75,85,93,155] else
  if w = 47175 then [1,3,5,15,17,25,37,51,75,85,111,185] else
  if w = 52275 then [1,3,5,15,17,25,41,51,75,85,123,205] else
  if w = 32775 then [1,3,5,15,19,23,25,57,69,75,95,115] else
  if w = 41325 then [1,3,5,15,19,25,29,57,75,87,95,145] else
  if w = 44175 then [1,3,5,15,19,25,31,57,75,93,95,155] else
  if w = 52725 then [1,3,5,15,19,25,37,57,75,95,111,185] else
  if w = 50025 then [1,3,5,15,23,25,29,69,75,87,115,145] else
  if w = 53475 then [1,3,5,15,23,25,31,69,75,93,115,155] else
  [1,3,5,15,25,29,31,75,87,93,145,155]

private def anchor (w : ℕ) : ℕ := w

private def bad (w b : ℕ) : Bool := (holes w).contains b

private def shf (w b : ℕ) : ℕ :=
  if !bad w (b-1) then 1 else if !bad w (b-2) then 2 else if !bad w (b-3) then 3 else if !bad w (b-4) then 4 else 5

private def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (fun d => decide (anchor w % d = 0 ∧ d < 1287)) &&
    (List.range 210).all (fun b => if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 5)
    else containedB [(b,b)] (subsetSumIvs (short w)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK2145 : smallOK 2145 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK2805 : smallOK 2805 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK3135 : smallOK 3135 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK3795 : smallOK 3795 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK4785 : smallOK 4785 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK5115 : smallOK 5115 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK6105 : smallOK 6105 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK3315 : smallOK 3315 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK3705 : smallOK 3705 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK4485 : smallOK 4485 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK5655 : smallOK 5655 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK6045 : smallOK 6045 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK4845 : smallOK 4845 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK5865 : smallOK 5865 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK7395 : smallOK 7395 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK6555 : smallOK 6555 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK10725 : smallOK 10725 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK14025 : smallOK 14025 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK15675 : smallOK 15675 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK18975 : smallOK 18975 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK23925 : smallOK 23925 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK25575 : smallOK 25575 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK30525 : smallOK 30525 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK33825 : smallOK 33825 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK35475 : smallOK 35475 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK38775 : smallOK 38775 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK43725 : smallOK 43725 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK48675 : smallOK 48675 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK16575 : smallOK 16575 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK18525 : smallOK 18525 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK22425 : smallOK 22425 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK28275 : smallOK 28275 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK30225 : smallOK 30225 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK36075 : smallOK 36075 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK39975 : smallOK 39975 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK41925 : smallOK 41925 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK45825 : smallOK 45825 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK24225 : smallOK 24225 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK29325 : smallOK 29325 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK36975 : smallOK 36975 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK39525 : smallOK 39525 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK47175 : smallOK 47175 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK52275 : smallOK 52275 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK32775 : smallOK 32775 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK41325 : smallOK 41325 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK44175 : smallOK 44175 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK52725 : smallOK 52725 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK50025 : smallOK 50025 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK53475 : smallOK 53475 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK67425 : smallOK 67425 = true := by decide +kernel

private lemma small_table : choices.all smallOK = true := by
  apply List.all_eq_true.mpr
  intro w hw
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact smallOK2145
  · exact smallOK2805
  · exact smallOK3135
  · exact smallOK3795
  · exact smallOK4785
  · exact smallOK5115
  · exact smallOK6105
  · exact smallOK3315
  · exact smallOK3705
  · exact smallOK4485
  · exact smallOK5655
  · exact smallOK6045
  · exact smallOK4845
  · exact smallOK5865
  · exact smallOK7395
  · exact smallOK6555
  · exact smallOK10725
  · exact smallOK14025
  · exact smallOK15675
  · exact smallOK18975
  · exact smallOK23925
  · exact smallOK25575
  · exact smallOK30525
  · exact smallOK33825
  · exact smallOK35475
  · exact smallOK38775
  · exact smallOK43725
  · exact smallOK48675
  · exact smallOK16575
  · exact smallOK18525
  · exact smallOK22425
  · exact smallOK28275
  · exact smallOK30225
  · exact smallOK36075
  · exact smallOK39975
  · exact smallOK41925
  · exact smallOK45825
  · exact smallOK24225
  · exact smallOK29325
  · exact smallOK36975
  · exact smallOK39525
  · exact smallOK47175
  · exact smallOK52275
  · exact smallOK32775
  · exact smallOK41325
  · exact smallOK44175
  · exact smallOK52725
  · exact smallOK50025
  · exact smallOK53475
  · exact smallOK67425

private lemma small_row {w : ℕ} (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, anchor w % d = 0 ∧ d < 1287) ∧
    ∀ b < 210, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 5)
    else containedB [(b,b)] (subsetSumIvs (short w))) = true := by
  have hx := List.all_eq_true.mp small_table w hw
  simpa only [smallOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] using hx

private lemma shift_ok {w : ℕ} (hw : w ∈ choices) (b : ℕ) (hb : b < 210) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 5 := by
  simpa only [hh, if_true, decide_eq_true_eq] using (small_row hw).2 b hb

private lemma small_rep {w B b : ℕ} (hw : w ∈ choices) (hP0 : anchor w ∣ B) (hB : 1287 ≤ B)
    (hb : b < 210) (hbad : bad w b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := small_row hw
  have hsub : (short w).toFinset ⊆ B.properDivisors := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans (Nat.dvd_of_mod_eq_zero h0) hP0, by omega⟩
  have h0 : containedB [(b,b)] (subsetSumIvs (short w)) = true := by
    simpa [hbad] using ht b hb
  exact validIvs_contained (validIvs_sub hsub (validIvs_subsetSumIvs _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

private lemma half_core {w A q B : ℕ} (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 6 * q + 419 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 420 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 210 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 210) q
  have hml := Nat.mod_lt (t - 210) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 210 ≤ a ∧ a ≤ 6 * q + 209 ∧
      (b < 210 → bad w b = false) ∧ q * b + 210 ≤ t := by
    by_cases hbad : (t - 210) / q < 210 ∧ bad w ((t - 210) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok hw _ hbad.1 hbad.2
      have hqs : q * shf w ((t - 210) / q) ≤ q * 5 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf w ((t - 210) / q) ≤ q * ((t - 210) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 210) / q - shf w ((t - 210) / q)) =
          q * ((t - 210) / q) - q * shf w ((t - 210) / q) := Nat.mul_sub _ _ _
      exact ⟨210 + (t - 210) % q + q * shf w ((t - 210) / q), (t - 210) / q - shf w ((t - 210) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨210 + (t - 210) % q, (t - 210) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad w ((t - 210) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 210 with hb | hb
    · exact small_rep hw (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 210 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {w A q : ℕ} (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 6 * q + 419 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 420 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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
    · exact half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1620/1000 -/

private lemma grow' {w A q : ℕ} (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1620 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 6 * q + 419 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1620 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 420 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1620 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 13 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 1287 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1620 * A) = 1620 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1620 * (A * q ^ e) = (1620 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {w A q : ℕ} (hw : w ∈ choices) (hA : 1287 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1620 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 10 * q + 720 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1620 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hw hA hP0 hP hr hq hqA hlo (by omega) e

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/239d1aef4f58100cd864b100c7289cb969a4fa30/proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H2.R1.H2.R1.H1.lean#L859-L870 (via LTS Wiki)
private theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

-- The sorted tail of small divisors supplies an initial interval.
-- A larger divisor may extend it whenever the translated interval touches it.
private def buildInterval : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, high =>
    if x ≤ 900 then containedB [(210,high)] (subsetSumIvs (x::xs))
    else decide (210+x ≤ high-x+1) && buildInterval xs (high-x)

private lemma buildInterval_ok {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : buildInterval xs high = true) :
    ∀ t, 210 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
  induction xs generalizing high with
  | nil => simp [buildInterval] at hc
  | cons x xs ih =>
    rw [buildInterval] at hc
    split at hc
    · exact validIvs_contained (validIvs_subsetSumIvs _ hd) hc _ (List.mem_singleton_self _)
    · rw [Bool.and_eq_true] at hc
      obtain ⟨htouch,htail⟩ := hc
      obtain ⟨hx,hnd⟩ := List.nodup_cons.mp hd
      intro t ht ht'
      rw [List.toFinset_cons]
      exact subsetSumIntervalInsert (by simpa using hx : x ∉ xs.toFinset)
        (ih hnd htail) (of_decide_eq_true htouch) t ht (by omega)

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 420) ||
    buildInterval ((divsS fs).filter (fun d => decide (d < P))) (S - P - 210)) &&
  decide (1620 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1620 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ((divsS fs).filter (fun d => decide (d < P))).toFinset ⊆ P.properDivisors := by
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
  · obtain ⟨U,hu,hs⟩ := buildInterval_ok ((nodup_of_descB hnd).filter _) hc t ht (by omega)
    exact ⟨U,hu.trans hv,hs⟩

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
private structure Covered (w A S : ℕ) : Prop where
  lower : 1287 ≤ A
  member : w ∈ choices
  factor : anchor w ∣ A
  total : ∑ d ∈ A.divisors, d = S
  interval : PP A
  ratio : 1620 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma extend {w A S p : ℕ} (h : Covered w A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 10*p+720 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {w n : ℕ} (hc : w ∈ choices) (hn : 1287 ≤ n) (hd : anchor w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, ∑ d ∈ n.divisors, d = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 210 with h | h
    · apply small_rep hc hd hn h
      by_contra he
      have hb : e ∈ holes w := List.contains_iff_mem.mp (show bad w e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hU hsum

private def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13

private def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
private def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

private lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 17 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 17 → ¬ q ∣ i := by
    intro i hi hi' hm
    have := Nat.le_of_dvd hi hm
    omega
  simp only [nd 2 (by decide) (by decide), nd 3 (by decide) (by decide),
    nd 5 (by decide) (by decide), nd 7 (by decide) (by decide),
    nd 11 (by decide) (by decide), nd 13 (by decide) (by decide), or_self, not_false_eq_true]

set_option maxHeartbeats 750000 in
private lemma wide_ok {q : ℕ} (hq : q.Prime) (hl : 128 ≤ q) : wide.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wide
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 128 → ¬ q ∣ i := by
    intro i hi hi' hm
    have := Nat.le_of_dvd hi hm
    omega
  simp only [nd 2 (by decide) (by decide),
    nd 3 (by decide) (by decide),
    nd 5 (by decide) (by decide),
    nd 7 (by decide) (by decide),
    nd 11 (by decide) (by decide),
    nd 13 (by decide) (by decide),
    nd 17 (by decide) (by decide),
    nd 19 (by decide) (by decide),
    nd 23 (by decide) (by decide),
    nd 29 (by decide) (by decide),
    nd 31 (by decide) (by decide),
    nd 37 (by decide) (by decide),
    nd 41 (by decide) (by decide),
    nd 43 (by decide) (by decide),
    nd 47 (by decide) (by decide),
    nd 53 (by decide) (by decide),
    nd 59 (by decide) (by decide),
    nd 61 (by decide) (by decide),
    nd 67 (by decide) (by decide),
    nd 71 (by decide) (by decide),
    nd 73 (by decide) (by decide),
    nd 79 (by decide) (by decide),
    nd 83 (by decide) (by decide),
    nd 89 (by decide) (by decide),
    nd 97 (by decide) (by decide),
    nd 101 (by decide) (by decide),
    nd 103 (by decide) (by decide),
    nd 107 (by decide) (by decide),
    nd 109 (by decide) (by decide),
    nd 113 (by decide) (by decide),
    nd 127 (by decide) (by decide), or_self, not_false_eq_true]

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

-- If U is the final prime power and V is its divisor sum then
-- V-1 is the prime times V-U. This gives an exact divisibility test.
private def rejectPower (r R T e : ℕ) : Bool :=
  let U := R/r^e
  let V := T/sigmaPE r e
  R % r^e != 0 || T % sigmaPE r e != 0 || decide (V ≤ U) || (V-1) % (V-U) != 0

-- If R = r*s and T = (r+1)*(s+1) then the discriminant is (s-r)^2.
private def badSquare (R T : ℕ) : Bool :=
  let D := (T-R-1)^2 - 4*R
  decide (D.sqrt ^ 2 + 4*R ≠ (T-R-1)^2)

-- The smaller of the final two primes lies between R/(T-R) and 2*T/(T-R).
private def extra (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  lo != 0 && decide (R < T) && ((decide (R < (R/(T-R))^3) && badSquare R T) ||
    (decide (cap < 400) &&
    ((decide (128 ≤ lo) && Nat.gcd wide R != 1) ||
      scan (fun j =>
        let r := l+2*j
        R % r != 0 || scan (fun d => rejectPower r R T (d+1)) 8) ((cap+2-l)/2))))

-- A Bézout coefficient w with 2*A*w = g modulo S, for g = gcd(2*A,S),
-- forces g*R = -t*w modulo S. Check the coefficient before using it.
private def reject (lo A S t g x : ℕ) : Bool :=
  let R := x / g
  decide (g * (10^21 / A) < x) || x % g != 0 || (2*A*R+t) % S != 0 ||
    Nat.gcd wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0) || extra lo R ((2*A*R+t)/S)

private def residueTest (lo A S t : ℕ) : Bool :=
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0
  let m := (t*w) % S
  let n := (g * (10^21 / A) + S) / S
  decide (S % 4 = 0 ∧ (2*A+t) % 4 ≠ 0) || t % g != 0 || (decide (n ≤ if lo = 0 then 128 else if 10^21/A < (S/(2*A-S))^3 then 4608 else 10) && (2*A*w % S == g % S) &&
    scan (fun j => reject lo A S t g (S*(j+1)-m)) n)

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

private lemma clean_power {p : ℕ} (hp : p.Prime) (h : 17 ≤ p) (i : ℕ) :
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

private lemma residue_false {lo A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) (hxtra : extra lo R T = false) : residueTest lo A S t = false := by
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0
  let m := t*w % S
  have hg : Nat.gcd (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg ht
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject lo A S t g (g * R) = false := by
    have hcop : Nat.gcd wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (Nat.mul_le_mul_left g hcap)
    simp only [reject, Nat.mul_div_cancel_left _ hg0, hcop, bne_self_eq_false,
      Nat.mod_eq_zero_of_dvd (dvd_mul_right g R), Nat.mod_eq_zero_of_dvd (dvd_mul_right S T),
      decide_eq_false H, Bool.false_or, ← h, Nat.mul_div_cancel_left _ hs, hxtra, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest lo A S t = true := by simpa using he
  have hpar : ¬ (S % 4 = 0 ∧ (2*A+t) % 4 ≠ 0) := by
    rintro ⟨hm4,hn4⟩
    have hr2 : ¬ 2 ∣ R := by
      intro h2
      have hdiv := Nat.dvd_gcd (by decide : 2 ∣ wheel) h2
      rw [show Nat.gcd wheel R = 1 from hw.1] at hdiv
      omega
    have hm : 4 ∣ S*T := (Nat.dvd_of_mod_eq_zero hm4).mul_right T
    obtain ⟨k,hk⟩ := (show Odd R from Nat.odd_iff.mpr (by omega))
    rw [h, hk, show 2*A*(2*k+1)+t = 4*(A*k)+(2*A+t) by ring] at hm
    omega
  simp only [residueTest, decide_eq_false hpar, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨-, hco⟩, hscan⟩ := hx
  have hco' : 2*A*w ≡ g [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ g * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  have hm0 := Nat.mul_pos hg0 hr
  have hlim := Nat.mul_le_mul_left g hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    simp only [this, mul_zero] at hk
    omega
  have hk1 : k ≤ (g * (10^21 / A) + S) / S := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm k]
    omega
  have hj := scan_ok hscan (i := k-1) (show k-1 < (g * (10^21 / A) + S) / S by omega)
  change reject lo A S t g (S*(k-1+1)-m) = true at hj
  rw [Nat.sub_add_cancel hk0, ← hk, Nat.add_sub_cancel, hre] at hj
  contradiction

private def first (x k i j b : ℕ) := 3 * 5^i * x^j * k^b
private def firstSum (x k i j b : ℕ) := 4 * sigmaPE 5 i * sigmaPE x j * sigmaPE k b
private def trial4 (x k i j b : ℕ) :=
  baseOK (first x k i j b) (firstSum x k i j b) [(3,1),(5,i),(x,j),(k,b)]
private def trial5 (x k i j b p d : ℕ) :=
  baseOK (first x k i j b*p^d) (firstSum x k i j b*sigmaPE p d) [(3,1),(5,i),(x,j),(k,b),(p,d)]

private def tag (x k i : ℕ) := if i = 1 then 15*x*k else 75*x*k
private def pairs : List (ℕ × ℕ) := [(11, 13),(11, 17),(11, 19),(11, 23),(11, 29),(11, 31),(11, 37),(11, 41),(11, 43),(11, 47),(11, 53),(11, 59),(13, 17),(13, 19),(13, 23),(13, 29),(13, 31),(13, 37),(13, 41),(13, 43),(13, 47),(17, 19),(17, 23),(17, 29),(17, 31),(17, 37),(17, 41),(19, 23),(19, 29),(19, 31),(19, 37),(23, 29),(23, 31),(29, 31)]
private def singles : List (ℕ × ℕ) := [(11, 13),(11, 17),(11, 19),(11, 23),(11, 29),(11, 31),(11, 37),(13, 17),(13, 19),(13, 23),(13, 29),(13, 31),(17, 19),(17, 23),(17, 29),(19, 23)]
private def fifths : List ℕ := [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]
private def fits (x k p : ℕ) := decide (k < p ∧ 30*(x-1)*(k-1)*(p-1)^5 < 24*x*k*p^5)

private def following (k : ℕ) : ℕ :=
  if k < 17 then 17 else
  if k < 19 then 19 else
  if k < 23 then 23 else
  if k < 29 then 29 else
  if k < 31 then 31 else
  if k < 37 then 37 else
  if k < 41 then 41 else
  if k < 43 then 43 else
  if k < 47 then 47 else
  if k < 53 then 53 else
  if k < 59 then 59 else
  if k < 61 then 61 else
  if k < 67 then 67 else
  if k < 71 then 71 else
  if k < 73 then 73 else
  if k < 79 then 79 else
  if k < 83 then 83 else
  if k < 89 then 89 else
  97

private def tailSize (k : ℕ) : ℕ :=
  let p := following k
  let q := following p
  let r := following q
  let s := following r
  let v := following s
  p*q*r*s*v

private def tailDen (k : ℕ) : ℕ :=
  let p := following k
  let q := following p
  let r := following q
  let s := following r
  let v := following s
  (p-1)*(q-1)*(r-1)*(s-1)*(v-1)

private def prune (A S k : ℕ) : Bool :=
  decide (10^21 ≤ A * tailSize k ∨ 2*A ≤ S ∨ S * tailSize k ≤ 2*A*tailDen k)

-- Divisors of the part of w coprime to q supply short representatives
-- of the residue classes that we need when increasing an exponent.
private def smallPart (w q : ℕ) :=
  if q = 5 then w/25 else if w % q = 0 then w/q else w

private def digits (w q : ℕ) := (short w).filter (fun d => smallPart w q % d == 0)

private def complete (w q : ℕ) : Bool :=
  let D := digits w q
  let K := smallPart w q
  decide (0 < K ∧ K ∣ w ∧ ¬q ∣ K ∧ D.Nodup) &&
    scan (fun r => (List.range 7).any (fun j =>
      let a := r+j*q
      decide (a ≤ 113) && a % q == r && containedB [(a,a)] (subsetSumIvs D))) q

private def Half (w R A : ℕ) : Prop := 10000 ≤ A ∧ 2*(210*R+113) ≤ A ∧ w ∣ A ∧
  ∀ t, 210 ≤ t → 2*t ≤ A → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private lemma half_mul {w R A q : ℕ} (hc : complete w q = true)
    (hq : q.Prime) (hR : q ≤ R) (h : Half w R A) : Half w R (q*A) := by
  obtain ⟨ha,hbound,hw,hi⟩ := h
  have hl := Nat.le_mul_of_pos_left A hq.pos
  refine ⟨ha.trans hl,hbound.trans hl,hw.mul_left _,?_⟩
  intro t ht hhi
  by_cases ht' : 2*t ≤ A
  · obtain ⟨U,hu,hz⟩ := hi t ht ht'
    refine ⟨U,?_,hz⟩
    intro d hd
    obtain ⟨hdv,hle⟩ := Nat.mem_properDivisors.mp (hu hd)
    exact Nat.mem_properDivisors.mpr ⟨hdv.mul_left _,by omega⟩
  simp only [complete,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hpos,hfactor,hnd,hn⟩,hr⟩ := hc
  obtain ⟨j,_,hgood⟩ := List.any_eq_true.mp (scan_ok hr (Nat.mod_lt t hq.pos))
  let a := t % q + j*q
  change (decide (a ≤ 113) && a % q == t%q && containedB [(a,a)] (subsetSumIvs (digits w q))) = true at hgood
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hgood
  have ham := hgood.1.1
  have hd : (digits w q).toFinset ⊆ (smallPart w q).divisors := by
    intro d hm
    have hx := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (eq_of_beq hx),by omega⟩
  obtain ⟨U,hu,hs⟩ := validIvs_contained
    (validIvs_sub hd (validIvs_subsetSumIvs _ hn)) hgood.2 _ (List.mem_singleton_self _) a le_rfl le_rfl
  have hdv : q ∣ t-a := Nat.dvd_of_mod_eq_zero (by
    have h1 := Nat.div_add_mod a q
    have h2 := Nat.div_add_mod t q
    rw [hgood.1.2] at h1
    have he : t-a = q*(t/q-a/q) := by rw [Nat.mul_sub]; omega
    rw [he,Nat.mul_mod_right])
  obtain ⟨b,hb⟩ := hdv
  have hb' : a+q*b = t := by omega
  have hlo : 210 ≤ b := by
    by_contra! hn'
    have hz := Nat.mul_le_mul hR (by omega : b ≤ 209)
    rw [mul_comm R 209] at hz
    omega
  have htop : 2*b ≤ A := Nat.le_of_mul_le_mul_left (by
    rw [← mul_assoc,mul_comm q 2,mul_assoc]
    omega) hq.pos
  obtain ⟨V,hv,hs'⟩ := hi b hlo htop
  obtain ⟨T,huv,hsum⟩ := combine hpos hq hnd (dvd_trans hfactor hw) (by omega) hu hv
  exact ⟨T,huv,by rwa [hsum,hs,hs']⟩

private lemma half_pow {w R A q : ℕ} (hc : complete w q = true)
    (hq : q.Prime) (hR : q ≤ R) (h : Half w R A) (i : ℕ) : Half w R (A*q^i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ,← mul_assoc,mul_comm _ q]
    exact half_mul hc hq hR ih

private lemma pp_of_half {w R A S : ℕ} (h : Half w R A) (hd : S < 2*A)
    (hs : ∑ d ∈ A.divisors, d = S) : PP A := by
  obtain ⟨ha,_,_,hi⟩ := h
  have hb := sum_div_split (show 0 < A by omega)
  intro t ht hu
  by_cases hlow : 2*t ≤ A
  · exact hi t ht hlow
  obtain ⟨U,hu',hz⟩ := hi (S-A-t) (by omega) (by omega)
  refine ⟨A.properDivisors \ U,Finset.sdiff_subset,?_⟩
  have := Finset.sum_sdiff (f := fun d : ℕ => d) hu'
  omega

-- Embedding all divisors by scaling transfers the ratio lower bound
-- from the seed to any multiple, including repeated prime factors.
private lemma transfer {D A : ℕ} (h : D ∣ A) (ha : 0 < A)
    (hr : 1620*D ≤ 1000*∑ d ∈ D.divisors, d) :
    1620*A ≤ 1000*∑ d ∈ A.divisors, d := by
  obtain ⟨m,rfl⟩ := h
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at ha)
  have hs : D.divisors.image (fun x => x*m) ⊆ (D*m).divisors := by
    intro d hd
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hv).1 (dvd_refl m),ha.ne'⟩
  have he := Finset.sum_le_sum_of_subset (f := fun t : ℕ => t) hs
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hm h),← Finset.sum_mul] at he
  calc
    _ = 1620*D*m := by ring
    _ ≤ (1000*∑ d ∈ D.divisors, d)*m := Nat.mul_le_mul_right m hr
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ he

-- With two copies of 5 the four smallest prime powers suffice.
-- Otherwise include the fifth prime once before extending the interval.
private def startSquare (x k : ℕ) : Bool :=
  let w := 75*x*k
  decide (10000 ≤ w ∧ 2*(210*k+113) ≤ w) &&
    complete w 5 && complete w x && complete w k && trial4 x k 2 1 1

private def startSingle (x k : ℕ) : Bool :=
  let w := 15*x*k
  complete w x && complete w k &&
    fifths.all (fun p => !fits x k p || (complete w p && trial5 x k 1 1 1 p 1))

private def singleLimit (x k : ℕ) : Bool :=
  decide (2*(3*5*(x-1)*(k-1))*tailDen k < 24*x*k*tailSize k)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_13 : startSquare 11 13 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_17 : startSquare 11 17 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_19 : startSquare 11 19 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_23 : startSquare 11 23 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_29 : startSquare 11 29 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_31 : startSquare 11 31 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_37 : startSquare 11 37 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_41 : startSquare 11 41 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_43 : startSquare 11 43 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_47 : startSquare 11 47 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_53 : startSquare 11 53 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_11_59 : startSquare 11 59 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_13_17 : startSquare 13 17 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_13_19 : startSquare 13 19 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_13_23 : startSquare 13 23 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_13_29 : startSquare 13 29 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_13_31 : startSquare 13 31 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_13_37 : startSquare 13 37 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_13_41 : startSquare 13 41 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_13_43 : startSquare 13 43 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_13_47 : startSquare 13 47 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_17_19 : startSquare 17 19 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_17_23 : startSquare 17 23 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_17_29 : startSquare 17 29 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_17_31 : startSquare 17 31 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_17_37 : startSquare 17 37 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_17_41 : startSquare 17 41 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_19_23 : startSquare 19 23 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_19_29 : startSquare 19 29 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_19_31 : startSquare 19 31 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_19_37 : startSquare 19 37 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_23_29 : startSquare 23 29 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_23_31 : startSquare 23 31 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSquare_29_31 : startSquare 29 31 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma startSquare_ok {x k : ℕ} (hm : (x,k) ∈ pairs) : startSquare x k = true := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact startSquare_11_13
  · exact startSquare_11_17
  · exact startSquare_11_19
  · exact startSquare_11_23
  · exact startSquare_11_29
  · exact startSquare_11_31
  · exact startSquare_11_37
  · exact startSquare_11_41
  · exact startSquare_11_43
  · exact startSquare_11_47
  · exact startSquare_11_53
  · exact startSquare_11_59
  · exact startSquare_13_17
  · exact startSquare_13_19
  · exact startSquare_13_23
  · exact startSquare_13_29
  · exact startSquare_13_31
  · exact startSquare_13_37
  · exact startSquare_13_41
  · exact startSquare_13_43
  · exact startSquare_13_47
  · exact startSquare_17_19
  · exact startSquare_17_23
  · exact startSquare_17_29
  · exact startSquare_17_31
  · exact startSquare_17_37
  · exact startSquare_17_41
  · exact startSquare_19_23
  · exact startSquare_19_29
  · exact startSquare_19_31
  · exact startSquare_19_37
  · exact startSquare_23_29
  · exact startSquare_23_31
  · exact startSquare_29_31

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_11_13 : startSingle 11 13 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_11_17 : startSingle 11 17 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_11_19 : startSingle 11 19 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_11_23 : startSingle 11 23 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_11_29 : startSingle 11 29 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_11_31 : startSingle 11 31 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_11_37 : startSingle 11 37 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_13_17 : startSingle 13 17 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_13_19 : startSingle 13 19 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_13_23 : startSingle 13 23 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_13_29 : startSingle 13 29 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_13_31 : startSingle 13 31 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_17_19 : startSingle 17 19 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_17_23 : startSingle 17 23 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_17_29 : startSingle 17 29 = true := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 44000000 in
private lemma startSingle_19_23 : startSingle 19 23 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma startSingle_ok {x k : ℕ} (hm : (x,k) ∈ singles) : startSingle x k = true := by
  simp only [singles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact startSingle_11_13
  · exact startSingle_11_17
  · exact startSingle_11_19
  · exact startSingle_11_23
  · exact startSingle_11_29
  · exact startSingle_11_31
  · exact startSingle_11_37
  · exact startSingle_13_17
  · exact startSingle_13_19
  · exact startSingle_13_23
  · exact startSingle_13_29
  · exact startSingle_13_31
  · exact startSingle_17_19
  · exact startSingle_17_23
  · exact startSingle_17_29
  · exact startSingle_19_23

private lemma first_free {x k p : ℕ} (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hp : p.Prime) (hl : k < p) (i j b : ℕ) :
    ¬ p ∣ first x k i j b :=
  ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp
    (fun hm => absurd (Nat.le_of_dvd (by decide : 0 < 3) hm) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 5) (by omega)))
    (ndvd_pow hp hx (by omega))) (ndvd_pow hp hk (by omega))

private lemma first_sum {x k : ℕ} (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (i j b : ℕ) :
    ∑ d ∈ (first x k i j b).divisors, d = firstSum x k i j b := by
  have h5 : Nat.Prime 5 := by decide
  have hsmall (p : ℕ) (hp : 5 ≤ p) : ¬ p ∣ 3 :=
    fun hm => absurd (Nat.le_of_dvd (by decide : 0 < 3) hm) (by omega)
  have hn : ¬ x ∣ 3*5^i := ndvd_mul2 hx (hsmall x (by omega)) (ndvd_pow hx h5 (by omega))
  have hn' : ¬ k ∣ 3*5^i*x^j :=
    ndvd_mul2 hk (ndvd_mul2 hk (hsmall k (by omega)) (ndvd_pow hk h5 (by omega)))
      (ndvd_pow hk hx (by omega))
  have h3 : ∑ d ∈ (3:ℕ).divisors, d = 4 := by
    simpa only [pow_one,show sigmaPE 3 1 = 4 by decide] using sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 1
  rw [first,firstSum,sig_mul_pow hk hn' b,sig_mul_pow hx hn j,
    sig_mul_pow h5 (hsmall 5 le_rfl) i,h3]

private lemma first_min {x k i j b : ℕ} (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) : 2145 ≤ first x k i j b :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3)
    (Nat.le_self_pow (by omega : i ≠ 0) 5)) (hx0.trans (Nat.le_self_pow (by omega : j ≠ 0) x)))
    ((by omega : 13 ≤ k).trans (Nat.le_self_pow (by omega : b ≠ 0) k))


private lemma to_half {D R w S : ℕ} {fs : List (ℕ × ℕ)}
    (ha : 10000 ≤ D) (hb : 2*(210*R+113) ≤ D) (hw : w ∣ D)
    (hs : ∑ d ∈ D.divisors, d = S) (ht : baseOK D S fs = true) :
    Half w R D ∧ 1620*D ≤ 1000*∑ d ∈ D.divisors, d := by
  obtain ⟨hi,hr⟩ := pp_of_baseOK hs ht
  exact ⟨⟨ha,hb,hw,fun t ht' hl => hi t ht' (by omega)⟩,hr⟩

private lemma from_half {w R A S D : ℕ} (hm : w ∈ choices) (hh : Half w R A)
    (hd : S < 2*A) (hs : ∑ d ∈ A.divisors, d = S)
    (hv : D ∣ A) (hr : 1620*D ≤ 1000*∑ d ∈ D.divisors, d) :
    Covered w A S :=
  ⟨(by decide : 1287 ≤ 10000).trans hh.1,hm,hh.2.2.1,hs,pp_of_half hh hd hs,
   transfer hv (lt_of_lt_of_le (by decide : 0 < 10000) hh.1) hr⟩

set_option maxHeartbeats 1800000 in
private lemma square_covered {x k i j b : ℕ}
    (hm : 75*x*k ∈ choices) (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hd : firstSum x k i j b < 2*first x k i j b)
    (ht : startSquare x k = true) :
    Covered (75*x*k) (first x k i j b) (firstSum x k i j b) := by
  simp only [startSquare,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨ha,hsize⟩,c5⟩,cx⟩,ck⟩,hz⟩ := ht
  have he : first x k 2 1 1 = 75*x*k := by unfold first; ring
  obtain ⟨h,hr⟩ := to_half (D := first x k 2 1 1) (w := 75*x*k) (R := k)
    (by rwa [he]) (by rwa [he]) (by rw [he]) (first_sum hx hk hx0 hk0 2 1 1) hz
  have hh := half_pow ck hk le_rfl (half_pow cx hx (by omega)
    (half_pow c5 (by decide : Nat.Prime 5) (by omega) h (i-2)) (j-1)) (b-1)
  have heq : first x k 2 1 1 * 5^(i-2) * x^(j-1) * k^(b-1) = first x k i j b := by
    calc
      _ = 3 * 5^(2+(i-2)) * x^(1+(j-1)) * k^(1+(b-1)) := by
        unfold first
        simp only [pow_add]
        ring
      _ = _ := by rw [Nat.add_sub_of_le hi,Nat.add_sub_of_le hj,Nat.add_sub_of_le hb]; rfl
  rw [heq] at hh
  exact from_half hm hh hd (first_sum hx hk hx0 hk0 i j b)
    (by rw [he]; exact hh.2.2.1) hr

set_option maxHeartbeats 2200000 in
private lemma single_covered {x k j b p d : ℕ}
    (hm : 15*x*k ∈ choices) (hx : x.Prime) (hk : k.Prime) (hp : p.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hp0 : k+2 ≤ p) (hp17 : 17 ≤ p)
    (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hp1 : p ∈ fifths) (hp2 : fits x k p = true)
    (hdef : firstSum x k 1 j b*sigmaPE p d < 2*(first x k 1 j b*p^d))
    (ht : startSingle x k = true) :
    Covered (15*x*k) (first x k 1 j b*p^d) (firstSum x k 1 j b*sigmaPE p d) := by
  simp only [startSingle,Bool.and_eq_true] at ht
  obtain ⟨⟨cx,ck⟩,hs⟩ := ht
  have hv := List.all_eq_true.mp hs p hp1
  simp only [hp2,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hv
  obtain ⟨cp,hz⟩ := hv
  have htot (l m n : ℕ) : ∑ t ∈ (first x k 1 l m*p^n).divisors, t =
      firstSum x k 1 l m*sigmaPE p n := by
    rw [sig_mul_pow hp (first_free hx hk hx0 hk0 hp (by omega) 1 l m) n,
      first_sum hx hk hx0 hk0]
  have hbase : first x k 1 1 1 * p^1 = 15*x*k*p := by unfold first; ring
  have hlo := Nat.mul_le_mul_right p (first_min (i := 1) (j := 1) (b := 1)
    hx0 hk0 le_rfl le_rfl le_rfl)
  obtain ⟨h,hr⟩ := to_half (D := first x k 1 1 1*p^1) (w := 15*x*k) (R := p)
    (by rw [pow_one]; omega) (by rw [pow_one]; omega)
    (by rw [hbase]; exact dvd_mul_right _ _) (htot 1 1 1) hz
  have hh := half_pow cp hp le_rfl (half_pow ck hk (by omega)
    (half_pow cx hx (by omega) h (j-1)) (b-1)) (d-1)
  have heq : first x k 1 1 1 * p^1 * x^(j-1) * k^(b-1) * p^(d-1) = first x k 1 j b*p^d := by
    calc
      _ = 3 * 5^1 * x^(1+(j-1)) * k^(1+(b-1)) * p^(1+(d-1)) := by
        unfold first
        simp only [pow_add]
        ring
      _ = _ := by rw [Nat.add_sub_of_le hj,Nat.add_sub_of_le hb,Nat.add_sub_of_le hd]; rfl
  have hdiv : first x k 1 1 1*p^1 ∣ first x k 1 j b*p^d := by
    rw [← heq]
    exact ((dvd_mul_right _ _).mul_right _).mul_right _
  rw [heq] at hh
  exact from_half hm hh hdef (htot j b d) hdiv hr

private def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || residueTest (if m = 2 then p else 0) A S t

private def below (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

private def outside (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || below A S m n

-- The final upper bound is always checked in expand.
private def seek (A S m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | fuel+1, l, u =>
    let mid := (l+u)/2
    if outside A S m mid then seek A S m fuel l mid else seek A S m fuel mid u

private def low (A S lo : ℕ) : ℕ := max lo (S / (2*A-S) + 1)

private def expand (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := max 2 (seek A S m 14 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && scan (fun j =>
    let p := l+2*j
    Nat.gcd wheel p != 1 || (decide (128 ≤ p) && Nat.gcd wide p != 1) ||
      outside A S m p ||
      scan (fun d => f p (A * p^(d+1)) (S * sigmaPE p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else if 10^21 ≤ A * p^(m+2) then 2 else if 10^21 ≤ A * p^(m+3) then 3 else 10)) ((cap+1-l)/2)

private def finalTest (t r A S : ℕ) : Bool :=
  let D := 2*A-S
  let l := max (r+2) ((S-t)/D)
  decide (2*A ≤ S) || scan (fun i =>
    let s := l+i
    (S-t) % s != 0 || scan (fun j => decide (10^21 ≤ A*s^(j+1) ∨ S*sigmaPE s (j+1) ≠ 2*A*s^(j+1)+t)) 8)
    (2*A/D+1-l)

private def afterR (t r A S : ℕ) : Bool :=
  let l := max 29 (r+2)
  below A S 2 l || cut A S t 2 l || expand A S 2 l (finalTest t)

private def afterQ (z c p t q A S : ℕ) : Bool :=
  let l := max 23 (q+2)
  (q/2+3*p) % c != z || cut A S t 3 l || expand A S 3 l (afterR t)

private def afterP (z c t p A S : ℕ) : Bool :=
  let l := max 19 (p+2)
  cut A S t 4 l || expand A S 4 l (afterQ z c p t)

private def row (x k i z c A S : ℕ) : Bool :=
  let l := max 17 (k+2)
  (holes (tag x k i)).all (fun t => cut A S t 5 l || expand A S 5 l (afterP z c t))

private def part (x k i c z : ℕ) : Bool :=
  scan (fun j => scan (fun b =>
    let A := first x k i (j+1) (b+1)
    let S := firstSum x k i (j+1) (b+1)
    prune A S k || row x k i z c A S) 10) 11


-- Divide the longer searches by the residue of q/2 + 3*p.
private def groups (x k i : ℕ) : ℕ :=
  (if x = 13 ∧ k = 19 ∧ i = 1 then 16 else
   if x = 11 ∧ k = 13 ∧ i = 2 then 10 else
   if x = 17 ∧ k = 19 ∧ i = 1 then 6 else
   if x = 13 ∧ k = 23 ∧ i = 1 then 4 else
   if x = 13 ∧ k = 17 ∧ i = 2 then 2 else
   if x = 11 ∧ k = 17 ∧ i = 2 then 2 else
   if x = 17 ∧ k = 23 ∧ i = 1 then 1 else
   0) + 1

private def chunk (x k i : ℕ) : Bool :=
  scan (part x k i (groups x k i)) (groups x k i)

private def searchBlock (x k : ℕ) := scan (fun i => chunk x k (i+1)) 16

-- The individual tables below are closed reductions checked by the kernel.
-- None depend on evaluated or externally computed values.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_1 : chunk 11 13 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_0 : part 11 13 2 11 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_1 : part 11 13 2 11 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_2 : part 11 13 2 11 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_3 : part 11 13 2 11 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_4 : part 11 13 2 11 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_5 : part 11 13 2 11 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_6 : part 11 13 2 11 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_7 : part 11 13 2 11 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_8 : part 11 13 2 11 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_9 : part 11 13 2 11 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_13_2_10 : part 11 13 2 11 10 = true := by decide +kernel

private lemma chunk_11_13_2 : chunk 11 13 2 = true := by
  unfold chunk
  rw [show groups 11 13 2 = 11 by decide]
  simp only [scan,Bool.and_eq_true]
  exact ⟨part_11_13_2_10, part_11_13_2_9, part_11_13_2_8, part_11_13_2_7, part_11_13_2_6, part_11_13_2_5, part_11_13_2_4, part_11_13_2_3, part_11_13_2_2, part_11_13_2_1, part_11_13_2_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_3 : chunk 11 13 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_4 : chunk 11 13 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_5 : chunk 11 13 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_6 : chunk 11 13 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_7 : chunk 11 13 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_8 : chunk 11 13 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_9 : chunk 11 13 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_10 : chunk 11 13 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_11 : chunk 11 13 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_12 : chunk 11 13 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_13 : chunk 11 13 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_14 : chunk 11 13 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_15 : chunk 11 13 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_13_16 : chunk 11 13 16 = true := by decide +kernel

private lemma searchBlock_11_13 : searchBlock 11 13 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_13_16, chunk_11_13_15, chunk_11_13_14, chunk_11_13_13, chunk_11_13_12, chunk_11_13_11, chunk_11_13_10, chunk_11_13_9, chunk_11_13_8, chunk_11_13_7, chunk_11_13_6, chunk_11_13_5, chunk_11_13_4, chunk_11_13_3, chunk_11_13_2, chunk_11_13_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_1 : chunk 11 17 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_17_2_0 : part 11 17 2 3 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_17_2_1 : part 11 17 2 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_11_17_2_2 : part 11 17 2 3 2 = true := by decide +kernel

private lemma chunk_11_17_2 : chunk 11 17 2 = true := by
  unfold chunk
  rw [show groups 11 17 2 = 3 by decide]
  simp only [scan,Bool.and_eq_true]
  exact ⟨part_11_17_2_2, part_11_17_2_1, part_11_17_2_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_3 : chunk 11 17 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_4 : chunk 11 17 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_5 : chunk 11 17 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_6 : chunk 11 17 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_7 : chunk 11 17 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_8 : chunk 11 17 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_9 : chunk 11 17 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_10 : chunk 11 17 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_11 : chunk 11 17 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_12 : chunk 11 17 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_13 : chunk 11 17 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_14 : chunk 11 17 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_15 : chunk 11 17 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_17_16 : chunk 11 17 16 = true := by decide +kernel

private lemma searchBlock_11_17 : searchBlock 11 17 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_17_16, chunk_11_17_15, chunk_11_17_14, chunk_11_17_13, chunk_11_17_12, chunk_11_17_11, chunk_11_17_10, chunk_11_17_9, chunk_11_17_8, chunk_11_17_7, chunk_11_17_6, chunk_11_17_5, chunk_11_17_4, chunk_11_17_3, chunk_11_17_2, chunk_11_17_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_1 : chunk 11 19 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_2 : chunk 11 19 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_3 : chunk 11 19 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_4 : chunk 11 19 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_5 : chunk 11 19 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_6 : chunk 11 19 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_7 : chunk 11 19 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_8 : chunk 11 19 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_9 : chunk 11 19 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_10 : chunk 11 19 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_11 : chunk 11 19 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_12 : chunk 11 19 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_13 : chunk 11 19 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_14 : chunk 11 19 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_15 : chunk 11 19 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_19_16 : chunk 11 19 16 = true := by decide +kernel

private lemma searchBlock_11_19 : searchBlock 11 19 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_19_16, chunk_11_19_15, chunk_11_19_14, chunk_11_19_13, chunk_11_19_12, chunk_11_19_11, chunk_11_19_10, chunk_11_19_9, chunk_11_19_8, chunk_11_19_7, chunk_11_19_6, chunk_11_19_5, chunk_11_19_4, chunk_11_19_3, chunk_11_19_2, chunk_11_19_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_1 : chunk 11 23 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_2 : chunk 11 23 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_3 : chunk 11 23 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_4 : chunk 11 23 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_5 : chunk 11 23 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_6 : chunk 11 23 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_7 : chunk 11 23 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_8 : chunk 11 23 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_9 : chunk 11 23 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_10 : chunk 11 23 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_11 : chunk 11 23 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_12 : chunk 11 23 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_13 : chunk 11 23 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_14 : chunk 11 23 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_15 : chunk 11 23 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_23_16 : chunk 11 23 16 = true := by decide +kernel

private lemma searchBlock_11_23 : searchBlock 11 23 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_23_16, chunk_11_23_15, chunk_11_23_14, chunk_11_23_13, chunk_11_23_12, chunk_11_23_11, chunk_11_23_10, chunk_11_23_9, chunk_11_23_8, chunk_11_23_7, chunk_11_23_6, chunk_11_23_5, chunk_11_23_4, chunk_11_23_3, chunk_11_23_2, chunk_11_23_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_1 : chunk 11 29 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_2 : chunk 11 29 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_3 : chunk 11 29 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_4 : chunk 11 29 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_5 : chunk 11 29 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_6 : chunk 11 29 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_7 : chunk 11 29 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_8 : chunk 11 29 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_9 : chunk 11 29 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_10 : chunk 11 29 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_11 : chunk 11 29 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_12 : chunk 11 29 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_13 : chunk 11 29 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_14 : chunk 11 29 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_15 : chunk 11 29 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_29_16 : chunk 11 29 16 = true := by decide +kernel

private lemma searchBlock_11_29 : searchBlock 11 29 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_29_16, chunk_11_29_15, chunk_11_29_14, chunk_11_29_13, chunk_11_29_12, chunk_11_29_11, chunk_11_29_10, chunk_11_29_9, chunk_11_29_8, chunk_11_29_7, chunk_11_29_6, chunk_11_29_5, chunk_11_29_4, chunk_11_29_3, chunk_11_29_2, chunk_11_29_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_1 : chunk 11 31 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_2 : chunk 11 31 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_3 : chunk 11 31 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_4 : chunk 11 31 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_5 : chunk 11 31 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_6 : chunk 11 31 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_7 : chunk 11 31 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_8 : chunk 11 31 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_9 : chunk 11 31 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_10 : chunk 11 31 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_11 : chunk 11 31 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_12 : chunk 11 31 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_13 : chunk 11 31 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_14 : chunk 11 31 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_15 : chunk 11 31 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_31_16 : chunk 11 31 16 = true := by decide +kernel

private lemma searchBlock_11_31 : searchBlock 11 31 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_31_16, chunk_11_31_15, chunk_11_31_14, chunk_11_31_13, chunk_11_31_12, chunk_11_31_11, chunk_11_31_10, chunk_11_31_9, chunk_11_31_8, chunk_11_31_7, chunk_11_31_6, chunk_11_31_5, chunk_11_31_4, chunk_11_31_3, chunk_11_31_2, chunk_11_31_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_1 : chunk 11 37 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_2 : chunk 11 37 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_3 : chunk 11 37 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_4 : chunk 11 37 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_5 : chunk 11 37 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_6 : chunk 11 37 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_7 : chunk 11 37 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_8 : chunk 11 37 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_9 : chunk 11 37 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_10 : chunk 11 37 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_11 : chunk 11 37 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_12 : chunk 11 37 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_13 : chunk 11 37 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_14 : chunk 11 37 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_15 : chunk 11 37 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_37_16 : chunk 11 37 16 = true := by decide +kernel

private lemma searchBlock_11_37 : searchBlock 11 37 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_37_16, chunk_11_37_15, chunk_11_37_14, chunk_11_37_13, chunk_11_37_12, chunk_11_37_11, chunk_11_37_10, chunk_11_37_9, chunk_11_37_8, chunk_11_37_7, chunk_11_37_6, chunk_11_37_5, chunk_11_37_4, chunk_11_37_3, chunk_11_37_2, chunk_11_37_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_1 : chunk 11 41 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_2 : chunk 11 41 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_3 : chunk 11 41 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_4 : chunk 11 41 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_5 : chunk 11 41 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_6 : chunk 11 41 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_7 : chunk 11 41 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_8 : chunk 11 41 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_9 : chunk 11 41 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_10 : chunk 11 41 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_11 : chunk 11 41 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_12 : chunk 11 41 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_13 : chunk 11 41 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_14 : chunk 11 41 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_15 : chunk 11 41 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_41_16 : chunk 11 41 16 = true := by decide +kernel

private lemma searchBlock_11_41 : searchBlock 11 41 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_41_16, chunk_11_41_15, chunk_11_41_14, chunk_11_41_13, chunk_11_41_12, chunk_11_41_11, chunk_11_41_10, chunk_11_41_9, chunk_11_41_8, chunk_11_41_7, chunk_11_41_6, chunk_11_41_5, chunk_11_41_4, chunk_11_41_3, chunk_11_41_2, chunk_11_41_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_1 : chunk 11 43 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_2 : chunk 11 43 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_3 : chunk 11 43 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_4 : chunk 11 43 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_5 : chunk 11 43 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_6 : chunk 11 43 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_7 : chunk 11 43 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_8 : chunk 11 43 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_9 : chunk 11 43 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_10 : chunk 11 43 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_11 : chunk 11 43 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_12 : chunk 11 43 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_13 : chunk 11 43 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_14 : chunk 11 43 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_15 : chunk 11 43 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_43_16 : chunk 11 43 16 = true := by decide +kernel

private lemma searchBlock_11_43 : searchBlock 11 43 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_43_16, chunk_11_43_15, chunk_11_43_14, chunk_11_43_13, chunk_11_43_12, chunk_11_43_11, chunk_11_43_10, chunk_11_43_9, chunk_11_43_8, chunk_11_43_7, chunk_11_43_6, chunk_11_43_5, chunk_11_43_4, chunk_11_43_3, chunk_11_43_2, chunk_11_43_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_1 : chunk 11 47 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_2 : chunk 11 47 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_3 : chunk 11 47 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_4 : chunk 11 47 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_5 : chunk 11 47 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_6 : chunk 11 47 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_7 : chunk 11 47 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_8 : chunk 11 47 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_9 : chunk 11 47 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_10 : chunk 11 47 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_11 : chunk 11 47 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_12 : chunk 11 47 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_13 : chunk 11 47 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_14 : chunk 11 47 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_15 : chunk 11 47 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_47_16 : chunk 11 47 16 = true := by decide +kernel

private lemma searchBlock_11_47 : searchBlock 11 47 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_47_16, chunk_11_47_15, chunk_11_47_14, chunk_11_47_13, chunk_11_47_12, chunk_11_47_11, chunk_11_47_10, chunk_11_47_9, chunk_11_47_8, chunk_11_47_7, chunk_11_47_6, chunk_11_47_5, chunk_11_47_4, chunk_11_47_3, chunk_11_47_2, chunk_11_47_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_1 : chunk 11 53 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_2 : chunk 11 53 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_3 : chunk 11 53 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_4 : chunk 11 53 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_5 : chunk 11 53 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_6 : chunk 11 53 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_7 : chunk 11 53 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_8 : chunk 11 53 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_9 : chunk 11 53 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_10 : chunk 11 53 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_11 : chunk 11 53 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_12 : chunk 11 53 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_13 : chunk 11 53 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_14 : chunk 11 53 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_15 : chunk 11 53 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_53_16 : chunk 11 53 16 = true := by decide +kernel

private lemma searchBlock_11_53 : searchBlock 11 53 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_53_16, chunk_11_53_15, chunk_11_53_14, chunk_11_53_13, chunk_11_53_12, chunk_11_53_11, chunk_11_53_10, chunk_11_53_9, chunk_11_53_8, chunk_11_53_7, chunk_11_53_6, chunk_11_53_5, chunk_11_53_4, chunk_11_53_3, chunk_11_53_2, chunk_11_53_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_1 : chunk 11 59 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_2 : chunk 11 59 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_3 : chunk 11 59 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_4 : chunk 11 59 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_5 : chunk 11 59 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_6 : chunk 11 59 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_7 : chunk 11 59 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_8 : chunk 11 59 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_9 : chunk 11 59 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_10 : chunk 11 59 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_11 : chunk 11 59 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_12 : chunk 11 59 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_13 : chunk 11 59 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_14 : chunk 11 59 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_15 : chunk 11 59 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_11_59_16 : chunk 11 59 16 = true := by decide +kernel

private lemma searchBlock_11_59 : searchBlock 11 59 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_11_59_16, chunk_11_59_15, chunk_11_59_14, chunk_11_59_13, chunk_11_59_12, chunk_11_59_11, chunk_11_59_10, chunk_11_59_9, chunk_11_59_8, chunk_11_59_7, chunk_11_59_6, chunk_11_59_5, chunk_11_59_4, chunk_11_59_3, chunk_11_59_2, chunk_11_59_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_1 : chunk 13 17 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_17_2_0 : part 13 17 2 3 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_17_2_1 : part 13 17 2 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_17_2_2 : part 13 17 2 3 2 = true := by decide +kernel

private lemma chunk_13_17_2 : chunk 13 17 2 = true := by
  unfold chunk
  rw [show groups 13 17 2 = 3 by decide]
  simp only [scan,Bool.and_eq_true]
  exact ⟨part_13_17_2_2, part_13_17_2_1, part_13_17_2_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_3 : chunk 13 17 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_4 : chunk 13 17 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_5 : chunk 13 17 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_6 : chunk 13 17 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_7 : chunk 13 17 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_8 : chunk 13 17 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_9 : chunk 13 17 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_10 : chunk 13 17 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_11 : chunk 13 17 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_12 : chunk 13 17 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_13 : chunk 13 17 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_14 : chunk 13 17 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_15 : chunk 13 17 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_17_16 : chunk 13 17 16 = true := by decide +kernel

private lemma searchBlock_13_17 : searchBlock 13 17 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_13_17_16, chunk_13_17_15, chunk_13_17_14, chunk_13_17_13, chunk_13_17_12, chunk_13_17_11, chunk_13_17_10, chunk_13_17_9, chunk_13_17_8, chunk_13_17_7, chunk_13_17_6, chunk_13_17_5, chunk_13_17_4, chunk_13_17_3, chunk_13_17_2, chunk_13_17_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_0 : part 13 19 1 17 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_1 : part 13 19 1 17 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_2 : part 13 19 1 17 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_3 : part 13 19 1 17 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_4 : part 13 19 1 17 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_5 : part 13 19 1 17 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_6 : part 13 19 1 17 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_7 : part 13 19 1 17 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_8 : part 13 19 1 17 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_9 : part 13 19 1 17 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_10 : part 13 19 1 17 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_11 : part 13 19 1 17 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_12 : part 13 19 1 17 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_13 : part 13 19 1 17 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_14 : part 13 19 1 17 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_15 : part 13 19 1 17 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_19_1_16 : part 13 19 1 17 16 = true := by decide +kernel

private lemma chunk_13_19_1 : chunk 13 19 1 = true := by
  unfold chunk
  rw [show groups 13 19 1 = 17 by decide]
  simp only [scan,Bool.and_eq_true]
  exact ⟨part_13_19_1_16, part_13_19_1_15, part_13_19_1_14, part_13_19_1_13, part_13_19_1_12, part_13_19_1_11, part_13_19_1_10, part_13_19_1_9, part_13_19_1_8, part_13_19_1_7, part_13_19_1_6, part_13_19_1_5, part_13_19_1_4, part_13_19_1_3, part_13_19_1_2, part_13_19_1_1, part_13_19_1_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_2 : chunk 13 19 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_3 : chunk 13 19 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_4 : chunk 13 19 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_5 : chunk 13 19 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_6 : chunk 13 19 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_7 : chunk 13 19 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_8 : chunk 13 19 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_9 : chunk 13 19 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_10 : chunk 13 19 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_11 : chunk 13 19 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_12 : chunk 13 19 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_13 : chunk 13 19 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_14 : chunk 13 19 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_15 : chunk 13 19 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_19_16 : chunk 13 19 16 = true := by decide +kernel

private lemma searchBlock_13_19 : searchBlock 13 19 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_13_19_16, chunk_13_19_15, chunk_13_19_14, chunk_13_19_13, chunk_13_19_12, chunk_13_19_11, chunk_13_19_10, chunk_13_19_9, chunk_13_19_8, chunk_13_19_7, chunk_13_19_6, chunk_13_19_5, chunk_13_19_4, chunk_13_19_3, chunk_13_19_2, chunk_13_19_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_23_1_0 : part 13 23 1 5 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_23_1_1 : part 13 23 1 5 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_23_1_2 : part 13 23 1 5 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_23_1_3 : part 13 23 1 5 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_13_23_1_4 : part 13 23 1 5 4 = true := by decide +kernel

private lemma chunk_13_23_1 : chunk 13 23 1 = true := by
  unfold chunk
  rw [show groups 13 23 1 = 5 by decide]
  simp only [scan,Bool.and_eq_true]
  exact ⟨part_13_23_1_4, part_13_23_1_3, part_13_23_1_2, part_13_23_1_1, part_13_23_1_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_2 : chunk 13 23 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_3 : chunk 13 23 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_4 : chunk 13 23 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_5 : chunk 13 23 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_6 : chunk 13 23 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_7 : chunk 13 23 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_8 : chunk 13 23 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_9 : chunk 13 23 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_10 : chunk 13 23 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_11 : chunk 13 23 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_12 : chunk 13 23 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_13 : chunk 13 23 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_14 : chunk 13 23 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_15 : chunk 13 23 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_23_16 : chunk 13 23 16 = true := by decide +kernel

private lemma searchBlock_13_23 : searchBlock 13 23 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_13_23_16, chunk_13_23_15, chunk_13_23_14, chunk_13_23_13, chunk_13_23_12, chunk_13_23_11, chunk_13_23_10, chunk_13_23_9, chunk_13_23_8, chunk_13_23_7, chunk_13_23_6, chunk_13_23_5, chunk_13_23_4, chunk_13_23_3, chunk_13_23_2, chunk_13_23_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_1 : chunk 13 29 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_2 : chunk 13 29 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_3 : chunk 13 29 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_4 : chunk 13 29 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_5 : chunk 13 29 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_6 : chunk 13 29 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_7 : chunk 13 29 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_8 : chunk 13 29 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_9 : chunk 13 29 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_10 : chunk 13 29 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_11 : chunk 13 29 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_12 : chunk 13 29 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_13 : chunk 13 29 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_14 : chunk 13 29 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_15 : chunk 13 29 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_29_16 : chunk 13 29 16 = true := by decide +kernel

private lemma searchBlock_13_29 : searchBlock 13 29 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_13_29_16, chunk_13_29_15, chunk_13_29_14, chunk_13_29_13, chunk_13_29_12, chunk_13_29_11, chunk_13_29_10, chunk_13_29_9, chunk_13_29_8, chunk_13_29_7, chunk_13_29_6, chunk_13_29_5, chunk_13_29_4, chunk_13_29_3, chunk_13_29_2, chunk_13_29_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_1 : chunk 13 31 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_2 : chunk 13 31 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_3 : chunk 13 31 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_4 : chunk 13 31 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_5 : chunk 13 31 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_6 : chunk 13 31 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_7 : chunk 13 31 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_8 : chunk 13 31 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_9 : chunk 13 31 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_10 : chunk 13 31 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_11 : chunk 13 31 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_12 : chunk 13 31 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_13 : chunk 13 31 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_14 : chunk 13 31 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_15 : chunk 13 31 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_31_16 : chunk 13 31 16 = true := by decide +kernel

private lemma searchBlock_13_31 : searchBlock 13 31 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_13_31_16, chunk_13_31_15, chunk_13_31_14, chunk_13_31_13, chunk_13_31_12, chunk_13_31_11, chunk_13_31_10, chunk_13_31_9, chunk_13_31_8, chunk_13_31_7, chunk_13_31_6, chunk_13_31_5, chunk_13_31_4, chunk_13_31_3, chunk_13_31_2, chunk_13_31_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_1 : chunk 13 37 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_2 : chunk 13 37 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_3 : chunk 13 37 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_4 : chunk 13 37 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_5 : chunk 13 37 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_6 : chunk 13 37 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_7 : chunk 13 37 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_8 : chunk 13 37 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_9 : chunk 13 37 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_10 : chunk 13 37 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_11 : chunk 13 37 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_12 : chunk 13 37 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_13 : chunk 13 37 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_14 : chunk 13 37 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_15 : chunk 13 37 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_37_16 : chunk 13 37 16 = true := by decide +kernel

private lemma searchBlock_13_37 : searchBlock 13 37 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_13_37_16, chunk_13_37_15, chunk_13_37_14, chunk_13_37_13, chunk_13_37_12, chunk_13_37_11, chunk_13_37_10, chunk_13_37_9, chunk_13_37_8, chunk_13_37_7, chunk_13_37_6, chunk_13_37_5, chunk_13_37_4, chunk_13_37_3, chunk_13_37_2, chunk_13_37_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_1 : chunk 13 41 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_2 : chunk 13 41 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_3 : chunk 13 41 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_4 : chunk 13 41 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_5 : chunk 13 41 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_6 : chunk 13 41 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_7 : chunk 13 41 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_8 : chunk 13 41 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_9 : chunk 13 41 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_10 : chunk 13 41 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_11 : chunk 13 41 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_12 : chunk 13 41 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_13 : chunk 13 41 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_14 : chunk 13 41 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_15 : chunk 13 41 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_41_16 : chunk 13 41 16 = true := by decide +kernel

private lemma searchBlock_13_41 : searchBlock 13 41 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_13_41_16, chunk_13_41_15, chunk_13_41_14, chunk_13_41_13, chunk_13_41_12, chunk_13_41_11, chunk_13_41_10, chunk_13_41_9, chunk_13_41_8, chunk_13_41_7, chunk_13_41_6, chunk_13_41_5, chunk_13_41_4, chunk_13_41_3, chunk_13_41_2, chunk_13_41_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_1 : chunk 13 43 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_2 : chunk 13 43 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_3 : chunk 13 43 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_4 : chunk 13 43 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_5 : chunk 13 43 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_6 : chunk 13 43 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_7 : chunk 13 43 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_8 : chunk 13 43 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_9 : chunk 13 43 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_10 : chunk 13 43 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_11 : chunk 13 43 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_12 : chunk 13 43 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_13 : chunk 13 43 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_14 : chunk 13 43 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_15 : chunk 13 43 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_43_16 : chunk 13 43 16 = true := by decide +kernel

private lemma searchBlock_13_43 : searchBlock 13 43 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_13_43_16, chunk_13_43_15, chunk_13_43_14, chunk_13_43_13, chunk_13_43_12, chunk_13_43_11, chunk_13_43_10, chunk_13_43_9, chunk_13_43_8, chunk_13_43_7, chunk_13_43_6, chunk_13_43_5, chunk_13_43_4, chunk_13_43_3, chunk_13_43_2, chunk_13_43_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_1 : chunk 13 47 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_2 : chunk 13 47 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_3 : chunk 13 47 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_4 : chunk 13 47 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_5 : chunk 13 47 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_6 : chunk 13 47 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_7 : chunk 13 47 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_8 : chunk 13 47 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_9 : chunk 13 47 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_10 : chunk 13 47 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_11 : chunk 13 47 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_12 : chunk 13 47 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_13 : chunk 13 47 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_14 : chunk 13 47 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_15 : chunk 13 47 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_13_47_16 : chunk 13 47 16 = true := by decide +kernel

private lemma searchBlock_13_47 : searchBlock 13 47 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_13_47_16, chunk_13_47_15, chunk_13_47_14, chunk_13_47_13, chunk_13_47_12, chunk_13_47_11, chunk_13_47_10, chunk_13_47_9, chunk_13_47_8, chunk_13_47_7, chunk_13_47_6, chunk_13_47_5, chunk_13_47_4, chunk_13_47_3, chunk_13_47_2, chunk_13_47_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_17_19_1_0 : part 17 19 1 7 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_17_19_1_1 : part 17 19 1 7 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_17_19_1_2 : part 17 19 1 7 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_17_19_1_3 : part 17 19 1 7 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_17_19_1_4 : part 17 19 1 7 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_17_19_1_5 : part 17 19 1 7 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_17_19_1_6 : part 17 19 1 7 6 = true := by decide +kernel

private lemma chunk_17_19_1 : chunk 17 19 1 = true := by
  unfold chunk
  rw [show groups 17 19 1 = 7 by decide]
  simp only [scan,Bool.and_eq_true]
  exact ⟨part_17_19_1_6, part_17_19_1_5, part_17_19_1_4, part_17_19_1_3, part_17_19_1_2, part_17_19_1_1, part_17_19_1_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_2 : chunk 17 19 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_3 : chunk 17 19 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_4 : chunk 17 19 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_5 : chunk 17 19 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_6 : chunk 17 19 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_7 : chunk 17 19 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_8 : chunk 17 19 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_9 : chunk 17 19 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_10 : chunk 17 19 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_11 : chunk 17 19 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_12 : chunk 17 19 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_13 : chunk 17 19 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_14 : chunk 17 19 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_15 : chunk 17 19 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_19_16 : chunk 17 19 16 = true := by decide +kernel

private lemma searchBlock_17_19 : searchBlock 17 19 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_17_19_16, chunk_17_19_15, chunk_17_19_14, chunk_17_19_13, chunk_17_19_12, chunk_17_19_11, chunk_17_19_10, chunk_17_19_9, chunk_17_19_8, chunk_17_19_7, chunk_17_19_6, chunk_17_19_5, chunk_17_19_4, chunk_17_19_3, chunk_17_19_2, chunk_17_19_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_17_23_1_0 : part 17 23 1 2 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma part_17_23_1_1 : part 17 23 1 2 1 = true := by decide +kernel

private lemma chunk_17_23_1 : chunk 17 23 1 = true := by
  unfold chunk
  rw [show groups 17 23 1 = 2 by decide]
  simp only [scan,Bool.and_eq_true]
  exact ⟨part_17_23_1_1, part_17_23_1_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_2 : chunk 17 23 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_3 : chunk 17 23 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_4 : chunk 17 23 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_5 : chunk 17 23 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_6 : chunk 17 23 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_7 : chunk 17 23 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_8 : chunk 17 23 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_9 : chunk 17 23 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_10 : chunk 17 23 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_11 : chunk 17 23 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_12 : chunk 17 23 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_13 : chunk 17 23 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_14 : chunk 17 23 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_15 : chunk 17 23 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_23_16 : chunk 17 23 16 = true := by decide +kernel

private lemma searchBlock_17_23 : searchBlock 17 23 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_17_23_16, chunk_17_23_15, chunk_17_23_14, chunk_17_23_13, chunk_17_23_12, chunk_17_23_11, chunk_17_23_10, chunk_17_23_9, chunk_17_23_8, chunk_17_23_7, chunk_17_23_6, chunk_17_23_5, chunk_17_23_4, chunk_17_23_3, chunk_17_23_2, chunk_17_23_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_1 : chunk 17 29 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_2 : chunk 17 29 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_3 : chunk 17 29 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_4 : chunk 17 29 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_5 : chunk 17 29 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_6 : chunk 17 29 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_7 : chunk 17 29 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_8 : chunk 17 29 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_9 : chunk 17 29 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_10 : chunk 17 29 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_11 : chunk 17 29 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_12 : chunk 17 29 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_13 : chunk 17 29 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_14 : chunk 17 29 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_15 : chunk 17 29 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_29_16 : chunk 17 29 16 = true := by decide +kernel

private lemma searchBlock_17_29 : searchBlock 17 29 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_17_29_16, chunk_17_29_15, chunk_17_29_14, chunk_17_29_13, chunk_17_29_12, chunk_17_29_11, chunk_17_29_10, chunk_17_29_9, chunk_17_29_8, chunk_17_29_7, chunk_17_29_6, chunk_17_29_5, chunk_17_29_4, chunk_17_29_3, chunk_17_29_2, chunk_17_29_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_1 : chunk 17 31 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_2 : chunk 17 31 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_3 : chunk 17 31 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_4 : chunk 17 31 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_5 : chunk 17 31 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_6 : chunk 17 31 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_7 : chunk 17 31 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_8 : chunk 17 31 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_9 : chunk 17 31 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_10 : chunk 17 31 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_11 : chunk 17 31 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_12 : chunk 17 31 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_13 : chunk 17 31 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_14 : chunk 17 31 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_15 : chunk 17 31 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_31_16 : chunk 17 31 16 = true := by decide +kernel

private lemma searchBlock_17_31 : searchBlock 17 31 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_17_31_16, chunk_17_31_15, chunk_17_31_14, chunk_17_31_13, chunk_17_31_12, chunk_17_31_11, chunk_17_31_10, chunk_17_31_9, chunk_17_31_8, chunk_17_31_7, chunk_17_31_6, chunk_17_31_5, chunk_17_31_4, chunk_17_31_3, chunk_17_31_2, chunk_17_31_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_1 : chunk 17 37 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_2 : chunk 17 37 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_3 : chunk 17 37 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_4 : chunk 17 37 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_5 : chunk 17 37 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_6 : chunk 17 37 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_7 : chunk 17 37 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_8 : chunk 17 37 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_9 : chunk 17 37 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_10 : chunk 17 37 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_11 : chunk 17 37 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_12 : chunk 17 37 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_13 : chunk 17 37 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_14 : chunk 17 37 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_15 : chunk 17 37 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_37_16 : chunk 17 37 16 = true := by decide +kernel

private lemma searchBlock_17_37 : searchBlock 17 37 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_17_37_16, chunk_17_37_15, chunk_17_37_14, chunk_17_37_13, chunk_17_37_12, chunk_17_37_11, chunk_17_37_10, chunk_17_37_9, chunk_17_37_8, chunk_17_37_7, chunk_17_37_6, chunk_17_37_5, chunk_17_37_4, chunk_17_37_3, chunk_17_37_2, chunk_17_37_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_1 : chunk 17 41 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_2 : chunk 17 41 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_3 : chunk 17 41 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_4 : chunk 17 41 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_5 : chunk 17 41 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_6 : chunk 17 41 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_7 : chunk 17 41 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_8 : chunk 17 41 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_9 : chunk 17 41 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_10 : chunk 17 41 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_11 : chunk 17 41 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_12 : chunk 17 41 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_13 : chunk 17 41 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_14 : chunk 17 41 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_15 : chunk 17 41 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_17_41_16 : chunk 17 41 16 = true := by decide +kernel

private lemma searchBlock_17_41 : searchBlock 17 41 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_17_41_16, chunk_17_41_15, chunk_17_41_14, chunk_17_41_13, chunk_17_41_12, chunk_17_41_11, chunk_17_41_10, chunk_17_41_9, chunk_17_41_8, chunk_17_41_7, chunk_17_41_6, chunk_17_41_5, chunk_17_41_4, chunk_17_41_3, chunk_17_41_2, chunk_17_41_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_1 : chunk 19 23 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_2 : chunk 19 23 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_3 : chunk 19 23 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_4 : chunk 19 23 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_5 : chunk 19 23 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_6 : chunk 19 23 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_7 : chunk 19 23 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_8 : chunk 19 23 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_9 : chunk 19 23 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_10 : chunk 19 23 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_11 : chunk 19 23 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_12 : chunk 19 23 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_13 : chunk 19 23 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_14 : chunk 19 23 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_15 : chunk 19 23 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_23_16 : chunk 19 23 16 = true := by decide +kernel

private lemma searchBlock_19_23 : searchBlock 19 23 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_19_23_16, chunk_19_23_15, chunk_19_23_14, chunk_19_23_13, chunk_19_23_12, chunk_19_23_11, chunk_19_23_10, chunk_19_23_9, chunk_19_23_8, chunk_19_23_7, chunk_19_23_6, chunk_19_23_5, chunk_19_23_4, chunk_19_23_3, chunk_19_23_2, chunk_19_23_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_1 : chunk 19 29 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_2 : chunk 19 29 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_3 : chunk 19 29 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_4 : chunk 19 29 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_5 : chunk 19 29 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_6 : chunk 19 29 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_7 : chunk 19 29 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_8 : chunk 19 29 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_9 : chunk 19 29 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_10 : chunk 19 29 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_11 : chunk 19 29 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_12 : chunk 19 29 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_13 : chunk 19 29 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_14 : chunk 19 29 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_15 : chunk 19 29 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_29_16 : chunk 19 29 16 = true := by decide +kernel

private lemma searchBlock_19_29 : searchBlock 19 29 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_19_29_16, chunk_19_29_15, chunk_19_29_14, chunk_19_29_13, chunk_19_29_12, chunk_19_29_11, chunk_19_29_10, chunk_19_29_9, chunk_19_29_8, chunk_19_29_7, chunk_19_29_6, chunk_19_29_5, chunk_19_29_4, chunk_19_29_3, chunk_19_29_2, chunk_19_29_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_1 : chunk 19 31 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_2 : chunk 19 31 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_3 : chunk 19 31 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_4 : chunk 19 31 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_5 : chunk 19 31 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_6 : chunk 19 31 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_7 : chunk 19 31 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_8 : chunk 19 31 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_9 : chunk 19 31 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_10 : chunk 19 31 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_11 : chunk 19 31 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_12 : chunk 19 31 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_13 : chunk 19 31 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_14 : chunk 19 31 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_15 : chunk 19 31 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_31_16 : chunk 19 31 16 = true := by decide +kernel

private lemma searchBlock_19_31 : searchBlock 19 31 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_19_31_16, chunk_19_31_15, chunk_19_31_14, chunk_19_31_13, chunk_19_31_12, chunk_19_31_11, chunk_19_31_10, chunk_19_31_9, chunk_19_31_8, chunk_19_31_7, chunk_19_31_6, chunk_19_31_5, chunk_19_31_4, chunk_19_31_3, chunk_19_31_2, chunk_19_31_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_1 : chunk 19 37 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_2 : chunk 19 37 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_3 : chunk 19 37 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_4 : chunk 19 37 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_5 : chunk 19 37 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_6 : chunk 19 37 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_7 : chunk 19 37 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_8 : chunk 19 37 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_9 : chunk 19 37 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_10 : chunk 19 37 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_11 : chunk 19 37 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_12 : chunk 19 37 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_13 : chunk 19 37 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_14 : chunk 19 37 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_15 : chunk 19 37 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_19_37_16 : chunk 19 37 16 = true := by decide +kernel

private lemma searchBlock_19_37 : searchBlock 19 37 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_19_37_16, chunk_19_37_15, chunk_19_37_14, chunk_19_37_13, chunk_19_37_12, chunk_19_37_11, chunk_19_37_10, chunk_19_37_9, chunk_19_37_8, chunk_19_37_7, chunk_19_37_6, chunk_19_37_5, chunk_19_37_4, chunk_19_37_3, chunk_19_37_2, chunk_19_37_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_1 : chunk 23 29 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_2 : chunk 23 29 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_3 : chunk 23 29 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_4 : chunk 23 29 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_5 : chunk 23 29 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_6 : chunk 23 29 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_7 : chunk 23 29 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_8 : chunk 23 29 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_9 : chunk 23 29 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_10 : chunk 23 29 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_11 : chunk 23 29 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_12 : chunk 23 29 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_13 : chunk 23 29 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_14 : chunk 23 29 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_15 : chunk 23 29 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_29_16 : chunk 23 29 16 = true := by decide +kernel

private lemma searchBlock_23_29 : searchBlock 23 29 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_23_29_16, chunk_23_29_15, chunk_23_29_14, chunk_23_29_13, chunk_23_29_12, chunk_23_29_11, chunk_23_29_10, chunk_23_29_9, chunk_23_29_8, chunk_23_29_7, chunk_23_29_6, chunk_23_29_5, chunk_23_29_4, chunk_23_29_3, chunk_23_29_2, chunk_23_29_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_1 : chunk 23 31 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_2 : chunk 23 31 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_3 : chunk 23 31 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_4 : chunk 23 31 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_5 : chunk 23 31 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_6 : chunk 23 31 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_7 : chunk 23 31 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_8 : chunk 23 31 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_9 : chunk 23 31 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_10 : chunk 23 31 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_11 : chunk 23 31 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_12 : chunk 23 31 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_13 : chunk 23 31 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_14 : chunk 23 31 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_15 : chunk 23 31 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_23_31_16 : chunk 23 31 16 = true := by decide +kernel

private lemma searchBlock_23_31 : searchBlock 23 31 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_23_31_16, chunk_23_31_15, chunk_23_31_14, chunk_23_31_13, chunk_23_31_12, chunk_23_31_11, chunk_23_31_10, chunk_23_31_9, chunk_23_31_8, chunk_23_31_7, chunk_23_31_6, chunk_23_31_5, chunk_23_31_4, chunk_23_31_3, chunk_23_31_2, chunk_23_31_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_1 : chunk 29 31 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_2 : chunk 29 31 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_3 : chunk 29 31 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_4 : chunk 29 31 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_5 : chunk 29 31 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_6 : chunk 29 31 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_7 : chunk 29 31 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_8 : chunk 29 31 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_9 : chunk 29 31 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_10 : chunk 29 31 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_11 : chunk 29 31 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_12 : chunk 29 31 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_13 : chunk 29 31 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_14 : chunk 29 31 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_15 : chunk 29 31 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma chunk_29_31_16 : chunk 29 31 16 = true := by decide +kernel

private lemma searchBlock_29_31 : searchBlock 29 31 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨chunk_29_31_16, chunk_29_31_15, chunk_29_31_14, chunk_29_31_13, chunk_29_31_12, chunk_29_31_11, chunk_29_31_10, chunk_29_31_9, chunk_29_31_8, chunk_29_31_7, chunk_29_31_6, chunk_29_31_5, chunk_29_31_4, chunk_29_31_3, chunk_29_31_2, chunk_29_31_1, True.intro⟩

set_option maxHeartbeats 1200000 in
private lemma searchBlock_ok {x k : ℕ} (hm : (x,k) ∈ pairs) : searchBlock x k = true := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact searchBlock_11_13
  · exact searchBlock_11_17
  · exact searchBlock_11_19
  · exact searchBlock_11_23
  · exact searchBlock_11_29
  · exact searchBlock_11_31
  · exact searchBlock_11_37
  · exact searchBlock_11_41
  · exact searchBlock_11_43
  · exact searchBlock_11_47
  · exact searchBlock_11_53
  · exact searchBlock_11_59
  · exact searchBlock_13_17
  · exact searchBlock_13_19
  · exact searchBlock_13_23
  · exact searchBlock_13_29
  · exact searchBlock_13_31
  · exact searchBlock_13_37
  · exact searchBlock_13_41
  · exact searchBlock_13_43
  · exact searchBlock_13_47
  · exact searchBlock_17_19
  · exact searchBlock_17_23
  · exact searchBlock_17_29
  · exact searchBlock_17_31
  · exact searchBlock_17_37
  · exact searchBlock_17_41
  · exact searchBlock_19_23
  · exact searchBlock_19_29
  · exact searchBlock_19_31
  · exact searchBlock_19_37
  · exact searchBlock_23_29
  · exact searchBlock_23_31
  · exact searchBlock_29_31

private lemma deficient_prefix {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : ∑ x ∈ A.divisors, x = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  omega

private lemma cut_false {A S t R T m p : ℕ}
    (hl : 1287 ≤ A) (hsum : ∑ d ∈ A.divisors, d = S) (ht : 0 < t) (hR : 1 < R) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : extra (if m = 2 then p else 0) R T = false) : cut A S t m p = false := by
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 1287) hl
  have hdef := deficient_prefix hp hR hsum hd
  have hsplit := sum_div_split hp
  rw [hsum] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
  have hsm := lt_of_le_of_lt (Nat.mul_le_mul_left A hpow) hc
  simp only [cut, decide_eq_false (Nat.not_le.mpr hsm), decide_eq_false (Nat.not_le.mpr hdef), hn,
    Bool.or_self]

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

private lemma possible5 {A S p q r s u d e f g h v t : ℕ}
    (hv : 2 ≤ v) (hp : v ≤ p) (hq : v ≤ q) (hr : v ≤ r) (hs : v ≤ s) (hu : v ≤ u) (ht : 0 < t)
    (heq : S * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)))) = 2 * A * (p^d * (q^e * (r^f * (s^g * u^h)))) + t) :
    below A S 5 v = false := by
  let N := (p^d * (q^e * (r^f * (s^g * u^h))))
  let T := (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h))))
  have wp := Nat.le_of_succ_le (geom_bound hv hp d)
  have wq := Nat.le_of_succ_le (geom_bound hv hq e)
  have wr := Nat.le_of_succ_le (geom_bound hv hr f)
  have ws := Nat.le_of_succ_le (geom_bound hv hs g)
  have wu := Nat.le_of_succ_le (geom_bound hv hu h)
  have hprod := (Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))))
  have hh' : 2*A*N < S*T := by
    change S*T = 2*A*N+t at heq
    omega
  have hgt : (2*A*(v-1)^5)*N < (S*v^5)*N := by
    calc
      _ = 2*A*N * (v-1)^5 := by ring
      _ < S*T * (v-1)^5 := Nat.mul_lt_mul_of_pos_right hh' (pow_pos (by omega) _)
      _ ≤ _ := by
        unfold N T
        convert Nat.mul_le_mul_left S hprod using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (Nat.lt_of_mul_lt_mul_right hgt))

private lemma rejectPower_false {r s f g : ℕ} (hr : r.Prime) (hg : 0 < g) :
    rejectPower r (r^f * s^g) (sigmaPE r f * sigmaPE s g) f = false := by
  have hv : s^g < sigmaPE s g ∧ (sigmaPE s g - 1) % (sigmaPE s g - s^g) = 0 := by
    cases g with
    | zero => omega
    | succ g =>
      have h1 : sigmaPE s (g+1) = sigmaPE s g + s^(g+1) := by rw [sigmaPE]
      have h2 := sigmaPE_succ_eq s g
      have h3 := sigmaPE_pos s g
      refine ⟨by omega, ?_⟩
      rw [show sigmaPE s (g+1) - 1 = s * sigmaPE s g by omega,
        show sigmaPE s (g+1) - s^(g+1) = sigmaPE s g by omega]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  simp only [rejectPower, Nat.mul_div_cancel_left _ (pow_pos hr.pos f),
    Nat.mul_div_cancel_left _ (sigmaPE_pos r f), Nat.mod_eq_zero_of_dvd (dvd_mul_right (r^f) (s^g)),
    Nat.mod_eq_zero_of_dvd (dvd_mul_right (sigmaPE r f) (sigmaPE s g)), hv.2,
    decide_eq_false (Nat.not_le.mpr hv.1), bne_self_eq_false, Bool.or_self]

set_option maxHeartbeats 800000 in
private lemma extra_two_false {lo r s f g : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hlo : 23 ≤ lo) (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) (hf' : f ≤ 8) (hg : 0 < g) :
    extra lo (r^f * s^g) (sigmaPE r f * sigmaPE s g) = false := by
  let R := r^f * s^g
  let T := sigmaPE r f * sigmaPE s g
  have hr2 := hr.two_le
  have hprod := Nat.mul_le_mul (Nat.le_of_succ_le (geom_bound hr2 le_rfl f))
    (Nat.le_of_succ_le (geom_bound hr2 hrs g))
  have hmul : (r-1)^2*T ≤ r^2*R := by
    unfold T R
    convert hprod using 1 <;> ring
  have heq : (r-1)^2 + 2*r = r^2+1 := by
    have h1 : r-1+1 = r := by omega
    nlinarith
  have hsub : r*T ≤ r*R + 2*T := by
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    calc
      r*(r*T) = r^2*T := by ring
      _ ≤ ((r-1)^2 + 2*r)*T := Nat.mul_le_mul_right T (by omega)
      _ ≤ r*(r*R + 2*T) := by
        rw [add_mul]
        convert Nat.add_le_add_right hmul (2*r*T) using 1
        ring
  by_contra h
  have hh : extra lo R T = true := by simpa using h
  simp only [extra, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨-,ht⟩,hc⟩ := hh
  have hsmall : (r+1)*r^f ≤ r*sigmaPE r f := by
    cases f with
    | zero => omega
    | succ e =>
      rw [sigmaPE, mul_add r, add_mul, one_mul, add_comm (r * r^(e+1)), pow_succ' r e]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left r (sigmaPE_ge_pow r e)) _
  have hbound : (r+1)*R ≤ r*T := by
    unfold R T
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hsmall (sigmaPE_ge_pow s g)
  have hlower : R / (T-R) ≤ r := by
    rw [add_mul, one_mul] at hbound
    apply Nat.div_le_of_le_mul
    rw [mul_comm, Nat.mul_sub]
    omega
  have hcube : R < (R/(T-R))^3 → badSquare R T = false := by
    intro hlt
    have h3 : R < r^3 := lt_of_lt_of_le hlt (Nat.pow_le_pow_left hlower 3)
    have hf1 : f = 1 := by
      by_contra! hne
      have ha : r^2 ≤ r^f := Nat.pow_le_pow_right hr.pos (by omega)
      have hb : r ≤ s^g := hrs.trans (Nat.le_self_pow (by omega) _)
      exact (not_le.mpr h3) (by rw [show r^3 = r^2*r by ring]; exact Nat.mul_le_mul ha hb)
    have hg1 : g = 1 := by
      by_contra! hne
      have ha : r ≤ r^f := Nat.le_self_pow (by omega) _
      have hb : r^2 ≤ s^g := (Nat.pow_le_pow_left hrs 2).trans (Nat.pow_le_pow_right hs.pos (by omega))
      exact (not_le.mpr h3) (by rw [show r^3 = r*r^2 by ring]; exact Nat.mul_le_mul ha hb)
    have hsum : T - R - 1 = r+s := by
      have hz : T = R + 1 + (r+s) := by
        unfold R T
        rw [hf1,hg1, show sigmaPE r 1 = 1+r by rw [sigmaPE, pow_one]; rfl,
          show sigmaPE s 1 = 1+s by rw [sigmaPE, pow_one]; rfl, pow_one, pow_one]
        ring
      omega
    have hz : (r+s)^2 = (s-r)^2 + 4*R := by
      unfold R
      rw [hf1,hg1,pow_one,pow_one]
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hrs
      rw [Nat.add_sub_cancel_left]
      ring
    simp only [badSquare,hsum,hz,Nat.add_sub_cancel,Nat.sqrt_eq',ne_eq,
      not_true_eq_false,decide_false]
  have hn : (decide (R < (R/(T-R))^3) && badSquare R T) = false := by
    by_cases hc : R < (R/(T-R))^3
    · simp [hcube hc]
    · simp [hc]
  simp only [hn, Bool.false_or, Bool.and_eq_true] at hc
  have hsn := hc.2
  have hcap : r ≤ 2*T/(T-R) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_sub]; omega)
  have hdiv : r ∣ R := (dvd_pow_self r (by omega : f ≠ 0)).mul_right _
  have hw' : (decide (128 ≤ lo) && Nat.gcd wide R != 1) = false := by
    by_cases h : 128 ≤ lo
    · have hcop : Nat.gcd wide R = 1 := ((wide_ok hr (by omega)).pow_right f).mul_right
        ((wide_ok hs (by omega)).pow_right g)
      simp [hcop]
    · simp [h]
  rw [hw', Bool.false_or] at hsn
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hl : l ≤ r := by unfold l; omega
  have hx := scan_ok hsn (i := (r-l)/2) (show (r-l)/2 < (2*T/(T-R)+2-l)/2 by omega)
  have he : 2 * (max lo (R/(T-R)) / 2) + 1 + 2*((r-l)/2) = r := by unfold l; omega
  simp only [he, Nat.mod_eq_zero_of_dvd hdiv, bne_self_eq_false, Bool.false_or] at hx
  have hd := scan_ok hx (i := f-1) (by omega)
  rw [Nat.sub_add_cancel hf] at hd
  exact Bool.false_ne_true ((rejectPower_false (f := f) hr hg).symm.trans hd)

private lemma lower_ok {A S p e : ℕ} (he : 1 ≤ e)
    (h : S * sigmaPE p e < 2 * (A * p^e)) : S / (2*A-S) + 1 ≤ p := by
  have hs : S < 2*A := Nat.lt_of_mul_lt_mul_right
    (lt_of_le_of_lt (Nat.mul_le_mul_left S (sigmaPE_ge_pow p e)) (by rwa [mul_assoc]))
  cases e with
  | zero => omega
  | succ e =>
    have h1 : (p+1) * p^e ≤ sigmaPE p (e+1) := by
      rw [sigmaPE, add_mul, one_mul, mul_comm p, ← pow_succ, add_comm]
      exact Nat.add_le_add_right (sigmaPE_ge_pow p e) _
    have hmul : S*(p+1) * p^e < 2*A*p * p^e := by
      rw [mul_assoc S, mul_assoc (2*A), ← pow_succ', mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left S h1) h
    have h2 : S*(p+1) < 2*A*p := Nat.lt_of_mul_lt_mul_right hmul
    change S / (2*A-S) < p
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, mul_comm p (2*A), mul_comm p S]
    rw [mul_add, mul_one] at h2
    omega

private lemma expand_ok {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 17 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 10)
    (hnext : S * sigmaPE p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * sigmaPE p e) = true := by
  let cap := max 2 (seek A S m 14 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  have hcap2 : 2 ≤ cap := le_max_left _ _
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hlow : low A S lo ≤ p := max_le hlo (lower_ok he hnext)
  have hl' : l ≤ p := by unfold l; omega
  simp only [expand, Bool.and_eq_true] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outside A S m v = false := by
    intro v hv hvp
    have hsm := lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hvp m)) hs
    simp only [outside, decide_eq_false (Nat.not_le.mpr hsm), hgeo v hv hvp, Bool.or_self]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scan_ok ht.2 (i := (p-l)/2) (show (p-l)/2 < (cap+1-l)/2 by omega)
  have hw : Nat.gcd wheel p = 1 := wheel_ok hp hl
  have hw' : (decide (128 ≤ p) && Nat.gcd wide p != 1) = false := by
    by_cases h : 128 ≤ p
    · have hh : Nat.gcd wide p = 1 := wide_ok hp h
      simp [hh]
    · simp [h]
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bne_self_eq_false, Bool.false_or] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else if 10^21 ≤ A * p^(m+2) then 2 else if 10^21 ≤ A * p^(m+3) then 3 else 10 := by
    split
    · rename_i h
      by_contra! hh
      have hb := Nat.mul_le_mul_left A
        (Nat.pow_le_pow_right hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mul_assoc] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    split
    · rename_i h
      by_contra! hh
      have hb := Nat.mul_le_mul_left A
        (Nat.pow_le_pow_right hp.pos (show m+2 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mul_assoc] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    split
    · rename_i h
      by_contra! hh
      have hb := Nat.mul_le_mul_left A
        (Nat.pow_le_pow_right hp.pos (show m+3 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mul_assoc] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [Nat.sub_add_cancel he] at hd

-- Lower bounds for consecutive prime factors. Past 97 it suffices
-- to keep using 97, which still gives a valid upper bound on the ratio.
set_option maxHeartbeats 3000000 in
private lemma following_bounds (k : ℕ) : 17 ≤ following k ∧ following k ≤ 97 := by
  by_cases h : k < 97
  · exact (by decide +kernel : ∀ t, t < 97 → 17 ≤ following t ∧ following t ≤ 97) k h
  have hz : following k = 97 := by
    unfold following
    rw [if_neg (by omega : ¬ k < 17),
      if_neg (by omega : ¬ k < 19),
      if_neg (by omega : ¬ k < 23),
      if_neg (by omega : ¬ k < 29),
      if_neg (by omega : ¬ k < 31),
      if_neg (by omega : ¬ k < 37),
      if_neg (by omega : ¬ k < 41),
      if_neg (by omega : ¬ k < 43),
      if_neg (by omega : ¬ k < 47),
      if_neg (by omega : ¬ k < 53),
      if_neg (by omega : ¬ k < 59),
      if_neg (by omega : ¬ k < 61),
      if_neg (by omega : ¬ k < 67),
      if_neg (by omega : ¬ k < 71),
      if_neg (by omega : ¬ k < 73),
      if_neg (by omega : ¬ k < 79),
      if_neg (by omega : ¬ k < 83),
      if_neg (by omega : ¬ k < 89)]
  rw [hz]
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 7000000 in
private lemma following_ok {k p : ℕ} (hp : p.Prime) (hp0 : 17 ≤ p) (hl : k < p) :
    following k ≤ p := by
  by_cases h : p < 97
  · exact (by decide +kernel :
      ∀ p, p < 97 → 17 ≤ p → p.Prime → ∀ k, k < p → following k ≤ p) p h hp0 hp k hl
  exact (following_bounds k).2.trans (by omega)

set_option maxHeartbeats 2300000 in
private lemma fourth_lt {x k i j b p q r s u d e f g h : ℕ}
    (hx0 : 11 ≤ x) (_hk0 : x+2 ≤ k)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) < firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) : k < 71 := by
  by_contra! hz
  have t3 : 3*4 ≤ 4*3 := by decide
  have t5 := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 5) (by omega : 5 ≤ 5) i)
  have tx := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 11) (by omega : 11 ≤ x) j)
  have tk := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 71) (by omega : 71 ≤ k) b)
  have tp := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 71) (by omega : 71 ≤ p) d)
  have tq := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 71) (by omega : 71 ≤ q) e)
  have tr := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 71) (by omega : 71 ≤ r) f)
  have ts := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 71) (by omega : 71 ≤ s) g)
  have tu := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 71) (by omega : 71 ≤ u) h)
  have hprod := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t3 t5) tx) tk) tp) tq) tr) ts) tu)
  have hupper : 14117880000000 * (firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) ≤
      28182062462620 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) := by
    unfold firstSum first
    convert hprod using 1 <;> ring
  omega

set_option maxHeartbeats 2300000 in
private lemma fifth_lt {x k i j b p q r s u d e f g h : ℕ}
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (_hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) < firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) : p < 800 := by
  by_contra! hz
  have t3 : 3*4 ≤ 4*3 := by decide
  have t5 := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 5) (by omega : 5 ≤ 5) i)
  have tx := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 11) (by omega : 11 ≤ x) j)
  have tk := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 13) (by omega : 13 ≤ k) b)
  have tp := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 800) (by omega : 800 ≤ p) d)
  have tq := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 800) (by omega : 800 ≤ q) e)
  have tr := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 800) (by omega : 800 ≤ r) f)
  have ts := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 800) (by omega : 800 ≤ s) g)
  have tu := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 800) (by omega : 800 ≤ u) h)
  have hprod := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t3 t5) tx) tk) tp) tq) tr) ts) tu)
  have hupper : 468917443589758560 * (firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) ≤
      937164800000000000 * (first x k i j b * p^d * q^e * r^f * s^g * u^h) := by
    unfold firstSum first
    convert hprod using 1 <;> ring
  omega

set_option maxHeartbeats 2300000 in
private lemma single_lt {x k j b p q r s u d e f g h : ℕ}
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (_hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first x k 1 j b * p^d * q^e * r^f * s^g * u^h) < firstSum x k 1 j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) : p < 107 := by
  by_contra! hz
  have t3 : 15*(4*sigmaPE 5 1) ≤ 24*(3*5^1) := by decide
  have tx := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 11) (by omega : 11 ≤ x) j)
  have tk := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 13) (by omega : 13 ≤ k) b)
  have tp := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 107) (by omega : 107 ≤ p) d)
  have tq := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 107) (by omega : 107 ≤ q) e)
  have tr := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 107) (by omega : 107 ≤ r) f)
  have ts := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 107) (by omega : 107 ≤ s) g)
  have tu := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 107) (by omega : 107 ≤ u) h)
  have hprod := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t3 tx) tk) tp) tq) tr) ts) tu)
  have hupper : 24088060396800 * (firstSum x k 1 j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) ≤
      48135575397624 * (first x k 1 j b * p^d * q^e * r^f * s^g * u^h) := by
    unfold firstSum first
    convert hprod using 1 <;> ring
  omega

private def midPrimes : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]

private lemma mid_prime {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (hu : p < 71) : p ∈ midPrimes :=
  (by decide +kernel : ∀ q, q < 71 → 11 ≤ q → q.Prime → q ∈ midPrimes) p hu hl hp

private lemma fifth_prime {p : ℕ} (hp : p.Prime) (hl : 17 ≤ p) (hu : p < 107) : p ∈ fifths :=
  (by decide +kernel : ∀ q, q < 107 → 17 ≤ q → q.Prime → q ∈ fifths) p hu hl hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private lemma selected {x k : ℕ} (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hu : k < 71)
    (h : 2*(3*4*(x-1)*(k-1))*tailDen k < 4*5*x*k*tailSize k) :
    (x,k) ∈ pairs ∧ 75*x*k ∈ choices := by
  have htable : ∀ x ∈ midPrimes, ∀ k ∈ midPrimes,
      x+2 ≤ k → 2*(3*4*(x-1)*(k-1))*tailDen k < 4*5*x*k*tailSize k →
      (x,k) ∈ pairs ∧ 75*x*k ∈ choices := by decide +kernel
  exact htable x (mid_prime hx hx0 (by omega)) k (mid_prime hk (by omega) hu) hk0 h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma single_pair {x k : ℕ} (hm : (x,k) ∈ pairs) (hl : singleLimit x k = true) :
    (x,k) ∈ singles ∧ 15*x*k ∈ choices := by
  have h : ∀ z ∈ pairs, singleLimit z.1 z.2 = true → z ∈ singles ∧ 15*z.1*z.2 ∈ choices := by decide +kernel
  exact h _ hm hl

set_option maxHeartbeats 1800000 in
private lemma tail_bounds {k p q r s u d e f g h : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp17 : 17 ≤ p) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) :
    0 < tailDen k ∧ tailSize k ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) ∧
    tailDen k * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)))) ≤ tailSize k * (p^d * (q^e * (r^f * (s^g * u^h)))) := by
  let vp := following k
  have lp : 17 ≤ vp := (following_bounds _).1
  have up : vp ≤ p := following_ok hp (by omega) (by omega)
  have dp : 0 < vp-1 := by omega
  have ap : vp ≤ p^d := up.trans (Nat.le_self_pow (by omega : d ≠ 0) _)
  let vq := following vp
  have lq : 17 ≤ vq := (following_bounds _).1
  have uq : vq ≤ q := following_ok hq (by omega) (by omega)
  have dq : 0 < vq-1 := by omega
  have aq : vq ≤ q^e := uq.trans (Nat.le_self_pow (by omega : e ≠ 0) _)
  let vr := following vq
  have lr : 17 ≤ vr := (following_bounds _).1
  have ur : vr ≤ r := following_ok hr (by omega) (by omega)
  have dr : 0 < vr-1 := by omega
  have ar : vr ≤ r^f := ur.trans (Nat.le_self_pow (by omega : f ≠ 0) _)
  let vs := following vr
  have ls : 17 ≤ vs := (following_bounds _).1
  have us : vs ≤ s := following_ok hs (by omega) (by omega)
  have ds : 0 < vs-1 := by omega
  have as : vs ≤ s^g := us.trans (Nat.le_self_pow (by omega : g ≠ 0) _)
  let vu := following vs
  have lu : 17 ≤ vu := (following_bounds _).1
  have uu : vu ≤ u := following_ok hu (by omega) (by omega)
  have du : 0 < vu-1 := by omega
  have au : vu ≤ u^h := uu.trans (Nat.le_self_pow (by omega : h ≠ 0) _)
  have tp := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vp) (by omega : vp ≤ p) d)
  have tq := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vq) (by omega : vq ≤ q) e)
  have tr := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vr) (by omega : vr ≤ r) f)
  have ts := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vs) (by omega : vs ≤ s) g)
  have tu := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vu) (by omega : vu ≤ u) h)
  change 0 < (vp-1)*(vq-1)*(vr-1)*(vs-1)*(vu-1) ∧ vp*vq*vr*vs*vu ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) ∧
    (vp-1)*(vq-1)*(vr-1)*(vs-1)*(vu-1) * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)))) ≤ vp*vq*vr*vs*vu * (p^d * (q^e * (r^f * (s^g * u^h))))
  refine ⟨by positivity,?_,?_⟩
  · convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ap aq) ar) as) au) using 1
    ring
  · convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul tp tq) tr) ts) tu) using 1 <;> ring

private lemma usable_tail {A S k T U : ℕ}
    (hdef : S < 2*A) (hsize : A*T < 10^21) (hbig : 2*(A*T) < S*U)
    (ht : 0 < tailDen k ∧ tailSize k ≤ T ∧ tailDen k * U ≤ tailSize k * T) :
    prune A S k = false ∧ 2*A*tailDen k < S*tailSize k := by
  have hs := lt_of_le_of_lt (Nat.mul_le_mul_left A ht.2.1) hsize
  have hl : 2*A*tailDen k * T < S*tailSize k * T := by
    calc
      _ = tailDen k * (2*(A*T)) := by ring
      _ < tailDen k * (S*U) := Nat.mul_lt_mul_of_pos_left hbig ht.1
      _ ≤ _ := by convert Nat.mul_le_mul_left S ht.2.2 using 1 <;> ring
  have hh := Nat.lt_of_mul_lt_mul_right hl
  exact ⟨decide_eq_false (by omega),hh⟩

private lemma large_ratio {x k i j b : ℕ} (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (h : 2*first x k i j b*tailDen k < firstSum x k i j b*tailSize k) :
    2*(3*4*(x-1)*(k-1))*tailDen k < 4*5*x*k*tailSize k := by
  have t3 : 3*4 ≤ 4*3 := by decide
  have t5 := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 5) (by omega : 5 ≤ 5) i)
  have tx := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ x) (by omega : x ≤ x) j)
  have tk := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ k) (by omega : k ≤ k) b)
  have ht : 3*4*(x-1)*(k-1)*firstSum x k i j b ≤ 4*5*x*k*first x k i j b := by
    unfold firstSum first
    convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t3 t5) tx) tk) using 1 <;> ring
  have hh : 2*(3*4*(x-1)*(k-1))*tailDen k*first x k i j b <
      4*5*x*k*tailSize k*first x k i j b := by
    calc
      _ = 3*4*(x-1)*(k-1)*(2*first x k i j b*tailDen k) := by ring
      _ < 3*4*(x-1)*(k-1)*(firstSum x k i j b*tailSize k) := by
        apply Nat.mul_lt_mul_of_pos_left h
        exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      _ ≤ _ := by convert Nat.mul_le_mul_right (tailSize k) ht using 1 <;> ring
  exact Nat.lt_of_mul_lt_mul_right hh

private lemma single_ratio {x k j b P D : ℕ} (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (h : 2*first x k 1 j b*D < firstSum x k 1 j b*P) :
    2*(3*5*(x-1)*(k-1))*D < 24*x*k*P := by
  have t3 : 15*(4*sigmaPE 5 1) ≤ 24*(3*5^1) := by decide
  have tx := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ x) le_rfl j)
  have tk := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ k) le_rfl b)
  have ht : 3*5*(x-1)*(k-1)*firstSum x k 1 j b ≤ 24*x*k*first x k 1 j b := by
    unfold firstSum first
    convert Nat.mul_le_mul (Nat.mul_le_mul t3 tx) tk using 1 <;> ring
  have hh : 2*(3*5*(x-1)*(k-1))*D*first x k 1 j b < 24*x*k*P*first x k 1 j b := by
    calc
      _ = 3*5*(x-1)*(k-1)*(2*first x k 1 j b*D) := by ring
      _ < 3*5*(x-1)*(k-1)*(firstSum x k 1 j b*P) := by
        apply Nat.mul_lt_mul_of_pos_left h
        exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      _ ≤ _ := by convert Nat.mul_le_mul_right P ht using 1 <;> ring
  exact Nat.lt_of_mul_lt_mul_right hh

private lemma holes_pos {w t : ℕ} (hw : w ∈ choices) (ht : t ∈ holes w) : 0 < t := by
  have h : choices.all (fun x => (holes x).all (fun d => decide (0 < d))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h w hw) t ht)

set_option maxHeartbeats 2200000 in
private lemma choose {x k i j b : ℕ} (p q : ℕ)
    (ss : searchBlock x k = true)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k) (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : first x k i j b * (17*(19*(23*(29*31)))) < 10^21)
    (hpr : prune (first x k i j b) (firstSum x k i j b) k = false) :
    row x k i ((q/2+3*p) % groups x k i) (groups x k i) (first x k i j b) (firstSum x k i j b) = true := by
  have h5 := Nat.le_self_pow (by omega : i ≠ 0) 5
  have hX := hx0.trans (Nat.le_self_pow (by omega : j ≠ 0) x)
  have hK := (show 13 ≤ k by omega).trans (Nat.le_self_pow (by omega : b ≠ 0) k)
  have hi1 : i ≤ 16 := by
    by_contra! h
    have hz := (Nat.pow_le_pow_left (show 5 ≤ 5 by omega) 17).trans
      (Nat.pow_le_pow_right (by omega) h)
    have hlow := Nat.mul_le_mul_right (17*(19*(23*(29*31)))) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) hz) hX) hK)
    exact absurd (lt_of_le_of_lt hlow hp) (by decide)
  have hj1 : j ≤ 11 := by
    by_contra! h
    have hz := (Nat.pow_le_pow_left (show 11 ≤ x by omega) 12).trans
      (Nat.pow_le_pow_right (by omega) h)
    have hlow := Nat.mul_le_mul_right (17*(19*(23*(29*31)))) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) h5) hz) hK)
    exact absurd (lt_of_le_of_lt hlow hp) (by decide)
  have hb1 : b ≤ 10 := by
    by_contra! h
    have hz := (Nat.pow_le_pow_left (show 13 ≤ k by omega) 11).trans
      (Nat.pow_le_pow_right (by omega) h)
    have hlow := Nat.mul_le_mul_right (17*(19*(23*(29*31)))) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) h5) hX) hz)
    exact absurd (lt_of_le_of_lt hlow hp) (by decide)
  have hts := scan_ok ss (i := i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at hts
  have hh := scan_ok hts (i := (q/2+3*p) % groups x k i) (Nat.mod_lt _ (Nat.succ_pos _))
  have hs := scan_ok (scan_ok hh (i := j-1) (by omega)) (i := b-1) (by omega)
  simpa only [Nat.sub_add_cancel hj,Nat.sub_add_cancel hb,hpr,Bool.false_or] using hs

set_option maxHeartbeats 2700000 in
private lemma first_covered {x k i j b p q r s u d e f g h : ℕ}
    (baseProof : startSquare x k = true)
    (singleProof : (x,k) ∈ singles → startSingle x k = true)
    (hm : (x,k) ∈ pairs) (hm2 : 75*x*k ∈ choices)
    (hx : x.Prime) (hk : k.Prime) (hp : p.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hp17 : 17 ≤ p)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hd0 : firstSum x k i j b < 2*first x k i j b)
    (hd1 : firstSum x k i j b*sigmaPE p d < 2*(first x k i j b*p^d))
    (hcover : 2*first x k i j b*tailDen k < firstSum x k i j b*tailSize k)
    (hbig : 2*(first x k i j b * p^d * q^e * r^f * s^g * u^h) < firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → below (first x k i j b) (firstSum x k i j b) 5 v = false) :
    Covered (tag x k i) (first x k i j b*p^d) (firstSum x k i j b*sigmaPE p d) := by
  by_cases hi1 : i = 1
  · subst i
    have hlimit : singleLimit x k = true := decide_eq_true (single_ratio hx0 hk0 hcover)
    obtain ⟨hm1,ha⟩ := single_pair hm hlimit
    have hp1 := single_lt hx0 hk0 hp0 hq0 hr0 hs0 hu0 hbig
    have hg := g5 p hp.two_le le_rfl
    simp only [below,decide_eq_false_iff_not,not_le] at hg
    have hfit : fits x k p = true := by
      have hz := single_ratio hx0 hk0 hg
      apply decide_eq_true
      refine ⟨by omega,?_⟩
      convert hz using 1
      ring
    exact single_covered ha hx hk hp hx0 hk0 hp0 hp17 hj hb hd
      (fifth_prime hp hp17 hp1) hfit hd1 (singleProof hm1)
  have hi2 : 2 ≤ i := by omega
  rw [tag,if_neg hi1]
  have hc := square_covered hm2 hx hk hx0 hk0 hi2 hj hb hd0 baseProof
  have hp1 := fifth_lt hx0 hk0 hp0 hq0 hr0 hs0 hu0 hbig
  have hlo : 10725 ≤ first x k i j b := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) (Nat.pow_le_pow_right (by decide : 0 < 5) hi2))
      (hx0.trans (Nat.le_self_pow (by omega : j ≠ 0) x)))
    ((show 13 ≤ k by omega).trans (Nat.le_self_pow (by omega : b ≠ 0) k))
  exact extend hc hp (first_free hx hk hx0 hk0 hp (by omega) i j b) (by omega) (by omega) d

private lemma grow_bound {A S m p : ℕ} (ha : 1287 ≤ A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (h : outside A S m ((A-720)/10+1) = true) : 10*p+720 ≤ A := by
  let v := (A-720)/10+1
  have hv : 2 ≤ v := by unfold v; omega
  have hsmall : p < v := by
    by_contra! hn
    have hlt := lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hn m)) hc
    have hf : outside A S m v = false := by
      simp only [outside, decide_eq_false (Nat.not_le.mpr hlt), geo v hv hn, Bool.false_or]
    exact Bool.false_ne_true (hf.symm.trans h)
  unfold v at hsmall
  omega

-- These tests only concern products too small for the size bound
-- alone to give the next interval extension.
private def prefixPrimes : List ℕ :=
  [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

private def visitSmall (A S lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  prefixPrimes.all (fun p => decide (p < lo) || f (A*p) (S*sigmaPE p 1) (p+2))

private def safeStep (A S m limit : ℕ) (next : Bool) : Bool :=
  decide (limit ≤ A ∨ 2*A ≤ S) || (outside A S m ((A-720)/10+1) && next)

private def safe2 (A S _lo : ℕ) : Bool := safeStep A S 2 47000000 true
private def safe3 (A S lo : ℕ) : Bool := safeStep A S 3 2050000 (visitSmall A S lo safe2)
private def safe4 (A S lo : ℕ) : Bool := safeStep A S 4 110000 (visitSmall A S lo safe3)

private lemma safe_large {m L A S : ℕ} {step : Bool} (h : L ≤ A) :
    safeStep A S m L step = true := by simp [safeStep,h]

private lemma follow_ok {A S lo p e D u L : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hp : p.Prime) (hp0 : 17 ≤ p) (hl : lo ≤ p) (he : 1 ≤ e)
    (ha : D ≤ A) (hu : u ≤ p) (hcap : L ≤ D*115) (hsq : L ≤ D*u^2)
    (large : ∀ {X Y l}, L ≤ X → f X Y l = true)
    (h : L ≤ A*p^e ∨ visitSmall A S lo f = true) :
    f (A*p^e) (S*sigmaPE p e) (p+2) = true := by
  rcases h with h|h
  · exact large h
  by_cases he1 : e = 1
  · subst e
    rw [pow_one]
    by_cases h115 : p < 115
    · have hm := (by decide +kernel : ∀ x, x < 115 → 17 ≤ x → x.Prime → x ∈ prefixPrimes)
        p h115 hp0 hp
      have hh := List.all_eq_true.mp h p hm
      simpa only [decide_eq_false (Nat.not_lt.mpr hl), Bool.false_or] using hh
    exact large (hcap.trans (Nat.mul_le_mul ha (by omega)))
  exact large (hsq.trans (Nat.mul_le_mul ha
    ((Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right hp.pos (by omega)))))

private lemma step_ok {A S m L p : ℕ} {step : Bool}
    (ha : 1287 ≤ A) (hd : S < 2*A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (limit : 10^21 ≤ L*((L-720)/10+1)^m) (hs : safeStep A S m L step = true) :
    10*p+720 ≤ A ∧ (L ≤ A ∨ step = true) := by
  by_cases hl : L ≤ A
  · have hp : p < (L-720)/10+1 := by
      by_contra! hn
      exact absurd (limit.trans (Nat.mul_le_mul hl (Nat.pow_le_pow_left hn m))) (not_le.mpr hc)
    exact ⟨by omega, Or.inl hl⟩
  have hbad : ¬ (L ≤ A ∨ 2*A ≤ S) := by omega
  simp only [safeStep,decide_eq_false hbad,Bool.false_or,Bool.and_eq_true] at hs
  exact ⟨grow_bound ha hc geo hs.1,Or.inr hs.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 24000000 in
private lemma small_starts {x k : ℕ} (hm : (x,k) ∈ pairs) :
    visitSmall (first x k 1 1 1) (firstSum x k 1 1 1) (k+2) safe4 = true := by
  have h : pairs.all (fun z =>
    visitSmall (first z.1 z.2 1 1 1) (firstSum z.1 z.2 1 1 1) (z.2+2) safe4) = true := by
    decide +kernel
  exact List.all_eq_true.mp h _ hm

private lemma growth_begin {x k i j b p d : ℕ}
    (hm : (x,k) ∈ pairs) (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : p.Prime) (hp17 : 17 ≤ p) (hp0 : k+2 ≤ p) (hd : 1 ≤ d) :
    safe4 (first x k i j b*p^d) (firstSum x k i j b*sigmaPE p d) (p+2) = true := by
  refine follow_ok (L := 110000) hp hp17 hp0 hd (first_min hx0 hk0 hi hj hb)
    hp17 (by decide) (by decide) (fun h => safe_large h) ?_
  have h5 := Nat.le_self_pow (by omega : i ≠ 0) 5
  have hX := hx0.trans (Nat.le_self_pow (by omega : j ≠ 0) x)
  have hK := (show 13 ≤ k by omega).trans (Nat.le_self_pow (by omega : b ≠ 0) k)
  have hp' := hp17.trans (Nat.le_self_pow (by omega : d ≠ 0) p)
  by_cases hi2 : 2 ≤ i
  · have hz := (Nat.pow_le_pow_left (by omega : 5 ≤ 5) 2).trans
      (Nat.pow_le_pow_right (by omega) hi2)
    exact Or.inl ((by decide : 110000 ≤ 3*25*11*13*17).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) hz) hX) hK) hp'))
  by_cases hj2 : 2 ≤ j
  · have hz := (Nat.pow_le_pow_left (by omega : 11 ≤ x) 2).trans
      (Nat.pow_le_pow_right (by omega) hj2)
    exact Or.inl ((by decide : 110000 ≤ 3*5*121*13*17).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) h5) hz) hK) hp'))
  by_cases hb2 : 2 ≤ b
  · have hz := (Nat.pow_le_pow_left (by omega : 13 ≤ k) 2).trans
      (Nat.pow_le_pow_right (by omega) hb2)
    exact Or.inl ((by decide : 110000 ≤ 3*5*11*169*17).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) h5) hX) hz) hp'))
  right
  rw [show i = 1 by omega,show j = 1 by omega,show b = 1 by omega]
  exact small_starts hm

-- The final prime lies in an interval obtained from the exact excess
-- and the lower and upper geometric bounds for the sum of its divisors.
private lemma finalTest_false {A S r s g t : ℕ} (hs : s.Prime)
    (hr : r+2 ≤ s) (hg : 1 ≤ g) (hg1 : g ≤ 8)
    (hdef : S < 2*A) (hlt : A*s^g < 10^21)
    (h : S*sigmaPE s g = 2*A*s^g+t) : finalTest t r A S = false := by
  let D := 2*A-S
  have hd : 0 < D := by unfold D; omega
  have hd' : D+S = 2*A := by unfold D; omega
  have hlow : (S-t)/D ≤ s := by
    cases g with
    | zero => omega
    | succ g =>
      have hj : S*sigmaPE s g = D*s*s^g+t := by
        rw [sigmaPE,mul_add,← hd', add_mul,pow_succ',← mul_assoc D] at h
        omega
      have hp := pow_pos hs.pos g
      have hmul : S*s^g ≤ (D*s+t)*s^g := by
        rw [add_mul]
        exact (Nat.mul_le_mul_left _ (sigmaPE_ge_pow s g)).trans
          (hj.le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _))
      have hle := Nat.le_of_mul_le_mul_right hmul hp
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,mul_comm s D]
      omega
  have hu : s ≤ 2*A/D := by
    have hv := Nat.mul_le_mul_left S (Nat.le_of_succ_le (geom_bound hs.two_le le_rfl g))
    have hmul : 2*A*(s-1)*s^g ≤ S*s*s^g := by
      calc
        _ = (s-1)*(2*A*s^g) := by ring
        _ ≤ (s-1)*(S*sigmaPE s g) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := by convert hv using 1 <;> ring
    have hle := Nat.le_of_mul_le_mul_right hmul (pow_pos hs.pos g)
    rw [Nat.le_div_iff_mul_le hd,mul_comm s D]
    rw [Nat.mul_sub,mul_one] at hle
    have hm := congrArg (fun x => x*s) hd'
    rw [add_mul] at hm
    omega
  let l := max (r+2) ((S-t)/D)
  have hl : l ≤ s := max_le hr hlow
  by_contra! hn
  have hh := Bool.eq_true_of_not_eq_false hn
  simp only [finalTest,decide_eq_false (Nat.not_le.mpr hdef),Bool.false_or] at hh
  have hc := scan_ok hh (i := s-l) (show s-l < 2*A/D+1-l by omega)
  have hz : max (r+2) ((S-t)/(2*A-S)) + (s-l) = s := Nat.add_sub_of_le hl
  have hm : (S-t) % s = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    cases g with
    | zero => omega
    | succ g =>
      rw [sigmaPE_succ_eq, mul_add, mul_one] at h
      have he : S-t = 2*A*s^(g+1) - S*(s*sigmaPE s g) := by omega
      rw [he]
      exact Nat.dvd_sub ((dvd_pow_self s (by omega : g+1 ≠ 0)).mul_left _)
        ((dvd_mul_right s _).mul_left _)
  simp only [hz,hm,bne_self_eq_false,Bool.false_or] at hc
  have hx := scan_ok hc (i := g-1) (by omega)
  simp only [Nat.sub_add_cancel hg, decide_eq_true_eq] at hx
  exact hx.elim (Nat.not_le.mpr hlt) (fun ne => ne h)

private lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*sigmaPE p e) t m v = false) :
    S * sigmaPE p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv m)) h.1.1⟩

set_option maxHeartbeats 2600000 in
private lemma no_row {x k i c A S p q r s u d e f g h t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hpMin : max 17 (k+2) ≤ p) (hqMin : max 19 (p+2) ≤ q)
    (hrMin : max 23 (q+2) ≤ r) (hsMin : max 29 (r+2) ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (hdMax : d ≤ 9) (he : 1 ≤ e) (heMax : e ≤ 9)
    (hf : 1 ≤ f) (hfMax : f ≤ 8) (hg : 1 ≤ g) (hgMax : g ≤ 8)
    (hh : 1 ≤ h) (hhMax : h ≤ 8)
    (hrow : row x k i ((q/2+3*p) % c) c A S = true) (ht : t ∈ holes (tag x k i))
    (hc5 : A * p^5 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → below (A) (S) 5 v = false)
    (hc4 : A * p^d * q^4 < 10^21)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → below (A * p^d) (S * sigmaPE p d) 4 v = false)
    (hc3 : A * p^d * q^e * r^3 < 10^21)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → below (A * p^d * q^e) (S * sigmaPE p d * sigmaPE q e) 3 v = false)
    (hc2 : A * p^d * q^e * r^f * s^2 < 10^21)
    (g2 : ∀ v, 2 ≤ v → v ≤ s → below (A * p^d * q^e * r^f) (S * sigmaPE p d * sigmaPE q e * sigmaPE r f) 2 v = false)
    (hd4 : S*sigmaPE p d*sigmaPE q e*sigmaPE r f*sigmaPE s g < 2*(A*p^d*q^e*r^f*s^g))
    (hsize : A*p^d*q^e*r^f*s^g*u^h < 10^21)
    (heq : S*sigmaPE p d*sigmaPE q e*sigmaPE r f*sigmaPE s g*sigmaPE u h =
      2*(A*p^d*q^e*r^f*s^g*u^h)+t)
    (h0 : cut (A) (S) t 5 (max 17 (k+2)) = false)
    (h1 : cut (A * p^d) (S * sigmaPE p d) t 4 (max 19 (p+2)) = false)
    (h2 : cut (A * p^d * q^e) (S * sigmaPE p d * sigmaPE q e) t 3 (max 23 (q+2)) = false)
    (h3 : cut (A * p^d * q^e * r^f) (S * sigmaPE p d * sigmaPE q e * sigmaPE r f) t 2 (max 29 (r+2)) = false) : False := by
  have hbr := List.all_eq_true.mp hrow t ht
  simp only [h0,Bool.false_or] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hcp := expand_ok hbr hp (by omega) hpMin hc5 (by decide) g5 hd (by omega) hp'.1 hp'.2
  simp only [afterP,h1,Bool.false_or] at hcp
  have hq' := next_data (p := q) (by omega) h2
  have hcq := expand_ok hcp hq (by omega) hqMin hc4 (by decide) g4 he (by omega) hq'.1 hq'.2
  simp only [afterQ,bne_self_eq_false,h2,Bool.false_or] at hcq
  have hr' := next_data (p := r) (by omega) h3
  have hcr := expand_ok hcq hr (by omega) hrMin hc3 (by decide) g3 hf (by omega) hr'.1 hr'.2
  simp only [afterR,g2 _ (by omega) hsMin,h3,Bool.false_or] at hcr
  have hlast : A*p^d*q^e*r^f*s^g*s < 10^21 := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ ((show s ≤ u by omega).trans (Nat.le_self_pow (by omega : h ≠ 0) _))) hsize
  have hcs := expand_ok hcr hs (by omega) hsMin hc2 (by decide) g2 hg (by omega) hd4
    (by simpa using hlast)
  rw [← mul_assoc 2] at heq
  exact Bool.false_ne_true ((finalTest_false hu hu0 hh hhMax hd4 hsize heq).symm.trans hcs)

-- When s is too large for interval propagation, its exponent is one.
-- Use the prefix interval directly, translating it by C or s at the edges.
set_option maxHeartbeats 1200000 in
private lemma last_gap {C S w s : ℕ} (h : Covered w C S) (hC : 170000000 ≤ C)
    (hnd : ¬ s ∣ C) (hl : C < 10*s+720) (he : 2 ∣ S) (hd : S < 2*C)
    (hw : (C*s).Weird) (hbig : 2*(C*s) < S*sigmaPE s 1)
    (htot : ∑ x ∈ (C*s).divisors, x = S*sigmaPE s 1) :
    ∃ t ∈ holes w, S*sigmaPE s 1 = 2*(C*s)+t := by
  obtain ⟨t,hpos,ht⟩ : ∃ t, 0 < t ∧ S*sigmaPE s 1 = 2*(C*s)+t :=
    ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  refine ⟨t,?_,ht⟩
  have ht' := ht
  rw [show sigmaPE s 1 = 1+s by rw [sigmaPE, pow_one]; rfl, mul_add, mul_one,
    ← mul_assoc 2] at ht'
  have ht2 : t + 2*s ≤ S := by
    have hz := Nat.mul_le_mul_right s (show S+2 ≤ 2*C by omega)
    rw [add_mul] at hz
    omega
  have near : 2*C ≤ S+21 := by
    by_contra! hn
    have hz := Nat.mul_le_mul_right s (show S+21 ≤ 2*C by omega)
    rw [add_mul] at hz
    omega
  have hlt : C < C*s := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < s by omega) (show 0 < C by omega)
  have hsub : C.properDivisors ⊆ (C*s).properDivisors := by
    intro d hm
    obtain ⟨hdv,hlt'⟩ := Nat.mem_properDivisors.mp hm
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hdv (dvd_mul_right _ _),by omega⟩
  have hi : ∀ x, 210 ≤ x → x+210+C ≤ S → ∃ U ⊆ C.properDivisors, ∑ d ∈ U, d = x := by
    rw [← h.total]
    exact h.interval
  have shift : ∀ x ∈ (C*s).properDivisors, x ∉ C.properDivisors →
      x+210 ≤ t → t-x+210+C ≤ S → ∃ U ⊆ (C*s).properDivisors, ∑ d ∈ U, d = t := by
    intro x hx hnot h1 h2
    obtain ⟨U,hu,hu'⟩ := hi (t-x) (by omega) h2
    refine ⟨insert x U, Finset.insert_subset hx (hu.trans hsub), ?_⟩
    rw [Finset.sum_insert (fun hmem => hnot (hu hmem)),hu']
    omega
  by_contra hn
  apply hw.2
  have hex : ∃ U ⊆ (C*s).properDivisors, ∑ d ∈ U, d = t := by
    by_cases hsmall : t < 210
    · have hbad : bad w t = false := by
        by_contra! hh
        exact hn (List.contains_iff_mem.mp (show bad w t = true by simpa using hh))
      obtain ⟨U,hu,hu'⟩ := small_rep h.member h.factor h.lower hsmall hbad
      exact ⟨U,hu.trans hsub,hu'⟩
    by_cases hfit : t+210+C ≤ S
    · obtain ⟨U,hu,hu'⟩ := hi t (by omega) hfit
      exact ⟨U,hu.trans hsub,hu'⟩
    by_cases hlarge : C+210 ≤ t
    · exact shift C (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,hlt⟩)
        Nat.self_notMem_properDivisors hlarge (by omega)
    have hlt' : s < C*s := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < C by omega) (show 0 < s by omega)
    exact shift s (Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,hlt'⟩)
      (fun hm => hnd (Nat.mem_properDivisors.mp hm).1) (by omega) (by omega)
  obtain ⟨U,hu,hu'⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hu (by omega)

set_option maxHeartbeats 9000000 in
private lemma ruled_out {x k i j b p q r s u d e f g h : ℕ}
    (hx : x.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hk0 : x+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ z ∈ (first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, z.Deficient) :
    False := by
  let A := first x k i j b
  have hA0 : 2145 ≤ A := first_min hx0 hk0 hi hj hb
  have hpd : p ≤ p^d := Nat.le_self_pow (by omega) _
  have hp17 : 17 ≤ p := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 17 → 15 ≤ n → ¬ Nat.Prime n) p h (by omega) hp
  have wp := hp17.trans hpd
  have hpMin := max_le hp17 hp0
  have hA1 : 36465 ≤ A * p^d := Nat.mul_le_mul hA0 wp
  have hpFree : ¬ p ∣ A :=
    (first_free hx hk hx0 hk0 hp (by omega) i j b)
  have hqe : q ≤ q^e := Nat.le_self_pow (by omega) _
  have hq19 : 19 ≤ q := by omega
  have wq := hq19.trans hqe
  have hqMin := max_le hq19 hq0
  have hA2 : 692835 ≤ A * p^d * q^e := Nat.mul_le_mul hA1 wq
  have hqFree : ¬ q ∣ A * p^d :=
    (ndvd_mul2 hq (first_free hx hk hx0 hk0 hq (by omega) i j b) (ndvd_pow hq hp (by omega)))
  have hrf : r ≤ r^f := Nat.le_self_pow (by omega) _
  have hr23 : 23 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 23 → 21 ≤ n → ¬ Nat.Prime n) r h (by omega) hr
  have wr := hr23.trans hrf
  have hrMin := max_le hr23 hr0
  have hA3 : 15935205 ≤ A * p^d * q^e * r^f := Nat.mul_le_mul hA2 wr
  have hrFree : ¬ r ∣ A * p^d * q^e :=
    (ndvd_mul2 hr (ndvd_mul2 hr (first_free hx hk hx0 hk0 hr (by omega) i j b) (ndvd_pow hr hp (by omega))) (ndvd_pow hr hq (by omega)))
  have hsg : s ≤ s^g := Nat.le_self_pow (by omega) _
  have hs29 : 29 ≤ s := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 29 → 25 ≤ n → ¬ Nat.Prime n) s h (by omega) hs
  have ws := hs29.trans hsg
  have hsMin := max_le hs29 hs0
  have hA4 : 462120945 ≤ A * p^d * q^e * r^f * s^g := Nat.mul_le_mul hA3 ws
  have hsFree : ¬ s ∣ A * p^d * q^e * r^f :=
    (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (first_free hx hk hx0 hk0 hs (by omega) i j b) (ndvd_pow hs hp (by omega))) (ndvd_pow hs hq (by omega))) (ndvd_pow hs hr (by omega)))
  have huh : u ≤ u^h := Nat.le_self_pow (by omega) _
  have hu31 : 31 ≤ u := by omega
  have wu := hu31.trans huh
  have huMin := max_le hu31 hu0
  have hA5 : 14325749295 ≤ A * p^d * q^e * r^f * s^g * u^h := Nat.mul_le_mul hA4 wu
  have huFree : ¬ u ∣ A * p^d * q^e * r^f * s^g :=
    (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (first_free hx hk hx0 hk0 hu (by omega) i j b) (ndvd_pow hu hp (by omega))) (ndvd_pow hu hq (by omega))) (ndvd_pow hu hr (by omega))) (ndvd_pow hu hs (by omega)))
  have htot : ∑ x ∈ (A * p^d * q^e * r^f * s^g * u^h).divisors, x = firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    rw [sig_mul_pow hu huFree h, sig_mul_pow hs hsFree g, sig_mul_pow hr hrFree f, sig_mul_pow hq hqFree e, sig_mul_pow hp hpFree d]
    unfold A
    rw [first_sum hx hk hx0 hk0]
  have hbig : 2 * (A * p^d * q^e * r^f * s^g * u^h) < firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    have hz : (A * p^d * q^e * r^f * s^g * u^h).Weird := by simpa only [A,mul_assoc] using hw
    have hsum := sum_div_split (show 0 < A * p^d * q^e * r^f * s^g * u^h by omega)
    have ha : A * p^d * q^e * r^f * s^g * u^h < ∑ x ∈ (A * p^d * q^e * r^f * s^g * u^h).properDivisors, x := hz.1
    omega
  have hsmall := fourth_lt hx0 hk0 hp0 hq0 hr0 hs0 hu0 hbig
  have htail := tail_bounds hp hq hr hs hu hp17 hp0 hq0 hr0 hs0 hu0 hd he hf hg hh
  have hminProd : (17 * (19 * (23 * (29 * 31)))) ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := (Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))))
  have hsize0 := lt_of_le_of_lt (Nat.mul_le_mul_left (first x k i j b) hminProd) hlt
  have hsum0 := deficient_prefix (show 0 < first x k i j b by change 0 < A; omega)
    (lt_of_lt_of_le (by decide : 1 < (17 * (19 * (23 * (29 * 31))))) hminProd)
    (first_sum hx hk hx0 hk0 i j b) hdef
  have htBig : 2*(first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h))))) < firstSum x k i j b * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * sigmaPE u h)))) := by
    simpa only [A,mul_assoc] using hbig
  obtain ⟨hpr,hcover⟩ := usable_tail hsum0 hlt htBig htail
  obtain ⟨hm,hm2⟩ := selected hx hk hx0 hk0 hsmall (large_ratio hx0 hk0 hcover)
  have hrow := choose p q (searchBlock_ok hm) hx0 hk0 hi hj hb hsize0 hpr
  have hdMax : d ≤ 9 := by
    by_contra! hc
    have hz := (Nat.pow_le_pow_left hp17 10).trans (Nat.pow_le_pow_right hp.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul hz (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))))) hlt
    exact absurd hn (by decide)
  have heMax : e ≤ 9 := by
    by_contra! hc
    have hz := (Nat.pow_le_pow_left hq19 10).trans (Nat.pow_le_pow_right hq.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul hz (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))))) hlt
    exact absurd hn (by decide)
  have hfMax : f ≤ 8 := by
    by_contra! hc
    have hz := (Nat.pow_le_pow_left hr23 9).trans (Nat.pow_le_pow_right hr.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul hz (Nat.mul_le_mul ws wu))))) hlt
    exact absurd hn (by decide)
  have hgMax : g ≤ 8 := by
    by_contra! hc
    have hz := (Nat.pow_le_pow_left hs29 9).trans (Nat.pow_le_pow_right hs.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul hz wu))))) hlt
    exact absurd hn (by decide)
  have hhMax : h ≤ 8 := by
    by_contra! hc
    have hz := (Nat.pow_le_pow_left hu31 9).trans (Nat.pow_le_pow_right hu.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws hz))))) hlt
    exact absurd hn (by decide)
  obtain ⟨t0,ht0,hpos⟩ : ∃ t, 0 < t ∧ firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h = 2*(A * p^d * q^e * r^f * s^g * u^h)+t :=
    ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  have hmin5 : p^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := by
    rw [show p^5 = (p * (p * (p * (p * p)))) by ring]
    exact (Nat.mul_le_mul hpd (Nat.mul_le_mul ((show p ≤ q by omega).trans hqe) (Nat.mul_le_mul ((show p ≤ r by omega).trans hrf) (Nat.mul_le_mul ((show p ≤ s by omega).trans hsg) ((show p ≤ u by omega).trans huh)))))
  have hc5 : A * p^5 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin5) (by simpa only [A,mul_assoc] using hlt)
  have g5 : ∀ v, 2 ≤ v → v ≤ p → below (A) (firstSum x k i j b) 5 v = false := by
    intro v hv hvp
    refine possible5 (p := p) (q := q) (r := r) (s := s) (u := u) (d := d) (e := e) (f := f) (g := g) (h := h)
      hv hvp (by omega) (by omega) (by omega) (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have hmin4 : q^4 ≤ (q^e * (r^f * (s^g * u^h))) := by
    rw [show q^4 = (q * (q * (q * q))) by ring]
    exact (Nat.mul_le_mul hqe (Nat.mul_le_mul ((show q ≤ r by omega).trans hrf) (Nat.mul_le_mul ((show q ≤ s by omega).trans hsg) ((show q ≤ u by omega).trans huh))))
  have hc4 : A * p^d * q^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin4) (by simpa only [A,mul_assoc] using hlt)
  have g4 : ∀ v, 2 ≤ v → v ≤ q → below (A * p^d) (firstSum x k i j b * sigmaPE p d) 4 v = false := by
    intro v hv hvp
    refine possible4 (q := q) (r := r) (s := s) (u := u) (e := e) (f := f) (g := g) (h := h)
      hv hvp (by omega) (by omega) (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have hmin3 : r^3 ≤ (r^f * (s^g * u^h)) := by
    rw [show r^3 = (r * (r * r)) by ring]
    exact (Nat.mul_le_mul hrf (Nat.mul_le_mul ((show r ≤ s by omega).trans hsg) ((show r ≤ u by omega).trans huh)))
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin3) (by simpa only [A,mul_assoc] using hlt)
  have g3 : ∀ v, 2 ≤ v → v ≤ r → below (A * p^d * q^e) (firstSum x k i j b * sigmaPE p d * sigmaPE q e) 3 v = false := by
    intro v hv hvp
    refine possible3 (r := r) (s := s) (u := u) (f := f) (g := g) (h := h)
      hv hvp (by omega) (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have hmin2 : s^2 ≤ (s^g * u^h) := by
    rw [show s^2 = (s * s) by ring]
    exact (Nat.mul_le_mul hsg ((show s ≤ u by omega).trans huh))
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin2) (by simpa only [A,mul_assoc] using hlt)
  have g2 : ∀ v, 2 ≤ v → v ≤ s → below (A * p^d * q^e * r^f) (firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f) 2 v = false := by
    intro v hv hvp
    refine possible2 (s := s) (u := u) (g := g) (h := h)
      hv hvp (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have htot1 : ∑ z ∈ (A * p^d).divisors, z = firstSum x k i j b * sigmaPE p d := by
    rw [sig_mul_pow hp hpFree d]
    unfold A
    rw [first_sum hx hk hx0 hk0]
  have hsum1 := deficient_prefix (show 0 < A * p^d by omega)
    (lt_of_lt_of_le (by decide : 1 < 19*(23*(29*31))) (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))))
    htot1 (by simpa only [A,mul_assoc] using hdef)
  have h1 := first_covered (startSquare_ok hm) (fun h => startSingle_ok h)
    hm hm2 hx hk hp hx0 hk0 hp0 hq0 hr0 hs0 hu0 hp17 hi hj hb hd hsum0 hsum1 hcover hbig g5
  have safe4ok := growth_begin hm hx0 hk0 hi hj hb hp hp17 hp0 hd
  obtain ⟨hgrow4,hgo3⟩ := step_ok (L := 110000) (by omega)
    hsum1 hc4 g4 (by decide) safe4ok
  have h2 := extend h1 hq hqFree (by omega) hgrow4 e
  have hsum2 := deficient_prefix (show 0 < A * p^d * q^e by omega)
    (lt_of_lt_of_le (by decide : 1 < (23 * (29 * 31))) (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu)))
    h2.total (by simpa only [A,mul_assoc] using hdef)
  have safe3ok : safe3 (A * p^d * q^e) (firstSum x k i j b * sigmaPE p d * sigmaPE q e) (q+2) = true := by
    refine follow_ok (L := 2050000) hq (by omega) hq0 he hA1 hq19
      (by decide) (by decide) (fun h => safe_large h) ?_
    exact hgo3.imp_left (fun h => (by decide : 2050000 ≤ 110000*19).trans
      (Nat.mul_le_mul h wq))
  obtain ⟨hgrow3,hgo2⟩ := step_ok (L := 2050000) (by omega)
    hsum2 hc3 g3 (by decide) safe3ok
  have h3 := extend h2 hr hrFree (by omega) hgrow3 f
  have hsum3 := deficient_prefix (show 0 < A * p^d * q^e * r^f by omega)
    (lt_of_lt_of_le (by decide : 1 < (29 * 31)) (Nat.mul_le_mul ws wu))
    h3.total (by simpa only [A,mul_assoc] using hdef)
  have safe2ok : safe2 (A * p^d * q^e * r^f) (firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f) (r+2) = true := by
    refine follow_ok (L := 47000000) hr (by omega) hr0 hf hA2 hr23
      (by decide) (by decide) (fun h => safe_large h) ?_
    exact hgo2.imp_left (fun h => (by decide : 47000000 ≤ 2050000*23).trans
      (Nat.mul_le_mul h wr))
  obtain ⟨hgrow2,_⟩ := step_ok (L := 47000000) (by omega)
    hsum3 hc2 g2 (by decide) safe2ok
  have h4 := extend h3 hs hsFree (by omega) hgrow2 g
  have hsize : A * p^d * q^e * r^f * s^g * u^h < 10^21 := by simpa only [A,mul_assoc] using hlt
  have hsumLast := deficient_prefix (show 0 < A * p^d * q^e * r^f * s^g by omega)
    (show 1 < u^h by omega) h4.total (by simpa only [A,mul_assoc] using hdef)
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ holes (tag x k i),
      firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h = 2*(A * p^d * q^e * r^f * s^g * u^h)+t := by
    by_cases hfit : 10*u+720 ≤ A * p^d * q^e * r^f * s^g
    · have hlast := extend h4 hu huFree (by omega) hfit h
      obtain ⟨t,ht,hex⟩ := small_gap hlast.member hlast.lower hlast.factor
        (by simpa only [A,mul_assoc] using hw) hlast.interval
      exact ⟨t,ht,hlast.total.symm.trans hex⟩
    have hlarge : 16000000 ≤ u := by omega
    have hsingle : h = 1 := by
      by_contra! hc
      have hz := (Nat.pow_le_pow_left hlarge 2).trans
        (Nat.pow_le_pow_right hu.pos (by omega : 2 ≤ h))
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA4 hz) hsize) (by decide)
    have heven : 2 ∣ firstSum x k i j b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g := by
      unfold firstSum
      exact (((((((by decide : 2 ∣ 4).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
    subst h
    rw [pow_one] at hbig htot ⊢
    exact last_gap h4 (by omega) huFree (by omega) heven hsumLast
      (by simpa only [A,mul_assoc,pow_one] using hw) hbig htot
  have htpos := holes_pos h1.member ht
  have clean4 := (clean_power hu (by omega) h)
  have clean3 := clean_mul (clean_power hs (by omega) g) clean4
  have clean2 := clean_mul (clean_power hr (by omega) f) clean3
  have clean1 := clean_mul (clean_power hq (by omega) e) clean2
  have clean0 := clean_mul (clean_power hp (by omega) d) clean1
  refine no_row hp hq hr hs hu hpMin hqMin hrMin hsMin hu0
    hd hdMax he heMax hf hfMax hg hgMax hh hhMax hrow ht
    hc5 g5 hc4 g4 hc3 g3 hc2 g2 hsumLast hsize heq ?_ ?_ ?_ ?_
  · have hl : (max 17 (k+2))^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) :=
      (Nat.pow_le_pow_left hpMin 5).trans hmin5
    have hpos : 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) :=
      lt_of_lt_of_le (by decide : 1 < 17^5) ((Nat.pow_le_pow_left (by omega) 5).trans hl)
    refine cut_false (by omega) (first_sum hx hk hx0 hk0 i j b) htpos hpos hl (by simpa only [A,mul_assoc] using hlt) clean0 ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 19 (p+2))^4 ≤ (q^e * (r^f * (s^g * u^h))) :=
      (Nat.pow_le_pow_left hqMin 4).trans hmin4
    have hpos : 1 < (q^e * (r^f * (s^g * u^h))) :=
      lt_of_lt_of_le (by decide : 1 < 19^4) ((Nat.pow_le_pow_left (by omega) 4).trans hl)
    refine cut_false h1.lower h1.total htpos hpos hl (by simpa only [A,mul_assoc] using hlt) clean1 ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 23 (q+2))^3 ≤ (r^f * (s^g * u^h)) :=
      (Nat.pow_le_pow_left hrMin 3).trans hmin3
    have hpos : 1 < (r^f * (s^g * u^h)) :=
      lt_of_lt_of_le (by decide : 1 < 23^3) ((Nat.pow_le_pow_left (by omega) 3).trans hl)
    refine cut_false h2.lower h2.total htpos hpos hl (by simpa only [A,mul_assoc] using hlt) clean2 ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 29 (r+2))^2 ≤ (s^g * u^h) :=
      (Nat.pow_le_pow_left hsMin 2).trans hmin2
    have hpos : 1 < (s^g * u^h) :=
      lt_of_lt_of_le (by decide : 1 < 29^2) ((Nat.pow_le_pow_left (by omega) 2).trans hl)
    refine cut_false h3.lower h3.total htpos hpos hl (by simpa only [A,mul_assoc] using hlt) clean3 ?_
      (by simpa only [A,mul_assoc] using hdef)
      (extra_two_false (lo := max 29 (r+2)) hs hu (by omega) hsMin
        (by omega) hg (by omega) hh)
    simpa only [A,mul_assoc] using heq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

private theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

private theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

private theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

private theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

private theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

private theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

private theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma next_pair {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hp : (x::y::l).Pairwise (fun u v => u.1 < v.1)) (hx : Odd x.1) (hy : Odd y.1) :
    x.1 + 2 ≤ y.1 ∧ (y::l).Pairwise (fun u v => u.1 < v.1) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
  have hl := h1 y (by simp)
  have := Nat.odd_iff.mp hx
  have := Nat.odd_iff.mp hy
  exact ⟨by omega,h2⟩

private lemma first_of_pairwise {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : (x::l).Pairwise (fun u v => u.1 < v.1)) (hm : y ∈ x::l) (hy : y.1 ≤ x.1) :
    x = y := by
  rcases List.mem_cons.mp hm with rfl | ht
  · rfl
  · exact False.elim (Nat.not_lt.mpr hy ((List.pairwise_cons.mp h).1 y ht))

private lemma data_of_mem {n : ℕ} (ho : Odd n) (h7 : ¬ 7 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ primeCoordinates n) :
    x.1.Prime ∧ Odd x.1 ∧ x.1 ≠ 7 ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := primeCoordinates_prime_pos hx
  refine ⟨hp,primeCoordinates_odd ho hx,?_,he⟩
  obtain ⟨p,e⟩ := x
  have h := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
  exact fun heq => h7 (heq ▸ h)

end SingleThreeFiveNine

open SingleThreeFiveNine

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1.H2]
  intro n hlt ho ha hdef h3 hc he3 h5 h7
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,n.factorization 3) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, rfl⟩
  have h5m : (5,n.factorization 5) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h7
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw h3m h5m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨x,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hx,ox,nx,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩,⟨hu,ou,nu,hh⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := next_pair hpw oz oy
  have h5y : 5 ≤ y := hpw1.1
  have h5m' := (List.mem_cons.mp h5m).resolve_left (by simp)
  have hm5 := first_of_pairwise hpw1.2 h5m' h5y
  have hy5 : y = 5 := (Prod.mk.inj hm5).1
  subst y
  have hpw2 := next_pair hpw1.2 oy ox
  have hx0 : 11 ≤ x := by
    have hl : 5+2 ≤ x := hpw2.1
    by_contra! hs
    exact (by decide +kernel : ∀ z, z < 11 → 7 ≤ z → z ≠ 7 → ¬ z.Prime) x hs hl nx hx
  have hpw3 := next_pair hpw2.2 ox ok
  have hk0 : x+2 ≤ k := hpw3.1
  have hpw4 := next_pair hpw3.2 ok op
  have hp0 : k+2 ≤ p := hpw4.1
  have hpw5 := next_pair hpw4.2 op oq
  have hq0 : p+2 ≤ q := hpw5.1
  have hpw6 := next_pair hpw5.2 oq or
  have hr0 : q+2 ≤ r := hpw6.1
  have hpw7 := next_pair hpw6.2 or os
  have hs0 : r+2 ≤ s := hpw7.1
  have hpw8 := next_pair hpw7.2 os ou
  have hu0 : s+2 ≤ u := hpw8.1
  have hfinish : first x k i j b * (p^d * (q^e * (r^f * (s^g * u^h)))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,he3]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hx hk hx0 hk0 hi hj hb
    hp hq hr hs hu hp0 hq0 hr0 hs0 hu0 hd he hf hg hh hlt hw hdef
