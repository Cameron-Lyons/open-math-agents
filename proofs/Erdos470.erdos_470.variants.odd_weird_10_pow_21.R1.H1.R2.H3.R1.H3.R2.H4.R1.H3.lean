import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1

/-!
Fang, Theorem 1.1. Eight distinct primes with 3 and at least one of 11 and 13, no 5 or 7, exponent of 3 from 2 through 21.

Order the eight prime powers and bound the first four primes and all exponents.
Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the fixed prime prefix.
namespace WeirdWithoutFiveSeven8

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

-- Each row is indexed by a divisor of the prefix. Its short
-- divisor list witnesses the small sums outside the excluded list.
private def choices : List ℕ := [1287,1683,1881,1989,2223,21879,24453,29601,37323,39897,47619,31977,38709,48807,43263,54549,37791,45747,51129]

private def holes (w : ℕ) : List ℕ :=
  if w = 1287 then [2,5,6,7,8,18,19,29,30,31,32,35,38,41,68,71,74,77,78,79,80,90,91,101,104,107] else
  if w = 1683 then [2,5,6,7,8,16,19,22,25,35,39,49,58,67,76,86,90,106,118,134,138,148,175] else
  if w = 1881 then [2,5,6,7,8,16,17,18,25,26,27,35,38,41,49,50,51,59,74,82,83,84,92,95,98,106,107,115,116,117,125,126,134,137,140,148,149,150,158,173,197,206] else
  if w = 1989 then [2,5,6,7,8,11,15,19,24,28,32,35,36,37,38,41,44,45,46,47,50,58,75,83,86,87,88,89,92,95,96,97,98,101,105,109,114,122,125,128,136,141,145,149,152,155,158,161,164,200,203] else
  if w = 2223 then [2,5,6,7,8,11,15,18,21,24,27,30,34,37,38,46,47,50,54,63,78,87,91,94,95,103,104,107,111,114,123,135,144,147,151,154,155,163,164,167,195,208] else
  if w = 21879 then [2,5,6,7,8,19,35] else
  if w = 24453 then [2,5,6,7,8,18,38] else
  if w = 29601 then [2,5,6,7,8,18,19,29,30,31,41] else
  if w = 37323 then [2,5,6,7,8,18,19,31,35] else
  if w = 39897 then [2,5,6,7,8,18,19,29,30,38] else
  if w = 47619 then [2,5,6,7,8,18,19,29,30,31,32,35,68,78] else
  if w = 31977 then [2,5,6,7,8,16,25,35] else
  if w = 38709 then [2,5,6,7,8,16,19,22,25,39,58] else
  if w = 48807 then [2,5,6,7,8,16,19,22,25,35] else
  if w = 43263 then [2,5,6,7,8,16,17,18,25,41,49,50,74] else
  if w = 54549 then [2,5,6,7,8,16,17,18,25,26,27,35] else
  if w = 37791 then [2,5,6,7,8,11,15,24,38,47] else
  if w = 45747 then [2,5,6,7,8,11,15,19,28,38,47,58] else
  [2,5,6,7,8,11,15,18,21,30,34,38,47,50]

private def short (w : ℕ) : List ℕ :=
  if w = 1287 then [1,3,9,11,13,33,39,99,117,143] else
  if w = 1683 then [1,3,9,11,17,33,51,99,153,187] else
  if w = 1881 then [1,3,9,11,19,33,57,99,171,209] else
  if w = 1989 then [1,3,9,13,17,39,51,117,153] else
  if w = 2223 then [1,3,9,13,19,39,57,117,171] else
  if w = 21879 then [1,3,9,11,13,17,33,39,51,99,117,143,153,187] else
  if w = 24453 then [1,3,9,11,13,19,33,39,57,99,117,143,171,209] else
  if w = 29601 then [1,3,9,11,13,23,33,39,69,99,117,143,207] else
  if w = 37323 then [1,3,9,11,13,29,33,39,87,99,117,143] else
  if w = 39897 then [1,3,9,11,13,31,33,39,93,99,117,143] else
  if w = 47619 then [1,3,9,11,13,33,37,39,99,111,117,143] else
  if w = 31977 then [1,3,9,11,17,19,33,51,57,99,153,171,187,209] else
  if w = 38709 then [1,3,9,11,17,23,33,51,69,99,153,187,207] else
  if w = 48807 then [1,3,9,11,17,29,33,51,87,99,153,187] else
  if w = 43263 then [1,3,9,11,19,23,33,57,69,99,171,207,209] else
  if w = 54549 then [1,3,9,11,19,29,33,57,87,99,171,209] else
  if w = 37791 then [1,3,9,13,17,19,39,51,57,117,153,171] else
  if w = 45747 then [1,3,9,13,17,23,39,51,69,117,153,207] else
  [1,3,9,13,19,23,39,57,69,117,171,207]

private def anchor (w : ℕ) : ℕ := w

private def bad (w b : ℕ) : Bool := (holes w).contains b

private def shf (w b : ℕ) : ℕ :=
  if !bad w (b-1) then 1 else if !bad w (b-2) then 2 else if !bad w (b-3) then 3 else 4

private def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (fun d => decide (anchor w % d = 0 ∧ d < 1287)) &&
    (List.range 210).all (fun b => if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 4)
    else containedB [(b,b)] (subsetSumIvs (short w)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK1287 : smallOK 1287 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK1683 : smallOK 1683 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK1881 : smallOK 1881 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK1989 : smallOK 1989 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK2223 : smallOK 2223 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK21879 : smallOK 21879 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK24453 : smallOK 24453 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK29601 : smallOK 29601 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK37323 : smallOK 37323 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK39897 : smallOK 39897 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK47619 : smallOK 47619 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK31977 : smallOK 31977 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK38709 : smallOK 38709 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK48807 : smallOK 48807 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK43263 : smallOK 43263 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK54549 : smallOK 54549 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK37791 : smallOK 37791 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK45747 : smallOK 45747 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK51129 : smallOK 51129 = true := by decide +kernel

private lemma small_table : choices.all smallOK = true := by
  apply List.all_eq_true.mpr
  intro w hw
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact smallOK1287
  · exact smallOK1683
  · exact smallOK1881
  · exact smallOK1989
  · exact smallOK2223
  · exact smallOK21879
  · exact smallOK24453
  · exact smallOK29601
  · exact smallOK37323
  · exact smallOK39897
  · exact smallOK47619
  · exact smallOK31977
  · exact smallOK38709
  · exact smallOK48807
  · exact smallOK43263
  · exact smallOK54549
  · exact smallOK37791
  · exact smallOK45747
  · exact smallOK51129

private lemma small_row {w : ℕ} (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, anchor w % d = 0 ∧ d < 1287) ∧
    ∀ b < 210, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 4)
    else containedB [(b,b)] (subsetSumIvs (short w))) = true := by
  have hx := List.all_eq_true.mp small_table w hw
  simpa only [smallOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] using hx

private lemma shift_ok {w : ℕ} (hw : w ∈ choices) (b : ℕ) (hb : b < 210) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 4 := by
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
    (h1 : 5 * q + 419 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 420 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 210 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 210) q
  have hml := Nat.mod_lt (t - 210) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 210 ≤ a ∧ a ≤ 5 * q + 209 ∧
      (b < 210 → bad w b = false) ∧ q * b + 210 ≤ t := by
    by_cases hbad : (t - 210) / q < 210 ∧ bad w ((t - 210) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok hw _ hbad.1 hbad.2
      have hqs : q * shf w ((t - 210) / q) ≤ q * 4 := Nat.mul_le_mul_left q hb3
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
    (h1 : 5 * q + 419 + A ≤ ∑ d ∈ A.divisors, d)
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
    (h1 : 5 * q + 419 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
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
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 9 * q + 720 ≤ A) (e : ℕ) :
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
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 9*p+720 ≤ A) (e : ℕ) :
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
  lo != 0 && decide (R < T) && ((decide (16000 ≤ cap ∧ R < (R/(T-R))^3) && badSquare R T) ||
    (decide (cap < 16000) &&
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
  decide (S % 4 = 0 ∧ (2*A+t) % 4 ≠ 0) || t % g != 0 || (decide (n ≤ if lo = 0 then 128 else 640) && (2*A*w % S == g % S) &&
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

private def seed (w x i y j : ℕ) := 3^w * x^i * y^j
private def seedSum (w x i y j : ℕ) := sigmaPE 3 w * sigmaPE x i * sigmaPE y j
private def first (w x i y j k b : ℕ) := seed w x i y j * k^b
private def firstSum (w x i y j k b : ℕ) := seedSum w x i y j * sigmaPE k b
private def trial (w x i y j : ℕ) :=
  baseOK (seed w x i y j) (seedSum w x i y j) [(3,w),(x,i),(y,j)]
private def trial4 (w x i y j k b : ℕ) :=
  baseOK (first w x i y j k b) (firstSum w x i y j k b) [(3,w),(x,i),(y,j),(k,b)]

private def pairs : List (ℕ × ℕ) := [(11,13),(11,17),(11,19),(13,17),(13,19)]

private def fourths (x y : ℕ) : List ℕ :=
  if x = 11 ∧ y = 13 then [17,19,23,29,31,37] else
  if x = 11 ∧ y = 17 then [19,23,29] else
  if x = 11 ∧ y = 19 then [23,29] else
  if x = 13 ∧ y = 17 then [19,23] else
  [23]

private def following (k : ℕ) : ℕ :=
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
  p*q*r*s

private def tailDen (k : ℕ) : ℕ :=
  let p := following k
  let q := following p
  let r := following q
  let s := following r
  (p-1)*(q-1)*(r-1)*(s-1)

private def prune (A S k : ℕ) : Bool :=
  decide (10^21 ≤ A * tailSize k ∨ 2*A ≤ S ∨ S * tailSize k ≤ 2*A*tailDen k)

private lemma seed_free {x y p : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx0 : 11 ≤ x) (hxy : x+2 ≤ y) (hp : p.Prime) (hl : y < p) (w i j : ℕ) :
    ¬ p ∣ seed w x i y j :=
  ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp hx (by omega))) (ndvd_pow hp hy (by omega))

private lemma seed_sum {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx0 : 11 ≤ x) (hxy : x+2 ≤ y) (w i j : ℕ) :
    ∑ d ∈ (seed w x i y j).divisors, d = seedSum w x i y j := by
  have h3 : Nat.Prime 3 := by decide
  have hn : ¬ y ∣ 3^w * x^i := ndvd_mul2 hy (ndvd_pow hy h3 (by omega)) (ndvd_pow hy hx (by omega))
  rw [seed,seedSum,sig_mul_pow hy hn j,sig_mul_pow hx (ndvd_pow hx h3 (by omega)) i,
    sum_divisors_prime_pow_eq_sigmaPE h3]

private lemma first_sum {x y k : ℕ} (hx : x.Prime) (hy : y.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hxy : x+2 ≤ y) (hyk : y+2 ≤ k) (w i j b : ℕ) :
    ∑ d ∈ (first w x i y j k b).divisors, d = firstSum w x i y j k b := by
  rw [first,firstSum,sig_mul_pow hk (seed_free hx hy hx0 hxy hk (by omega) w i j) b,
    seed_sum hx hy hx0 hxy]

private lemma seed_min {w x i y j : ℕ} (hx0 : 11 ≤ x) (hxy : x+2 ≤ y)
    (hw : 2 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j) : 1287 ≤ seed w x i y j :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hw)
    (hx0.trans (Nat.le_self_pow (by omega : i ≠ 0) x)))
    ((by omega : 13 ≤ y).trans (Nat.le_self_pow (by omega : j ≠ 0) y))

-- Add a family of divisors, one at a time. The available interval
-- can only get longer, so the first length bound suffices throughout.
private lemma add_short {D : Finset ℕ} (hcov : ∀ t, 210 ≤ t →
    t+210 ≤ ∑ v ∈ D, v → ∃ U ⊆ D, ∑ d ∈ U, d = t)
    (E : Finset ℕ) (he : ∀ v ∈ E, 419+v ≤ ∑ d ∈ D, d) :
    ∀ t, 210 ≤ t → t+210 ≤ ∑ d ∈ D ∪ E, d → ∃ U ⊆ D ∪ E, ∑ d ∈ U, d = t := by
  induction E using Finset.induction_on with
  | empty => simpa only [Finset.union_empty] using hcov
  | @insert v E hne ih =>
    have hc := ih (fun x h => he x (Finset.mem_insert_of_mem h))
    by_cases h : v ∈ D
    · rw [Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left _ h)]
      exact hc
    have hv : v ∉ D ∪ E := by simp [h,hne]
    have hh := he v (Finset.mem_insert_self _ _)
    have hs : (∑ d ∈ D, d) ≤ ∑ d ∈ D ∪ E, d :=
      Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    rw [Finset.union_insert]
    intro t ht htop
    rw [Finset.sum_insert hv] at htop
    exact subsetSumIntervalInsert (a := 210) (b := (∑ d ∈ D ∪ E, d)-210) hv
      (fun x hx hy => hc x hx (by omega)) (by omega) t ht (by omega)

private lemma triple_pp {A : ℕ} (ha : 10000 ≤ A) (h2 : ¬ 2 ∣ 3*A) (h5 : ¬ 5 ∣ 3*A)
    (h : PP A) (hs : 5*A+419 ≤ 3 * ∑ d ∈ A.divisors, d)
    (hs' : 3 * (∑ d ∈ A.divisors, d) ≤ ∑ d ∈ (3*A).divisors, d) : PP (3*A) := by
  let E := (3*A).properDivisors.erase A
  have hA : A ∈ (3*A).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have hu : A.properDivisors ⊆ E := by
    intro v hv
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hv
    exact Finset.mem_erase.mpr ⟨by omega,Nat.mem_properDivisors.mpr
      ⟨hd.mul_left _,by omega⟩⟩
  have ha0 := sum_div_split (show 0 < A by omega)
  have ha1 := sum_div_split (show 0 < 3*A by omega)
  have hc : ∀ t, 210 ≤ t → t+210 ≤ ∑ d ∈ E, d → ∃ U ⊆ E, ∑ d ∈ U, d = t := by
    rw [← Finset.union_eq_right.mpr hu]
    apply add_short (fun t ht hu => h t ht (by omega))
    intro v hv
    obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hv
    obtain ⟨⟨m,hm⟩,hl⟩ := Nat.mem_properDivisors.mp hd
    have hm6 : 6 ≤ m := by
      by_contra! he
      have hx : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · omega
      · omega
      · exact h2 ⟨v,by omega⟩
      · omega
      · exact h2 ⟨2*v,by omega⟩
      · exact h5 ⟨v,by omega⟩
    have hmul := Nat.mul_le_mul_left v hm6
    omega
  have hn : A ∉ E := Finset.notMem_erase _ _
  have heq : insert A E = (3*A).properDivisors := Finset.insert_erase hA
  have hsum : (∑ d ∈ (3*A).properDivisors, d) = A + ∑ d ∈ E, d := by
    rw [← heq,Finset.sum_insert hn]
  intro t ht ht'
  rw [← heq]
  exact subsetSumIntervalInsert (a := 210) (b := (∑ d ∈ E, d)-210) hn
    (fun x hx hy => hc x hx (by omega)) (by omega) t ht (by omega)

-- The seed at exponent five suffices for every higher exponent.
private lemma advance {w x i y j : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hw : 5 ≤ w) (h : trial 5 x i y j = true)
    (hs : 5*seed 5 x i y j+419 ≤ 3*seedSum 5 x i y j) :
    PP (seed w x i y j) ∧
    5*seed w x i y j+419 ≤ 3*∑ d ∈ (seed w x i y j).divisors, d := by
  induction w, hw using Nat.le_induction with
  | base =>
    have hz := seed_sum hx hy hx0 hy0 5 i j
    exact ⟨(pp_of_baseOK hz h).1,by rwa [hz]⟩
  | succ w hw ih =>
    have hA : 10000 ≤ seed w x i y j := by
      have hz := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hw)
        (hx0.trans (Nat.le_self_pow (by omega : i ≠ 0) x)))
        ((by omega : 13 ≤ y).trans (Nat.le_self_pow (by omega : j ≠ 0) y))
      exact (by decide : 10000 ≤ 3^5*11*13).trans hz
    have he : seed (w+1) x i y j = 3*seed w x i y j := by
      unfold seed
      rw [pow_succ]
      ring
    have hf : ∀ p, p.Prime → p ≠ 3 → p < 11 → ¬ p ∣ 3*seed w x i y j := by
      intro p hp hne hlt
      rw [← he]
      exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) hne)
        (ndvd_pow hp hx (by omega))) (ndvd_pow hp hy (by omega))
    have hsum : 3*(∑ d ∈ (seed w x i y j).divisors, d) ≤
        ∑ d ∈ (3*seed w x i y j).divisors, d := by
      rw [← he,seed_sum hx hy hx0 hy0,seed_sum hx hy hx0 hy0]
      unfold seedSum
      rw [sigmaPE_succ_eq]
      have hb := Nat.mul_le_mul_right (sigmaPE y j) (Nat.mul_le_mul_right (sigmaPE x i)
        (show 3*sigmaPE 3 w ≤ 1+3*sigmaPE 3 w by omega))
      simpa only [mul_assoc] using hb
    rw [he]
    refine ⟨triple_pp hA (hf 2 (by decide) (by decide) (by decide))
      (hf 5 (by decide) (by decide) (by decide)) ih.1 ih.2 hsum,?_⟩
    omega

private lemma first_covered {w x i y j k b : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hxy : x+2 ≤ y) (hyk : y+2 ≤ k) (hu : k < 61) (hb : 1 ≤ b)
    (hw : 2 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hm : 9*x*y ∈ choices) (hm' : 9*x*y*k ∈ choices)
    (ht : (trial w x i y j = true ∨ (5 ≤ w ∧ trial 5 x i y j = true ∧
      5*seed 5 x i y j+419 ≤ 3*seedSum 5 x i y j)) ∨ trial4 w x i y j k b = true) :
    Covered (9*x*y*k) (first w x i y j k b) (firstSum w x i y j k b) := by
  have ha := seed_min hx0 hxy hw hi hj
  have hd : 9*x*y ∣ seed w x i y j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 hw)
      (dvd_pow_self x (by omega : i ≠ 0))) (dvd_pow_self y (by omega : j ≠ 0))
  have hf : 9*x*y*k ∣ first w x i y j k b := Nat.mul_dvd_mul hd (dvd_pow_self k (by omega : b ≠ 0))
  have hc := first_sum hx hy hk hx0 hxy hyk w i j b
  have hp : PP (first w x i y j k b) ∧
      1620 * first w x i y j k b ≤ 1000 * ∑ d ∈ (first w x i y j k b).divisors, d := by
    rcases ht with ht|ht
    · have hh : PP (seed w x i y j) ∧
          1620*seed w x i y j ≤ 1000*∑ d ∈ (seed w x i y j).divisors, d := by
        rcases ht with ht|⟨hw5,ht,hs⟩
        · exact pp_of_baseOK (seed_sum hx hy hx0 hxy w i j) ht
        have hv := advance hx hy hx0 hxy hi hj hw5 ht hs
        exact ⟨hv.1,by omega⟩
      exact grow hm ha hd hh.1 hh.2 hk (seed_free hx hy hx0 hxy hk (by omega) w i j)
        (by omega) (by omega) b
    exact pp_of_baseOK hc ht
  exact ⟨ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hk.pos _)),hm',hf,hc,hp.1,hp.2⟩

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
  let cap := max 2 (seek A S m 11 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  outside A S m cap && scan (fun j =>
    let p := l+2*j
    Nat.gcd wheel p != 1 || (decide (128 ≤ p) && Nat.gcd wide p != 1) ||
      outside A S m p ||
      scan (fun d => f p (A * p^(d+1)) (S * sigmaPE p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 10)) ((cap+1-l)/2)

-- With one prime left the geometric series confines it to a short interval.
private def finalTest (t r A S : ℕ) : Bool :=
  let D := 2*A-S
  let l := max (r+2) ((S-t)/D)
  decide (2*A ≤ S) || scan (fun i =>
    let s := l+i
    scan (fun j => decide (10^21 ≤ A*s^(j+1) ∨ S*sigmaPE s (j+1) ≠ 2*A*s^(j+1)+t)) 8)
    (2*A/D+1-l)

private def afterQ (t q A S : ℕ) : Bool :=
  let l := max 29 (q+2)
  below A S 2 l || cut A S t 2 l || expand A S 2 l (finalTest t)

-- A residue class of the next pair of primes splits the larger
-- computations into small independent decisions.
private def groups (x y w i : ℕ) : ℕ :=
  (if x = 11 ∧ y = 13 then
    if w = 3 ∧ i = 1 then 12 else
    if w = 3 ∧ i = 2 then 8 else
    if w = 6 ∧ i = 1 then 8 else
    if w = 6 ∧ i = 2 then 6 else
    if w = 7 ∧ i = 1 then 6 else
    if w = 3 ∧ i = 3 then 4 else
    if w = 3 ∧ i = 4 then 3 else
    if w = 7 ∧ i = 2 then 3 else
    if w = 6 ∧ i = 3 then 2 else
    if w = 10 ∧ i = 1 then 1 else
    0
   else 0) + 1

private def afterP (c u k t p A S : ℕ) : Bool :=
  let l := max 23 (p+2)
  (p/2+3*k) % c != u || cut A S t 3 l || expand A S 3 l (afterQ t)

private def row (x y c u k A S : ℕ) : Bool :=
  let l := max 19 (k+2)
  (holes (9*x*y*k)).all (fun t => cut A S t 4 l || expand A S 4 l (afterP c u k t))

private def easy (x y w i j : ℕ) : Bool :=
  let A := seed w x i y j
  decide (10^21 ≤ A * (17*19*23*29*31) ∨ 2*A ≤ seedSum w x i y j)

private def initial (x y w i j : ℕ) : Bool :=
  easy x y w i j || trial w x i y j || (fourths x y).all (fun k =>
    scan (fun z =>
      let b := z+1
      prune (first w x i y j k b) (firstSum w x i y j k b) k ||
        trial4 w x i y j k b) 9)

private def startRow (x y w i j u : ℕ) : Bool :=
  easy x y w i j || (fourths x y).all (fun k =>
    scan (fun z =>
      let b := z+1
      let A := first w x i y j k b
      let S := firstSum w x i y j k b
      prune A S k || row x y (groups x y w i) u k A S) 9)

private def seedsFor (x y w i : ℕ) : Bool :=
  scan (fun j => initial x y w i (j+1)) 10

private def partialRow (x y w i u : ℕ) : Bool :=
  scan (fun j => startRow x y w i (j+1) u) 10

private def rowsFor (x y w i : ℕ) : Bool :=
  scan (partialRow x y w i) (groups x y w i)

private def seedsBy (x y w : ℕ) : Bool := scan (fun i => seedsFor x y w (i+1)) 11
private def rowsBy (x y w : ℕ) : Bool := scan (fun i => rowsFor x y w (i+1)) 11

private def highSeed (x y i j : ℕ) : Bool :=
  decide (10^21 ≤ seed 5 x i y j * (17*19*23*29*31)) ||
    (trial 5 x i y j && decide (5*seed 5 x i y j+419 ≤ 3*seedSum 5 x i y j))

private def highFor (x y i : ℕ) := scan (fun j => highSeed x y i (j+1)) 10
private def highBlock (x y : ℕ) := scan (fun i => highFor x y (i+1)) 11

private def seedBlock (x y : ℕ) : Bool :=
  scan (fun w => seedsBy x y (w+2)) 3 && highBlock x y

private def searchBlock (x y : ℕ) : Bool := scan (fun w => rowsBy x y (w+2)) 20

-- Every instance below is a closed reduction in the Lean kernel.
-- Small lemmas let the checker discard intermediate arithmetic.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_1 : initial 11 13 2 1 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_2 : initial 11 13 2 1 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_3 : initial 11 13 2 1 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_4 : initial 11 13 2 1 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_5 : initial 11 13 2 1 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_6 : initial 11 13 2 1 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_7 : initial 11 13 2 1 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_8 : initial 11 13 2 1 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_9 : initial 11 13 2 1 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma initial_11_13_2_1_10 : initial 11 13 2 1 10 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsFor_11_13_2_1 : seedsFor 11 13 2 1 = true := by
  unfold seedsFor
  simp only [scan,Bool.and_eq_true]
  exact ⟨initial_11_13_2_1_10, initial_11_13_2_1_9, initial_11_13_2_1_8, initial_11_13_2_1_7, initial_11_13_2_1_6, initial_11_13_2_1_5, initial_11_13_2_1_4, initial_11_13_2_1_3, initial_11_13_2_1_2, initial_11_13_2_1_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_2 : seedsFor 11 13 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_3 : seedsFor 11 13 2 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_4 : seedsFor 11 13 2 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_5 : seedsFor 11 13 2 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_6 : seedsFor 11 13 2 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_7 : seedsFor 11 13 2 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_8 : seedsFor 11 13 2 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_9 : seedsFor 11 13 2 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_10 : seedsFor 11 13 2 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_2_11 : seedsFor 11 13 2 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_11_13_2 : seedsBy 11 13 2 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_11_13_2_11, seedsFor_11_13_2_10, seedsFor_11_13_2_9, seedsFor_11_13_2_8, seedsFor_11_13_2_7, seedsFor_11_13_2_6, seedsFor_11_13_2_5, seedsFor_11_13_2_4, seedsFor_11_13_2_3, seedsFor_11_13_2_2, seedsFor_11_13_2_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_1 : seedsFor 11 13 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_2 : seedsFor 11 13 3 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_3 : seedsFor 11 13 3 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_4 : seedsFor 11 13 3 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_5 : seedsFor 11 13 3 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_6 : seedsFor 11 13 3 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_7 : seedsFor 11 13 3 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_8 : seedsFor 11 13 3 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_9 : seedsFor 11 13 3 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_10 : seedsFor 11 13 3 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_3_11 : seedsFor 11 13 3 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_11_13_3 : seedsBy 11 13 3 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_11_13_3_11, seedsFor_11_13_3_10, seedsFor_11_13_3_9, seedsFor_11_13_3_8, seedsFor_11_13_3_7, seedsFor_11_13_3_6, seedsFor_11_13_3_5, seedsFor_11_13_3_4, seedsFor_11_13_3_3, seedsFor_11_13_3_2, seedsFor_11_13_3_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_1 : seedsFor 11 13 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_2 : seedsFor 11 13 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_3 : seedsFor 11 13 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_4 : seedsFor 11 13 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_5 : seedsFor 11 13 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_6 : seedsFor 11 13 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_7 : seedsFor 11 13 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_8 : seedsFor 11 13 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_9 : seedsFor 11 13 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_10 : seedsFor 11 13 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_13_4_11 : seedsFor 11 13 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_11_13_4 : seedsBy 11 13 4 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_11_13_4_11, seedsFor_11_13_4_10, seedsFor_11_13_4_9, seedsFor_11_13_4_8, seedsFor_11_13_4_7, seedsFor_11_13_4_6, seedsFor_11_13_4_5, seedsFor_11_13_4_4, seedsFor_11_13_4_3, seedsFor_11_13_4_2, seedsFor_11_13_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_1 : highFor 11 13 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_2 : highFor 11 13 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_3 : highFor 11 13 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_4 : highFor 11 13 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_5 : highFor 11 13 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_6 : highFor 11 13 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_7 : highFor 11 13 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_8 : highFor 11 13 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_9 : highFor 11 13 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_10 : highFor 11 13 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_13_11 : highFor 11 13 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma highBlock_11_13 : highBlock 11 13 = true := by
  unfold highBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨highFor_11_13_11, highFor_11_13_10, highFor_11_13_9, highFor_11_13_8, highFor_11_13_7, highFor_11_13_6, highFor_11_13_5, highFor_11_13_4, highFor_11_13_3, highFor_11_13_2, highFor_11_13_1, True.intro⟩

private lemma seedBlock_11_13 : seedBlock 11 13 = true := by
  unfold seedBlock
  rw [Bool.and_eq_true]
  refine ⟨?_,highBlock_11_13⟩
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsBy_11_13_4, seedsBy_11_13_3, seedsBy_11_13_2,True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_1 : seedsFor 11 17 2 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_2 : seedsFor 11 17 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_3 : seedsFor 11 17 2 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_4 : seedsFor 11 17 2 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_5 : seedsFor 11 17 2 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_6 : seedsFor 11 17 2 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_7 : seedsFor 11 17 2 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_8 : seedsFor 11 17 2 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_9 : seedsFor 11 17 2 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_10 : seedsFor 11 17 2 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_2_11 : seedsFor 11 17 2 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_11_17_2 : seedsBy 11 17 2 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_11_17_2_11, seedsFor_11_17_2_10, seedsFor_11_17_2_9, seedsFor_11_17_2_8, seedsFor_11_17_2_7, seedsFor_11_17_2_6, seedsFor_11_17_2_5, seedsFor_11_17_2_4, seedsFor_11_17_2_3, seedsFor_11_17_2_2, seedsFor_11_17_2_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_1 : seedsFor 11 17 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_2 : seedsFor 11 17 3 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_3 : seedsFor 11 17 3 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_4 : seedsFor 11 17 3 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_5 : seedsFor 11 17 3 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_6 : seedsFor 11 17 3 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_7 : seedsFor 11 17 3 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_8 : seedsFor 11 17 3 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_9 : seedsFor 11 17 3 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_10 : seedsFor 11 17 3 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_3_11 : seedsFor 11 17 3 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_11_17_3 : seedsBy 11 17 3 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_11_17_3_11, seedsFor_11_17_3_10, seedsFor_11_17_3_9, seedsFor_11_17_3_8, seedsFor_11_17_3_7, seedsFor_11_17_3_6, seedsFor_11_17_3_5, seedsFor_11_17_3_4, seedsFor_11_17_3_3, seedsFor_11_17_3_2, seedsFor_11_17_3_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_1 : seedsFor 11 17 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_2 : seedsFor 11 17 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_3 : seedsFor 11 17 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_4 : seedsFor 11 17 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_5 : seedsFor 11 17 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_6 : seedsFor 11 17 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_7 : seedsFor 11 17 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_8 : seedsFor 11 17 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_9 : seedsFor 11 17 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_10 : seedsFor 11 17 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_17_4_11 : seedsFor 11 17 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_11_17_4 : seedsBy 11 17 4 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_11_17_4_11, seedsFor_11_17_4_10, seedsFor_11_17_4_9, seedsFor_11_17_4_8, seedsFor_11_17_4_7, seedsFor_11_17_4_6, seedsFor_11_17_4_5, seedsFor_11_17_4_4, seedsFor_11_17_4_3, seedsFor_11_17_4_2, seedsFor_11_17_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_1 : highFor 11 17 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_2 : highFor 11 17 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_3 : highFor 11 17 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_4 : highFor 11 17 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_5 : highFor 11 17 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_6 : highFor 11 17 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_7 : highFor 11 17 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_8 : highFor 11 17 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_9 : highFor 11 17 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_10 : highFor 11 17 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_17_11 : highFor 11 17 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma highBlock_11_17 : highBlock 11 17 = true := by
  unfold highBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨highFor_11_17_11, highFor_11_17_10, highFor_11_17_9, highFor_11_17_8, highFor_11_17_7, highFor_11_17_6, highFor_11_17_5, highFor_11_17_4, highFor_11_17_3, highFor_11_17_2, highFor_11_17_1, True.intro⟩

private lemma seedBlock_11_17 : seedBlock 11 17 = true := by
  unfold seedBlock
  rw [Bool.and_eq_true]
  refine ⟨?_,highBlock_11_17⟩
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsBy_11_17_4, seedsBy_11_17_3, seedsBy_11_17_2,True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_1 : seedsFor 11 19 2 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_2 : seedsFor 11 19 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_3 : seedsFor 11 19 2 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_4 : seedsFor 11 19 2 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_5 : seedsFor 11 19 2 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_6 : seedsFor 11 19 2 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_7 : seedsFor 11 19 2 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_8 : seedsFor 11 19 2 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_9 : seedsFor 11 19 2 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_10 : seedsFor 11 19 2 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_2_11 : seedsFor 11 19 2 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_11_19_2 : seedsBy 11 19 2 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_11_19_2_11, seedsFor_11_19_2_10, seedsFor_11_19_2_9, seedsFor_11_19_2_8, seedsFor_11_19_2_7, seedsFor_11_19_2_6, seedsFor_11_19_2_5, seedsFor_11_19_2_4, seedsFor_11_19_2_3, seedsFor_11_19_2_2, seedsFor_11_19_2_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_1 : seedsFor 11 19 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_2 : seedsFor 11 19 3 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_3 : seedsFor 11 19 3 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_4 : seedsFor 11 19 3 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_5 : seedsFor 11 19 3 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_6 : seedsFor 11 19 3 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_7 : seedsFor 11 19 3 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_8 : seedsFor 11 19 3 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_9 : seedsFor 11 19 3 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_10 : seedsFor 11 19 3 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_3_11 : seedsFor 11 19 3 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_11_19_3 : seedsBy 11 19 3 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_11_19_3_11, seedsFor_11_19_3_10, seedsFor_11_19_3_9, seedsFor_11_19_3_8, seedsFor_11_19_3_7, seedsFor_11_19_3_6, seedsFor_11_19_3_5, seedsFor_11_19_3_4, seedsFor_11_19_3_3, seedsFor_11_19_3_2, seedsFor_11_19_3_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_1 : seedsFor 11 19 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_2 : seedsFor 11 19 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_3 : seedsFor 11 19 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_4 : seedsFor 11 19 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_5 : seedsFor 11 19 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_6 : seedsFor 11 19 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_7 : seedsFor 11 19 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_8 : seedsFor 11 19 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_9 : seedsFor 11 19 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_10 : seedsFor 11 19 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_11_19_4_11 : seedsFor 11 19 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_11_19_4 : seedsBy 11 19 4 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_11_19_4_11, seedsFor_11_19_4_10, seedsFor_11_19_4_9, seedsFor_11_19_4_8, seedsFor_11_19_4_7, seedsFor_11_19_4_6, seedsFor_11_19_4_5, seedsFor_11_19_4_4, seedsFor_11_19_4_3, seedsFor_11_19_4_2, seedsFor_11_19_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_1 : highFor 11 19 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_2 : highFor 11 19 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_3 : highFor 11 19 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_4 : highFor 11 19 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_5 : highFor 11 19 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_6 : highFor 11 19 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_7 : highFor 11 19 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_8 : highFor 11 19 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_9 : highFor 11 19 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_10 : highFor 11 19 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_11_19_11 : highFor 11 19 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma highBlock_11_19 : highBlock 11 19 = true := by
  unfold highBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨highFor_11_19_11, highFor_11_19_10, highFor_11_19_9, highFor_11_19_8, highFor_11_19_7, highFor_11_19_6, highFor_11_19_5, highFor_11_19_4, highFor_11_19_3, highFor_11_19_2, highFor_11_19_1, True.intro⟩

private lemma seedBlock_11_19 : seedBlock 11 19 = true := by
  unfold seedBlock
  rw [Bool.and_eq_true]
  refine ⟨?_,highBlock_11_19⟩
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsBy_11_19_4, seedsBy_11_19_3, seedsBy_11_19_2,True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_1 : seedsFor 13 17 2 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_2 : seedsFor 13 17 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_3 : seedsFor 13 17 2 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_4 : seedsFor 13 17 2 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_5 : seedsFor 13 17 2 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_6 : seedsFor 13 17 2 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_7 : seedsFor 13 17 2 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_8 : seedsFor 13 17 2 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_9 : seedsFor 13 17 2 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_10 : seedsFor 13 17 2 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_2_11 : seedsFor 13 17 2 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_13_17_2 : seedsBy 13 17 2 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_13_17_2_11, seedsFor_13_17_2_10, seedsFor_13_17_2_9, seedsFor_13_17_2_8, seedsFor_13_17_2_7, seedsFor_13_17_2_6, seedsFor_13_17_2_5, seedsFor_13_17_2_4, seedsFor_13_17_2_3, seedsFor_13_17_2_2, seedsFor_13_17_2_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_1 : seedsFor 13 17 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_2 : seedsFor 13 17 3 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_3 : seedsFor 13 17 3 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_4 : seedsFor 13 17 3 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_5 : seedsFor 13 17 3 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_6 : seedsFor 13 17 3 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_7 : seedsFor 13 17 3 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_8 : seedsFor 13 17 3 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_9 : seedsFor 13 17 3 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_10 : seedsFor 13 17 3 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_3_11 : seedsFor 13 17 3 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_13_17_3 : seedsBy 13 17 3 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_13_17_3_11, seedsFor_13_17_3_10, seedsFor_13_17_3_9, seedsFor_13_17_3_8, seedsFor_13_17_3_7, seedsFor_13_17_3_6, seedsFor_13_17_3_5, seedsFor_13_17_3_4, seedsFor_13_17_3_3, seedsFor_13_17_3_2, seedsFor_13_17_3_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_1 : seedsFor 13 17 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_2 : seedsFor 13 17 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_3 : seedsFor 13 17 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_4 : seedsFor 13 17 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_5 : seedsFor 13 17 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_6 : seedsFor 13 17 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_7 : seedsFor 13 17 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_8 : seedsFor 13 17 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_9 : seedsFor 13 17 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_10 : seedsFor 13 17 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_17_4_11 : seedsFor 13 17 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_13_17_4 : seedsBy 13 17 4 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_13_17_4_11, seedsFor_13_17_4_10, seedsFor_13_17_4_9, seedsFor_13_17_4_8, seedsFor_13_17_4_7, seedsFor_13_17_4_6, seedsFor_13_17_4_5, seedsFor_13_17_4_4, seedsFor_13_17_4_3, seedsFor_13_17_4_2, seedsFor_13_17_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_1 : highFor 13 17 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_2 : highFor 13 17 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_3 : highFor 13 17 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_4 : highFor 13 17 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_5 : highFor 13 17 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_6 : highFor 13 17 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_7 : highFor 13 17 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_8 : highFor 13 17 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_9 : highFor 13 17 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_10 : highFor 13 17 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_17_11 : highFor 13 17 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma highBlock_13_17 : highBlock 13 17 = true := by
  unfold highBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨highFor_13_17_11, highFor_13_17_10, highFor_13_17_9, highFor_13_17_8, highFor_13_17_7, highFor_13_17_6, highFor_13_17_5, highFor_13_17_4, highFor_13_17_3, highFor_13_17_2, highFor_13_17_1, True.intro⟩

private lemma seedBlock_13_17 : seedBlock 13 17 = true := by
  unfold seedBlock
  rw [Bool.and_eq_true]
  refine ⟨?_,highBlock_13_17⟩
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsBy_13_17_4, seedsBy_13_17_3, seedsBy_13_17_2,True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsBy_13_19_2 : seedsBy 13 19 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_1 : seedsFor 13 19 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_2 : seedsFor 13 19 3 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_3 : seedsFor 13 19 3 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_4 : seedsFor 13 19 3 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_5 : seedsFor 13 19 3 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_6 : seedsFor 13 19 3 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_7 : seedsFor 13 19 3 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_8 : seedsFor 13 19 3 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_9 : seedsFor 13 19 3 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_10 : seedsFor 13 19 3 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_3_11 : seedsFor 13 19 3 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_13_19_3 : seedsBy 13 19 3 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_13_19_3_11, seedsFor_13_19_3_10, seedsFor_13_19_3_9, seedsFor_13_19_3_8, seedsFor_13_19_3_7, seedsFor_13_19_3_6, seedsFor_13_19_3_5, seedsFor_13_19_3_4, seedsFor_13_19_3_3, seedsFor_13_19_3_2, seedsFor_13_19_3_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_1 : seedsFor 13 19 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_2 : seedsFor 13 19 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_3 : seedsFor 13 19 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_4 : seedsFor 13 19 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_5 : seedsFor 13 19 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_6 : seedsFor 13 19 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_7 : seedsFor 13 19 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_8 : seedsFor 13 19 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_9 : seedsFor 13 19 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_10 : seedsFor 13 19 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma seedsFor_13_19_4_11 : seedsFor 13 19 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma seedsBy_13_19_4 : seedsBy 13 19 4 = true := by
  unfold seedsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsFor_13_19_4_11, seedsFor_13_19_4_10, seedsFor_13_19_4_9, seedsFor_13_19_4_8, seedsFor_13_19_4_7, seedsFor_13_19_4_6, seedsFor_13_19_4_5, seedsFor_13_19_4_4, seedsFor_13_19_4_3, seedsFor_13_19_4_2, seedsFor_13_19_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_1 : highFor 13 19 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_2 : highFor 13 19 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_3 : highFor 13 19 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_4 : highFor 13 19 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_5 : highFor 13 19 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_6 : highFor 13 19 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_7 : highFor 13 19 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_8 : highFor 13 19 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_9 : highFor 13 19 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_10 : highFor 13 19 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma highFor_13_19_11 : highFor 13 19 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma highBlock_13_19 : highBlock 13 19 = true := by
  unfold highBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨highFor_13_19_11, highFor_13_19_10, highFor_13_19_9, highFor_13_19_8, highFor_13_19_7, highFor_13_19_6, highFor_13_19_5, highFor_13_19_4, highFor_13_19_3, highFor_13_19_2, highFor_13_19_1, True.intro⟩

private lemma seedBlock_13_19 : seedBlock 13 19 = true := by
  unfold seedBlock
  rw [Bool.and_eq_true]
  refine ⟨?_,highBlock_13_19⟩
  simp only [scan,Bool.and_eq_true]
  exact ⟨seedsBy_13_19_4, seedsBy_13_19_3, seedsBy_13_19_2,True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_1 : rowsFor 11 13 2 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_2 : rowsFor 11 13 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_3 : rowsFor 11 13 2 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_4 : rowsFor 11 13 2 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_5 : rowsFor 11 13 2 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_6 : rowsFor 11 13 2 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_7 : rowsFor 11 13 2 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_8 : rowsFor 11 13 2 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_9 : rowsFor 11 13 2 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_10 : rowsFor 11 13 2 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_2_11 : rowsFor 11 13 2 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_2 : rowsBy 11 13 2 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_2_11, rowsFor_11_13_2_10, rowsFor_11_13_2_9, rowsFor_11_13_2_8, rowsFor_11_13_2_7, rowsFor_11_13_2_6, rowsFor_11_13_2_5, rowsFor_11_13_2_4, rowsFor_11_13_2_3, rowsFor_11_13_2_2, rowsFor_11_13_2_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_0 : partialRow 11 13 3 1 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_1 : partialRow 11 13 3 1 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_2 : partialRow 11 13 3 1 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_3 : partialRow 11 13 3 1 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_4 : partialRow 11 13 3 1 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_5 : partialRow 11 13 3 1 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_6 : partialRow 11 13 3 1 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_7 : partialRow 11 13 3 1 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_8 : partialRow 11 13 3 1 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_9 : partialRow 11 13 3 1 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_10 : partialRow 11 13 3 1 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_11 : partialRow 11 13 3 1 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_1_12 : partialRow 11 13 3 1 12 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_3_1 : rowsFor 11 13 3 1 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 3 1) 13 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_3_1_12, partialRow_11_13_3_1_11, partialRow_11_13_3_1_10, partialRow_11_13_3_1_9, partialRow_11_13_3_1_8, partialRow_11_13_3_1_7, partialRow_11_13_3_1_6, partialRow_11_13_3_1_5, partialRow_11_13_3_1_4, partialRow_11_13_3_1_3, partialRow_11_13_3_1_2, partialRow_11_13_3_1_1, partialRow_11_13_3_1_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_2_0 : partialRow 11 13 3 2 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_2_1 : partialRow 11 13 3 2 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_2_2 : partialRow 11 13 3 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_2_3 : partialRow 11 13 3 2 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_2_4 : partialRow 11 13 3 2 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_2_5 : partialRow 11 13 3 2 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_2_6 : partialRow 11 13 3 2 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_2_7 : partialRow 11 13 3 2 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_2_8 : partialRow 11 13 3 2 8 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_3_2 : rowsFor 11 13 3 2 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 3 2) 9 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_3_2_8, partialRow_11_13_3_2_7, partialRow_11_13_3_2_6, partialRow_11_13_3_2_5, partialRow_11_13_3_2_4, partialRow_11_13_3_2_3, partialRow_11_13_3_2_2, partialRow_11_13_3_2_1, partialRow_11_13_3_2_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_3_0 : partialRow 11 13 3 3 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_3_1 : partialRow 11 13 3 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_3_2 : partialRow 11 13 3 3 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_3_3 : partialRow 11 13 3 3 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_3_4 : partialRow 11 13 3 3 4 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_3_3 : rowsFor 11 13 3 3 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 3 3) 5 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_3_3_4, partialRow_11_13_3_3_3, partialRow_11_13_3_3_2, partialRow_11_13_3_3_1, partialRow_11_13_3_3_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_4_0 : partialRow 11 13 3 4 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_4_1 : partialRow 11 13 3 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_4_2 : partialRow 11 13 3 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_3_4_3 : partialRow 11 13 3 4 3 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_3_4 : rowsFor 11 13 3 4 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 3 4) 4 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_3_4_3, partialRow_11_13_3_4_2, partialRow_11_13_3_4_1, partialRow_11_13_3_4_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_3_5 : rowsFor 11 13 3 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_3_6 : rowsFor 11 13 3 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_3_7 : rowsFor 11 13 3 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_3_8 : rowsFor 11 13 3 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_3_9 : rowsFor 11 13 3 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_3_10 : rowsFor 11 13 3 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_3_11 : rowsFor 11 13 3 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_3 : rowsBy 11 13 3 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_3_11, rowsFor_11_13_3_10, rowsFor_11_13_3_9, rowsFor_11_13_3_8, rowsFor_11_13_3_7, rowsFor_11_13_3_6, rowsFor_11_13_3_5, rowsFor_11_13_3_4, rowsFor_11_13_3_3, rowsFor_11_13_3_2, rowsFor_11_13_3_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_1 : rowsFor 11 13 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_2 : rowsFor 11 13 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_3 : rowsFor 11 13 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_4 : rowsFor 11 13 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_5 : rowsFor 11 13 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_6 : rowsFor 11 13 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_7 : rowsFor 11 13 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_8 : rowsFor 11 13 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_9 : rowsFor 11 13 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_10 : rowsFor 11 13 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_4_11 : rowsFor 11 13 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_4 : rowsBy 11 13 4 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_4_11, rowsFor_11_13_4_10, rowsFor_11_13_4_9, rowsFor_11_13_4_8, rowsFor_11_13_4_7, rowsFor_11_13_4_6, rowsFor_11_13_4_5, rowsFor_11_13_4_4, rowsFor_11_13_4_3, rowsFor_11_13_4_2, rowsFor_11_13_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_1 : rowsFor 11 13 5 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_2 : rowsFor 11 13 5 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_3 : rowsFor 11 13 5 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_4 : rowsFor 11 13 5 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_5 : rowsFor 11 13 5 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_6 : rowsFor 11 13 5 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_7 : rowsFor 11 13 5 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_8 : rowsFor 11 13 5 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_9 : rowsFor 11 13 5 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_10 : rowsFor 11 13 5 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_5_11 : rowsFor 11 13 5 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_5 : rowsBy 11 13 5 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_5_11, rowsFor_11_13_5_10, rowsFor_11_13_5_9, rowsFor_11_13_5_8, rowsFor_11_13_5_7, rowsFor_11_13_5_6, rowsFor_11_13_5_5, rowsFor_11_13_5_4, rowsFor_11_13_5_3, rowsFor_11_13_5_2, rowsFor_11_13_5_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_1_0 : partialRow 11 13 6 1 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_1_1 : partialRow 11 13 6 1 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_1_2 : partialRow 11 13 6 1 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_1_3 : partialRow 11 13 6 1 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_1_4 : partialRow 11 13 6 1 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_1_5 : partialRow 11 13 6 1 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_1_6 : partialRow 11 13 6 1 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_1_7 : partialRow 11 13 6 1 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_1_8 : partialRow 11 13 6 1 8 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_6_1 : rowsFor 11 13 6 1 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 6 1) 9 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_6_1_8, partialRow_11_13_6_1_7, partialRow_11_13_6_1_6, partialRow_11_13_6_1_5, partialRow_11_13_6_1_4, partialRow_11_13_6_1_3, partialRow_11_13_6_1_2, partialRow_11_13_6_1_1, partialRow_11_13_6_1_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_2_0 : partialRow 11 13 6 2 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_2_1 : partialRow 11 13 6 2 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_2_2 : partialRow 11 13 6 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_2_3 : partialRow 11 13 6 2 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_2_4 : partialRow 11 13 6 2 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_2_5 : partialRow 11 13 6 2 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_2_6 : partialRow 11 13 6 2 6 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_6_2 : rowsFor 11 13 6 2 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 6 2) 7 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_6_2_6, partialRow_11_13_6_2_5, partialRow_11_13_6_2_4, partialRow_11_13_6_2_3, partialRow_11_13_6_2_2, partialRow_11_13_6_2_1, partialRow_11_13_6_2_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_3_0 : partialRow 11 13 6 3 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_3_1 : partialRow 11 13 6 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_6_3_2 : partialRow 11 13 6 3 2 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_6_3 : rowsFor 11 13 6 3 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 6 3) 3 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_6_3_2, partialRow_11_13_6_3_1, partialRow_11_13_6_3_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_6_4 : rowsFor 11 13 6 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_6_5 : rowsFor 11 13 6 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_6_6 : rowsFor 11 13 6 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_6_7 : rowsFor 11 13 6 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_6_8 : rowsFor 11 13 6 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_6_9 : rowsFor 11 13 6 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_6_10 : rowsFor 11 13 6 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_6_11 : rowsFor 11 13 6 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_6 : rowsBy 11 13 6 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_6_11, rowsFor_11_13_6_10, rowsFor_11_13_6_9, rowsFor_11_13_6_8, rowsFor_11_13_6_7, rowsFor_11_13_6_6, rowsFor_11_13_6_5, rowsFor_11_13_6_4, rowsFor_11_13_6_3, rowsFor_11_13_6_2, rowsFor_11_13_6_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_1_0 : partialRow 11 13 7 1 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_1_1 : partialRow 11 13 7 1 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_1_2 : partialRow 11 13 7 1 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_1_3 : partialRow 11 13 7 1 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_1_4 : partialRow 11 13 7 1 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_1_5 : partialRow 11 13 7 1 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_1_6 : partialRow 11 13 7 1 6 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_7_1 : rowsFor 11 13 7 1 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 7 1) 7 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_7_1_6, partialRow_11_13_7_1_5, partialRow_11_13_7_1_4, partialRow_11_13_7_1_3, partialRow_11_13_7_1_2, partialRow_11_13_7_1_1, partialRow_11_13_7_1_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_2_0 : partialRow 11 13 7 2 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_2_1 : partialRow 11 13 7 2 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_2_2 : partialRow 11 13 7 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_7_2_3 : partialRow 11 13 7 2 3 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_7_2 : rowsFor 11 13 7 2 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 7 2) 4 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_7_2_3, partialRow_11_13_7_2_2, partialRow_11_13_7_2_1, partialRow_11_13_7_2_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_7_3 : rowsFor 11 13 7 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_7_4 : rowsFor 11 13 7 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_7_5 : rowsFor 11 13 7 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_7_6 : rowsFor 11 13 7 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_7_7 : rowsFor 11 13 7 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_7_8 : rowsFor 11 13 7 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_7_9 : rowsFor 11 13 7 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_7_10 : rowsFor 11 13 7 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_7_11 : rowsFor 11 13 7 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_7 : rowsBy 11 13 7 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_7_11, rowsFor_11_13_7_10, rowsFor_11_13_7_9, rowsFor_11_13_7_8, rowsFor_11_13_7_7, rowsFor_11_13_7_6, rowsFor_11_13_7_5, rowsFor_11_13_7_4, rowsFor_11_13_7_3, rowsFor_11_13_7_2, rowsFor_11_13_7_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_1 : rowsFor 11 13 8 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_2 : rowsFor 11 13 8 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_3 : rowsFor 11 13 8 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_4 : rowsFor 11 13 8 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_5 : rowsFor 11 13 8 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_6 : rowsFor 11 13 8 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_7 : rowsFor 11 13 8 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_8 : rowsFor 11 13 8 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_9 : rowsFor 11 13 8 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_10 : rowsFor 11 13 8 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_8_11 : rowsFor 11 13 8 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_8 : rowsBy 11 13 8 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_8_11, rowsFor_11_13_8_10, rowsFor_11_13_8_9, rowsFor_11_13_8_8, rowsFor_11_13_8_7, rowsFor_11_13_8_6, rowsFor_11_13_8_5, rowsFor_11_13_8_4, rowsFor_11_13_8_3, rowsFor_11_13_8_2, rowsFor_11_13_8_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_1 : rowsFor 11 13 9 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_2 : rowsFor 11 13 9 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_3 : rowsFor 11 13 9 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_4 : rowsFor 11 13 9 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_5 : rowsFor 11 13 9 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_6 : rowsFor 11 13 9 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_7 : rowsFor 11 13 9 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_8 : rowsFor 11 13 9 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_9 : rowsFor 11 13 9 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_10 : rowsFor 11 13 9 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_9_11 : rowsFor 11 13 9 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_9 : rowsBy 11 13 9 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_9_11, rowsFor_11_13_9_10, rowsFor_11_13_9_9, rowsFor_11_13_9_8, rowsFor_11_13_9_7, rowsFor_11_13_9_6, rowsFor_11_13_9_5, rowsFor_11_13_9_4, rowsFor_11_13_9_3, rowsFor_11_13_9_2, rowsFor_11_13_9_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_10_1_0 : partialRow 11 13 10 1 0 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma partialRow_11_13_10_1_1 : partialRow 11 13 10 1 1 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsFor_11_13_10_1 : rowsFor 11 13 10 1 = true := by
  unfold rowsFor
  change scan (partialRow 11 13 10 1) 2 = true
  simp only [scan,Bool.and_eq_true]
  exact ⟨partialRow_11_13_10_1_1, partialRow_11_13_10_1_0, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_2 : rowsFor 11 13 10 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_3 : rowsFor 11 13 10 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_4 : rowsFor 11 13 10 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_5 : rowsFor 11 13 10 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_6 : rowsFor 11 13 10 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_7 : rowsFor 11 13 10 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_8 : rowsFor 11 13 10 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_9 : rowsFor 11 13 10 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_10 : rowsFor 11 13 10 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_10_11 : rowsFor 11 13 10 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_10 : rowsBy 11 13 10 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_10_11, rowsFor_11_13_10_10, rowsFor_11_13_10_9, rowsFor_11_13_10_8, rowsFor_11_13_10_7, rowsFor_11_13_10_6, rowsFor_11_13_10_5, rowsFor_11_13_10_4, rowsFor_11_13_10_3, rowsFor_11_13_10_2, rowsFor_11_13_10_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_1 : rowsFor 11 13 11 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_2 : rowsFor 11 13 11 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_3 : rowsFor 11 13 11 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_4 : rowsFor 11 13 11 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_5 : rowsFor 11 13 11 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_6 : rowsFor 11 13 11 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_7 : rowsFor 11 13 11 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_8 : rowsFor 11 13 11 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_9 : rowsFor 11 13 11 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_10 : rowsFor 11 13 11 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_11_11 : rowsFor 11 13 11 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_11 : rowsBy 11 13 11 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_11_11, rowsFor_11_13_11_10, rowsFor_11_13_11_9, rowsFor_11_13_11_8, rowsFor_11_13_11_7, rowsFor_11_13_11_6, rowsFor_11_13_11_5, rowsFor_11_13_11_4, rowsFor_11_13_11_3, rowsFor_11_13_11_2, rowsFor_11_13_11_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_1 : rowsFor 11 13 12 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_2 : rowsFor 11 13 12 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_3 : rowsFor 11 13 12 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_4 : rowsFor 11 13 12 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_5 : rowsFor 11 13 12 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_6 : rowsFor 11 13 12 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_7 : rowsFor 11 13 12 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_8 : rowsFor 11 13 12 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_9 : rowsFor 11 13 12 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_10 : rowsFor 11 13 12 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_12_11 : rowsFor 11 13 12 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_12 : rowsBy 11 13 12 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_12_11, rowsFor_11_13_12_10, rowsFor_11_13_12_9, rowsFor_11_13_12_8, rowsFor_11_13_12_7, rowsFor_11_13_12_6, rowsFor_11_13_12_5, rowsFor_11_13_12_4, rowsFor_11_13_12_3, rowsFor_11_13_12_2, rowsFor_11_13_12_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_1 : rowsFor 11 13 13 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_2 : rowsFor 11 13 13 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_3 : rowsFor 11 13 13 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_4 : rowsFor 11 13 13 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_5 : rowsFor 11 13 13 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_6 : rowsFor 11 13 13 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_7 : rowsFor 11 13 13 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_8 : rowsFor 11 13 13 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_9 : rowsFor 11 13 13 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_10 : rowsFor 11 13 13 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_13_11 : rowsFor 11 13 13 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_13 : rowsBy 11 13 13 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_13_11, rowsFor_11_13_13_10, rowsFor_11_13_13_9, rowsFor_11_13_13_8, rowsFor_11_13_13_7, rowsFor_11_13_13_6, rowsFor_11_13_13_5, rowsFor_11_13_13_4, rowsFor_11_13_13_3, rowsFor_11_13_13_2, rowsFor_11_13_13_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_1 : rowsFor 11 13 14 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_2 : rowsFor 11 13 14 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_3 : rowsFor 11 13 14 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_4 : rowsFor 11 13 14 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_5 : rowsFor 11 13 14 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_6 : rowsFor 11 13 14 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_7 : rowsFor 11 13 14 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_8 : rowsFor 11 13 14 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_9 : rowsFor 11 13 14 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_10 : rowsFor 11 13 14 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_14_11 : rowsFor 11 13 14 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_14 : rowsBy 11 13 14 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_14_11, rowsFor_11_13_14_10, rowsFor_11_13_14_9, rowsFor_11_13_14_8, rowsFor_11_13_14_7, rowsFor_11_13_14_6, rowsFor_11_13_14_5, rowsFor_11_13_14_4, rowsFor_11_13_14_3, rowsFor_11_13_14_2, rowsFor_11_13_14_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_1 : rowsFor 11 13 15 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_2 : rowsFor 11 13 15 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_3 : rowsFor 11 13 15 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_4 : rowsFor 11 13 15 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_5 : rowsFor 11 13 15 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_6 : rowsFor 11 13 15 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_7 : rowsFor 11 13 15 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_8 : rowsFor 11 13 15 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_9 : rowsFor 11 13 15 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_10 : rowsFor 11 13 15 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_13_15_11 : rowsFor 11 13 15 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_13_15 : rowsBy 11 13 15 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_13_15_11, rowsFor_11_13_15_10, rowsFor_11_13_15_9, rowsFor_11_13_15_8, rowsFor_11_13_15_7, rowsFor_11_13_15_6, rowsFor_11_13_15_5, rowsFor_11_13_15_4, rowsFor_11_13_15_3, rowsFor_11_13_15_2, rowsFor_11_13_15_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_13_16 : rowsBy 11 13 16 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_13_17 : rowsBy 11 13 17 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_13_18 : rowsBy 11 13 18 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_13_19 : rowsBy 11 13 19 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_13_20 : rowsBy 11 13 20 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_13_21 : rowsBy 11 13 21 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma searchBlock_11_13 : searchBlock 11 13 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsBy_11_13_21, rowsBy_11_13_20, rowsBy_11_13_19, rowsBy_11_13_18, rowsBy_11_13_17, rowsBy_11_13_16, rowsBy_11_13_15, rowsBy_11_13_14, rowsBy_11_13_13, rowsBy_11_13_12, rowsBy_11_13_11, rowsBy_11_13_10, rowsBy_11_13_9, rowsBy_11_13_8, rowsBy_11_13_7, rowsBy_11_13_6, rowsBy_11_13_5, rowsBy_11_13_4, rowsBy_11_13_3, rowsBy_11_13_2, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_1 : rowsFor 11 17 2 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_2 : rowsFor 11 17 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_3 : rowsFor 11 17 2 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_4 : rowsFor 11 17 2 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_5 : rowsFor 11 17 2 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_6 : rowsFor 11 17 2 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_7 : rowsFor 11 17 2 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_8 : rowsFor 11 17 2 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_9 : rowsFor 11 17 2 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_10 : rowsFor 11 17 2 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_2_11 : rowsFor 11 17 2 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_2 : rowsBy 11 17 2 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_2_11, rowsFor_11_17_2_10, rowsFor_11_17_2_9, rowsFor_11_17_2_8, rowsFor_11_17_2_7, rowsFor_11_17_2_6, rowsFor_11_17_2_5, rowsFor_11_17_2_4, rowsFor_11_17_2_3, rowsFor_11_17_2_2, rowsFor_11_17_2_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_1 : rowsFor 11 17 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_2 : rowsFor 11 17 3 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_3 : rowsFor 11 17 3 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_4 : rowsFor 11 17 3 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_5 : rowsFor 11 17 3 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_6 : rowsFor 11 17 3 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_7 : rowsFor 11 17 3 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_8 : rowsFor 11 17 3 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_9 : rowsFor 11 17 3 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_10 : rowsFor 11 17 3 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_3_11 : rowsFor 11 17 3 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_3 : rowsBy 11 17 3 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_3_11, rowsFor_11_17_3_10, rowsFor_11_17_3_9, rowsFor_11_17_3_8, rowsFor_11_17_3_7, rowsFor_11_17_3_6, rowsFor_11_17_3_5, rowsFor_11_17_3_4, rowsFor_11_17_3_3, rowsFor_11_17_3_2, rowsFor_11_17_3_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_1 : rowsFor 11 17 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_2 : rowsFor 11 17 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_3 : rowsFor 11 17 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_4 : rowsFor 11 17 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_5 : rowsFor 11 17 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_6 : rowsFor 11 17 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_7 : rowsFor 11 17 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_8 : rowsFor 11 17 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_9 : rowsFor 11 17 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_10 : rowsFor 11 17 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_4_11 : rowsFor 11 17 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_4 : rowsBy 11 17 4 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_4_11, rowsFor_11_17_4_10, rowsFor_11_17_4_9, rowsFor_11_17_4_8, rowsFor_11_17_4_7, rowsFor_11_17_4_6, rowsFor_11_17_4_5, rowsFor_11_17_4_4, rowsFor_11_17_4_3, rowsFor_11_17_4_2, rowsFor_11_17_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_1 : rowsFor 11 17 5 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_2 : rowsFor 11 17 5 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_3 : rowsFor 11 17 5 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_4 : rowsFor 11 17 5 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_5 : rowsFor 11 17 5 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_6 : rowsFor 11 17 5 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_7 : rowsFor 11 17 5 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_8 : rowsFor 11 17 5 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_9 : rowsFor 11 17 5 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_10 : rowsFor 11 17 5 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_5_11 : rowsFor 11 17 5 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_5 : rowsBy 11 17 5 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_5_11, rowsFor_11_17_5_10, rowsFor_11_17_5_9, rowsFor_11_17_5_8, rowsFor_11_17_5_7, rowsFor_11_17_5_6, rowsFor_11_17_5_5, rowsFor_11_17_5_4, rowsFor_11_17_5_3, rowsFor_11_17_5_2, rowsFor_11_17_5_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_1 : rowsFor 11 17 6 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_2 : rowsFor 11 17 6 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_3 : rowsFor 11 17 6 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_4 : rowsFor 11 17 6 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_5 : rowsFor 11 17 6 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_6 : rowsFor 11 17 6 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_7 : rowsFor 11 17 6 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_8 : rowsFor 11 17 6 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_9 : rowsFor 11 17 6 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_10 : rowsFor 11 17 6 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_6_11 : rowsFor 11 17 6 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_6 : rowsBy 11 17 6 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_6_11, rowsFor_11_17_6_10, rowsFor_11_17_6_9, rowsFor_11_17_6_8, rowsFor_11_17_6_7, rowsFor_11_17_6_6, rowsFor_11_17_6_5, rowsFor_11_17_6_4, rowsFor_11_17_6_3, rowsFor_11_17_6_2, rowsFor_11_17_6_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_1 : rowsFor 11 17 7 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_2 : rowsFor 11 17 7 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_3 : rowsFor 11 17 7 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_4 : rowsFor 11 17 7 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_5 : rowsFor 11 17 7 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_6 : rowsFor 11 17 7 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_7 : rowsFor 11 17 7 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_8 : rowsFor 11 17 7 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_9 : rowsFor 11 17 7 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_10 : rowsFor 11 17 7 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_7_11 : rowsFor 11 17 7 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_7 : rowsBy 11 17 7 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_7_11, rowsFor_11_17_7_10, rowsFor_11_17_7_9, rowsFor_11_17_7_8, rowsFor_11_17_7_7, rowsFor_11_17_7_6, rowsFor_11_17_7_5, rowsFor_11_17_7_4, rowsFor_11_17_7_3, rowsFor_11_17_7_2, rowsFor_11_17_7_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_1 : rowsFor 11 17 8 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_2 : rowsFor 11 17 8 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_3 : rowsFor 11 17 8 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_4 : rowsFor 11 17 8 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_5 : rowsFor 11 17 8 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_6 : rowsFor 11 17 8 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_7 : rowsFor 11 17 8 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_8 : rowsFor 11 17 8 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_9 : rowsFor 11 17 8 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_10 : rowsFor 11 17 8 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_8_11 : rowsFor 11 17 8 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_8 : rowsBy 11 17 8 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_8_11, rowsFor_11_17_8_10, rowsFor_11_17_8_9, rowsFor_11_17_8_8, rowsFor_11_17_8_7, rowsFor_11_17_8_6, rowsFor_11_17_8_5, rowsFor_11_17_8_4, rowsFor_11_17_8_3, rowsFor_11_17_8_2, rowsFor_11_17_8_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_1 : rowsFor 11 17 9 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_2 : rowsFor 11 17 9 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_3 : rowsFor 11 17 9 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_4 : rowsFor 11 17 9 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_5 : rowsFor 11 17 9 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_6 : rowsFor 11 17 9 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_7 : rowsFor 11 17 9 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_8 : rowsFor 11 17 9 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_9 : rowsFor 11 17 9 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_10 : rowsFor 11 17 9 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_9_11 : rowsFor 11 17 9 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_9 : rowsBy 11 17 9 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_9_11, rowsFor_11_17_9_10, rowsFor_11_17_9_9, rowsFor_11_17_9_8, rowsFor_11_17_9_7, rowsFor_11_17_9_6, rowsFor_11_17_9_5, rowsFor_11_17_9_4, rowsFor_11_17_9_3, rowsFor_11_17_9_2, rowsFor_11_17_9_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_1 : rowsFor 11 17 10 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_2 : rowsFor 11 17 10 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_3 : rowsFor 11 17 10 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_4 : rowsFor 11 17 10 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_5 : rowsFor 11 17 10 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_6 : rowsFor 11 17 10 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_7 : rowsFor 11 17 10 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_8 : rowsFor 11 17 10 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_9 : rowsFor 11 17 10 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_10 : rowsFor 11 17 10 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_10_11 : rowsFor 11 17 10 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_10 : rowsBy 11 17 10 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_10_11, rowsFor_11_17_10_10, rowsFor_11_17_10_9, rowsFor_11_17_10_8, rowsFor_11_17_10_7, rowsFor_11_17_10_6, rowsFor_11_17_10_5, rowsFor_11_17_10_4, rowsFor_11_17_10_3, rowsFor_11_17_10_2, rowsFor_11_17_10_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_1 : rowsFor 11 17 11 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_2 : rowsFor 11 17 11 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_3 : rowsFor 11 17 11 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_4 : rowsFor 11 17 11 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_5 : rowsFor 11 17 11 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_6 : rowsFor 11 17 11 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_7 : rowsFor 11 17 11 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_8 : rowsFor 11 17 11 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_9 : rowsFor 11 17 11 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_10 : rowsFor 11 17 11 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_17_11_11 : rowsFor 11 17 11 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_17_11 : rowsBy 11 17 11 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_17_11_11, rowsFor_11_17_11_10, rowsFor_11_17_11_9, rowsFor_11_17_11_8, rowsFor_11_17_11_7, rowsFor_11_17_11_6, rowsFor_11_17_11_5, rowsFor_11_17_11_4, rowsFor_11_17_11_3, rowsFor_11_17_11_2, rowsFor_11_17_11_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_12 : rowsBy 11 17 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_13 : rowsBy 11 17 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_14 : rowsBy 11 17 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_15 : rowsBy 11 17 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_16 : rowsBy 11 17 16 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_17 : rowsBy 11 17 17 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_18 : rowsBy 11 17 18 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_19 : rowsBy 11 17 19 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_20 : rowsBy 11 17 20 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_17_21 : rowsBy 11 17 21 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma searchBlock_11_17 : searchBlock 11 17 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsBy_11_17_21, rowsBy_11_17_20, rowsBy_11_17_19, rowsBy_11_17_18, rowsBy_11_17_17, rowsBy_11_17_16, rowsBy_11_17_15, rowsBy_11_17_14, rowsBy_11_17_13, rowsBy_11_17_12, rowsBy_11_17_11, rowsBy_11_17_10, rowsBy_11_17_9, rowsBy_11_17_8, rowsBy_11_17_7, rowsBy_11_17_6, rowsBy_11_17_5, rowsBy_11_17_4, rowsBy_11_17_3, rowsBy_11_17_2, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_2 : rowsBy 11 19 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_1 : rowsFor 11 19 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_2 : rowsFor 11 19 3 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_3 : rowsFor 11 19 3 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_4 : rowsFor 11 19 3 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_5 : rowsFor 11 19 3 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_6 : rowsFor 11 19 3 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_7 : rowsFor 11 19 3 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_8 : rowsFor 11 19 3 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_9 : rowsFor 11 19 3 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_10 : rowsFor 11 19 3 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_3_11 : rowsFor 11 19 3 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_19_3 : rowsBy 11 19 3 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_19_3_11, rowsFor_11_19_3_10, rowsFor_11_19_3_9, rowsFor_11_19_3_8, rowsFor_11_19_3_7, rowsFor_11_19_3_6, rowsFor_11_19_3_5, rowsFor_11_19_3_4, rowsFor_11_19_3_3, rowsFor_11_19_3_2, rowsFor_11_19_3_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_1 : rowsFor 11 19 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_2 : rowsFor 11 19 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_3 : rowsFor 11 19 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_4 : rowsFor 11 19 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_5 : rowsFor 11 19 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_6 : rowsFor 11 19 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_7 : rowsFor 11 19 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_8 : rowsFor 11 19 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_9 : rowsFor 11 19 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_10 : rowsFor 11 19 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_4_11 : rowsFor 11 19 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_19_4 : rowsBy 11 19 4 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_19_4_11, rowsFor_11_19_4_10, rowsFor_11_19_4_9, rowsFor_11_19_4_8, rowsFor_11_19_4_7, rowsFor_11_19_4_6, rowsFor_11_19_4_5, rowsFor_11_19_4_4, rowsFor_11_19_4_3, rowsFor_11_19_4_2, rowsFor_11_19_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_1 : rowsFor 11 19 5 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_2 : rowsFor 11 19 5 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_3 : rowsFor 11 19 5 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_4 : rowsFor 11 19 5 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_5 : rowsFor 11 19 5 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_6 : rowsFor 11 19 5 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_7 : rowsFor 11 19 5 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_8 : rowsFor 11 19 5 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_9 : rowsFor 11 19 5 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_10 : rowsFor 11 19 5 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_5_11 : rowsFor 11 19 5 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_19_5 : rowsBy 11 19 5 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_19_5_11, rowsFor_11_19_5_10, rowsFor_11_19_5_9, rowsFor_11_19_5_8, rowsFor_11_19_5_7, rowsFor_11_19_5_6, rowsFor_11_19_5_5, rowsFor_11_19_5_4, rowsFor_11_19_5_3, rowsFor_11_19_5_2, rowsFor_11_19_5_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_1 : rowsFor 11 19 6 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_2 : rowsFor 11 19 6 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_3 : rowsFor 11 19 6 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_4 : rowsFor 11 19 6 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_5 : rowsFor 11 19 6 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_6 : rowsFor 11 19 6 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_7 : rowsFor 11 19 6 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_8 : rowsFor 11 19 6 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_9 : rowsFor 11 19 6 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_10 : rowsFor 11 19 6 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_6_11 : rowsFor 11 19 6 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_19_6 : rowsBy 11 19 6 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_19_6_11, rowsFor_11_19_6_10, rowsFor_11_19_6_9, rowsFor_11_19_6_8, rowsFor_11_19_6_7, rowsFor_11_19_6_6, rowsFor_11_19_6_5, rowsFor_11_19_6_4, rowsFor_11_19_6_3, rowsFor_11_19_6_2, rowsFor_11_19_6_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_1 : rowsFor 11 19 7 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_2 : rowsFor 11 19 7 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_3 : rowsFor 11 19 7 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_4 : rowsFor 11 19 7 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_5 : rowsFor 11 19 7 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_6 : rowsFor 11 19 7 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_7 : rowsFor 11 19 7 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_8 : rowsFor 11 19 7 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_9 : rowsFor 11 19 7 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_10 : rowsFor 11 19 7 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_7_11 : rowsFor 11 19 7 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_19_7 : rowsBy 11 19 7 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_19_7_11, rowsFor_11_19_7_10, rowsFor_11_19_7_9, rowsFor_11_19_7_8, rowsFor_11_19_7_7, rowsFor_11_19_7_6, rowsFor_11_19_7_5, rowsFor_11_19_7_4, rowsFor_11_19_7_3, rowsFor_11_19_7_2, rowsFor_11_19_7_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_1 : rowsFor 11 19 8 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_2 : rowsFor 11 19 8 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_3 : rowsFor 11 19 8 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_4 : rowsFor 11 19 8 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_5 : rowsFor 11 19 8 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_6 : rowsFor 11 19 8 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_7 : rowsFor 11 19 8 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_8 : rowsFor 11 19 8 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_9 : rowsFor 11 19 8 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_10 : rowsFor 11 19 8 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_11_19_8_11 : rowsFor 11 19 8 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_11_19_8 : rowsBy 11 19 8 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_11_19_8_11, rowsFor_11_19_8_10, rowsFor_11_19_8_9, rowsFor_11_19_8_8, rowsFor_11_19_8_7, rowsFor_11_19_8_6, rowsFor_11_19_8_5, rowsFor_11_19_8_4, rowsFor_11_19_8_3, rowsFor_11_19_8_2, rowsFor_11_19_8_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_9 : rowsBy 11 19 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_10 : rowsBy 11 19 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_11 : rowsBy 11 19 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_12 : rowsBy 11 19 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_13 : rowsBy 11 19 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_14 : rowsBy 11 19 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_15 : rowsBy 11 19 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_16 : rowsBy 11 19 16 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_17 : rowsBy 11 19 17 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_18 : rowsBy 11 19 18 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_19 : rowsBy 11 19 19 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_20 : rowsBy 11 19 20 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_11_19_21 : rowsBy 11 19 21 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma searchBlock_11_19 : searchBlock 11 19 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsBy_11_19_21, rowsBy_11_19_20, rowsBy_11_19_19, rowsBy_11_19_18, rowsBy_11_19_17, rowsBy_11_19_16, rowsBy_11_19_15, rowsBy_11_19_14, rowsBy_11_19_13, rowsBy_11_19_12, rowsBy_11_19_11, rowsBy_11_19_10, rowsBy_11_19_9, rowsBy_11_19_8, rowsBy_11_19_7, rowsBy_11_19_6, rowsBy_11_19_5, rowsBy_11_19_4, rowsBy_11_19_3, rowsBy_11_19_2, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_1 : rowsFor 13 17 2 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_2 : rowsFor 13 17 2 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_3 : rowsFor 13 17 2 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_4 : rowsFor 13 17 2 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_5 : rowsFor 13 17 2 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_6 : rowsFor 13 17 2 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_7 : rowsFor 13 17 2 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_8 : rowsFor 13 17 2 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_9 : rowsFor 13 17 2 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_10 : rowsFor 13 17 2 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_2_11 : rowsFor 13 17 2 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_17_2 : rowsBy 13 17 2 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_17_2_11, rowsFor_13_17_2_10, rowsFor_13_17_2_9, rowsFor_13_17_2_8, rowsFor_13_17_2_7, rowsFor_13_17_2_6, rowsFor_13_17_2_5, rowsFor_13_17_2_4, rowsFor_13_17_2_3, rowsFor_13_17_2_2, rowsFor_13_17_2_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_1 : rowsFor 13 17 3 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_2 : rowsFor 13 17 3 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_3 : rowsFor 13 17 3 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_4 : rowsFor 13 17 3 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_5 : rowsFor 13 17 3 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_6 : rowsFor 13 17 3 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_7 : rowsFor 13 17 3 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_8 : rowsFor 13 17 3 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_9 : rowsFor 13 17 3 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_10 : rowsFor 13 17 3 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_3_11 : rowsFor 13 17 3 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_17_3 : rowsBy 13 17 3 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_17_3_11, rowsFor_13_17_3_10, rowsFor_13_17_3_9, rowsFor_13_17_3_8, rowsFor_13_17_3_7, rowsFor_13_17_3_6, rowsFor_13_17_3_5, rowsFor_13_17_3_4, rowsFor_13_17_3_3, rowsFor_13_17_3_2, rowsFor_13_17_3_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_1 : rowsFor 13 17 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_2 : rowsFor 13 17 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_3 : rowsFor 13 17 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_4 : rowsFor 13 17 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_5 : rowsFor 13 17 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_6 : rowsFor 13 17 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_7 : rowsFor 13 17 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_8 : rowsFor 13 17 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_9 : rowsFor 13 17 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_10 : rowsFor 13 17 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_4_11 : rowsFor 13 17 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_17_4 : rowsBy 13 17 4 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_17_4_11, rowsFor_13_17_4_10, rowsFor_13_17_4_9, rowsFor_13_17_4_8, rowsFor_13_17_4_7, rowsFor_13_17_4_6, rowsFor_13_17_4_5, rowsFor_13_17_4_4, rowsFor_13_17_4_3, rowsFor_13_17_4_2, rowsFor_13_17_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_1 : rowsFor 13 17 5 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_2 : rowsFor 13 17 5 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_3 : rowsFor 13 17 5 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_4 : rowsFor 13 17 5 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_5 : rowsFor 13 17 5 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_6 : rowsFor 13 17 5 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_7 : rowsFor 13 17 5 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_8 : rowsFor 13 17 5 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_9 : rowsFor 13 17 5 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_10 : rowsFor 13 17 5 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_5_11 : rowsFor 13 17 5 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_17_5 : rowsBy 13 17 5 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_17_5_11, rowsFor_13_17_5_10, rowsFor_13_17_5_9, rowsFor_13_17_5_8, rowsFor_13_17_5_7, rowsFor_13_17_5_6, rowsFor_13_17_5_5, rowsFor_13_17_5_4, rowsFor_13_17_5_3, rowsFor_13_17_5_2, rowsFor_13_17_5_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_1 : rowsFor 13 17 6 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_2 : rowsFor 13 17 6 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_3 : rowsFor 13 17 6 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_4 : rowsFor 13 17 6 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_5 : rowsFor 13 17 6 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_6 : rowsFor 13 17 6 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_7 : rowsFor 13 17 6 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_8 : rowsFor 13 17 6 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_9 : rowsFor 13 17 6 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_10 : rowsFor 13 17 6 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_6_11 : rowsFor 13 17 6 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_17_6 : rowsBy 13 17 6 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_17_6_11, rowsFor_13_17_6_10, rowsFor_13_17_6_9, rowsFor_13_17_6_8, rowsFor_13_17_6_7, rowsFor_13_17_6_6, rowsFor_13_17_6_5, rowsFor_13_17_6_4, rowsFor_13_17_6_3, rowsFor_13_17_6_2, rowsFor_13_17_6_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_1 : rowsFor 13 17 7 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_2 : rowsFor 13 17 7 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_3 : rowsFor 13 17 7 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_4 : rowsFor 13 17 7 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_5 : rowsFor 13 17 7 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_6 : rowsFor 13 17 7 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_7 : rowsFor 13 17 7 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_8 : rowsFor 13 17 7 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_9 : rowsFor 13 17 7 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_10 : rowsFor 13 17 7 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_7_11 : rowsFor 13 17 7 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_17_7 : rowsBy 13 17 7 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_17_7_11, rowsFor_13_17_7_10, rowsFor_13_17_7_9, rowsFor_13_17_7_8, rowsFor_13_17_7_7, rowsFor_13_17_7_6, rowsFor_13_17_7_5, rowsFor_13_17_7_4, rowsFor_13_17_7_3, rowsFor_13_17_7_2, rowsFor_13_17_7_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_1 : rowsFor 13 17 8 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_2 : rowsFor 13 17 8 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_3 : rowsFor 13 17 8 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_4 : rowsFor 13 17 8 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_5 : rowsFor 13 17 8 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_6 : rowsFor 13 17 8 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_7 : rowsFor 13 17 8 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_8 : rowsFor 13 17 8 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_9 : rowsFor 13 17 8 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_10 : rowsFor 13 17 8 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_8_11 : rowsFor 13 17 8 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_17_8 : rowsBy 13 17 8 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_17_8_11, rowsFor_13_17_8_10, rowsFor_13_17_8_9, rowsFor_13_17_8_8, rowsFor_13_17_8_7, rowsFor_13_17_8_6, rowsFor_13_17_8_5, rowsFor_13_17_8_4, rowsFor_13_17_8_3, rowsFor_13_17_8_2, rowsFor_13_17_8_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_1 : rowsFor 13 17 9 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_2 : rowsFor 13 17 9 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_3 : rowsFor 13 17 9 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_4 : rowsFor 13 17 9 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_5 : rowsFor 13 17 9 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_6 : rowsFor 13 17 9 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_7 : rowsFor 13 17 9 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_8 : rowsFor 13 17 9 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_9 : rowsFor 13 17 9 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_10 : rowsFor 13 17 9 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_17_9_11 : rowsFor 13 17 9 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_17_9 : rowsBy 13 17 9 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_17_9_11, rowsFor_13_17_9_10, rowsFor_13_17_9_9, rowsFor_13_17_9_8, rowsFor_13_17_9_7, rowsFor_13_17_9_6, rowsFor_13_17_9_5, rowsFor_13_17_9_4, rowsFor_13_17_9_3, rowsFor_13_17_9_2, rowsFor_13_17_9_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_10 : rowsBy 13 17 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_11 : rowsBy 13 17 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_12 : rowsBy 13 17 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_13 : rowsBy 13 17 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_14 : rowsBy 13 17 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_15 : rowsBy 13 17 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_16 : rowsBy 13 17 16 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_17 : rowsBy 13 17 17 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_18 : rowsBy 13 17 18 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_19 : rowsBy 13 17 19 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_20 : rowsBy 13 17 20 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_17_21 : rowsBy 13 17 21 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma searchBlock_13_17 : searchBlock 13 17 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsBy_13_17_21, rowsBy_13_17_20, rowsBy_13_17_19, rowsBy_13_17_18, rowsBy_13_17_17, rowsBy_13_17_16, rowsBy_13_17_15, rowsBy_13_17_14, rowsBy_13_17_13, rowsBy_13_17_12, rowsBy_13_17_11, rowsBy_13_17_10, rowsBy_13_17_9, rowsBy_13_17_8, rowsBy_13_17_7, rowsBy_13_17_6, rowsBy_13_17_5, rowsBy_13_17_4, rowsBy_13_17_3, rowsBy_13_17_2, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_2 : rowsBy 13 19 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_3 : rowsBy 13 19 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_1 : rowsFor 13 19 4 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_2 : rowsFor 13 19 4 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_3 : rowsFor 13 19 4 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_4 : rowsFor 13 19 4 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_5 : rowsFor 13 19 4 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_6 : rowsFor 13 19 4 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_7 : rowsFor 13 19 4 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_8 : rowsFor 13 19 4 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_9 : rowsFor 13 19 4 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_10 : rowsFor 13 19 4 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_4_11 : rowsFor 13 19 4 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_19_4 : rowsBy 13 19 4 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_19_4_11, rowsFor_13_19_4_10, rowsFor_13_19_4_9, rowsFor_13_19_4_8, rowsFor_13_19_4_7, rowsFor_13_19_4_6, rowsFor_13_19_4_5, rowsFor_13_19_4_4, rowsFor_13_19_4_3, rowsFor_13_19_4_2, rowsFor_13_19_4_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_5 : rowsBy 13 19 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_1 : rowsFor 13 19 6 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_2 : rowsFor 13 19 6 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_3 : rowsFor 13 19 6 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_4 : rowsFor 13 19 6 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_5 : rowsFor 13 19 6 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_6 : rowsFor 13 19 6 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_7 : rowsFor 13 19 6 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_8 : rowsFor 13 19 6 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_9 : rowsFor 13 19 6 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_10 : rowsFor 13 19 6 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_6_11 : rowsFor 13 19 6 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_19_6 : rowsBy 13 19 6 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_19_6_11, rowsFor_13_19_6_10, rowsFor_13_19_6_9, rowsFor_13_19_6_8, rowsFor_13_19_6_7, rowsFor_13_19_6_6, rowsFor_13_19_6_5, rowsFor_13_19_6_4, rowsFor_13_19_6_3, rowsFor_13_19_6_2, rowsFor_13_19_6_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_1 : rowsFor 13 19 7 1 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_2 : rowsFor 13 19 7 2 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_3 : rowsFor 13 19 7 3 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_4 : rowsFor 13 19 7 4 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_5 : rowsFor 13 19 7 5 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_6 : rowsFor 13 19 7 6 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_7 : rowsFor 13 19 7 7 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_8 : rowsFor 13 19 7 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_9 : rowsFor 13 19 7 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_10 : rowsFor 13 19 7 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsFor_13_19_7_11 : rowsFor 13 19 7 11 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma rowsBy_13_19_7 : rowsBy 13 19 7 = true := by
  unfold rowsBy
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsFor_13_19_7_11, rowsFor_13_19_7_10, rowsFor_13_19_7_9, rowsFor_13_19_7_8, rowsFor_13_19_7_7, rowsFor_13_19_7_6, rowsFor_13_19_7_5, rowsFor_13_19_7_4, rowsFor_13_19_7_3, rowsFor_13_19_7_2, rowsFor_13_19_7_1, True.intro⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_8 : rowsBy 13 19 8 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_9 : rowsBy 13 19 9 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_10 : rowsBy 13 19 10 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_11 : rowsBy 13 19 11 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_12 : rowsBy 13 19 12 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_13 : rowsBy 13 19 13 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_14 : rowsBy 13 19 14 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_15 : rowsBy 13 19 15 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_16 : rowsBy 13 19 16 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_17 : rowsBy 13 19 17 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_18 : rowsBy 13 19 18 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_19 : rowsBy 13 19 19 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_20 : rowsBy 13 19 20 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private lemma rowsBy_13_19_21 : rowsBy 13 19 21 = true := by decide +kernel

set_option maxHeartbeats 1700000 in
private lemma searchBlock_13_19 : searchBlock 13 19 = true := by
  unfold searchBlock
  simp only [scan,Bool.and_eq_true]
  exact ⟨rowsBy_13_19_21, rowsBy_13_19_20, rowsBy_13_19_19, rowsBy_13_19_18, rowsBy_13_19_17, rowsBy_13_19_16, rowsBy_13_19_15, rowsBy_13_19_14, rowsBy_13_19_13, rowsBy_13_19_12, rowsBy_13_19_11, rowsBy_13_19_10, rowsBy_13_19_9, rowsBy_13_19_8, rowsBy_13_19_7, rowsBy_13_19_6, rowsBy_13_19_5, rowsBy_13_19_4, rowsBy_13_19_3, rowsBy_13_19_2, True.intro⟩

private lemma seedBlock_ok {x y : ℕ} (hm : (x,y) ∈ pairs) : seedBlock x y = true := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact seedBlock_11_13
  · exact seedBlock_11_17
  · exact seedBlock_11_19
  · exact seedBlock_13_17
  · exact seedBlock_13_19

private lemma searchBlock_ok {x y : ℕ} (hm : (x,y) ∈ pairs) : searchBlock x y = true := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact searchBlock_11_13
  · exact searchBlock_11_17
  · exact searchBlock_11_19
  · exact searchBlock_13_17
  · exact searchBlock_13_19

private lemma deficient_prefix {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : ∑ x ∈ A.divisors, x = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  omega

private lemma cut_false {w A S t R T m p : ℕ}
    (hA : Covered w A S) (ht : 0 < t) (hR : 1 < R) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : extra (if m = 2 then p else 0) R T = false) : cut A S t m p = false := by
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 1287) hA.lower
  have hdef := deficient_prefix hp hR hA.total hd
  have hsplit := sum_div_split hp
  rw [hA.total] at hsplit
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
  have hn : (decide (16000 ≤ 2*T/(T-R) ∧ R < (R/(T-R))^3) && badSquare R T) = false := by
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
  let cap := max 2 (seek A S m 11 2 32768)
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
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 10 := by
    split
    · rename_i h
      by_contra! hh
      have hb := Nat.mul_le_mul_left A
        (Nat.pow_le_pow_right hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mul_assoc] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [Nat.sub_add_cancel he] at hd

-- Lower bounds for consecutive prime factors. Past 97 it suffices
-- to keep using 97, which still gives a valid upper bound on the ratio.
set_option maxHeartbeats 3000000 in
private lemma following_bounds (k : ℕ) : 19 ≤ following k ∧ following k ≤ 97 := by
  by_cases h : k < 97
  · exact (by decide +kernel : ∀ t, t < 97 → 19 ≤ following t ∧ following t ≤ 97) k h
  have hz : following k = 97 := by
    unfold following
    rw [if_neg (by omega : ¬ k < 19),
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
private lemma following_ok {k p : ℕ} (hp : p.Prime) (hp0 : 19 ≤ p) (hl : k < p) :
    following k ≤ p := by
  by_cases h : p < 97
  · exact (by decide +kernel :
      ∀ p, p < 97 → 19 ≤ p → p.Prime → ∀ k, k < p → following k ≤ p) p h hp0 hp k hl
  exact (following_bounds k).2.trans (by omega)

set_option maxHeartbeats 2000000 in
private lemma fourth_lt {w x i y j k b p q r s d e f g : ℕ}
    (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (_hk0 : y+2 ≤ k)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hbig : 2 * (first w x i y j k b * p^d * q^e * r^f * s^g) < firstSum w x i y j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g) : k < 61 := by
  by_contra! hz
  have t3 := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 3) (by omega : 3 ≤ 3) w)
  have tx := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 11) (by omega : 11 ≤ x) i)
  have ty := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 13) (by omega : 13 ≤ y) j)
  have tk := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ k) b)
  have tp := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ p) d)
  have tq := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ q) e)
  have tr := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ r) f)
  have ts := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 61) (by omega : 61 ≤ s) g)
  have hprod := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t3 tx) ty) tk) tp) tq) tr) ts)
  have hupper : 186624000000 * (firstSum w x i y j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g) ≤
      362331813129 * (first w x i y j k b * p^d * q^e * r^f * s^g) := by
    unfold firstSum first seedSum seed
    convert hprod using 1 <;> ring
  omega

private def midPrimes : List ℕ := [13,17,19,23,29,31,37,41,43,47,53,59]

private lemma mid_prime {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (hu : p < 61) : p ∈ midPrimes :=
  (by decide +kernel : ∀ q, q < 61 → 13 ≤ q → q.Prime → q ∈ midPrimes) p hu hl hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
private lemma selected {x y k : ℕ} (hx : x.Prime) (hy : y.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hx1 : x ≤ 13) (hy0 : x+2 ≤ y) (hk0 : y+2 ≤ k) (hu : k < 61)
    (h : 2*(2*(x-1)*(y-1)*(k-1))*tailDen k < 3*x*y*k*tailSize k) :
    (x,y) ∈ pairs ∧ k ∈ fourths x y ∧ 9*x*y ∈ choices ∧ 9*x*y*k ∈ choices := by
  have hx2 : x ∈ ([11,13] : List ℕ) := (by decide +kernel :
    ∀ p, p < 14 → 11 ≤ p → p.Prime → p ∈ ([11,13] : List ℕ)) x (by omega) hx0 hx
  have htable : ∀ x ∈ ([11,13] : List ℕ), ∀ y ∈ midPrimes, ∀ k ∈ midPrimes,
      x+2 ≤ y → y+2 ≤ k → 2*(2*(x-1)*(y-1)*(k-1))*tailDen k < 3*x*y*k*tailSize k →
      (x,y) ∈ pairs ∧ k ∈ fourths x y ∧ 9*x*y ∈ choices ∧ 9*x*y*k ∈ choices := by decide +kernel
  exact htable x hx2 y (mid_prime hy (by omega) (by omega)) k (mid_prime hk (by omega) hu) hy0 hk0 h

set_option maxHeartbeats 1800000 in
private lemma tail_bounds {k p q r s d e f g : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp19 : 19 ≤ p) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) :
    0 < tailDen k ∧ tailSize k ≤ (p^d * (q^e * (r^f * s^g))) ∧
    tailDen k * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * sigmaPE s g))) ≤ tailSize k * (p^d * (q^e * (r^f * s^g))) := by
  let vp := following k
  have lp : 19 ≤ vp := (following_bounds _).1
  have up : vp ≤ p := following_ok hp (by omega) (by omega)
  have dp : 0 < vp-1 := by omega
  have ap : vp ≤ p^d := up.trans (Nat.le_self_pow (by omega : d ≠ 0) _)
  let vq := following vp
  have lq : 19 ≤ vq := (following_bounds _).1
  have uq : vq ≤ q := following_ok hq (by omega) (by omega)
  have dq : 0 < vq-1 := by omega
  have aq : vq ≤ q^e := uq.trans (Nat.le_self_pow (by omega : e ≠ 0) _)
  let vr := following vq
  have lr : 19 ≤ vr := (following_bounds _).1
  have ur : vr ≤ r := following_ok hr (by omega) (by omega)
  have dr : 0 < vr-1 := by omega
  have ar : vr ≤ r^f := ur.trans (Nat.le_self_pow (by omega : f ≠ 0) _)
  let vs := following vr
  have ls : 19 ≤ vs := (following_bounds _).1
  have us : vs ≤ s := following_ok hs (by omega) (by omega)
  have ds : 0 < vs-1 := by omega
  have as : vs ≤ s^g := us.trans (Nat.le_self_pow (by omega : g ≠ 0) _)
  have tp := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vp) (by omega : vp ≤ p) d)
  have tq := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vq) (by omega : vq ≤ q) e)
  have tr := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vr) (by omega : vr ≤ r) f)
  have ts := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vs) (by omega : vs ≤ s) g)
  change 0 < (vp-1)*(vq-1)*(vr-1)*(vs-1) ∧ vp*vq*vr*vs ≤ (p^d * (q^e * (r^f * s^g))) ∧
    (vp-1)*(vq-1)*(vr-1)*(vs-1) * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * sigmaPE s g))) ≤ vp*vq*vr*vs * (p^d * (q^e * (r^f * s^g)))
  refine ⟨by positivity,?_,?_⟩
  · convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ap aq) ar) as) using 1
    ring
  · convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul tp tq) tr) ts) using 1 <;> ring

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

private lemma large_ratio {w x i y j k b : ℕ} (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (hk0 : y+2 ≤ k)
    (h : 2*first w x i y j k b*tailDen k < firstSum w x i y j k b*tailSize k) :
    2*(2*(x-1)*(y-1)*(k-1))*tailDen k < 3*x*y*k*tailSize k := by
  have t3 := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ 3) (by omega : 3 ≤ 3) w)
  have tx := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ x) (by omega : x ≤ x) i)
  have ty := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ y) (by omega : y ≤ y) j)
  have tk := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ k) (by omega : k ≤ k) b)
  have ht : 2*(x-1)*(y-1)*(k-1)*firstSum w x i y j k b ≤ 3*x*y*k*first w x i y j k b := by
    unfold firstSum first seedSum seed
    convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t3 tx) ty) tk) using 1 <;> ring
  have hh : 2*(2*(x-1)*(y-1)*(k-1))*tailDen k*first w x i y j k b <
      3*x*y*k*tailSize k*first w x i y j k b := by
    calc
      _ = 2*(x-1)*(y-1)*(k-1)*(2*first w x i y j k b*tailDen k) := by ring
      _ < 2*(x-1)*(y-1)*(k-1)*(firstSum w x i y j k b*tailSize k) := by
        apply Nat.mul_lt_mul_of_pos_left h
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
      _ ≤ _ := by convert Nat.mul_le_mul_right (tailSize k) ht using 1 <;> ring
  exact Nat.lt_of_mul_lt_mul_right hh

private lemma holes_pos {w t : ℕ} (hw : w ∈ choices) (ht : t ∈ holes w) : 0 < t := by
  have h : choices.all (fun x => (holes x).all (fun d => decide (0 < d))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h w hw) t ht)

set_option maxHeartbeats 1600000 in
private lemma choose (p : ℕ) {w x i y j k b : ℕ}
    (hm : (x,y) ∈ pairs) (hk1 : k ∈ fourths x y)
    (hw0 : 2 ≤ w) (hw1 : w < 22) (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (hk0 : 17 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : first w x i y j k b * (19*23*29*31) < 10^21)
    (hdef : firstSum w x i y j k b < 2*first w x i y j k b)
    (hpr : prune (first w x i y j k b) (firstSum w x i y j k b) k = false) :
    ((trial w x i y j = true ∨ (5 ≤ w ∧ trial 5 x i y j = true ∧
      5*seed 5 x i y j+419 ≤ 3*seedSum 5 x i y j)) ∨ trial4 w x i y j k b = true) ∧
    row x y (groups x y w i) ((p/2+3*k) % groups x y w i) k (first w x i y j k b) (firstSum w x i y j k b) = true := by
  have hl : seed w x i y j * (17*19*23*29*31) < 10^21 := by
    rw [show 17*19*23*29*31 = 17*(19*23*29*31) by decide, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (seed w x i y j)
      (hk0.trans (Nat.le_self_pow (by omega : b ≠ 0) k)))) hp
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hw0
  have hX := hx0.trans (Nat.le_self_pow (by omega : i ≠ 0) x)
  have hY := (show 13 ≤ y by omega).trans (Nat.le_self_pow (by omega : j ≠ 0) y)
  have hK := hk0.trans (Nat.le_self_pow (by omega : b ≠ 0) k)
  have hi1 : i ≤ 11 := by
    by_contra! h
    have hz := (Nat.pow_le_pow_left (show 11 ≤ x by omega) 12).trans
      (Nat.pow_le_pow_right (by omega) h)
    have hlow := Nat.mul_le_mul_right (19*23*29*31) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 hz) hY) hK)
    exact absurd (lt_of_le_of_lt hlow hp) (by decide)
  have hj1 : j ≤ 10 := by
    by_contra! h
    have hz := (Nat.pow_le_pow_left (show 13 ≤ y by omega) 11).trans
      (Nat.pow_le_pow_right (by omega) h)
    have hlow := Nat.mul_le_mul_right (19*23*29*31) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 hX) hz) hK)
    exact absurd (lt_of_le_of_lt hlow hp) (by decide)
  have hb1 : b ≤ 9 := by
    by_contra! h
    have hz := (Nat.pow_le_pow_left (show 17 ≤ k by omega) 10).trans
      (Nat.pow_le_pow_right (by omega) h)
    have hlow := Nat.mul_le_mul_right (19*23*29*31) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 hX) hY) hz)
    exact absurd (lt_of_le_of_lt hlow hp) (by decide)
  have hsd : seedSum w x i y j < 2*seed w x i y j := by
    have hh := Nat.mul_le_mul_left (seedSum w x i y j) (sigmaPE_ge_pow k b)
    have hlt : seedSum w x i y j * k^b < 2*seed w x i y j*k^b := by
      rw [mul_assoc 2]
      exact lt_of_le_of_lt hh hdef
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hinit : easy x y w i j = false := decide_eq_false (by omega)
  have hsb := seedBlock_ok hm
  rw [seedBlock,Bool.and_eq_true] at hsb
  have ht := scan_ok (scan_ok (searchBlock_ok hm) (i := w-2) (by omega))
    (i := i-1) (by omega)
  rw [Nat.sub_add_cancel hw0,Nat.sub_add_cancel hi] at ht
  have ht' := scan_ok ht (i := (p/2+3*k) % groups x y w i) (Nat.mod_lt _ (Nat.succ_pos _))
  have hr := scan_ok ht' (i := j-1) (by omega)
  simp only [Nat.sub_add_cancel hj,
    startRow,hinit,Bool.false_or] at hr
  constructor
  · by_cases hw5 : 5 ≤ w
    · have hlim : seed 5 x i y j * (17*19*23*29*31) < 10^21 := by
        have hle : seed 5 x i y j ≤ seed w x i y j :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by decide : 0 < 3) hw5))
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hl
      have hh := scan_ok (scan_ok hsb.2 (i := i-1) (by omega)) (i := j-1) (by omega)
      simp only [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj,highSeed,
        decide_eq_false (Nat.not_le.mpr hlim),Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact Or.inl (Or.inr ⟨hw5,hh⟩)
    have hs := scan_ok (scan_ok (scan_ok hsb.1 (i := w-2) (by omega))
      (i := i-1) (by omega)) (i := j-1) (by omega)
    simp only [Nat.sub_add_cancel hw0,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj,
      initial,hinit,Bool.false_or,Bool.or_eq_true] at hs
    rcases hs with h|h
    · exact Or.inl (Or.inl h)
    have h1 := scan_ok (List.all_eq_true.mp h k hk1) (i := b-1) (by omega)
    right
    simpa only [Nat.sub_add_cancel hb,hpr,Bool.false_or] using h1
  · have h1 := scan_ok (List.all_eq_true.mp hr k hk1) (i := b-1) (by omega)
    simpa only [Nat.sub_add_cancel hb,hpr,Bool.false_or] using h1

private lemma grow_bound {A S m p : ℕ} (ha : 1287 ≤ A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (h : outside A S m ((A-720)/9+1) = true) : 9*p+720 ≤ A := by
  let v := (A-720)/9+1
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

private def checkNext (A S lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  prefixPrimes.all (fun p => decide (p < lo) || f (A*p) (S*sigmaPE p 1) (p+2))

private def safeStep (A S m limit : ℕ) (next : Bool) : Bool :=
  decide (limit ≤ A ∨ 2*A ≤ S) || (outside A S m ((A-720)/9+1) && next)

private def safe2 (A S _lo : ℕ) : Bool := safeStep A S 2 44000000 true
private def safe3 (A S lo : ℕ) : Bool := safeStep A S 3 1950000 (checkNext A S lo safe2)
private def safe4 (A S lo : ℕ) : Bool := safeStep A S 4 112000 (checkNext A S lo safe3)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private lemma start_small {x y k w : ℕ} (hm : (x,y) ∈ pairs) (hk : k ∈ fourths x y)
    (hw : w ∈ ([2,3] : List ℕ)) :
    safe4 (first w x 1 y 1 k 1) (firstSum w x 1 y 1 k 1) (k+2) = true := by
  have h : ∀ z ∈ pairs, ∀ k ∈ fourths z.1 z.2, ∀ w ∈ ([2,3] : List ℕ),
      safe4 (first w z.1 1 z.2 1 k 1) (firstSum w z.1 1 z.2 1 k 1) (k+2) = true := by
    decide +kernel
  exact h (x,y) hm k hk w hw

private lemma safe_large {m L A S : ℕ} {step : Bool} (h : L ≤ A) :
    safeStep A S m L step = true := by simp [safeStep,h]

private lemma follow_ok {A S lo p e D u L : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hp : p.Prime) (hp0 : 17 ≤ p) (hl : lo ≤ p) (he : 1 ≤ e)
    (ha : D ≤ A) (hu : u ≤ p) (hcap : L ≤ D*115) (hsq : L ≤ D*u^2)
    (large : ∀ {X Y l}, L ≤ X → f X Y l = true)
    (h : L ≤ A*p^e ∨ checkNext A S lo f = true) :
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

private lemma growth_begin {w x i y j k b : ℕ}
    (hm : (x,y) ∈ pairs) (hk : k ∈ fourths x y)
    (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (hk0 : 17 ≤ k)
    (hw : 2 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) :
    safe4 (first w x i y j k b) (firstSum w x i y j k b) (k+2) = true := by
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hw
  have hx := hx0.trans (Nat.le_self_pow (by omega : i ≠ 0) x)
  have hy := (show 13 ≤ y by omega).trans (Nat.le_self_pow (by omega : j ≠ 0) y)
  have hz := hk0.trans (Nat.le_self_pow (by omega : b ≠ 0) k)
  by_cases hw2 : 4 ≤ w
  · have h := (Nat.pow_le_pow_left (show 3 ≤ 3 by omega) 4).trans
      (Nat.pow_le_pow_right (by omega) hw2)
    exact safe_large ((by decide : 112000 ≤ 3^4*11*13*17).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h hx) hy) hz))
  by_cases hi2 : 2 ≤ i
  · have h := (Nat.pow_le_pow_left (show 11 ≤ x by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) hi2)
    exact safe_large ((by decide : 112000 ≤ 3^2*11^2*13*17).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h) hy) hz))
  by_cases hj2 : 2 ≤ j
  · have h := (Nat.pow_le_pow_left (show 13 ≤ y by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) hj2)
    exact safe_large ((by decide : 112000 ≤ 3^2*11*13^2*17).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 hx) h) hz))
  by_cases hb2 : 2 ≤ b
  · have h := (Nat.pow_le_pow_left (show 17 ≤ k by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) hb2)
    exact safe_large ((by decide : 112000 ≤ 3^2*11*13*17^2).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 hx) hy) h))
  rw [show i = 1 by omega,show j = 1 by omega,show b = 1 by omega]
  exact start_small hm hk (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)

private lemma step_ok {A S m L p : ℕ} {step : Bool}
    (ha : 1287 ≤ A) (hd : S < 2*A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (limit : 10^21 ≤ L*((L-720)/9+1)^m) (hs : safeStep A S m L step = true) :
    9*p+720 ≤ A ∧ (L ≤ A ∨ step = true) := by
  by_cases hl : L ≤ A
  · have hp : p < (L-720)/9+1 := by
      by_contra! hn
      exact absurd (limit.trans (Nat.mul_le_mul hl (Nat.pow_le_pow_left hn m))) (not_le.mpr hc)
    exact ⟨by omega, Or.inl hl⟩
  have hbad : ¬ (L ≤ A ∨ 2*A ≤ S) := by omega
  simp only [safeStep,decide_eq_false hbad,Bool.false_or,Bool.and_eq_true] at hs
  exact ⟨grow_bound ha hc geo hs.1,Or.inr hs.2⟩

private lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*sigmaPE p e) t m v = false) :
    S * sigmaPE p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv m)) h.1.1⟩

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
  have hx := scan_ok hc (i := g-1) (by omega)
  have hz : max (r+2) ((S-t)/(2*A-S)) + (s-l) = s := Nat.add_sub_of_le hl
  simp only [hz, Nat.sub_add_cancel hg, decide_eq_true_eq] at hx
  exact hx.elim (Nat.not_le.mpr hlt) (fun ne => ne h)

set_option maxHeartbeats 2400000 in
private lemma no_row {w x i y j k b p q r s d e f g t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpMin : max 19 (k+2) ≤ p) (hqMin : max 23 (p+2) ≤ q) (hrMin : max 29 (q+2) ≤ r)
    (hd : 1 ≤ d) (hdMax : d ≤ 9) (he : 1 ≤ e) (heMax : e ≤ 9) (hf : 1 ≤ f) (hfMax : f ≤ 8) (hg : 1 ≤ g) (hgMax : g ≤ 8)
    (hrow : row x y (groups x y w i) ((p/2+3*k) % groups x y w i) k (first w x i y j k b) (firstSum w x i y j k b) = true) (ht : t ∈ holes (9*x*y*k))
    (hc4 : first w x i y j k b * p^4 < 10^21)
    (g4 : ∀ v, 2 ≤ v → v ≤ p → below (first w x i y j k b) (firstSum w x i y j k b) 4 v = false)
    (hc3 : first w x i y j k b * p^d * q^3 < 10^21)
    (g3 : ∀ v, 2 ≤ v → v ≤ q → below (first w x i y j k b * p^d) (firstSum w x i y j k b * sigmaPE p d) 3 v = false)
    (hc2 : first w x i y j k b * p^d * q^e * r^2 < 10^21)
    (g2 : ∀ v, 2 ≤ v → v ≤ r → below (first w x i y j k b * p^d * q^e) (firstSum w x i y j k b * sigmaPE p d * sigmaPE q e) 2 v = false)
    (hrs : r+2 ≤ s)
    (hd3 : firstSum w x i y j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f < 2*(first w x i y j k b * p^d * q^e * r^f)) (hsize : first w x i y j k b * p^d * q^e * r^f * s^g < 10^21)
    (heq : firstSum w x i y j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g = 2*(first w x i y j k b * p^d * q^e * r^f)*s^g+t)
    (h0 : cut (first w x i y j k b) (firstSum w x i y j k b) t 4 (max 19 (k+2)) = false)
    (h1 : cut (first w x i y j k b * p^d) (firstSum w x i y j k b * sigmaPE p d) t 3 (max 23 (p+2)) = false)
    (h2 : cut (first w x i y j k b * p^d * q^e) (firstSum w x i y j k b * sigmaPE p d * sigmaPE q e) t 2 (max 29 (q+2)) = false) : False := by
  have hbr := List.all_eq_true.mp hrow t ht
  simp only [h0,Bool.false_or] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hcp := expand_ok hbr hp (by omega) hpMin hc4 (by decide) g4 hd (by omega) hp'.1 hp'.2
  simp only [afterP,bne_self_eq_false,h1,Bool.false_or] at hcp
  have hq' := next_data (p := q) (by omega) h2
  have hcq := expand_ok hcp hq (by omega) hqMin hc3 (by decide) g3 he (by omega) hq'.1 hq'.2
  simp only [afterQ,g2 _ (by omega) hrMin,h2,Bool.false_or] at hcq
  have hlast : first w x i y j k b * p^d * q^e * r^f * r < 10^21 := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ ((show r ≤ s by omega).trans (Nat.le_self_pow (by omega : g ≠ 0) _))) hsize
  have hcr := expand_ok hcq hr (by omega) hrMin hc2 (by decide) g2 hf (by omega) hd3 (by simpa using hlast)
  exact Bool.false_ne_true ((finalTest_false hs hrs hg hgMax hd3 hsize heq).symm.trans hcr)

private lemma odd_pair {x y : ℕ} (h : ¬ 2 ∣ x*y) : ¬ 2 ∣ x ∧ ¬ 2 ∣ y :=
  ⟨fun hd => h (hd.mul_right y),fun hd => h (hd.mul_left x)⟩

private lemma odd_exponent {p e : ℕ} (hp : p.Prime) (hp0 : 3 ≤ p) (he : 1 ≤ e)
    (h : ¬ 2 ∣ sigmaPE p e) : 2 ≤ e := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  by_contra! hn
  rw [show e = 1 by omega, show sigmaPE p 1 = 1+p by rw [sigmaPE, pow_one]; rfl] at h
  omega

private lemma even_total {w x y k p q r i j b d e f : ℕ}
    (hw : 2 ≤ w) (hx : x.Prime) (hy : y.Prime) (hk : k.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hx0 : 11 ≤ x) (hy0 : 13 ≤ y) (hk0 : 17 ≤ k) (hp0 : 19 ≤ p) (hq0 : 23 ≤ q) (hr0 : 29 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hlt : first w x i y j k b * p^d * q^e * r^f < 60000000000000) :
    2 ∣ firstSum w x i y j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f := by
  by_contra hn
  unfold firstSum seedSum at hn
  obtain ⟨hn,hnr⟩ := odd_pair hn
  obtain ⟨hn,hnq⟩ := odd_pair hn
  obtain ⟨hn,hnp⟩ := odd_pair hn
  obtain ⟨hn,hnk⟩ := odd_pair hn
  obtain ⟨hn,hny⟩ := odd_pair hn
  obtain ⟨hn,hnx⟩ := odd_pair hn
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hw
  have h11 := (Nat.pow_le_pow_left hx0 2).trans
    (Nat.pow_le_pow_right hx.pos (odd_exponent hx (by omega) hi hnx))
  have h13 := (Nat.pow_le_pow_left hy0 2).trans
    (Nat.pow_le_pow_right hy.pos (odd_exponent hy (by omega) hj hny))
  have h17 := (Nat.pow_le_pow_left hk0 2).trans
    (Nat.pow_le_pow_right hk.pos (odd_exponent hk (by omega) hb hnk))
  have h19 := (Nat.pow_le_pow_left hp0 2).trans
    (Nat.pow_le_pow_right hp.pos (odd_exponent hp (by omega) hd hnp))
  have h23 := (Nat.pow_le_pow_left hq0 2).trans
    (Nat.pow_le_pow_right hq.pos (odd_exponent hq (by omega) he hnq))
  have h29 := (Nat.pow_le_pow_left hr0 2).trans
    (Nat.pow_le_pow_right hr.pos (odd_exponent hr (by omega) hf hnr))
  have hl := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h11) h13) h17) h19) h23) h29)
  exact absurd (lt_of_le_of_lt hl hlt) (by decide)

-- When s is too large for interval propagation, its exponent is one.
-- Use the prefix interval directly, translating it by C or s at the edges.
set_option maxHeartbeats 1200000 in
private lemma last_gap {C S w s : ℕ} (h : Covered w C S) (hC : 170000000 ≤ C)
    (hnd : ¬ s ∣ C) (hl : C < 9*s+720) (he : 2 ∣ S) (hd : S < 2*C)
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
  have near : 2*C ≤ S+19 := by
    by_contra! hn
    have hz := Nat.mul_le_mul_right s (show S+19 ≤ 2*C by omega)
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
private lemma ruled_out {w x i y j k b p q r s d e f g : ℕ}
    (hw0 : 2 ≤ w) (hw1 : w < 22) (hx : x.Prime) (hy : y.Prime) (hk : k.Prime)
    (hx0 : 11 ≤ x) (hx1 : x ≤ 13) (hy0 : x+2 ≤ y) (hk0 : y+2 ≤ k) (hks : 17 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hlt : first w x i y j k b * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first w x i y j k b * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ z ∈ (first w x i y j k b * (p^d * (q^e * (r^f * s^g)))).properDivisors, z.Deficient) :
    False := by
  let A := first w x i y j k b
  have hA0 : 21879 ≤ A := Nat.mul_le_mul (seed_min hx0 hy0 hw0 hi hj)
    (hks.trans (Nat.le_self_pow (by omega : b ≠ 0) k))
  have hy13 : 13 ≤ y := by omega
  have hpd : p ≤ p^d := Nat.le_self_pow (by omega) _
  have hp19 : 19 ≤ p := by omega
  have wp := hp19.trans hpd
  have hpMin := max_le hp19 hp0
  have hA1 : 415701 ≤ A * p^d := Nat.mul_le_mul hA0 wp
  have hpFree : ¬ p ∣ A :=
    (ndvd_mul2 hp (seed_free hx hy hx0 hy0 hp (by omega) w i j) (ndvd_pow hp hk (by omega)))
  have hqe : q ≤ q^e := Nat.le_self_pow (by omega) _
  have hq23 : 23 ≤ q := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 23 → 21 ≤ n → ¬ Nat.Prime n) q h (by omega) hq
  have wq := hq23.trans hqe
  have hqMin := max_le hq23 hq0
  have hA2 : 9561123 ≤ A * p^d * q^e := Nat.mul_le_mul hA1 wq
  have hqFree : ¬ q ∣ A * p^d :=
    (ndvd_mul2 hq (ndvd_mul2 hq (seed_free hx hy hx0 hy0 hq (by omega) w i j) (ndvd_pow hq hk (by omega))) (ndvd_pow hq hp (by omega)))
  have hrf : r ≤ r^f := Nat.le_self_pow (by omega) _
  have hr29 : 29 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 29 → 25 ≤ n → ¬ Nat.Prime n) r h (by omega) hr
  have wr := hr29.trans hrf
  have hrMin := max_le hr29 hr0
  have hA3 : 277272567 ≤ A * p^d * q^e * r^f := Nat.mul_le_mul hA2 wr
  have hrFree : ¬ r ∣ A * p^d * q^e :=
    (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (seed_free hx hy hx0 hy0 hr (by omega) w i j) (ndvd_pow hr hk (by omega))) (ndvd_pow hr hp (by omega))) (ndvd_pow hr hq (by omega)))
  have hsg : s ≤ s^g := Nat.le_self_pow (by omega) _
  have hs31 : 31 ≤ s := by omega
  have ws := hs31.trans hsg
  have hsMin := max_le hs31 hs0
  have hA4 : 8595449577 ≤ A * p^d * q^e * r^f * s^g := Nat.mul_le_mul hA3 ws
  have hsFree : ¬ s ∣ A * p^d * q^e * r^f :=
    (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (seed_free hx hy hx0 hy0 hs (by omega) w i j) (ndvd_pow hs hk (by omega))) (ndvd_pow hs hp (by omega))) (ndvd_pow hs hq (by omega))) (ndvd_pow hs hr (by omega)))
  have htot : ∑ x ∈ (A * p^d * q^e * r^f * s^g).divisors, x = firstSum w x i y j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g := by
    rw [sig_mul_pow hs hsFree g, sig_mul_pow hr hrFree f, sig_mul_pow hq hqFree e, sig_mul_pow hp hpFree d]
    unfold A
    rw [first_sum hx hy hk hx0 hy0 hk0]
  have hbig : 2 * (A * p^d * q^e * r^f * s^g) < firstSum w x i y j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g := by
    have hz : (A * p^d * q^e * r^f * s^g).Weird := by simpa only [A,mul_assoc] using hw
    have hsum := sum_div_split (show 0 < A * p^d * q^e * r^f * s^g by omega)
    have ha : A * p^d * q^e * r^f * s^g < ∑ x ∈ (A * p^d * q^e * r^f * s^g).properDivisors, x := hz.1
    omega
  have hsmall := fourth_lt hx0 hy0 hk0 hp0 hq0 hr0 hs0 hbig
  have htail := tail_bounds hp hq hr hs hp19 hp0 hq0 hr0 hs0 hd he hf hg
  have hminProd : (19 * (23 * (29 * 31))) ≤ (p^d * (q^e * (r^f * s^g))) := (Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul wr ws)))
  have hsize0 := lt_of_le_of_lt (Nat.mul_le_mul_left (first w x i y j k b) hminProd) hlt
  have hsum0 := deficient_prefix (show 0 < first w x i y j k b by change 0 < A; omega)
    (lt_of_lt_of_le (by decide : 1 < (19 * (23 * (29 * 31)))) hminProd)
    (first_sum hx hy hk hx0 hy0 hk0 w i j b) hdef
  have htBig : 2*(first w x i y j k b * (p^d * (q^e * (r^f * s^g)))) < firstSum w x i y j k b * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * sigmaPE s g))) := by
    simpa only [A,mul_assoc] using hbig
  obtain ⟨hpr,hcover⟩ := usable_tail hsum0 hlt htBig htail
  obtain ⟨hm,hks1,hm1,hm2⟩ := selected hx hy hk hx0 hx1 hy0 hk0 hsmall
    (large_ratio hx0 hy0 hk0 hcover)
  obtain ⟨htrial,hrow⟩ := choose p hm hks1 hw0 hw1 hx0 hy0 hks hi hj hb hsize0 hsum0 hpr
  have h0 := first_covered hx hy hk hx0 hy0 hk0 hsmall hb hw0 hi hj hm1 hm2 htrial
  have hdMax : d ≤ 9 := by
    by_contra! hc
    have hz := (Nat.pow_le_pow_left hp19 10).trans (Nat.pow_le_pow_right hp.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul hz (Nat.mul_le_mul wq (Nat.mul_le_mul wr ws)))) hlt
    exact absurd hn (by decide)
  have heMax : e ≤ 9 := by
    by_contra! hc
    have hz := (Nat.pow_le_pow_left hq23 10).trans (Nat.pow_le_pow_right hq.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul hz (Nat.mul_le_mul wr ws)))) hlt
    exact absurd hn (by decide)
  have hfMax : f ≤ 8 := by
    by_contra! hc
    have hz := (Nat.pow_le_pow_left hr29 9).trans (Nat.pow_le_pow_right hr.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul hz ws)))) hlt
    exact absurd hn (by decide)
  have hgMax : g ≤ 8 := by
    by_contra! hc
    have hz := (Nat.pow_le_pow_left hs31 9).trans (Nat.pow_le_pow_right hs.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul wr hz)))) hlt
    exact absurd hn (by decide)
  obtain ⟨t0,ht0,hpos⟩ : ∃ t, 0 < t ∧ firstSum w x i y j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g = 2*(A * p^d * q^e * r^f * s^g)+t :=
    ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  have hmin4 : p^4 ≤ (p^d * (q^e * (r^f * s^g))) := by
    rw [show p^4 = (p * (p * (p * p))) by ring]
    exact (Nat.mul_le_mul hpd (Nat.mul_le_mul ((show p ≤ q by omega).trans hqe) (Nat.mul_le_mul ((show p ≤ r by omega).trans hrf) ((show p ≤ s by omega).trans hsg))))
  have hc4 : A * p^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin4) (by simpa only [A,mul_assoc] using hlt)
  have g4 : ∀ v, 2 ≤ v → v ≤ p → below (A) (firstSum w x i y j k b) 4 v = false := by
    intro v hv hvp
    refine possible4 (q := p) (r := q) (s := r) (u := s) (e := d) (f := e) (g := f) (h := g)
      hv hvp (by omega) (by omega) (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have hmin3 : q^3 ≤ (q^e * (r^f * s^g)) := by
    rw [show q^3 = (q * (q * q)) by ring]
    exact (Nat.mul_le_mul hqe (Nat.mul_le_mul ((show q ≤ r by omega).trans hrf) ((show q ≤ s by omega).trans hsg)))
  have hc3 : A * p^d * q^3 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin3) (by simpa only [A,mul_assoc] using hlt)
  have g3 : ∀ v, 2 ≤ v → v ≤ q → below (A * p^d) (firstSum w x i y j k b * sigmaPE p d) 3 v = false := by
    intro v hv hvp
    refine possible3 (r := q) (s := r) (u := s) (f := e) (g := f) (h := g)
      hv hvp (by omega) (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have hmin2 : r^2 ≤ (r^f * s^g) := by
    rw [show r^2 = (r * r) by ring]
    exact (Nat.mul_le_mul hrf ((show r ≤ s by omega).trans hsg))
  have hc2 : A * p^d * q^e * r^2 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin2) (by simpa only [A,mul_assoc] using hlt)
  have g2 : ∀ v, 2 ≤ v → v ≤ r → below (A * p^d * q^e) (firstSum w x i y j k b * sigmaPE p d * sigmaPE q e) 2 v = false := by
    intro v hv hvp
    refine possible2 (s := r) (u := s) (g := f) (h := g)
      hv hvp (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have safe4ok := growth_begin hm hks1 hx0 hy0 hks hw0 hi hj hb
  obtain ⟨hpg,hgo3⟩ := step_ok (L := 112000) (by omega)
    hsum0 hc4 g4 (by decide) safe4ok
  have h1 := extend h0 hp hpFree (by omega) hpg d
  have hsum1 := deficient_prefix (show 0 < A * p^d by omega)
    (lt_of_lt_of_le (by decide : 1 < (23 * (29 * 31))) (Nat.mul_le_mul wq (Nat.mul_le_mul wr ws)))
    h1.total (by simpa only [A,mul_assoc] using hdef)
  have safe3ok : safe3 (A * p^d) (firstSum w x i y j k b * sigmaPE p d) (p+2) = true := by
    refine follow_ok (L := 1950000) hp (by omega) hp0 hd hA0 hp19
      (by decide) (by decide) (fun h => safe_large h) ?_
    exact hgo3.imp_left (fun h => (by decide : 1950000 ≤ 112000*19).trans
      (Nat.mul_le_mul h wp))
  obtain ⟨hqg,hgo2⟩ := step_ok (L := 1950000) (by omega)
    hsum1 hc3 g3 (by decide) safe3ok
  have h2 := extend h1 hq hqFree (by omega) hqg e
  have hsum2 := deficient_prefix (show 0 < A * p^d * q^e by omega)
    (lt_of_lt_of_le (by decide : 1 < (29 * 31)) (Nat.mul_le_mul wr ws))
    h2.total (by simpa only [A,mul_assoc] using hdef)
  have safe2ok : safe2 (A * p^d * q^e) (firstSum w x i y j k b * sigmaPE p d * sigmaPE q e) (q+2) = true := by
    refine follow_ok (L := 44000000) hq (by omega) hq0 he hA1 hq23
      (by decide) (by decide) (fun h => safe_large h) ?_
    exact hgo2.imp_left (fun h => (by decide : 44000000 ≤ 1950000*23).trans
      (Nat.mul_le_mul h wq))
  obtain ⟨hrg,_⟩ := step_ok (L := 44000000) (by omega)
    hsum2 hc2 g2 (by decide) safe2ok
  have h3 := extend h2 hr hrFree (by omega) hrg f
  have hsize : A * p^d * q^e * r^f * s^g < 10^21 := by simpa only [A,mul_assoc] using hlt
  have hsumLast := deficient_prefix (show 0 < A * p^d * q^e * r^f by omega)
    (show 1 < s^g by omega) h3.total (by simpa only [A,mul_assoc] using hdef)
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ holes (9*x*y*k),
      firstSum w x i y j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g = 2*(A * p^d * q^e * r^f * s^g)+t := by
    by_cases hfit : 9*s+720 ≤ A * p^d * q^e * r^f
    · have hlast := extend h3 hs hsFree (by omega) hfit g
      obtain ⟨t,ht,hex⟩ := small_gap hlast.member hlast.lower hlast.factor
        (by simpa only [A,mul_assoc] using hw) hlast.interval
      exact ⟨t,ht,hlast.total.symm.trans hex⟩
    have hlarge : 17000000 ≤ s := by omega
    have hsingle : g = 1 := by
      by_contra! hc
      have hz := (Nat.pow_le_pow_left hlarge 2).trans
        (Nat.pow_le_pow_right hs.pos (by omega : 2 ≤ g))
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA3 hz) hsize) (by decide)
    have hc : A * p^d * q^e * r^f < 60000000000000 := by
      by_contra! h
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul h (hlarge.trans hsg)) hsize) (by decide)
    have heven := even_total hw0 hx hy hk hp hq hr hx0 hy13 hks
      hp19 hq23 hr29 hi hj hb hd he hf hc
    subst g
    rw [pow_one] at hbig htot ⊢
    exact last_gap h3 (by omega) hsFree (by omega) heven hsumLast
      (by simpa only [A,mul_assoc,pow_one] using hw) hbig htot
  have htpos := holes_pos hm2 ht
  have clean3 := (clean_power hs (by omega) g)
  have clean2 := clean_mul (clean_power hr (by omega) f) clean3
  have clean1 := clean_mul (clean_power hq (by omega) e) clean2
  have clean0 := clean_mul (clean_power hp (by omega) d) clean1
  refine no_row hp hq hr hs hpMin hqMin hrMin
    hd hdMax he heMax hf hfMax hg hgMax hrow ht
    hc4 g4 hc3 g3 hc2 g2
    hs0 hsumLast hsize (by simpa only [A,mul_assoc] using heq) ?_ ?_ ?_
  · have hl : (max 19 (k+2))^4 ≤ (p^d * (q^e * (r^f * s^g))) :=
      (Nat.pow_le_pow_left hpMin 4).trans hmin4
    have hpos : 1 < (p^d * (q^e * (r^f * s^g))) :=
      lt_of_lt_of_le (by decide : 1 < 19^4) ((Nat.pow_le_pow_left (by omega) 4).trans hl)
    refine cut_false h0 htpos hpos hl (by simpa only [A,mul_assoc] using hlt) clean0 ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 23 (p+2))^3 ≤ (q^e * (r^f * s^g)) :=
      (Nat.pow_le_pow_left hqMin 3).trans hmin3
    have hpos : 1 < (q^e * (r^f * s^g)) :=
      lt_of_lt_of_le (by decide : 1 < 23^3) ((Nat.pow_le_pow_left (by omega) 3).trans hl)
    refine cut_false h1 htpos hpos hl (by simpa only [A,mul_assoc] using hlt) clean1 ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 29 (q+2))^2 ≤ (r^f * s^g) :=
      (Nat.pow_le_pow_left hrMin 2).trans hmin2
    have hpos : 1 < (r^f * s^g) :=
      lt_of_lt_of_le (by decide : 1 < 29^2) ((Nat.pow_le_pow_left (by omega) 2).trans hl)
    refine cut_false h2 htpos hpos hl (by simpa only [A,mul_assoc] using hlt) clean2 ?_
      (by simpa only [A,mul_assoc] using hdef)
      (extra_two_false (lo := max 29 (q+2)) hr hs (by omega) hrMin
        (by omega) hf (by omega) hg)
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

private lemma data_of_mem {n : ℕ} (ho : Odd n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ primeCoordinates n) :
    x.1.Prime ∧ Odd x.1 ∧ (x.1 ≠ 5 ∧ x.1 ≠ 7) ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := primeCoordinates_prime_pos hx
  refine ⟨hp,primeCoordinates_odd ho hx,?_,he⟩
  obtain ⟨p,e⟩ := x
  have h := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
  exact ⟨fun heq => h5 (heq ▸ h),fun heq => h7 (heq ▸ h)⟩

end WeirdWithoutFiveSeven8

open WeirdWithoutFiveSeven8

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1.H3]
  intro n hlt ho ha hdef h3 hc hlo hhi h5 h7 hex
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,n.factorization 3) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, rfl⟩
  obtain ⟨v,hv,hvd⟩ := hex
  have hvp : v.Prime ∧ 11 ≤ v ∧ v ≤ 13 := (by decide +kernel :
    ∀ p ∈ ([11,13] : List ℕ), p.Prime ∧ 11 ≤ p ∧ p ≤ 13) v hv
  have hvm : (v,n.factorization v) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨hvp.1,hvd,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h5 h7
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw h3m hvm
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨x,i⟩,_ | ⟨⟨y,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hx,ox,nx,hi⟩,⟨hy,oy,ny,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := next_pair hpw oz ox
  have hx0 : 11 ≤ x := by
    have hl : 3+2 ≤ x := hpw1.1
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 11 → 5 ≤ z → z ≠ 5 → z ≠ 7 → ¬ z.Prime)
      x h hl nx.1 nx.2 hx
  have hvm' := (List.mem_cons.mp hvm).resolve_left (by intro h; have := (Prod.mk.inj h).1; omega)
  have hx1 : x ≤ 13 := by
    by_contra! h
    have hxv := first_of_pairwise hpw1.2 hvm' (show v ≤ x by omega)
    have := (Prod.mk.inj hxv).1
    omega
  have hpw2 := next_pair hpw1.2 ox oy
  have hy0 : x+2 ≤ y := hpw2.1
  have hpw3 := next_pair hpw2.2 oy ok
  have hk0 : y+2 ≤ k := hpw3.1
  have hpw4 := next_pair hpw3.2 ok op
  have hp0 : k+2 ≤ p := hpw4.1
  have hpw5 := next_pair hpw4.2 op oq
  have hq0 : p+2 ≤ q := hpw5.1
  have hpw6 := next_pair hpw5.2 oq or
  have hr0 : q+2 ≤ r := hpw6.1
  have hpw7 := next_pair hpw6.2 or os
  have hs0 : r+2 ≤ s := hpw7.1
  have hks : 17 ≤ k := by
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 17 → 15 ≤ z → ¬ z.Prime) k h (by omega) hk
  have hfinish : first (n.factorization 3) x i y j k b * (p^d * (q^e * (r^f * s^g))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,seed,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hlo hhi hx hy hk hx0 hx1 hy0 hk0 hks hi hj hb
    hp hq hr hs hp0 hq0 hr0 hs0 hd he hf hg hlt hw hdef
