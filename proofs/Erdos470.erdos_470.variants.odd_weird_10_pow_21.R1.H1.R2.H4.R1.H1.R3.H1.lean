import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3

/-!
Fang, Theorem 1.1. Ten distinct prime factors with exponent at least 14 at 3.

The exact exponent of three is at least fourteen. Truncate the
first three powers to 3^13*x*y and retain the seven remaining powers.
Deficiency of this proper divisor and the size limit control the prefix.
The key lower bound is p^39 * 40^40 ≤ (p+1)^40 * 39^39.
The geometric upper bounds leave eleven initial triples of exponents
and primes. For each, extend a central interval of subset sums and
exclude small excesses by a congruence modulo the first four factors'
divisor sum. All finite cases are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the fixed prime prefix.
namespace TenLargeThree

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

-- Index the short divisor lists by the common factor 3^5*x*y.
private def choices : List ℕ := [34749,45441,50787,61479,53703,60021,72657,78489]

private def holes (w : ℕ) : List ℕ :=
  if w = 34749 then [2,5,6,7,8,18,19,29,32,35,68] else
  if w = 45441 then [2,5,6,7,8,16,19,22,25,35,49,76] else
  if w = 50787 then [2,5,6,7,8,16,17,18,25,26,35] else
  if w = 61479 then [2,5,6,7,8,16,17,18,19,22,25,29,49,52,55,58,88] else
  if w = 53703 then [2,5,6,7,8,11,15,19,24,32,35,38,46] else
  if w = 60021 then [2,5,6,7,8,11,15,18,21,24,34,38,54] else
  if w = 72657 then [2,5,6,7,8,11,15,18,19,20,21,29,34,38,47,57,58,68,77] else
  [2,5,6,7,8,11,14,15,16,24,25,33,34,35,38,41,42,43,62,65,92,119,122,143,146]

private def short (w : ℕ) : List ℕ :=
  if w = 34749 then [1,3,9,11,13,27,33,39,81,99,117,143] else
  if w = 45441 then [1,3,9,11,17,27,33,51,81,99,153,187] else
  if w = 50787 then [1,3,9,11,19,27,33,57,81,99,171,209] else
  if w = 61479 then [1,3,9,11,23,27,33,69,81,99,207] else
  if w = 53703 then [1,3,9,13,17,27,39,51,81,117,153] else
  if w = 60021 then [1,3,9,13,19,27,39,57,81,117,171] else
  if w = 72657 then [1,3,9,13,23,27,39,69,81,117,207] else
  [1,3,9,17,19,27,51,57,81,153,171]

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
private lemma smallOK34749 : smallOK 34749 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK45441 : smallOK 45441 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK50787 : smallOK 50787 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK61479 : smallOK 61479 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK53703 : smallOK 53703 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK60021 : smallOK 60021 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK72657 : smallOK 72657 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private lemma smallOK78489 : smallOK 78489 = true := by decide +kernel

private lemma small_table : choices.all smallOK = true := by
  apply List.all_eq_true.mpr
  intro w hw
  simp only [choices,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact smallOK34749
  · exact smallOK45441
  · exact smallOK50787
  · exact smallOK61479
  · exact smallOK53703
  · exact smallOK60021
  · exact smallOK72657
  · exact smallOK78489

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

private def seed (w x i y j : ℕ) := 3^w * x^i * y^j
private def seedSum (w x i y j : ℕ) := sigmaPE 3 w * sigmaPE x i * sigmaPE y j
private def first (w x i y j k b : ℕ) := seed w x i y j * k^b
private def firstSum (w x i y j k b : ℕ) := seedSum w x i y j * sigmaPE k b
private def trial (w x i y j : ℕ) :=
  baseOK (seed w x i y j) (seedSum w x i y j) [(3,w),(x,i),(y,j)]

private def pairs : List (ℕ × ℕ) := [(11, 13),(11, 17),(11, 19),(11, 23),(13, 17),(13, 19),(13, 23),(17, 19)]
private def smooth : List (ℕ × ℕ × ℕ) := [(14, 11, 13),(14, 11, 17),(14, 11, 19),(14, 11, 23),(14, 13, 17),(14, 13, 19),(15, 13, 19),(14, 13, 23),(15, 13, 23),(14, 17, 19),(15, 17, 19)]

private lemma seed_free {x y p : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx0 : 5 ≤ x) (hxy : x+2 ≤ y) (hp : p.Prime) (hl : y < p) (w i j : ℕ) :
    ¬ p ∣ seed w x i y j :=
  ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp hx (by omega))) (ndvd_pow hp hy (by omega))

private lemma seed_sum {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx0 : 5 ≤ x) (hxy : x+2 ≤ y) (w i j : ℕ) :
    ∑ d ∈ (seed w x i y j).divisors, d = seedSum w x i y j := by
  have h3 : Nat.Prime 3 := by decide
  have hn : ¬ y ∣ 3^w * x^i := ndvd_mul2 hy (ndvd_pow hy h3 (by omega)) (ndvd_pow hy hx (by omega))
  rw [seed,seedSum,sig_mul_pow hy hn j,sig_mul_pow hx (ndvd_pow hx h3 (by omega)) i,
    sum_divisors_prime_pow_eq_sigmaPE h3]

private lemma first_sum {x y k : ℕ} (hx : x.Prime) (hy : y.Prime) (hk : k.Prime)
    (hx0 : 5 ≤ x) (hxy : x+2 ≤ y) (hyk : y+2 ≤ k) (w i j b : ℕ) :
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

-- The seed at exponent six suffices for every higher exponent.
private lemma advance {w x i y j : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx0 : 11 ≤ x) (hy0 : x+2 ≤ y) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hw : 6 ≤ w) (h : trial 6 x i y j = true)
    (hs : 5*seed 6 x i y j+419 ≤ 3*seedSum 6 x i y j) :
    PP (seed w x i y j) ∧
    5*seed w x i y j+419 ≤ 3*∑ d ∈ (seed w x i y j).divisors, d := by
  induction w, hw using Nat.le_induction with
  | base =>
    have hz := seed_sum hx hy (by omega) hy0 6 i j
    exact ⟨(pp_of_baseOK hz h).1,by rwa [hz]⟩
  | succ w hw ih =>
    have hA : 10000 ≤ seed w x i y j := by
      have hz := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hw)
        (hx0.trans (Nat.le_self_pow (by omega : i ≠ 0) x)))
        ((by omega : 13 ≤ y).trans (Nat.le_self_pow (by omega : j ≠ 0) y))
      exact (by decide : 10000 ≤ 3^6*11*13).trans hz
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
      rw [← he,seed_sum hx hy (by omega) hy0,seed_sum hx hy (by omega) hy0]
      unfold seedSum
      rw [sigmaPE_succ_eq]
      have hb := Nat.mul_le_mul_right (sigmaPE y j) (Nat.mul_le_mul_right (sigmaPE x i)
        (show 3*sigmaPE 3 w ≤ 1+3*sigmaPE 3 w by omega))
      simpa only [mul_assoc] using hb
    rw [he]
    refine ⟨triple_pp hA (hf 2 (by decide) (by decide) (by decide))
      (hf 5 (by decide) (by decide) (by decide)) ih.1 ih.2 hsum,?_⟩
    omega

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

-- The bound is sharp at 39. Above 108 just use the leading power.
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
private lemma tangent (p : ℕ) : p^39 * 40^40 ≤ (p+1)^40 * 39^39 := by
  by_cases h : p < 108
  · exact (by decide +kernel : ∀ n : ℕ, n < 108 → n^39 * 40^40 ≤ (n+1)^40 * 39^39) p h
  have hl : 40^40 ≤ p * 39^39 := le_trans (by decide : 40^40 ≤ 108 * 39^39)
    (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ p^39 * (p * 39^39) := Nat.mul_le_mul_left _ hl
    _ = p^40 * 39^39 := by rw [← mul_assoc, ← pow_succ]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

private def Lower (m R T : ℕ) : Prop :=
  R^39 * (40^40)^m ≤ T^40 * (39^39)^m

private lemma lower_item {p e : ℕ} (he : 1 ≤ e) : Lower 1 (p^e) (sigmaPE p e) := by
  have h : p^e + 1 ≤ sigmaPE p e := by
    cases e with
    | zero => omega
    | succ e => have := sigmaPE_pos p e; rw [sigmaPE]; omega
  simp only [Lower,pow_one]
  exact (tangent _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))

private lemma lower_mul {m n R T U V : ℕ} (h : Lower m R T) (k : Lower n U V) :
    Lower (m+n) (R*U) (T*V) := by
  unfold Lower at *
  rw [mul_pow, mul_pow, pow_add, pow_add]
  rw [mul_mul_mul_comm (R^39) (U^39), mul_mul_mul_comm (T^40) (V^40)]
  exact Nat.mul_le_mul h k

private lemma mean_cut {A B C R T : ℕ} (hr : 0 < R) (hlen : A * R < 10^21)
    (hs : C * T < 2 * B * R) (hl : Lower 7 R T) :
    A * C^40 * (40^40)^7 ≤ 10^21 * (2*B)^40 * (39^39)^7 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hr 39)
  calc
    _ = A * C^40 * (R^39 * (40^40)^7) := by
      rw [mul_assoc (A*C^40), mul_comm ((40^40)^7) (R^39)]
    _ ≤ A * C^40 * (T^40 * (39^39)^7) := Nat.mul_le_mul_left _ hl
    _ = A * (C*T)^40 * (39^39)^7 := by rw [mul_pow]; simp only [mul_assoc]
    _ ≤ A * (2*B*R)^40 * (39^39)^7 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs.le _))
    _ = (A*R) * (2*B)^40 * (39^39)^7 * R^39 := by
      rw [mul_pow (2*B) R, show R^40 = R^39 * R from pow_succ R 39]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen.le))

-- A lower bound for each next prime. These are exact until the cap.
private def following (k : ℕ) : ℕ :=
  if k < 7 then 7 else
  if k < 11 then 11 else
  if k < 13 then 13 else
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

private def size7 (u : ℕ) : ℕ :=
  let v1 := following u
  let v2 := following v1
  let v3 := following v2
  let v4 := following v3
  let v5 := following v4
  let v6 := following v5
  let v7 := following v6
  v1*v2*v3*v4*v5*v6*v7

private def den7 (u : ℕ) : ℕ :=
  let v1 := following u
  let v2 := following v1
  let v3 := following v2
  let v4 := following v3
  let v5 := following v4
  let v6 := following v5
  let v7 := following v6
  (v1-1)*(v2-1)*(v3-1)*(v4-1)*(v5-1)*(v6-1)*(v7-1)

private def size6 (u : ℕ) : ℕ :=
  let v1 := following u
  let v2 := following v1
  let v3 := following v2
  let v4 := following v3
  let v5 := following v4
  let v6 := following v5
  v1*v2*v3*v4*v5*v6

set_option maxHeartbeats 3000000 in
private lemma following_bounds (k : ℕ) : 7 ≤ following k ∧ following k ≤ 97 := by
  by_cases h : k < 97
  · exact (by decide +kernel : ∀ t, t < 97 → 7 ≤ following t ∧ following t ≤ 97) k h
  have hz : following k = 97 := by
    unfold following
    rw [if_neg (by omega : ¬ k < 7),
      if_neg (by omega : ¬ k < 11),
      if_neg (by omega : ¬ k < 13),
      if_neg (by omega : ¬ k < 17),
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
private lemma following_ok {k p : ℕ} (hp : p.Prime) (hp0 : 7 ≤ p) (hl : k < p) :
    following k ≤ p := by
  by_cases h : p < 97
  · exact (by decide +kernel :
      ∀ p, p < 97 → 7 ≤ p → p.Prime → ∀ k, k < p → following k ≤ p) p h hp0 hp k hl
  exact (following_bounds k).2.trans (by omega)

private def small : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]

private lemma small_mem {x : ℕ} (hx : x.Prime) (hl : 5 ≤ x) (hu : x < 51) : x ∈ small :=
  (by decide +kernel : ∀ n, n < 51 → n.Prime → 5 ≤ n → n ∈ small) x hu hx hl

private def top (x y : ℕ) := seedSum 13 x 1 y 1 ^ 40 * (40^40)^7
private def budget (x y : ℕ) := 10^21 * (2*seed 13 x 1 y 1)^40 * (39^39)^7

-- The divisor 3^13*x*y times the full tail is proper. Deficiency
-- and the tangent inequality constrain the size of the actual prefix.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
private lemma cap_table : ∀ x ∈ small, ∀ y ∈ small, x+2 ≤ y →
    let U := seed 14 x 1 y 1 * min x 9
    10^21 ≤ U * size7 y ∨ budget x y < U * top x y := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 7000000 in
private lemma pair_table : ∀ x ∈ small, ∀ y ∈ small, x+2 ≤ y →
    ∀ w ∈ ([14,15] : List ℕ),
    seed w x 1 y 1 * size7 y < 10^21 →
    seed w x 1 y 1 * top x y ≤ budget x y →
    2*seed w x 1 y 1 * den7 y < seedSum w x 1 y 1 * size7 y →
    (w,x,y) ∈ smooth := by decide +kernel

private lemma smooth_pair : ∀ row ∈ smooth,
    (row.2.1,row.2.2) ∈ pairs ∧ 11 ≤ row.2.1 ∧ 243*row.2.1*row.2.2 ∈ choices :=
  by decide +kernel

private lemma bounded {w x i y j : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx0 : 5 ≤ x) (hy0 : x+2 ≤ y) (hw : 14 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hmin : seed w x i y j * y^7 < 10^21)
    (hs : seed w x i y j * size7 y < 10^21)
    (hl : seed w x i y j * top x y ≤ budget x y)
    (hu : 2*seed w x i y j * den7 y < seedSum w x i y j * size7 y) :
    i = 1 ∧ j = 1 ∧ (w,x,y) ∈ smooth := by
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hw
  have hxi := Nat.le_self_pow (by omega : i ≠ 0) x
  have hyj := Nat.le_self_pow (by omega : j ≠ 0) y
  have hy51 : y < 51 := by
    by_contra! h
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 (hx0.trans hxi))
      (h.trans hyj)) (Nat.pow_le_pow_left h 7)
    exact absurd (lt_of_le_of_lt hh hmin) (by decide)
  have mx := small_mem hx hx0 (by omega)
  have my := small_mem hy (by omega) hy51
  have hcap : seed w x i y j < seed 14 x 1 y 1 * min x 9 := by
    by_contra! he
    rcases cap_table x mx y my hy0 with h|h
    · exact (not_le.mpr hs) (h.trans (Nat.mul_le_mul_right _ he))
    · exact (not_lt.mpr hl) (h.trans_le (Nat.mul_le_mul_right _ he))
  have i1 : i = 1 := by
    by_contra h
    have h2 := Nat.pow_le_pow_right hx.pos (by omega : 2 ≤ i)
    apply (not_le.mpr hcap)
    calc
      _ ≤ seed 14 x 1 y 1 * x := Nat.mul_le_mul_left _ (min_le_left _ _)
      _ = 3^14 * x^2 * y := by unfold seed; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h3 h2) hyj
  have j1 : j = 1 := by
    by_contra h
    have h2 := Nat.pow_le_pow_right hy.pos (by omega : 2 ≤ j)
    apply (not_le.mpr hcap)
    calc
      _ ≤ seed 14 x 1 y 1 * y := Nat.mul_le_mul_left _ ((min_le_left _ _).trans (by omega))
      _ = 3^14 * x * y^2 := by unfold seed; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h3 hxi) h2
  have w16 : w < 16 := by
    by_contra! h
    apply (not_le.mpr hcap)
    calc
      _ ≤ seed 14 x 1 y 1 * 9 := Nat.mul_le_mul_left _ (min_le_right _ _)
      _ = 3^16 * x * y := by unfold seed; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) hxi) hyj
  subst i; subst j
  exact ⟨rfl, rfl, pair_table x mx y my hy0 w (by simp; omega) hs hl hu⟩

set_option maxHeartbeats 2500000 in
private lemma total_ordered {x y k p q r s u v : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx0 : 5 ≤ x) (hy0 : x+2 ≤ y)
    (hk : k.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime) (hv : v.Prime)
    (hk0 : y+2 ≤ k) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u) (hv0 : u+2 ≤ v)
    (w i j b d e f g h l : ℕ) :
    ∑ t ∈ (seed w x i y j * (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l))))))).divisors, t = seedSum w x i y j * (sigmaPE k b * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * (sigmaPE u h * sigmaPE v l)))))) := by
  have hkN : ¬ k ∣ seed w x i y j :=
    (seed_free hx hy hx0 hy0 hk (by omega) w i j)
  have hpN : ¬ p ∣ seed w x i y j * k^b :=
    (ndvd_mul2 hp (seed_free hx hy hx0 hy0 hp (by omega) w i j) (ndvd_pow hp hk (by omega)))
  have hqN : ¬ q ∣ seed w x i y j * k^b * p^d :=
    (ndvd_mul2 hq (ndvd_mul2 hq (seed_free hx hy hx0 hy0 hq (by omega) w i j) (ndvd_pow hq hk (by omega))) (ndvd_pow hq hp (by omega)))
  have hrN : ¬ r ∣ seed w x i y j * k^b * p^d * q^e :=
    (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (seed_free hx hy hx0 hy0 hr (by omega) w i j) (ndvd_pow hr hk (by omega))) (ndvd_pow hr hp (by omega))) (ndvd_pow hr hq (by omega)))
  have hsN : ¬ s ∣ seed w x i y j * k^b * p^d * q^e * r^f :=
    (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (seed_free hx hy hx0 hy0 hs (by omega) w i j) (ndvd_pow hs hk (by omega))) (ndvd_pow hs hp (by omega))) (ndvd_pow hs hq (by omega))) (ndvd_pow hs hr (by omega)))
  have huN : ¬ u ∣ seed w x i y j * k^b * p^d * q^e * r^f * s^g :=
    (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (seed_free hx hy hx0 hy0 hu (by omega) w i j) (ndvd_pow hu hk (by omega))) (ndvd_pow hu hp (by omega))) (ndvd_pow hu hq (by omega))) (ndvd_pow hu hr (by omega))) (ndvd_pow hu hs (by omega)))
  have hvN : ¬ v ∣ seed w x i y j * k^b * p^d * q^e * r^f * s^g * u^h :=
    (ndvd_mul2 hv (ndvd_mul2 hv (ndvd_mul2 hv (ndvd_mul2 hv (ndvd_mul2 hv (ndvd_mul2 hv (seed_free hx hy hx0 hy0 hv (by omega) w i j) (ndvd_pow hv hk (by omega))) (ndvd_pow hv hp (by omega))) (ndvd_pow hv hq (by omega))) (ndvd_pow hv hr (by omega))) (ndvd_pow hv hs (by omega))) (ndvd_pow hv hu (by omega)))
  have ht : ∑ t ∈ (seed w x i y j * k^b * p^d * q^e * r^f * s^g * u^h * v^l).divisors, t =
      seedSum w x i y j * sigmaPE k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h * sigmaPE v l := by
    rw [sig_mul_pow hv hvN l,
        sig_mul_pow hu huN h,
        sig_mul_pow hs hsN g,
        sig_mul_pow hr hrN f,
        sig_mul_pow hq hqN e,
        sig_mul_pow hp hpN d,
        sig_mul_pow hk hkN b,
        seed_sum hx hy hx0 hy0]
  simpa only [mul_assoc] using ht

private lemma small_divisor {w x i y j : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hw : 14 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    seed 13 x 1 y 1 ∣ seed w x i y j ∧ seed 13 x 1 y 1 < seed w x i y j := by
  constructor
  · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 (by omega)) (pow_dvd_pow x hi))
      (pow_dvd_pow y hj)
  have ha : 0 < seed 13 x 1 y 1 := by
    have := hx.pos
    have := hy.pos
    unfold seed
    positivity
  have hb : 3*seed 13 x 1 y 1 ≤ seed w x i y j := by
    rw [show 3*seed 13 x 1 y 1 = 3^14 * x^1 * y^1 by unfold seed; ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hw)
      (Nat.pow_le_pow_right hx.pos hi)) (Nat.pow_le_pow_right hy.pos hj)
  omega

private lemma select_prefix {w x i y j R T : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hx0 : 5 ≤ x) (hy0 : x+2 ≤ y) (hw : 14 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hr : 0 < R) (hmin : y^7 ≤ R)
    (hn : seed w x i y j * R < 10^21) (ha : (seed w x i y j * R).Abundant)
    (hd : ∀ z ∈ (seed w x i y j * R).properDivisors, z.Deficient)
    (hs : ∑ t ∈ (seed w x i y j * R).divisors, t = seedSum w x i y j * T)
    (hs' : ∑ t ∈ (seed 13 x 1 y 1 * R).divisors, t = seedSum 13 x 1 y 1 * T)
    (ht : 0 < den7 y ∧ size7 y ≤ R ∧ den7 y * T ≤ size7 y * R ∧ Lower 7 R T) :
    i = 1 ∧ j = 1 ∧ (w,x,y) ∈ smooth := by
  have ha0 : 0 < seed w x i y j := by
    unfold seed
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by decide : 0 < 3) _) (pow_pos hx.pos _)) (pow_pos hy.pos _)
  have ha1 : 0 < seed 13 x 1 y 1 := by
    unfold seed
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by decide : 0 < 3) _) (pow_pos hx.pos _)) (pow_pos hy.pos _)
  obtain ⟨hdv, hlt⟩ := small_divisor hx hy hw hi hj
  have he := hd _ (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul hdv (dvd_refl R), Nat.mul_lt_mul_of_pos_right hlt hr⟩)
  have hl : seedSum 13 x 1 y 1 * T < 2*seed 13 x 1 y 1 * R := by
    have := sum_div_split (Nat.mul_pos ha1 hr)
    unfold Nat.Deficient at he
    rw [mul_assoc]
    omega
  have hcut := mean_cut hr hn hl ht.2.2.2
  have hbound : seed w x i y j * top x y ≤ budget x y := by
    unfold top budget
    rw [← mul_assoc]
    exact hcut
  have hbig : 2*(seed w x i y j*R) < seedSum w x i y j * T := by
    have := sum_div_split (Nat.mul_pos ha0 hr)
    unfold Nat.Abundant at ha
    omega
  have hh : 2*seed w x i y j*den7 y * R < seedSum w x i y j*size7 y * R := by
    calc
      _ = den7 y * (2*(seed w x i y j * R)) := by ring
      _ < den7 y * (seedSum w x i y j*T) := Nat.mul_lt_mul_of_pos_left hbig ht.1
      _ ≤ _ := by convert Nat.mul_le_mul_left (seedSum w x i y j) ht.2.2.1 using 1 <;> ring
  exact bounded hx hy hx0 hy0 hw hi hj (lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin) hn)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ ht.2.1) hn) hbound (Nat.lt_of_mul_lt_mul_right hh)

set_option maxHeartbeats 2800000 in
private lemma tail_bounds {y k p q r s u v b d e f g h l : ℕ} (hy : 7 ≤ y)
    (hk : k.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime) (hv : v.Prime)
    (hk0 : y+2 ≤ k) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u) (hv0 : u+2 ≤ v)
    (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) (hl : 1 ≤ l) :
    0 < den7 y ∧ size7 y ≤ (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))) ∧
    den7 y * (sigmaPE k b * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * (sigmaPE u h * sigmaPE v l)))))) ≤ size7 y * (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))) ∧
    Lower 7 (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))) (sigmaPE k b * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * (sigmaPE u h * sigmaPE v l)))))) := by
  let vk := following y
  have lk : 7 ≤ vk := (following_bounds _).1
  have uk : vk ≤ k := following_ok hk (by omega) (by omega)
  have ak := uk.trans (Nat.le_self_pow (by omega : b ≠ 0) k)
  have tk := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vk) uk b)
  let vp := following vk
  have lp : 7 ≤ vp := (following_bounds _).1
  have up : vp ≤ p := following_ok hp (by omega) (by omega)
  have ap := up.trans (Nat.le_self_pow (by omega : d ≠ 0) p)
  have tp := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vp) up d)
  let vq := following vp
  have lq : 7 ≤ vq := (following_bounds _).1
  have uq : vq ≤ q := following_ok hq (by omega) (by omega)
  have aq := uq.trans (Nat.le_self_pow (by omega : e ≠ 0) q)
  have tq := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vq) uq e)
  let vr := following vq
  have lr : 7 ≤ vr := (following_bounds _).1
  have ur : vr ≤ r := following_ok hr (by omega) (by omega)
  have ar := ur.trans (Nat.le_self_pow (by omega : f ≠ 0) r)
  have tr := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vr) ur f)
  let vs := following vr
  have ls : 7 ≤ vs := (following_bounds _).1
  have us : vs ≤ s := following_ok hs (by omega) (by omega)
  have as := us.trans (Nat.le_self_pow (by omega : g ≠ 0) s)
  have ts := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vs) us g)
  let vu := following vs
  have lu : 7 ≤ vu := (following_bounds _).1
  have uu : vu ≤ u := following_ok hu (by omega) (by omega)
  have au := uu.trans (Nat.le_self_pow (by omega : h ≠ 0) u)
  have tu := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vu) uu h)
  let vv := following vu
  have lv : 7 ≤ vv := (following_bounds _).1
  have uv : vv ≤ v := following_ok hv (by omega) (by omega)
  have av := uv.trans (Nat.le_self_pow (by omega : l ≠ 0) v)
  have tv := Nat.le_of_succ_le (geom_bound (by omega : 2 ≤ vv) uv l)
  change 0 < (vk-1)*(vp-1)*(vq-1)*(vr-1)*(vs-1)*(vu-1)*(vv-1) ∧ vk*vp*vq*vr*vs*vu*vv ≤ (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))) ∧
    (vk-1)*(vp-1)*(vq-1)*(vr-1)*(vs-1)*(vu-1)*(vv-1) * (sigmaPE k b * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * (sigmaPE u h * sigmaPE v l)))))) ≤ vk*vp*vq*vr*vs*vu*vv * (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))) ∧ _
  refine ⟨(Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 7) lk)) (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 7) lp))) (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 7) lq))) (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 7) lr))) (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 7) ls))) (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 7) lu))) (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 7) lv))),?_,?_,?_⟩
  · convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ak ap) aq) ar) as) au) av) using 1
    ring
  · convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul tk tp) tq) tr) ts) tu) tv) using 1 <;> ring
  · exact (lower_mul (lower_item (p := k) hb) (lower_mul (lower_item (p := p) hd) (lower_mul (lower_item (p := q) he) (lower_mul (lower_item (p := r) hf) (lower_mul (lower_item (p := s) hg) (lower_mul (lower_item (p := u) hh) (lower_item (p := v) hl)))))))

private lemma tail_six {k p q r s u v d e f g h l : ℕ} (hk : 7 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime) (hv : v.Prime)
    (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u) (hv0 : u+2 ≤ v)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) (hl : 1 ≤ l) :
    size6 k ≤ (p^d * (q^e * (r^f * (s^g * (u^h * v^l))))) := by
  let vp := following k
  have lp : 7 ≤ vp := (following_bounds _).1
  have up : vp ≤ p := following_ok hp (by omega) (by omega)
  have ap := up.trans (Nat.le_self_pow (by omega : d ≠ 0) p)
  let vq := following vp
  have lq : 7 ≤ vq := (following_bounds _).1
  have uq : vq ≤ q := following_ok hq (by omega) (by omega)
  have aq := uq.trans (Nat.le_self_pow (by omega : e ≠ 0) q)
  let vr := following vq
  have lr : 7 ≤ vr := (following_bounds _).1
  have ur : vr ≤ r := following_ok hr (by omega) (by omega)
  have ar := ur.trans (Nat.le_self_pow (by omega : f ≠ 0) r)
  let vs := following vr
  have ls : 7 ≤ vs := (following_bounds _).1
  have us : vs ≤ s := following_ok hs (by omega) (by omega)
  have as := us.trans (Nat.le_self_pow (by omega : g ≠ 0) s)
  let vu := following vs
  have lu : 7 ≤ vu := (following_bounds _).1
  have uu : vu ≤ u := following_ok hu (by omega) (by omega)
  have au := uu.trans (Nat.le_self_pow (by omega : h ≠ 0) u)
  let vv := following vu
  have lv : 7 ≤ vv := (following_bounds _).1
  have uv : vv ≤ v := following_ok hv (by omega) (by omega)
  have av := uv.trans (Nat.le_self_pow (by omega : l ≠ 0) v)
  change vp*vq*vr*vs*vu*vv ≤ (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))
  convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ap aq) ar) as) au) av) using 1
  ring

private def wheel : ℕ := 2 * 11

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
  simp only [nd 2 (by decide) (by decide), nd 11 (by decide) (by decide),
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

-- A Bézout coefficient w with 2*A*w = g modulo S, for g = gcd(2*A,S),
-- forces g*R = -t*w modulo S. Check the coefficient before using it.
private def reject (A S t g x : ℕ) : Bool :=
  let R := x / g
  decide (g * (10^21 / A) < x) || x % g != 0 || (2*A*R+t) % S != 0 ||
    Nat.gcd wheel R != 1

private def residueTest (A S t : ℕ) : Bool :=
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0
  let m := (t*w) % S
  let n := (g * (10^21 / A) + S) / S
  t % g != 0 || ((2*A*w % S == g % S) &&
    scan (fun j => reject A S t g (S*(j+1)-m)) n)

private lemma residue_false {A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : wheel.Coprime R)
    (h : S*T = 2*A*R+t) : residueTest A S t = false := by
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0
  let m := t*w % S
  have hg : Nat.gcd (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg ht
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject A S t g (g * R) = false := by
    have hcop : Nat.gcd wheel R = 1 := hw
    have H := Nat.not_lt.mpr (Nat.mul_le_mul_left g hcap)
    simp only [reject, Nat.mul_div_cancel_left _ hg0, hcop, bne_self_eq_false,
      Nat.mod_eq_zero_of_dvd (dvd_mul_right g R), Nat.mod_eq_zero_of_dvd (dvd_mul_right S T),
      decide_eq_false H, Bool.false_or, ← h]
  by_contra he
  have hx : residueTest A S t = true := by simpa using he
  simp only [residueTest, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨hco, hscan⟩ := hx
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
  change reject A S t g (S*(k-1+1)-m) = true at hj
  rw [Nat.sub_add_cancel hk0, ← hk, Nat.add_sub_cancel, hre] at hj
  contradiction

private def later : List ℕ := [17,19,23,29,31,37,41,43,47,53]

private lemma later_mem {k : ℕ} (hk : k.Prime) (hl : 17 ≤ k) (hu : k < 55) : k ∈ later :=
  (by decide +kernel : ∀ p, p < 55 → p.Prime → 17 ≤ p → p ∈ later) k hu hk hl

-- Only 46 prefixes satisfy the size bound here. The remaining six
-- prime powers have product coprime to both 2 and 11.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma close_table : ∀ row ∈ smooth,
    let w := row.1
    let x := row.2.1
    let y := row.2.2
    ∀ k ∈ later, y+2 ≤ k → ∀ b ∈ ([1,2] : List ℕ),
      first w x 1 y 1 k b * size6 k < 10^21 →
      ∀ t ∈ holes (243*x*y), residueTest (first w x 1 y 1 k b)
        (firstSum w x 1 y 1 k b) t = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
private lemma start_table : ∀ z ∈ pairs,
    trial 6 z.1 1 z.2 1 = true ∧
    5*seed 6 z.1 1 z.2 1 + 419 ≤ 3*seedSum 6 z.1 1 z.2 1 := by decide +kernel

private lemma seed_cover {w x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hy0 : x+2 ≤ y) (hw : 14 ≤ w) (hm : (w,x,y) ∈ smooth) :
    Covered (243*x*y) (seed w x 1 y 1) (seedSum w x 1 y 1) := by
  obtain ⟨hxy,hx0,hindex⟩ := smooth_pair (w,x,y) hm
  change 11 ≤ x at hx0
  obtain ⟨ht,hs⟩ := start_table (x,y) hxy
  have ha := advance (w := w) (i := 1) (j := 1) hx hy hx0 hy0
    (by decide) (by decide) (by omega) ht hs
  have hf : 243*x*y ∣ seed w x 1 y 1 := by
    simp only [seed, pow_one]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 (show 5 ≤ w by omega)) (dvd_refl x))
      (dvd_refl y)
  exact ⟨seed_min hx0 hy0 (by omega) (by decide) (by decide), hindex, hf,
    seed_sum hx hy (by omega) hy0 w 1 1, ha.1, by have := ha.2; omega⟩

-- The first three prime powers already have large product. Six
-- of the other factors are at least 17, so even the largest prime
-- is small enough for the interval extension lemma.
set_option maxHeartbeats 4500000 in
private lemma full_cover {w x y k p q r s u v b d e f g h l : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hx0 : 11 ≤ x)
    (hy0 : x+2 ≤ y) (hw : 14 ≤ w) (hm : (w,x,y) ∈ smooth)
    (hk : k.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime) (hv : v.Prime)
    (hk0 : y+2 ≤ k) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u) (hv0 : u+2 ≤ v)
    (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (hn : seed w x 1 y 1 * (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))) < 10^21) :
    PP (seed w x 1 y 1 * (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l))))))) := by
  let A := seed w x 1 y 1
  have hA : 683964567 ≤ A :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hw)
      (hx0.trans (Nat.le_self_pow (by decide : 1 ≠ 0) x)))
      ((by omega : 13 ≤ y).trans (Nat.le_self_pow (by decide : 1 ≠ 0) y))
  have hk17 : 17 ≤ k := by
    by_contra! hn
    exact (by decide : ∀ n, n < 17 → 15 ≤ n → ¬ Nat.Prime n) k hn (by omega) hk
  have ak := Nat.le_self_pow (by omega : b ≠ 0) k
  have ap := Nat.le_self_pow (by omega : d ≠ 0) p
  have aq := Nat.le_self_pow (by omega : e ≠ 0) q
  have ar := Nat.le_self_pow (by omega : f ≠ 0) r
  have as := Nat.le_self_pow (by omega : g ≠ 0) s
  have au := Nat.le_self_pow (by omega : h ≠ 0) u
  have av := Nat.le_self_pow (by omega : l ≠ 0) v
  have hn0 := lt_of_le_of_lt (Nat.mul_le_mul hA (Nat.mul_le_mul ((by omega : 17 ≤ k).trans ak) (Nat.mul_le_mul ((by omega : 17 ≤ p).trans ap) (Nat.mul_le_mul ((by omega : 17 ≤ q).trans aq) (Nat.mul_le_mul ((by omega : 17 ≤ r).trans ar) (Nat.mul_le_mul ((by omega : 17 ≤ s).trans as) (Nat.mul_le_mul ((by omega : 17 ≤ u).trans au) av))))))) hn
  have hbound : 9*v+720 ≤ A := by omega
  have c0 := seed_cover hx hy hy0 hw hm
  have nk : ¬ k ∣ A :=
    (seed_free hx hy (by omega) hy0 hk (by omega) w 1 1)
  have z1 : 9*k+720 ≤ A := by omega
  have c1 := extend c0 hk nk (by omega) z1 b
  have d1 : A ≤ A * k^b := Nat.le_mul_of_pos_right _ (pow_pos hk.pos _)
  have np : ¬ p ∣ A * k^b :=
    (ndvd_mul2 hp (seed_free hx hy (by omega) hy0 hp (by omega) w 1 1) (ndvd_pow hp hk (by omega)))
  have z2 : 9*p+720 ≤ A * k^b := by omega
  have c2 := extend c1 hp np (by omega) z2 d
  have d2 : A * k^b ≤ A * k^b * p^d := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
  have nq : ¬ q ∣ A * k^b * p^d :=
    (ndvd_mul2 hq (ndvd_mul2 hq (seed_free hx hy (by omega) hy0 hq (by omega) w 1 1) (ndvd_pow hq hk (by omega))) (ndvd_pow hq hp (by omega)))
  have z3 : 9*q+720 ≤ A * k^b * p^d := by omega
  have c3 := extend c2 hq nq (by omega) z3 e
  have d3 : A * k^b * p^d ≤ A * k^b * p^d * q^e := Nat.le_mul_of_pos_right _ (pow_pos hq.pos _)
  have nr : ¬ r ∣ A * k^b * p^d * q^e :=
    (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (seed_free hx hy (by omega) hy0 hr (by omega) w 1 1) (ndvd_pow hr hk (by omega))) (ndvd_pow hr hp (by omega))) (ndvd_pow hr hq (by omega)))
  have z4 : 9*r+720 ≤ A * k^b * p^d * q^e := by omega
  have c4 := extend c3 hr nr (by omega) z4 f
  have d4 : A * k^b * p^d * q^e ≤ A * k^b * p^d * q^e * r^f := Nat.le_mul_of_pos_right _ (pow_pos hr.pos _)
  have ns : ¬ s ∣ A * k^b * p^d * q^e * r^f :=
    (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (seed_free hx hy (by omega) hy0 hs (by omega) w 1 1) (ndvd_pow hs hk (by omega))) (ndvd_pow hs hp (by omega))) (ndvd_pow hs hq (by omega))) (ndvd_pow hs hr (by omega)))
  have z5 : 9*s+720 ≤ A * k^b * p^d * q^e * r^f := by omega
  have c5 := extend c4 hs ns (by omega) z5 g
  have d5 : A * k^b * p^d * q^e * r^f ≤ A * k^b * p^d * q^e * r^f * s^g := Nat.le_mul_of_pos_right _ (pow_pos hs.pos _)
  have nu : ¬ u ∣ A * k^b * p^d * q^e * r^f * s^g :=
    (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (seed_free hx hy (by omega) hy0 hu (by omega) w 1 1) (ndvd_pow hu hk (by omega))) (ndvd_pow hu hp (by omega))) (ndvd_pow hu hq (by omega))) (ndvd_pow hu hr (by omega))) (ndvd_pow hu hs (by omega)))
  have z6 : 9*u+720 ≤ A * k^b * p^d * q^e * r^f * s^g := by omega
  have c6 := extend c5 hu nu (by omega) z6 h
  have d6 : A * k^b * p^d * q^e * r^f * s^g ≤ A * k^b * p^d * q^e * r^f * s^g * u^h := Nat.le_mul_of_pos_right _ (pow_pos hu.pos _)
  have nv : ¬ v ∣ A * k^b * p^d * q^e * r^f * s^g * u^h :=
    (ndvd_mul2 hv (ndvd_mul2 hv (ndvd_mul2 hv (ndvd_mul2 hv (ndvd_mul2 hv (ndvd_mul2 hv (seed_free hx hy (by omega) hy0 hv (by omega) w 1 1) (ndvd_pow hv hk (by omega))) (ndvd_pow hv hp (by omega))) (ndvd_pow hv hq (by omega))) (ndvd_pow hv hr (by omega))) (ndvd_pow hv hs (by omega))) (ndvd_pow hv hu (by omega)))
  have z7 : 9*v+720 ≤ A * k^b * p^d * q^e * r^f * s^g * u^h := by omega
  have c7 := extend c6 hv nv (by omega) z7 l
  simpa only [mul_assoc] using c7.interval

private lemma large_fourth : ∀ k ∈ later, 10^21 ≤ 683964567 * k^3 * size6 k := by decide +kernel

set_option maxHeartbeats 4500000 in
private lemma ruled_out {w x i y j k p q r s u v b d e f g h l : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hx0 : 5 ≤ x)
    (hy0 : x+2 ≤ y) (hw : 14 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hk : k.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime) (hv : v.Prime)
    (hk0 : y+2 ≤ k) (hp0 : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u) (hv0 : u+2 ≤ v)
    (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (hn : seed w x i y j * (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))) < 10^21) (hwrd : (seed w x i y j * (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l))))))).Weird)
    (hdn : ∀ z ∈ (seed w x i y j * (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l))))))).properDivisors, z.Deficient) : False := by
  have htot := total_ordered hx hy hx0 hy0 hk hp hq hr hs hu hv hk0 hp0 hq0 hr0 hs0 hu0 hv0 w i j b d e f g h l
  have hsub := total_ordered hx hy hx0 hy0 hk hp hq hr hs hu hv hk0 hp0 hq0 hr0 hs0 hu0 hv0 13 1 1 b d e f g h l
  have ht := tail_bounds (by omega : 7 ≤ y) hk hp hq hr hs hu hv hk0 hp0 hq0 hr0 hs0 hu0 hv0 hb hd he hf hg hh hl
  have hk7 : k^7 ≤ (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))) := by
    rw [show k^7 = (k * (k * (k * (k * (k * (k * k)))))) by ring]
    exact (Nat.mul_le_mul ((by omega : k ≤ k).trans (Nat.le_self_pow (by omega : b ≠ 0) k)) (Nat.mul_le_mul ((by omega : k ≤ p).trans (Nat.le_self_pow (by omega : d ≠ 0) p)) (Nat.mul_le_mul ((by omega : k ≤ q).trans (Nat.le_self_pow (by omega : e ≠ 0) q)) (Nat.mul_le_mul ((by omega : k ≤ r).trans (Nat.le_self_pow (by omega : f ≠ 0) r)) (Nat.mul_le_mul ((by omega : k ≤ s).trans (Nat.le_self_pow (by omega : g ≠ 0) s)) (Nat.mul_le_mul ((by omega : k ≤ u).trans (Nat.le_self_pow (by omega : h ≠ 0) u)) ((by omega : k ≤ v).trans (Nat.le_self_pow (by omega : l ≠ 0) v))))))))
  have right_pos : 0 < (p^d * (q^e * (r^f * (s^g * (u^h * v^l))))) := by
    exact (Nat.mul_pos (pow_pos hp.pos d) (Nat.mul_pos (pow_pos hq.pos e) (Nat.mul_pos (pow_pos hr.pos f) (Nat.mul_pos (pow_pos hs.pos g) (Nat.mul_pos (pow_pos hu.pos h) (pow_pos hv.pos l))))))
  have hr0' := Nat.mul_pos (pow_pos hk.pos b) right_pos
  obtain ⟨rfl, rfl, hm⟩ := select_prefix hx hy hx0 hy0 hw hi hj hr0'
    ((Nat.pow_le_pow_left (by omega : y ≤ k) 7).trans hk7) hn hwrd.1 hdn htot hsub ht
  have hx11 : 11 ≤ x := (smooth_pair _ hm).2.1
  have hk17 : 17 ≤ k := by
    by_contra! h'
    exact (by decide : ∀ n, n < 17 → 15 ≤ n → ¬ Nat.Prime n) k h' (by omega) hk
  have hA : 683964567 ≤ seed w x 1 y 1 := by
    simp only [seed,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hw)
      hx11) (show 13 ≤ y by omega)
  have hk55 : k < 55 := by
    by_contra! h'
    have hh' := Nat.mul_le_mul hA ((Nat.pow_le_pow_left h' 7).trans hk7)
    exact absurd (lt_of_le_of_lt hh' hn) (by decide)
  have hkl := later_mem hk hk17 hk55
  have hn' : first w x 1 y 1 k b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l))))) < 10^21 := by
    simpa only [first,mul_assoc] using hn
  have hsize := tail_six (by omega : 7 ≤ k) hp hq hr hs hu hv hp0 hq0 hr0 hs0 hu0 hv0 hd he hf hg hh hl
  have hs6 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hsize) hn'
  have hb2 : b ≤ 2 := by
    by_contra! h'
    have hu' := Nat.mul_le_mul_right (size6 k)
      (Nat.mul_le_mul hA (Nat.pow_le_pow_right hk.pos h'))
    exact (not_le.mpr hs6) ((large_fourth k hkl).trans hu')
  have hc := seed_cover hx hy hy0 hw hm
  have hcov := full_cover hx hy hx11 hy0 hw hm hk hp hq hr hs hu hv hk0 hp0 hq0 hr0 hs0 hu0 hv0 hb hd he hf hg hh hl hn
  have hmul := Nat.le_mul_of_pos_right (seed w x 1 y 1) hr0'
  obtain ⟨t, hh', heq⟩ := small_gap hc.member (hc.lower.trans hmul) (hc.factor.mul_right _) hwrd hcov
  have ht0 : 0 < t := by
    have := sum_div_split (lt_of_lt_of_le (by decide : 0 < 1287) (hc.lower.trans hmul))
    have ha := hwrd.1
    unfold Nat.Abundant at ha
    omega
  have hrow := close_table (w,x,y) hm k hkl hk0 b (by simp; omega) hs6 t hh'
  have hwheel : wheel.Coprime (p^d * (q^e * (r^f * (s^g * (u^h * v^l))))) := (Nat.Coprime.mul_right ((wheel_ok hp (by omega)).pow_right d) (Nat.Coprime.mul_right ((wheel_ok hq (by omega)).pow_right e) (Nat.Coprime.mul_right ((wheel_ok hr (by omega)).pow_right f) (Nat.Coprime.mul_right ((wheel_ok hs (by omega)).pow_right g) (Nat.Coprime.mul_right ((wheel_ok hu (by omega)).pow_right h) ((wheel_ok hv (by omega)).pow_right l))))))
  have ha' : 0 < first w x 1 y 1 k b :=
    Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 683964567) hA) (pow_pos hk.pos _)
  have hs' : 0 < firstSum w x 1 y 1 k b := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (sigmaPE_pos _ _) (sigmaPE_pos _ _)) (sigmaPE_pos _ _)) (sigmaPE_pos _ _)
  have hlink : firstSum w x 1 y 1 k b * (sigmaPE p d * (sigmaPE q e * (sigmaPE r f * (sigmaPE s g * (sigmaPE u h * sigmaPE v l))))) = 2*first w x 1 y 1 k b*(p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))+t := by
    rw [htot] at heq
    simpa only [firstSum,first,mul_assoc] using heq
  have hf' := residue_false ha' hs' ht0 right_pos hn' hwheel hlink
  exact Bool.noConfusion (hrow.symm.trans hf')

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

private lemma data_of_mem {n : ℕ} (ho : Odd n)
    (x : ℕ × ℕ) (hx : x ∈ primeCoordinates n) :
    x.1.Prime ∧ Odd x.1 ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := primeCoordinates_prime_pos hx
  exact ⟨hp,primeCoordinates_odd ho hx,he⟩

end TenLargeThree

open TenLargeThree

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3.H1]
  intro n hlt ho ha hdef h3 hc hpow
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,n.factorization 3) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, rfl⟩
  have hlo : 14 ≤ n.factorization 3 :=
    ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hn0).mp hpow
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw h3m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨x,i⟩,_ | ⟨⟨y,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨⟨v,l⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,hm⟩,⟨hx,ox,hi⟩,⟨hy,oy,hj⟩,⟨hk,ok,hb⟩,⟨hp,op,hd⟩,⟨hq,oq,he⟩,⟨hr,or,hf⟩,⟨hs,os,hg⟩,⟨hu,ou,hh⟩,⟨hv,ov,hl⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := next_pair hpw oz ox
  have hx0 : 5 ≤ x := hpw1.1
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
  have hpw8 := next_pair hpw7.2 os ou
  have hu0 : s+2 ≤ u := hpw8.1
  have hpw9 := next_pair hpw8.2 ou ov
  have hv0 : u+2 ≤ v := hpw9.1
  have hfinish : seed (n.factorization 3) x i y j * (k^b * (p^d * (q^e * (r^f * (s^g * (u^h * v^l)))))) = n := by
    refine Eq.trans ?_ htotal
    simp only [seed,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hx hy hx0 hy0 hlo hi hj
    hk hp hq hr hs hu hv hk0 hp0 hq0 hr0 hs0 hu0 hv0 hb hd he hf hg hh hl hlt hw hdef
