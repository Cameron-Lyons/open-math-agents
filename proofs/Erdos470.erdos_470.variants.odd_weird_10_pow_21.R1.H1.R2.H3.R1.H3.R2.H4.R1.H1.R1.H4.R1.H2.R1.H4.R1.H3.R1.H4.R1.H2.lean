import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1

/-!
Fang, Theorem 1.1. Eight distinct primes, exact exponent 4 at 3, divisible by 5, no factor 7.

Order the eight prime powers and bound the third prime.
Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the possible third primes.
namespace WeirdEightWithFive4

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


/- ### Subset sums grow along a coprime prime power (threshold 87) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 87 ≤ t → t + 87 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

-- The geometric bound leaves this list of possible third primes.
private def choices : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

private def holes : ℕ → List ℕ
  | 11 => [2,7,22]
  | 13 => [2,7,11]
  | 17 => [2,7,11]
  | 19 => [2,7,11,26]
  | 23 => [2,7,11,22,34]
  | 29 => [2,7,11,22,26,67]
  | 31 => [2,7,11,22,26,38]
  | 37 => [2,7,11,22,26,34,71]
  | 41 => [2,7,11,22,26,34,38,67,79]
  | 43 => [2,7,11,22,26,34,38]
  | 47 => [2,7,11,22,26,34,38]
  | 53 => [2,7,11,22,26,34,38,79]
  | 59 => [2,7,11,22,26,34,38]
  | 61 => [2,7,11,22,26,34,38,83]
  | 67 => [2,7,11,22,26,34,38]
  | 71 => [2,7,11,22,26,34,38,67]
  | _ => [2,7,11,22,26,34,38,67,71]

private def bad (w b : ℕ) : Bool := (holes w).contains b

private def shf (w b : ℕ) : ℕ := if bad w (b-1) then 2 else 1

private def short (w : ℕ) : List ℕ := [1,3,5,9,15,27,45,w,3*w,5*w]

private def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (fun d => decide (405*w % d = 0 ∧ d < 4455)) &&
    (List.range 87).all (fun b => if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w)))

private lemma smallOK11 : smallOK 11 = true := by decide +kernel
private lemma smallOK13 : smallOK 13 = true := by decide +kernel
private lemma smallOK17 : smallOK 17 = true := by decide +kernel
private lemma smallOK19 : smallOK 19 = true := by decide +kernel
private lemma smallOK23 : smallOK 23 = true := by decide +kernel
private lemma smallOK29 : smallOK 29 = true := by decide +kernel
private lemma smallOK31 : smallOK 31 = true := by decide +kernel
private lemma smallOK37 : smallOK 37 = true := by decide +kernel
private lemma smallOK41 : smallOK 41 = true := by decide +kernel
private lemma smallOK43 : smallOK 43 = true := by decide +kernel
private lemma smallOK47 : smallOK 47 = true := by decide +kernel
private lemma smallOK53 : smallOK 53 = true := by decide +kernel
private lemma smallOK59 : smallOK 59 = true := by decide +kernel
private lemma smallOK61 : smallOK 61 = true := by decide +kernel
private lemma smallOK67 : smallOK 67 = true := by decide +kernel
private lemma smallOK71 : smallOK 71 = true := by decide +kernel
private lemma smallOK73 : smallOK 73 = true := by decide +kernel

private lemma small_table : choices.all smallOK = true := by
  rw [List.all_eq_true]
  intro w hw
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact smallOK11
  · exact smallOK13
  · exact smallOK17
  · exact smallOK19
  · exact smallOK23
  · exact smallOK29
  · exact smallOK31
  · exact smallOK37
  · exact smallOK41
  · exact smallOK43
  · exact smallOK47
  · exact smallOK53
  · exact smallOK59
  · exact smallOK61
  · exact smallOK67
  · exact smallOK71
  · exact smallOK73

private lemma small_row {w : ℕ} (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, 405*w % d = 0 ∧ d < 4455) ∧
    ∀ b < 87, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w))) = true := by
  have hx := List.all_eq_true.mp small_table w hw
  simpa only [smallOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] using hx

private lemma shift_ok {w : ℕ} (hw : w ∈ choices) (b : ℕ) (hb : b < 87) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2 := by
  simpa only [hh, if_true, decide_eq_true_eq] using (small_row hw).2 b hb

private lemma small_rep {w B b : ℕ} (hw : w ∈ choices) (hP0 : 405*w ∣ B) (hB : 4455 ≤ B)
    (hb : b < 87) (hbad : bad w b = false) :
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

private lemma half_core {w A q B : ℕ} (hw : w ∈ choices) (hA : 4455 ≤ A) (hP0 : 405*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 173 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 174 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 87 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 87) q
  have hml := Nat.mod_lt (t - 87) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 87 ≤ a ∧ a ≤ 3 * q + 86 ∧
      (b < 87 → bad w b = false) ∧ q * b + 87 ≤ t := by
    by_cases hbad : (t - 87) / q < 87 ∧ bad w ((t - 87) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok hw _ hbad.1 hbad.2
      have hqs : q * shf w ((t - 87) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf w ((t - 87) / q) ≤ q * ((t - 87) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 87) / q - shf w ((t - 87) / q)) =
          q * ((t - 87) / q) - q * shf w ((t - 87) / q) := Nat.mul_sub _ _ _
      exact ⟨87 + (t - 87) % q + q * shf w ((t - 87) / q), (t - 87) / q - shf w ((t - 87) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨87 + (t - 87) % q, (t - 87) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad w ((t - 87) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 87 with hb | hb
    · exact small_rep hw (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 87 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {w A q : ℕ} (hw : w ∈ choices) (hA : 4455 ≤ A) (hP0 : 405*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 173 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 174 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1770/1000 -/

private lemma grow' {w A q : ℕ} (hw : w ∈ choices) (hA : 4455 ≤ A) (hP0 : 405*w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 173 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 174 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1770 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 13 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 4455 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1770 * A) = 1770 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1770 * (A * q ^ e) = (1770 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {w A q : ℕ} (hw : w ∈ choices) (hA : 4455 ≤ A) (hP0 : 405*w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 5 * q + 300 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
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
    if x ≤ 300 then containedB [(87,high)] (subsetSumIvs (x::xs))
    else decide (87+x ≤ high-x+1) && buildInterval xs (high-x)

private lemma buildInterval_ok {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : buildInterval xs high = true) :
    ∀ t, 87 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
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
  (decide (S < P + 174) ||
    buildInterval ((divsS fs).filter (fun d => decide (d < P))) (S - P - 87)) &&
  decide (1770 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1770 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  lower : 4455 ≤ A
  member : w ∈ choices
  factor : 405*w ∣ A
  total : ∑ d ∈ A.divisors, d = S
  interval : PP A
  ratio : 1770 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma extend {w A S p : ℕ} (h : Covered w A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 5*p+300 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {w n : ℕ} (hc : w ∈ choices) (hn : 4455 ≤ n) (hd : 405*w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, ∑ d ∈ n.divisors, d = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 87 with h | h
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

private def wheel : ℕ := 2 * 3 * 5 * 7 * 11

private def wide : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
private def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

private lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 13 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 13 → ¬ q ∣ i := by
    intro i hi hi' hm
    have := Nat.le_of_dvd hi hm
    omega
  simp only [nd 2 (by decide) (by decide), nd 3 (by decide) (by decide),
    nd 5 (by decide) (by decide), nd 7 (by decide) (by decide),
    nd 11 (by decide) (by decide), or_self, not_false_eq_true]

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

-- The smaller of the final two primes lies between R/(T-R) and 2*T/(T-R).
private def extra (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  lo != 0 && decide (R < T) && decide (cap < 16000) &&
    ((decide (128 ≤ lo) && Nat.gcd wide R != 1) ||
      scan (fun j =>
        let r := l+2*j
        R % r != 0 || scan (fun d => rejectPower r R T (d+1)) 9) ((cap+2-l)/2))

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
  t % g != 0 || (decide (n ≤ if lo = 0 then 128 else 512) && (2*A*w % S == g % S) &&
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

private lemma clean_power {p : ℕ} (hp : p.Prime) (h : 13 ≤ p) (i : ℕ) :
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
  simp only [residueTest, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, Bool.false_or,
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

private def first (i w j k b : ℕ) := 81 * 5^i * w^j * k^b
private def firstSum (i w j k b : ℕ) :=
  121 * sigmaPE 5 i * sigmaPE w j * sigmaPE k b

private def seed (i w j : ℕ) := 81 * 5^i * w^j
private def seedSum (i w j : ℕ) := 121 * sigmaPE 5 i * sigmaPE w j

private def trial (i w j : ℕ) := baseOK (seed i w j) (seedSum i w j) [(3,4),(5,i),(w,j)]

private lemma seed_sum {w : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (i j : ℕ) :
    ∑ d ∈ (seed i w j).divisors, d = seedSum i w j := by
  have h5 : Nat.Prime 5 := by decide
  have hnw : ¬ w ∣ 81 * 5^i := by
    rw [show (81 : ℕ) = 3^4 by decide]
    exact ndvd_mul2 hw (ndvd_pow hw (by decide : Nat.Prime 3) (by omega))
      (ndvd_pow hw h5 (by omega))
  have hpow : ∑ d ∈ (81 : ℕ).divisors, d = 121 := by
    rw [show (81 : ℕ) = 3^4 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
    decide
  rw [seed, seedSum, sig_mul_pow hw hnw j, sig_mul_pow (A := 81) h5 (by decide) i, hpow]

private lemma seed_free {w p : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (hp : p.Prime)
    (hl : w < p) (i j : ℕ) : ¬ p ∣ seed i w j := by
  unfold seed
  rw [show (81 : ℕ) = 3^4 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 5) (by omega)))
    (ndvd_pow hp hw (by omega))

private lemma first_sum {w k : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w)
    (hk : k.Prime) (hk0 : w < k) (i j b : ℕ) :
    ∑ d ∈ (first i w j k b).divisors, d = firstSum i w j k b := by
  change ∑ d ∈ (seed i w j * k^b).divisors, d = seedSum i w j * sigmaPE k b
  rw [sig_mul_pow hk (seed_free hw hw0 hk hk0 i j) b, seed_sum hw hw0]

private lemma start_covered {i w j : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (hmem : w ∈ choices)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (ht : trial i w j = true) :
    Covered w (seed i w j) (seedSum i w j) := by
  have hs := seed_sum hw hw0 i j
  have hp := pp_of_baseOK hs ht
  have hd : 405*w ∣ seed i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81) (dvd_pow_self 5 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hpos : 0 < seed i w j := by unfold seed; positivity
  exact ⟨(Nat.mul_le_mul_left 405 hw0).trans (Nat.le_of_dvd hpos hd),hmem,hd,hs,hp.1,hp.2⟩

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

private def afterQ (t q A S : ℕ) : Bool :=
  let l := max 23 (q+2)
  below A S 2 l || cut A S t 2 l

-- The actual fourth and fifth primes determine a residue class.
-- Splitting these computations keeps each kernel evaluation small.
private def parts (w i : ℕ) : ℕ :=
  if w = 13 ∧ i = 2 then 20 else
  if w = 23 ∧ i = 2 then 8 else
  if w = 31 ∧ i = 4 then 8 else
  if w = 17 ∧ i = 2 then 6 else
  if w = 37 ∧ i = 2 then 6 else
  if w = 29 ∧ i = 2 then 6 else
  if w = 37 ∧ i = 4 then 4 else
  if w = 43 ∧ i = 2 then 4 else
  if w = 41 ∧ i = 2 then 4 else
  if w = 43 ∧ i = 4 then 4 else
  1

private lemma parts_pos (w i : ℕ) : 0 < parts w i := by
  unfold parts
  split_ifs <;> decide

private def afterP (w i z k t p A S : ℕ) : Bool :=
  let l := max 19 (p+2)
  (k+p/2) % parts w i != z || cut A S t 3 l || expand A S 3 l (afterQ t)

private def row (w i z k A S : ℕ) : Bool :=
  let l := max 17 (k+2)
  (holes w).all (fun t => cut A S t 4 l || expand A S 4 l (afterP w i z k t))

private def startRow (i w j z : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  decide (10^21 ≤ A * (13*17*19*23*29)) ||
    decide (2*A ≤ S ∨ 10^21 ≤ A*(w+2)^5) || below A S 5 (w+2) ||
    expand A S 5 (max 13 (w+2)) (row w i z)

private def sectionRow (w i z : ℕ) : Bool :=
  scan (fun j => startRow i w (j+1) z) 11

private def rowsFor (w i : ℕ) : Bool :=
  scan (sectionRow w i) (parts w i)


private def initial (w i j : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  decide (10^21 ≤ A * (13*17*19*23*29)) ||
    decide (2*A ≤ S ∨ 10^21 ≤ A*(w+2)^5) || below A S 5 (w+2) ||
    (outside A S 5 ((A-300)/5+1) && trial i w j)

private def seedsFor (w i : ℕ) : Bool :=
  scan (fun j => initial w i (j+1)) 11

private def seedBlock (w : ℕ) : Bool :=
  scan (fun i => seedsFor w (i+1)) 16

private def searchBlock (w : ℕ) : Bool :=
  scan (fun i => rowsFor w (i+1)) 16

private lemma scan_intro {f : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → f i = true) :
    scan f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, Bool.and_eq_true]
    exact ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

-- Separate kernel declarations keep the interval computations independent.

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_1 : seedsFor 11 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_2 : seedsFor 11 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_3 : seedsFor 11 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_4 : seedsFor 11 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_5 : seedsFor 11 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_6 : seedsFor 11 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_7 : seedsFor 11 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_8 : seedsFor 11 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_9 : seedsFor 11 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_10 : seedsFor 11 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_11 : seedsFor 11 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_12 : seedsFor 11 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_13 : seedsFor 11 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_14 : seedsFor 11 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_15 : seedsFor 11 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor11_16 : seedsFor 11 16 = true := by decide +kernel

private lemma seedBlock11 : seedBlock 11 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor11_1
  · exact seedsFor11_2
  · exact seedsFor11_3
  · exact seedsFor11_4
  · exact seedsFor11_5
  · exact seedsFor11_6
  · exact seedsFor11_7
  · exact seedsFor11_8
  · exact seedsFor11_9
  · exact seedsFor11_10
  · exact seedsFor11_11
  · exact seedsFor11_12
  · exact seedsFor11_13
  · exact seedsFor11_14
  · exact seedsFor11_15
  · exact seedsFor11_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_1 : seedsFor 13 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_2 : seedsFor 13 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_3 : seedsFor 13 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_4 : seedsFor 13 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_5 : seedsFor 13 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_6 : seedsFor 13 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_7 : seedsFor 13 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_8 : seedsFor 13 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_9 : seedsFor 13 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_10 : seedsFor 13 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_11 : seedsFor 13 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_12 : seedsFor 13 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_13 : seedsFor 13 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_14 : seedsFor 13 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_15 : seedsFor 13 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor13_16 : seedsFor 13 16 = true := by decide +kernel

private lemma seedBlock13 : seedBlock 13 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor13_1
  · exact seedsFor13_2
  · exact seedsFor13_3
  · exact seedsFor13_4
  · exact seedsFor13_5
  · exact seedsFor13_6
  · exact seedsFor13_7
  · exact seedsFor13_8
  · exact seedsFor13_9
  · exact seedsFor13_10
  · exact seedsFor13_11
  · exact seedsFor13_12
  · exact seedsFor13_13
  · exact seedsFor13_14
  · exact seedsFor13_15
  · exact seedsFor13_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_1 : seedsFor 17 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_2 : seedsFor 17 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_3 : seedsFor 17 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_4 : seedsFor 17 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_5 : seedsFor 17 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_6 : seedsFor 17 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_7 : seedsFor 17 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_8 : seedsFor 17 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_9 : seedsFor 17 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_10 : seedsFor 17 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_11 : seedsFor 17 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_12 : seedsFor 17 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_13 : seedsFor 17 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_14 : seedsFor 17 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_15 : seedsFor 17 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor17_16 : seedsFor 17 16 = true := by decide +kernel

private lemma seedBlock17 : seedBlock 17 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor17_1
  · exact seedsFor17_2
  · exact seedsFor17_3
  · exact seedsFor17_4
  · exact seedsFor17_5
  · exact seedsFor17_6
  · exact seedsFor17_7
  · exact seedsFor17_8
  · exact seedsFor17_9
  · exact seedsFor17_10
  · exact seedsFor17_11
  · exact seedsFor17_12
  · exact seedsFor17_13
  · exact seedsFor17_14
  · exact seedsFor17_15
  · exact seedsFor17_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_1 : seedsFor 19 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_2 : seedsFor 19 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_3 : seedsFor 19 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_4 : seedsFor 19 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_5 : seedsFor 19 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_6 : seedsFor 19 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_7 : seedsFor 19 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_8 : seedsFor 19 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_9 : seedsFor 19 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_10 : seedsFor 19 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_11 : seedsFor 19 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_12 : seedsFor 19 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_13 : seedsFor 19 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_14 : seedsFor 19 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_15 : seedsFor 19 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor19_16 : seedsFor 19 16 = true := by decide +kernel

private lemma seedBlock19 : seedBlock 19 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor19_1
  · exact seedsFor19_2
  · exact seedsFor19_3
  · exact seedsFor19_4
  · exact seedsFor19_5
  · exact seedsFor19_6
  · exact seedsFor19_7
  · exact seedsFor19_8
  · exact seedsFor19_9
  · exact seedsFor19_10
  · exact seedsFor19_11
  · exact seedsFor19_12
  · exact seedsFor19_13
  · exact seedsFor19_14
  · exact seedsFor19_15
  · exact seedsFor19_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_1 : seedsFor 23 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_2 : seedsFor 23 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_3 : seedsFor 23 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_4 : seedsFor 23 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_5 : seedsFor 23 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_6 : seedsFor 23 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_7 : seedsFor 23 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_8 : seedsFor 23 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_9 : seedsFor 23 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_10 : seedsFor 23 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_11 : seedsFor 23 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_12 : seedsFor 23 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_13 : seedsFor 23 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_14 : seedsFor 23 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_15 : seedsFor 23 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor23_16 : seedsFor 23 16 = true := by decide +kernel

private lemma seedBlock23 : seedBlock 23 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor23_1
  · exact seedsFor23_2
  · exact seedsFor23_3
  · exact seedsFor23_4
  · exact seedsFor23_5
  · exact seedsFor23_6
  · exact seedsFor23_7
  · exact seedsFor23_8
  · exact seedsFor23_9
  · exact seedsFor23_10
  · exact seedsFor23_11
  · exact seedsFor23_12
  · exact seedsFor23_13
  · exact seedsFor23_14
  · exact seedsFor23_15
  · exact seedsFor23_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_1 : seedsFor 29 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_2 : seedsFor 29 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_3 : seedsFor 29 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_4 : seedsFor 29 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_5 : seedsFor 29 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_6 : seedsFor 29 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_7 : seedsFor 29 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_8 : seedsFor 29 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_9 : seedsFor 29 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_10 : seedsFor 29 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_11 : seedsFor 29 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_12 : seedsFor 29 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_13 : seedsFor 29 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_14 : seedsFor 29 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_15 : seedsFor 29 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor29_16 : seedsFor 29 16 = true := by decide +kernel

private lemma seedBlock29 : seedBlock 29 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor29_1
  · exact seedsFor29_2
  · exact seedsFor29_3
  · exact seedsFor29_4
  · exact seedsFor29_5
  · exact seedsFor29_6
  · exact seedsFor29_7
  · exact seedsFor29_8
  · exact seedsFor29_9
  · exact seedsFor29_10
  · exact seedsFor29_11
  · exact seedsFor29_12
  · exact seedsFor29_13
  · exact seedsFor29_14
  · exact seedsFor29_15
  · exact seedsFor29_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_1 : seedsFor 31 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_2 : seedsFor 31 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_3 : seedsFor 31 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_4 : seedsFor 31 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_5 : seedsFor 31 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_6 : seedsFor 31 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_7 : seedsFor 31 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_8 : seedsFor 31 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_9 : seedsFor 31 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_10 : seedsFor 31 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_11 : seedsFor 31 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_12 : seedsFor 31 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_13 : seedsFor 31 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_14 : seedsFor 31 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_15 : seedsFor 31 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor31_16 : seedsFor 31 16 = true := by decide +kernel

private lemma seedBlock31 : seedBlock 31 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor31_1
  · exact seedsFor31_2
  · exact seedsFor31_3
  · exact seedsFor31_4
  · exact seedsFor31_5
  · exact seedsFor31_6
  · exact seedsFor31_7
  · exact seedsFor31_8
  · exact seedsFor31_9
  · exact seedsFor31_10
  · exact seedsFor31_11
  · exact seedsFor31_12
  · exact seedsFor31_13
  · exact seedsFor31_14
  · exact seedsFor31_15
  · exact seedsFor31_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_1 : seedsFor 37 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_2 : seedsFor 37 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_3 : seedsFor 37 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_4 : seedsFor 37 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_5 : seedsFor 37 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_6 : seedsFor 37 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_7 : seedsFor 37 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_8 : seedsFor 37 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_9 : seedsFor 37 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_10 : seedsFor 37 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_11 : seedsFor 37 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_12 : seedsFor 37 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_13 : seedsFor 37 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_14 : seedsFor 37 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_15 : seedsFor 37 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor37_16 : seedsFor 37 16 = true := by decide +kernel

private lemma seedBlock37 : seedBlock 37 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor37_1
  · exact seedsFor37_2
  · exact seedsFor37_3
  · exact seedsFor37_4
  · exact seedsFor37_5
  · exact seedsFor37_6
  · exact seedsFor37_7
  · exact seedsFor37_8
  · exact seedsFor37_9
  · exact seedsFor37_10
  · exact seedsFor37_11
  · exact seedsFor37_12
  · exact seedsFor37_13
  · exact seedsFor37_14
  · exact seedsFor37_15
  · exact seedsFor37_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_1 : seedsFor 41 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_2 : seedsFor 41 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_3 : seedsFor 41 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_4 : seedsFor 41 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_5 : seedsFor 41 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_6 : seedsFor 41 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_7 : seedsFor 41 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_8 : seedsFor 41 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_9 : seedsFor 41 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_10 : seedsFor 41 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_11 : seedsFor 41 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_12 : seedsFor 41 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_13 : seedsFor 41 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_14 : seedsFor 41 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_15 : seedsFor 41 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor41_16 : seedsFor 41 16 = true := by decide +kernel

private lemma seedBlock41 : seedBlock 41 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor41_1
  · exact seedsFor41_2
  · exact seedsFor41_3
  · exact seedsFor41_4
  · exact seedsFor41_5
  · exact seedsFor41_6
  · exact seedsFor41_7
  · exact seedsFor41_8
  · exact seedsFor41_9
  · exact seedsFor41_10
  · exact seedsFor41_11
  · exact seedsFor41_12
  · exact seedsFor41_13
  · exact seedsFor41_14
  · exact seedsFor41_15
  · exact seedsFor41_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_1 : seedsFor 43 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_2 : seedsFor 43 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_3 : seedsFor 43 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_4 : seedsFor 43 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_5 : seedsFor 43 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_6 : seedsFor 43 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_7 : seedsFor 43 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_8 : seedsFor 43 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_9 : seedsFor 43 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_10 : seedsFor 43 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_11 : seedsFor 43 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_12 : seedsFor 43 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_13 : seedsFor 43 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_14 : seedsFor 43 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_15 : seedsFor 43 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor43_16 : seedsFor 43 16 = true := by decide +kernel

private lemma seedBlock43 : seedBlock 43 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor43_1
  · exact seedsFor43_2
  · exact seedsFor43_3
  · exact seedsFor43_4
  · exact seedsFor43_5
  · exact seedsFor43_6
  · exact seedsFor43_7
  · exact seedsFor43_8
  · exact seedsFor43_9
  · exact seedsFor43_10
  · exact seedsFor43_11
  · exact seedsFor43_12
  · exact seedsFor43_13
  · exact seedsFor43_14
  · exact seedsFor43_15
  · exact seedsFor43_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_1 : seedsFor 47 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_2 : seedsFor 47 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_3 : seedsFor 47 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_4 : seedsFor 47 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_5 : seedsFor 47 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_6 : seedsFor 47 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_7 : seedsFor 47 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_8 : seedsFor 47 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_9 : seedsFor 47 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_10 : seedsFor 47 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_11 : seedsFor 47 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_12 : seedsFor 47 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_13 : seedsFor 47 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_14 : seedsFor 47 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_15 : seedsFor 47 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor47_16 : seedsFor 47 16 = true := by decide +kernel

private lemma seedBlock47 : seedBlock 47 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor47_1
  · exact seedsFor47_2
  · exact seedsFor47_3
  · exact seedsFor47_4
  · exact seedsFor47_5
  · exact seedsFor47_6
  · exact seedsFor47_7
  · exact seedsFor47_8
  · exact seedsFor47_9
  · exact seedsFor47_10
  · exact seedsFor47_11
  · exact seedsFor47_12
  · exact seedsFor47_13
  · exact seedsFor47_14
  · exact seedsFor47_15
  · exact seedsFor47_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_1 : seedsFor 53 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_2 : seedsFor 53 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_3 : seedsFor 53 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_4 : seedsFor 53 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_5 : seedsFor 53 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_6 : seedsFor 53 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_7 : seedsFor 53 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_8 : seedsFor 53 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_9 : seedsFor 53 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_10 : seedsFor 53 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_11 : seedsFor 53 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_12 : seedsFor 53 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_13 : seedsFor 53 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_14 : seedsFor 53 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_15 : seedsFor 53 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor53_16 : seedsFor 53 16 = true := by decide +kernel

private lemma seedBlock53 : seedBlock 53 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor53_1
  · exact seedsFor53_2
  · exact seedsFor53_3
  · exact seedsFor53_4
  · exact seedsFor53_5
  · exact seedsFor53_6
  · exact seedsFor53_7
  · exact seedsFor53_8
  · exact seedsFor53_9
  · exact seedsFor53_10
  · exact seedsFor53_11
  · exact seedsFor53_12
  · exact seedsFor53_13
  · exact seedsFor53_14
  · exact seedsFor53_15
  · exact seedsFor53_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_1 : seedsFor 59 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_2 : seedsFor 59 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_3 : seedsFor 59 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_4 : seedsFor 59 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_5 : seedsFor 59 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_6 : seedsFor 59 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_7 : seedsFor 59 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_8 : seedsFor 59 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_9 : seedsFor 59 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_10 : seedsFor 59 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_11 : seedsFor 59 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_12 : seedsFor 59 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_13 : seedsFor 59 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_14 : seedsFor 59 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_15 : seedsFor 59 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor59_16 : seedsFor 59 16 = true := by decide +kernel

private lemma seedBlock59 : seedBlock 59 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor59_1
  · exact seedsFor59_2
  · exact seedsFor59_3
  · exact seedsFor59_4
  · exact seedsFor59_5
  · exact seedsFor59_6
  · exact seedsFor59_7
  · exact seedsFor59_8
  · exact seedsFor59_9
  · exact seedsFor59_10
  · exact seedsFor59_11
  · exact seedsFor59_12
  · exact seedsFor59_13
  · exact seedsFor59_14
  · exact seedsFor59_15
  · exact seedsFor59_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_1 : seedsFor 61 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_2 : seedsFor 61 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_3 : seedsFor 61 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_4 : seedsFor 61 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_5 : seedsFor 61 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_6 : seedsFor 61 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_7 : seedsFor 61 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_8 : seedsFor 61 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_9 : seedsFor 61 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_10 : seedsFor 61 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_11 : seedsFor 61 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_12 : seedsFor 61 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_13 : seedsFor 61 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_14 : seedsFor 61 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_15 : seedsFor 61 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor61_16 : seedsFor 61 16 = true := by decide +kernel

private lemma seedBlock61 : seedBlock 61 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor61_1
  · exact seedsFor61_2
  · exact seedsFor61_3
  · exact seedsFor61_4
  · exact seedsFor61_5
  · exact seedsFor61_6
  · exact seedsFor61_7
  · exact seedsFor61_8
  · exact seedsFor61_9
  · exact seedsFor61_10
  · exact seedsFor61_11
  · exact seedsFor61_12
  · exact seedsFor61_13
  · exact seedsFor61_14
  · exact seedsFor61_15
  · exact seedsFor61_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_1 : seedsFor 67 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_2 : seedsFor 67 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_3 : seedsFor 67 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_4 : seedsFor 67 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_5 : seedsFor 67 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_6 : seedsFor 67 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_7 : seedsFor 67 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_8 : seedsFor 67 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_9 : seedsFor 67 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_10 : seedsFor 67 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_11 : seedsFor 67 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_12 : seedsFor 67 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_13 : seedsFor 67 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_14 : seedsFor 67 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_15 : seedsFor 67 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor67_16 : seedsFor 67 16 = true := by decide +kernel

private lemma seedBlock67 : seedBlock 67 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor67_1
  · exact seedsFor67_2
  · exact seedsFor67_3
  · exact seedsFor67_4
  · exact seedsFor67_5
  · exact seedsFor67_6
  · exact seedsFor67_7
  · exact seedsFor67_8
  · exact seedsFor67_9
  · exact seedsFor67_10
  · exact seedsFor67_11
  · exact seedsFor67_12
  · exact seedsFor67_13
  · exact seedsFor67_14
  · exact seedsFor67_15
  · exact seedsFor67_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_1 : seedsFor 71 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_2 : seedsFor 71 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_3 : seedsFor 71 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_4 : seedsFor 71 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_5 : seedsFor 71 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_6 : seedsFor 71 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_7 : seedsFor 71 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_8 : seedsFor 71 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_9 : seedsFor 71 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_10 : seedsFor 71 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_11 : seedsFor 71 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_12 : seedsFor 71 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_13 : seedsFor 71 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_14 : seedsFor 71 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_15 : seedsFor 71 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor71_16 : seedsFor 71 16 = true := by decide +kernel

private lemma seedBlock71 : seedBlock 71 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor71_1
  · exact seedsFor71_2
  · exact seedsFor71_3
  · exact seedsFor71_4
  · exact seedsFor71_5
  · exact seedsFor71_6
  · exact seedsFor71_7
  · exact seedsFor71_8
  · exact seedsFor71_9
  · exact seedsFor71_10
  · exact seedsFor71_11
  · exact seedsFor71_12
  · exact seedsFor71_13
  · exact seedsFor71_14
  · exact seedsFor71_15
  · exact seedsFor71_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_1 : seedsFor 73 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_2 : seedsFor 73 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_3 : seedsFor 73 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_4 : seedsFor 73 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_5 : seedsFor 73 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_6 : seedsFor 73 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_7 : seedsFor 73 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_8 : seedsFor 73 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_9 : seedsFor 73 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_10 : seedsFor 73 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_11 : seedsFor 73 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_12 : seedsFor 73 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_13 : seedsFor 73 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_14 : seedsFor 73 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_15 : seedsFor 73 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor73_16 : seedsFor 73 16 = true := by decide +kernel

private lemma seedBlock73 : seedBlock 73 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor73_1
  · exact seedsFor73_2
  · exact seedsFor73_3
  · exact seedsFor73_4
  · exact seedsFor73_5
  · exact seedsFor73_6
  · exact seedsFor73_7
  · exact seedsFor73_8
  · exact seedsFor73_9
  · exact seedsFor73_10
  · exact seedsFor73_11
  · exact seedsFor73_12
  · exact seedsFor73_13
  · exact seedsFor73_14
  · exact seedsFor73_15
  · exact seedsFor73_16

private lemma seedBlock_ok {w : ℕ} (hm : w ∈ choices) : seedBlock w = true := by
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedBlock11
  · exact seedBlock13
  · exact seedBlock17
  · exact seedBlock19
  · exact seedBlock23
  · exact seedBlock29
  · exact seedBlock31
  · exact seedBlock37
  · exact seedBlock41
  · exact seedBlock43
  · exact seedBlock47
  · exact seedBlock53
  · exact seedBlock59
  · exact seedBlock61
  · exact seedBlock67
  · exact seedBlock71
  · exact seedBlock73

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_1 : rowsFor 11 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_2 : rowsFor 11 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_3 : rowsFor 11 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_4 : rowsFor 11 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_5 : rowsFor 11 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_6 : rowsFor 11 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_7 : rowsFor 11 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_8 : rowsFor 11 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_9 : rowsFor 11 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_10 : rowsFor 11 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_11 : rowsFor 11 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_12 : rowsFor 11 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_13 : rowsFor 11 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_14 : rowsFor 11 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_15 : rowsFor 11 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor11_16 : rowsFor 11 16 = true := by decide +kernel

private lemma searchBlock11 : searchBlock 11 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor11_1
  · exact rowsFor11_2
  · exact rowsFor11_3
  · exact rowsFor11_4
  · exact rowsFor11_5
  · exact rowsFor11_6
  · exact rowsFor11_7
  · exact rowsFor11_8
  · exact rowsFor11_9
  · exact rowsFor11_10
  · exact rowsFor11_11
  · exact rowsFor11_12
  · exact rowsFor11_13
  · exact rowsFor11_14
  · exact rowsFor11_15
  · exact rowsFor11_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_1 : rowsFor 13 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_0 : sectionRow 13 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_1 : sectionRow 13 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_2 : sectionRow 13 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_3 : sectionRow 13 2 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_4 : sectionRow 13 2 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_5 : sectionRow 13 2 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_6 : sectionRow 13 2 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_7 : sectionRow 13 2 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_8 : sectionRow 13 2 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_9 : sectionRow 13 2 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_10 : sectionRow 13 2 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_11 : sectionRow 13 2 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_12 : sectionRow 13 2 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_13 : sectionRow 13 2 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_14 : sectionRow 13 2 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_15 : sectionRow 13 2 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_16 : sectionRow 13 2 16 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_17 : sectionRow 13 2 17 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_18 : sectionRow 13 2 18 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part13_2_19 : sectionRow 13 2 19 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor13_2 : rowsFor 13 2 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 20 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part13_2_0
  · exact part13_2_1
  · exact part13_2_2
  · exact part13_2_3
  · exact part13_2_4
  · exact part13_2_5
  · exact part13_2_6
  · exact part13_2_7
  · exact part13_2_8
  · exact part13_2_9
  · exact part13_2_10
  · exact part13_2_11
  · exact part13_2_12
  · exact part13_2_13
  · exact part13_2_14
  · exact part13_2_15
  · exact part13_2_16
  · exact part13_2_17
  · exact part13_2_18
  · exact part13_2_19


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_3 : rowsFor 13 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_4 : rowsFor 13 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_5 : rowsFor 13 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_6 : rowsFor 13 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_7 : rowsFor 13 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_8 : rowsFor 13 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_9 : rowsFor 13 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_10 : rowsFor 13 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_11 : rowsFor 13 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_12 : rowsFor 13 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_13 : rowsFor 13 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_14 : rowsFor 13 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_15 : rowsFor 13 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_16 : rowsFor 13 16 = true := by decide +kernel

private lemma searchBlock13 : searchBlock 13 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor13_1
  · exact rowsFor13_2
  · exact rowsFor13_3
  · exact rowsFor13_4
  · exact rowsFor13_5
  · exact rowsFor13_6
  · exact rowsFor13_7
  · exact rowsFor13_8
  · exact rowsFor13_9
  · exact rowsFor13_10
  · exact rowsFor13_11
  · exact rowsFor13_12
  · exact rowsFor13_13
  · exact rowsFor13_14
  · exact rowsFor13_15
  · exact rowsFor13_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_1 : rowsFor 17 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part17_2_0 : sectionRow 17 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part17_2_1 : sectionRow 17 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part17_2_2 : sectionRow 17 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part17_2_3 : sectionRow 17 2 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part17_2_4 : sectionRow 17 2 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part17_2_5 : sectionRow 17 2 5 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor17_2 : rowsFor 17 2 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 6 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact part17_2_0
  · exact part17_2_1
  · exact part17_2_2
  · exact part17_2_3
  · exact part17_2_4
  · exact part17_2_5


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_3 : rowsFor 17 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_4 : rowsFor 17 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_5 : rowsFor 17 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_6 : rowsFor 17 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_7 : rowsFor 17 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_8 : rowsFor 17 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_9 : rowsFor 17 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_10 : rowsFor 17 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_11 : rowsFor 17 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_12 : rowsFor 17 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_13 : rowsFor 17 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_14 : rowsFor 17 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_15 : rowsFor 17 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_16 : rowsFor 17 16 = true := by decide +kernel

private lemma searchBlock17 : searchBlock 17 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor17_1
  · exact rowsFor17_2
  · exact rowsFor17_3
  · exact rowsFor17_4
  · exact rowsFor17_5
  · exact rowsFor17_6
  · exact rowsFor17_7
  · exact rowsFor17_8
  · exact rowsFor17_9
  · exact rowsFor17_10
  · exact rowsFor17_11
  · exact rowsFor17_12
  · exact rowsFor17_13
  · exact rowsFor17_14
  · exact rowsFor17_15
  · exact rowsFor17_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_1 : rowsFor 19 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_2 : rowsFor 19 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_3 : rowsFor 19 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_4 : rowsFor 19 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_5 : rowsFor 19 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_6 : rowsFor 19 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_7 : rowsFor 19 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_8 : rowsFor 19 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_9 : rowsFor 19 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_10 : rowsFor 19 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_11 : rowsFor 19 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_12 : rowsFor 19 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_13 : rowsFor 19 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_14 : rowsFor 19 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_15 : rowsFor 19 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor19_16 : rowsFor 19 16 = true := by decide +kernel

private lemma searchBlock19 : searchBlock 19 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor19_1
  · exact rowsFor19_2
  · exact rowsFor19_3
  · exact rowsFor19_4
  · exact rowsFor19_5
  · exact rowsFor19_6
  · exact rowsFor19_7
  · exact rowsFor19_8
  · exact rowsFor19_9
  · exact rowsFor19_10
  · exact rowsFor19_11
  · exact rowsFor19_12
  · exact rowsFor19_13
  · exact rowsFor19_14
  · exact rowsFor19_15
  · exact rowsFor19_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_1 : rowsFor 23 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part23_2_0 : sectionRow 23 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part23_2_1 : sectionRow 23 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part23_2_2 : sectionRow 23 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part23_2_3 : sectionRow 23 2 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part23_2_4 : sectionRow 23 2 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part23_2_5 : sectionRow 23 2 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part23_2_6 : sectionRow 23 2 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part23_2_7 : sectionRow 23 2 7 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor23_2 : rowsFor 23 2 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 8 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part23_2_0
  · exact part23_2_1
  · exact part23_2_2
  · exact part23_2_3
  · exact part23_2_4
  · exact part23_2_5
  · exact part23_2_6
  · exact part23_2_7


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_3 : rowsFor 23 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_4 : rowsFor 23 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_5 : rowsFor 23 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_6 : rowsFor 23 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_7 : rowsFor 23 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_8 : rowsFor 23 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_9 : rowsFor 23 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_10 : rowsFor 23 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_11 : rowsFor 23 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_12 : rowsFor 23 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_13 : rowsFor 23 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_14 : rowsFor 23 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_15 : rowsFor 23 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor23_16 : rowsFor 23 16 = true := by decide +kernel

private lemma searchBlock23 : searchBlock 23 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor23_1
  · exact rowsFor23_2
  · exact rowsFor23_3
  · exact rowsFor23_4
  · exact rowsFor23_5
  · exact rowsFor23_6
  · exact rowsFor23_7
  · exact rowsFor23_8
  · exact rowsFor23_9
  · exact rowsFor23_10
  · exact rowsFor23_11
  · exact rowsFor23_12
  · exact rowsFor23_13
  · exact rowsFor23_14
  · exact rowsFor23_15
  · exact rowsFor23_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_1 : rowsFor 29 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part29_2_0 : sectionRow 29 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part29_2_1 : sectionRow 29 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part29_2_2 : sectionRow 29 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part29_2_3 : sectionRow 29 2 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part29_2_4 : sectionRow 29 2 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part29_2_5 : sectionRow 29 2 5 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor29_2 : rowsFor 29 2 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 6 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact part29_2_0
  · exact part29_2_1
  · exact part29_2_2
  · exact part29_2_3
  · exact part29_2_4
  · exact part29_2_5


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_3 : rowsFor 29 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_4 : rowsFor 29 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_5 : rowsFor 29 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_6 : rowsFor 29 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_7 : rowsFor 29 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_8 : rowsFor 29 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_9 : rowsFor 29 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_10 : rowsFor 29 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_11 : rowsFor 29 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_12 : rowsFor 29 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_13 : rowsFor 29 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_14 : rowsFor 29 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_15 : rowsFor 29 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor29_16 : rowsFor 29 16 = true := by decide +kernel

private lemma searchBlock29 : searchBlock 29 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor29_1
  · exact rowsFor29_2
  · exact rowsFor29_3
  · exact rowsFor29_4
  · exact rowsFor29_5
  · exact rowsFor29_6
  · exact rowsFor29_7
  · exact rowsFor29_8
  · exact rowsFor29_9
  · exact rowsFor29_10
  · exact rowsFor29_11
  · exact rowsFor29_12
  · exact rowsFor29_13
  · exact rowsFor29_14
  · exact rowsFor29_15
  · exact rowsFor29_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_1 : rowsFor 31 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_2 : rowsFor 31 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_3 : rowsFor 31 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part31_4_0 : sectionRow 31 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part31_4_1 : sectionRow 31 4 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part31_4_2 : sectionRow 31 4 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part31_4_3 : sectionRow 31 4 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part31_4_4 : sectionRow 31 4 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part31_4_5 : sectionRow 31 4 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part31_4_6 : sectionRow 31 4 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part31_4_7 : sectionRow 31 4 7 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor31_4 : rowsFor 31 4 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 8 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part31_4_0
  · exact part31_4_1
  · exact part31_4_2
  · exact part31_4_3
  · exact part31_4_4
  · exact part31_4_5
  · exact part31_4_6
  · exact part31_4_7


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_5 : rowsFor 31 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_6 : rowsFor 31 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_7 : rowsFor 31 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_8 : rowsFor 31 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_9 : rowsFor 31 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_10 : rowsFor 31 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_11 : rowsFor 31 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_12 : rowsFor 31 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_13 : rowsFor 31 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_14 : rowsFor 31 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_15 : rowsFor 31 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor31_16 : rowsFor 31 16 = true := by decide +kernel

private lemma searchBlock31 : searchBlock 31 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor31_1
  · exact rowsFor31_2
  · exact rowsFor31_3
  · exact rowsFor31_4
  · exact rowsFor31_5
  · exact rowsFor31_6
  · exact rowsFor31_7
  · exact rowsFor31_8
  · exact rowsFor31_9
  · exact rowsFor31_10
  · exact rowsFor31_11
  · exact rowsFor31_12
  · exact rowsFor31_13
  · exact rowsFor31_14
  · exact rowsFor31_15
  · exact rowsFor31_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_1 : rowsFor 37 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_2_0 : sectionRow 37 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_2_1 : sectionRow 37 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_2_2 : sectionRow 37 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_2_3 : sectionRow 37 2 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_2_4 : sectionRow 37 2 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_2_5 : sectionRow 37 2 5 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor37_2 : rowsFor 37 2 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 6 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact part37_2_0
  · exact part37_2_1
  · exact part37_2_2
  · exact part37_2_3
  · exact part37_2_4
  · exact part37_2_5


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_3 : rowsFor 37 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_4_0 : sectionRow 37 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_4_1 : sectionRow 37 4 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_4_2 : sectionRow 37 4 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part37_4_3 : sectionRow 37 4 3 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor37_4 : rowsFor 37 4 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 4 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · exact part37_4_0
  · exact part37_4_1
  · exact part37_4_2
  · exact part37_4_3


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_5 : rowsFor 37 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_6 : rowsFor 37 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_7 : rowsFor 37 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_8 : rowsFor 37 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_9 : rowsFor 37 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_10 : rowsFor 37 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_11 : rowsFor 37 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_12 : rowsFor 37 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_13 : rowsFor 37 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_14 : rowsFor 37 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_15 : rowsFor 37 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor37_16 : rowsFor 37 16 = true := by decide +kernel

private lemma searchBlock37 : searchBlock 37 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor37_1
  · exact rowsFor37_2
  · exact rowsFor37_3
  · exact rowsFor37_4
  · exact rowsFor37_5
  · exact rowsFor37_6
  · exact rowsFor37_7
  · exact rowsFor37_8
  · exact rowsFor37_9
  · exact rowsFor37_10
  · exact rowsFor37_11
  · exact rowsFor37_12
  · exact rowsFor37_13
  · exact rowsFor37_14
  · exact rowsFor37_15
  · exact rowsFor37_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_1 : rowsFor 41 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part41_2_0 : sectionRow 41 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part41_2_1 : sectionRow 41 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part41_2_2 : sectionRow 41 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part41_2_3 : sectionRow 41 2 3 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor41_2 : rowsFor 41 2 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 4 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · exact part41_2_0
  · exact part41_2_1
  · exact part41_2_2
  · exact part41_2_3


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_3 : rowsFor 41 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_4 : rowsFor 41 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_5 : rowsFor 41 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_6 : rowsFor 41 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_7 : rowsFor 41 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_8 : rowsFor 41 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_9 : rowsFor 41 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_10 : rowsFor 41 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_11 : rowsFor 41 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_12 : rowsFor 41 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_13 : rowsFor 41 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_14 : rowsFor 41 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_15 : rowsFor 41 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor41_16 : rowsFor 41 16 = true := by decide +kernel

private lemma searchBlock41 : searchBlock 41 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor41_1
  · exact rowsFor41_2
  · exact rowsFor41_3
  · exact rowsFor41_4
  · exact rowsFor41_5
  · exact rowsFor41_6
  · exact rowsFor41_7
  · exact rowsFor41_8
  · exact rowsFor41_9
  · exact rowsFor41_10
  · exact rowsFor41_11
  · exact rowsFor41_12
  · exact rowsFor41_13
  · exact rowsFor41_14
  · exact rowsFor41_15
  · exact rowsFor41_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_1 : rowsFor 43 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part43_2_0 : sectionRow 43 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part43_2_1 : sectionRow 43 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part43_2_2 : sectionRow 43 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part43_2_3 : sectionRow 43 2 3 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor43_2 : rowsFor 43 2 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 4 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · exact part43_2_0
  · exact part43_2_1
  · exact part43_2_2
  · exact part43_2_3


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_3 : rowsFor 43 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part43_4_0 : sectionRow 43 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part43_4_1 : sectionRow 43 4 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part43_4_2 : sectionRow 43 4 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 48000000 in
private lemma part43_4_3 : sectionRow 43 4 3 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma rowsFor43_4 : rowsFor 43 4 = true := by
  unfold rowsFor
  apply scan_intro
  intro r hr
  change r < 4 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · exact part43_4_0
  · exact part43_4_1
  · exact part43_4_2
  · exact part43_4_3


set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_5 : rowsFor 43 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_6 : rowsFor 43 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_7 : rowsFor 43 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_8 : rowsFor 43 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_9 : rowsFor 43 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_10 : rowsFor 43 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_11 : rowsFor 43 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_12 : rowsFor 43 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_13 : rowsFor 43 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_14 : rowsFor 43 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_15 : rowsFor 43 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor43_16 : rowsFor 43 16 = true := by decide +kernel

private lemma searchBlock43 : searchBlock 43 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor43_1
  · exact rowsFor43_2
  · exact rowsFor43_3
  · exact rowsFor43_4
  · exact rowsFor43_5
  · exact rowsFor43_6
  · exact rowsFor43_7
  · exact rowsFor43_8
  · exact rowsFor43_9
  · exact rowsFor43_10
  · exact rowsFor43_11
  · exact rowsFor43_12
  · exact rowsFor43_13
  · exact rowsFor43_14
  · exact rowsFor43_15
  · exact rowsFor43_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_1 : rowsFor 47 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_2 : rowsFor 47 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_3 : rowsFor 47 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_4 : rowsFor 47 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_5 : rowsFor 47 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_6 : rowsFor 47 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_7 : rowsFor 47 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_8 : rowsFor 47 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_9 : rowsFor 47 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_10 : rowsFor 47 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_11 : rowsFor 47 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_12 : rowsFor 47 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_13 : rowsFor 47 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_14 : rowsFor 47 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_15 : rowsFor 47 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor47_16 : rowsFor 47 16 = true := by decide +kernel

private lemma searchBlock47 : searchBlock 47 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor47_1
  · exact rowsFor47_2
  · exact rowsFor47_3
  · exact rowsFor47_4
  · exact rowsFor47_5
  · exact rowsFor47_6
  · exact rowsFor47_7
  · exact rowsFor47_8
  · exact rowsFor47_9
  · exact rowsFor47_10
  · exact rowsFor47_11
  · exact rowsFor47_12
  · exact rowsFor47_13
  · exact rowsFor47_14
  · exact rowsFor47_15
  · exact rowsFor47_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_1 : rowsFor 53 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_2 : rowsFor 53 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_3 : rowsFor 53 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_4 : rowsFor 53 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_5 : rowsFor 53 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_6 : rowsFor 53 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_7 : rowsFor 53 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_8 : rowsFor 53 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_9 : rowsFor 53 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_10 : rowsFor 53 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_11 : rowsFor 53 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_12 : rowsFor 53 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_13 : rowsFor 53 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_14 : rowsFor 53 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_15 : rowsFor 53 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor53_16 : rowsFor 53 16 = true := by decide +kernel

private lemma searchBlock53 : searchBlock 53 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor53_1
  · exact rowsFor53_2
  · exact rowsFor53_3
  · exact rowsFor53_4
  · exact rowsFor53_5
  · exact rowsFor53_6
  · exact rowsFor53_7
  · exact rowsFor53_8
  · exact rowsFor53_9
  · exact rowsFor53_10
  · exact rowsFor53_11
  · exact rowsFor53_12
  · exact rowsFor53_13
  · exact rowsFor53_14
  · exact rowsFor53_15
  · exact rowsFor53_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_1 : rowsFor 59 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_2 : rowsFor 59 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_3 : rowsFor 59 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_4 : rowsFor 59 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_5 : rowsFor 59 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_6 : rowsFor 59 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_7 : rowsFor 59 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_8 : rowsFor 59 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_9 : rowsFor 59 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_10 : rowsFor 59 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_11 : rowsFor 59 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_12 : rowsFor 59 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_13 : rowsFor 59 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_14 : rowsFor 59 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_15 : rowsFor 59 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor59_16 : rowsFor 59 16 = true := by decide +kernel

private lemma searchBlock59 : searchBlock 59 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor59_1
  · exact rowsFor59_2
  · exact rowsFor59_3
  · exact rowsFor59_4
  · exact rowsFor59_5
  · exact rowsFor59_6
  · exact rowsFor59_7
  · exact rowsFor59_8
  · exact rowsFor59_9
  · exact rowsFor59_10
  · exact rowsFor59_11
  · exact rowsFor59_12
  · exact rowsFor59_13
  · exact rowsFor59_14
  · exact rowsFor59_15
  · exact rowsFor59_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_1 : rowsFor 61 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_2 : rowsFor 61 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_3 : rowsFor 61 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_4 : rowsFor 61 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_5 : rowsFor 61 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_6 : rowsFor 61 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_7 : rowsFor 61 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_8 : rowsFor 61 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_9 : rowsFor 61 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_10 : rowsFor 61 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_11 : rowsFor 61 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_12 : rowsFor 61 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_13 : rowsFor 61 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_14 : rowsFor 61 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_15 : rowsFor 61 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor61_16 : rowsFor 61 16 = true := by decide +kernel

private lemma searchBlock61 : searchBlock 61 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor61_1
  · exact rowsFor61_2
  · exact rowsFor61_3
  · exact rowsFor61_4
  · exact rowsFor61_5
  · exact rowsFor61_6
  · exact rowsFor61_7
  · exact rowsFor61_8
  · exact rowsFor61_9
  · exact rowsFor61_10
  · exact rowsFor61_11
  · exact rowsFor61_12
  · exact rowsFor61_13
  · exact rowsFor61_14
  · exact rowsFor61_15
  · exact rowsFor61_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_1 : rowsFor 67 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_2 : rowsFor 67 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_3 : rowsFor 67 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_4 : rowsFor 67 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_5 : rowsFor 67 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_6 : rowsFor 67 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_7 : rowsFor 67 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_8 : rowsFor 67 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_9 : rowsFor 67 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_10 : rowsFor 67 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_11 : rowsFor 67 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_12 : rowsFor 67 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_13 : rowsFor 67 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_14 : rowsFor 67 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_15 : rowsFor 67 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor67_16 : rowsFor 67 16 = true := by decide +kernel

private lemma searchBlock67 : searchBlock 67 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor67_1
  · exact rowsFor67_2
  · exact rowsFor67_3
  · exact rowsFor67_4
  · exact rowsFor67_5
  · exact rowsFor67_6
  · exact rowsFor67_7
  · exact rowsFor67_8
  · exact rowsFor67_9
  · exact rowsFor67_10
  · exact rowsFor67_11
  · exact rowsFor67_12
  · exact rowsFor67_13
  · exact rowsFor67_14
  · exact rowsFor67_15
  · exact rowsFor67_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_1 : rowsFor 71 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_2 : rowsFor 71 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_3 : rowsFor 71 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_4 : rowsFor 71 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_5 : rowsFor 71 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_6 : rowsFor 71 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_7 : rowsFor 71 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_8 : rowsFor 71 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_9 : rowsFor 71 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_10 : rowsFor 71 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_11 : rowsFor 71 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_12 : rowsFor 71 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_13 : rowsFor 71 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_14 : rowsFor 71 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_15 : rowsFor 71 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor71_16 : rowsFor 71 16 = true := by decide +kernel

private lemma searchBlock71 : searchBlock 71 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor71_1
  · exact rowsFor71_2
  · exact rowsFor71_3
  · exact rowsFor71_4
  · exact rowsFor71_5
  · exact rowsFor71_6
  · exact rowsFor71_7
  · exact rowsFor71_8
  · exact rowsFor71_9
  · exact rowsFor71_10
  · exact rowsFor71_11
  · exact rowsFor71_12
  · exact rowsFor71_13
  · exact rowsFor71_14
  · exact rowsFor71_15
  · exact rowsFor71_16

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_1 : rowsFor 73 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_2 : rowsFor 73 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_3 : rowsFor 73 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_4 : rowsFor 73 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_5 : rowsFor 73 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_6 : rowsFor 73 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_7 : rowsFor 73 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_8 : rowsFor 73 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_9 : rowsFor 73 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_10 : rowsFor 73 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_11 : rowsFor 73 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_12 : rowsFor 73 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_13 : rowsFor 73 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_14 : rowsFor 73 14 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_15 : rowsFor 73 15 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor73_16 : rowsFor 73 16 = true := by decide +kernel

private lemma searchBlock73 : searchBlock 73 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor73_1
  · exact rowsFor73_2
  · exact rowsFor73_3
  · exact rowsFor73_4
  · exact rowsFor73_5
  · exact rowsFor73_6
  · exact rowsFor73_7
  · exact rowsFor73_8
  · exact rowsFor73_9
  · exact rowsFor73_10
  · exact rowsFor73_11
  · exact rowsFor73_12
  · exact rowsFor73_13
  · exact rowsFor73_14
  · exact rowsFor73_15
  · exact rowsFor73_16

private lemma searchBlock_ok {w : ℕ} (hm : w ∈ choices) : searchBlock w = true := by
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact searchBlock11
  · exact searchBlock13
  · exact searchBlock17
  · exact searchBlock19
  · exact searchBlock23
  · exact searchBlock29
  · exact searchBlock31
  · exact searchBlock37
  · exact searchBlock41
  · exact searchBlock43
  · exact searchBlock47
  · exact searchBlock53
  · exact searchBlock59
  · exact searchBlock61
  · exact searchBlock67
  · exact searchBlock71
  · exact searchBlock73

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
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 4455) hA.lower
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
    (hlo : 23 ≤ lo) (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) (hf' : f ≤ 9) (hg : 0 < g) :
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
  obtain ⟨⟨⟨-,ht⟩,-⟩,hsn⟩ := hh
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
    (ht : expand A S m lo f = true) (hp : p.Prime) (hl : 13 ≤ p)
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

-- At 79 or above the geometric bounds for six consecutive
-- possible primes already give a total ratio strictly less than 2.
set_option maxHeartbeats 1800000 in
private lemma first_choices {i w j k b p q r s d e f g : ℕ}
    (hw : w.Prime) (hw0 : 11 ≤ w) (hk : k.Prime)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (_hs : s.Prime)
    (hkw : w+2 ≤ k) (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q)
    (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hbig : 2 * (first i w j k b * p^d * q^e * r^f * s^g) <
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g) :
    w ∈ choices := by
  have hwLimit : w < 79 := by
    by_contra! hz
    have hk83 : 83 ≤ k := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 83 → 81 ≤ n → ¬ Nat.Prime n) k hl (by omega) hk
    have hp89 : 89 ≤ p := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 89 → 85 ≤ n → ¬ Nat.Prime n) p hl (by omega) hp
    have hq97 : 97 ≤ q := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 97 → 91 ≤ n → ¬ Nat.Prime n) q hl (by omega) hq
    have hr101 : 101 ≤ r := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 101 → 99 ≤ n → ¬ Nat.Prime n) r hl (by omega) hr
    have hs103 : 103 ≤ s := by omega
    have t5 := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 5) (by omega : 5 ≤ 5) i)
    have tw := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 79) (by omega : 79 ≤ w) j)
    have tk := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 83) (by omega : 83 ≤ k) b)
    have tp := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 89) (by omega : 89 ≤ p) d)
    have tq := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 97) (by omega : 97 ≤ q) e)
    have tr := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 101) (by omega : 101 ≤ r) f)
    have ts := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 103) (by omega : 103 ≤ s) g)
    have hprod := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t5 tw) tk) tp) tq) tr) ts)
    have hupper : 178569606758400 * (firstSum i w j k b * sigmaPE p d * sigmaPE q e *
        sigmaPE r f * sigmaPE s g) ≤
        356271348596515 * (first i w j k b * p^d * q^e * r^f * s^g) := by
      unfold firstSum first
      convert Nat.mul_le_mul_left (81*121) hprod using 1 <;> ring
    omega
  exact (by decide +kernel : ∀ n, n < 79 → 11 ≤ n → n.Prime → n ∈ choices) w hwLimit hw0 hw

private lemma holes_pos {w t : ℕ} (hw : w ∈ choices) (ht : t ∈ holes w) : 0 < t := by
  have h : choices.all (fun x => (holes x).all (fun d => decide (0 < d))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h w hw) t ht)

private lemma choose (p : ℕ) {i w j k b : ℕ}
    (hm : w ∈ choices) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hk : k.Prime) (hks : 13 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : seed i w j * k^5 < 10^21)
    (hp : first i w j k b * (17*19*23*29) < 10^21)
    (hnext : firstSum i w j k b < 2 * first i w j k b)
    (hsize : first i w j k b * k^4 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 5 v = false) :
    trial i w j = true ∧ 5*k+300 ≤ seed i w j ∧ row w i ((k+p/2) % parts w i) k (first i w j k b) (firstSum i w j k b) = true := by
  have hlim : seed i w j * (13*17*19*23*29) < 10^21 := by
    rw [show 13*17*19*23*29 = 13*(17*19*23*29) by decide, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (seed i w j)
      (hks.trans (Nat.le_self_pow (by omega : b ≠ 0) k)))) hp
  have h5 := Nat.le_self_pow (by omega : i ≠ 0) 5
  have h11 := hw0.trans (Nat.le_self_pow (by omega : j ≠ 0) w)
  have hi' : i ≤ 16 := by
    by_contra! h
    have hlow := Nat.mul_le_mul (Nat.mul_le_mul_left 81
      (Nat.pow_le_pow_right (by decide : 0 < 5) h)) h11
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hlow) hlim) (by decide)
  have hj' : j ≤ 11 := by
    by_contra! h
    have hlow := Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5)
      ((Nat.pow_le_pow_left hw0 12).trans (Nat.pow_le_pow_right (by omega : 0 < w) h))
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hlow) hlim) (by decide)
  have hb' : b ≤ 10 := by
    by_contra! h
    have ha := Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5) h11
    have h13 := (Nat.pow_le_pow_left hks 11).trans (Nat.pow_le_pow_right hk.pos h)
    have hm := Nat.mul_le_mul_right (17*19*23*29) (Nat.mul_le_mul ha h13)
    exact absurd (lt_of_le_of_lt hm hp) (by decide)
  have hseed : 4455 ≤ seed i w j := Nat.mul_le_mul (Nat.mul_le_mul_left 81 h5) h11
  have hdef : seedSum i w j < 2*seed i w j := by
    have hh : seedSum i w j * k^b ≤ firstSum i w j k b :=
      Nat.mul_le_mul_left _ (sigmaPE_ge_pow k b)
    have hlt : seedSum i w j * k^b < 2*seed i w j * k^b := by
      rw [mul_assoc 2]
      exact lt_of_le_of_lt hh hnext
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hlow := lt_of_le_of_lt (Nat.mul_le_mul_left (seed i w j) (Nat.pow_le_pow_left hkw 5)) hcap
  have hinit : ¬ (2*seed i w j ≤ seedSum i w j ∨ 10^21 ≤ seed i w j * (w+2)^5) := by omega
  have hs := scan_ok (scan_ok (seedBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  have hs0 := scan_ok (searchBlock_ok hm) (i := i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at hs0
  have hs1 := scan_ok hs0 (i := (k+p/2) % parts w i) (Nat.mod_lt _ (parts_pos w i))
  have hh := scan_ok hs1 (i := j-1) (by omega)
  simp only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, initial, startRow,
    decide_eq_false (Nat.not_le.mpr hlim), decide_eq_false hinit,
    geo (w+2) (by omega) hkw, Bool.false_or] at hs hh
  rw [Bool.and_eq_true] at hs
  have hmax : 5*k+300 ≤ seed i w j := by
    let v := (seed i w j - 300)/5+1
    have hv : 2 ≤ v := by unfold v; omega
    have hsmall : k < v := by
      by_contra! hh
      have hlt := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 5)) hcap
      have hf : outside (seed i w j) (seedSum i w j) 5 v = false := by
        simp only [outside, decide_eq_false (Nat.not_le.mpr hlt), geo v hv hh, Bool.false_or]
      exact Bool.false_ne_true (hf.symm.trans hs.1)
    unfold v at hsmall
    omega
  exact ⟨hs.2,hmax,expand_ok hh hk hks (max_le hks hkw) hcap (by decide) geo hb hb' hnext hsize⟩

private lemma next_data {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*sigmaPE p e) t m v = false) :
    S * sigmaPE p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv m)) h.1.1⟩

set_option maxHeartbeats 1400000 in
private lemma no_row {i w j k b p q d e t : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hp0 : max 17 (k+2) ≤ p) (hq0 : max 19 (p+2) ≤ q)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hd' : d ≤ 9) (he' : e ≤ 9)
    (hrow : row w i ((k+p/2) % parts w i) k (first i w j k b) (firstSum i w j k b) = true) (ht : t ∈ holes w)
    (h4 : first i w j k b * p^4 < 10^21)
    (h3 : first i w j k b * p^d * q^3 < 10^21)
    (g4 : ∀ v, 2 ≤ v → v ≤ p → below (first i w j k b) (firstSum i w j k b) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ q → below (first i w j k b * p^d)
      (firstSum i w j k b * sigmaPE p d) 3 v = false)
    (g2 : below (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) 2 (max 23 (q+2)) = false)
    (h0 : cut (first i w j k b) (firstSum i w j k b) t 4 (max 17 (k+2)) = false)
    (h1 : cut (first i w j k b * p^d) (firstSum i w j k b * sigmaPE p d) t 3 (max 19 (p+2)) = false)
    (h2 : cut (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) t 2 (max 23 (q+2)) = false) :
    False := by
  have hbr := List.all_eq_true.mp hrow t ht
  simp only [h0, Bool.false_or] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hq' := next_data (p := q) (by omega) h2
  have hpc := expand_ok hbr hp (by omega) hp0 h4 (by decide) g4 hd (by omega) hp'.1 hp'.2
  simp only [afterP, bne_self_eq_false, h1, Bool.false_or] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 h3 (by decide) g3 he (by omega) hq'.1 hq'.2
  simp only [afterQ, g2, h2, Bool.false_or, Bool.false_eq_true] at hqc

-- A positive exponent gives at least the top two terms in the
-- divisor sum. Bounding the base from above lowers this ratio.
private lemma sigma_lower {p c e : ℕ} (he : 1 ≤ e) (hc : p ≤ c) :
    (c+1) * p^e ≤ c * sigmaPE p e := by
  cases e with
  | zero => omega
  | succ e =>
    have aux : p^(e+1) ≤ c * sigmaPE p e := by
      rw [pow_succ']
      exact Nat.mul_le_mul hc (sigmaPE_ge_pow p e)
    rw [sigmaPE, mul_add c, add_mul, one_mul, add_comm (c * p^(e+1))]
    exact Nat.add_le_add_right aux _

-- A seven-prime proper divisor stays deficient even after all
-- its exponents except the first are reduced to one. Bound its size.
private def below120 : List ℕ :=
  [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

private def mass : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, A, S, _ => decide (76000000000 ≤ A ∨ 2*A ≤ S)
  | d+1, A, S, l =>
    decide (76000000000 ≤ A*l^(d+1) ∨ 2*A ≤ S) ||
    (decide (76000000000 ≤ A*120^(d+1)) &&
      below120.all (fun p => decide (p < l) || mass d (A*p) (S*(p+1)) (p+2)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
private lemma mass_start : mass 5 405 726 11 = true := by decide +kernel

private lemma mass_auto {d A S l : ℕ}
    (h : 76000000000 ≤ A*l^d ∨ 2*A ≤ S) : mass d A S l = true := by
  cases d with
  | zero => simpa [mass] using h
  | succ d => simp only [mass, decide_eq_true h, Bool.true_or]

private lemma mass_next {d A S l p : ℕ} (hp : p.Prime) (hl : 11 ≤ l) (hlp : l ≤ p)
    (h : mass (d+1) A S l = true) : mass d (A*p) (S*(p+1)) (p+2) = true := by
  have enough : 76000000000 ≤ A*p^(d+1) → mass d (A*p) (S*(p+1)) (p+2) = true := by
    intro hsize
    apply mass_auto
    left
    rw [pow_succ', ← mul_assoc] at hsize
    exact hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  simp only [mass, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with (hsize|hratio)|⟨hcap,h⟩
  · exact enough (hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlp _)))
  · apply mass_auto
    right
    rw [← mul_assoc]
    exact Nat.mul_le_mul hratio (by omega)
  · by_cases h120 : 120 ≤ p
    · exact enough (hcap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h120 _)))
    have hm := (by decide +kernel : ∀ x, x < 120 → 11 ≤ x → x.Prime → x ∈ below120)
      p (by omega) (by omega) hp
    have hh := h p hm
    exact hh.resolve_left (by omega)

private lemma prefix_mass {i w j k b p d q e r f : ℕ}
    (hw : w.Prime) (hk : k.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hkp : k+2 ≤ p)
    (hpq : p+2 ≤ q) (hqr : q+2 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hσ : firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f <
      2*(first i w j k b * p^d * q^e * r^f)) :
    76000000000 ≤ first i w j k b * p^d * q^e * r^f := by
  have h0 := mass_next hw le_rfl hw0 mass_start
  have h1 := mass_next hk (by omega) hkw h0
  have h2 := mass_next hp (by omega) hkp h1
  have h3 := mass_next hq (by omega) hpq h2
  have h4 := mass_next hr (by omega) hqr h3
  rw [mass, decide_eq_true_eq] at h4
  rcases h4 with h4|h4
  · exact h4.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.le_self_pow (by omega : i ≠ 0) 5))
        (Nat.le_self_pow (by omega : j ≠ 0) w)) (Nat.le_self_pow (by omega : b ≠ 0) k))
        (Nat.le_self_pow (by omega : d ≠ 0) p)) (Nat.le_self_pow (by omega : e ≠ 0) q))
        (Nat.le_self_pow (by omega : f ≠ 0) r))
  · let A := first i w j k b * p^d * q^e * r^f
    let U := firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f
    let D := 405*w*k*p*q*r
    have hD : 0 < D := by
      have := hw.pos; have := hk.pos; have := hp.pos
      have := hq.pos; have := hr.pos
      unfold D
      positivity
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (sigma_lower (p := 5) hi le_rfl)
        (sigma_lower (p := w) hj le_rfl)) (sigma_lower (p := k) hb le_rfl))
        (sigma_lower (p := p) hd le_rfl)) (sigma_lower (p := q) he le_rfl))
        (sigma_lower (p := r) hf le_rfl)
    have hbound : 726*(w+1)*(k+1)*(p+1)*(q+1)*(r+1) * A ≤ D * U := by
      unfold A U D firstSum first
      convert Nat.mul_le_mul_left (81*121) t using 1 <;> ring
    have bad : D * (2*A) ≤ D * U := by
      rw [← mul_assoc, mul_comm D 2]
      exact le_trans (Nat.mul_le_mul_right A h4) hbound
    exact absurd bad (not_le.mpr (Nat.mul_lt_mul_of_pos_left hσ hD))

set_option maxHeartbeats 5500000 in
private lemma ruled_out {i w j k b p q r s d e f g : ℕ}
    (hw' : w.Prime) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : k.Prime) (hks : 13 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hlt : first i w j k b * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first i w j k b * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ x ∈ (first i w j k b * (p^d * (q^e * (r^f * s^g)))).properDivisors, x.Deficient) : False := by
  let A := first i w j k b
  have hA0 : 57915 ≤ A := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81
    (Nat.le_self_pow (by omega : i ≠ 0) 5)) (hw0.trans (Nat.le_self_pow (by omega : j ≠ 0) w)))
    (hks.trans (Nat.le_self_pow (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := Nat.le_self_pow (by omega) _
  have hqe : q ≤ q^e := Nat.le_self_pow (by omega) _
  have hrf : r ≤ r^f := Nat.le_self_pow (by omega) _
  have hsg : s ≤ s^g := Nat.le_self_pow (by omega) _
  have hp17 : 17 ≤ p := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 17 → 15 ≤ n → ¬ Nat.Prime n) p h (by omega) hp
  have hq19 : 19 ≤ q := by omega
  have hr23 : 23 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 23 → 21 ≤ n → ¬ Nat.Prime n) r h (by omega) hr
  have hs29 : 29 ≤ s := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 29 → 25 ≤ n → ¬ Nat.Prime n) s h (by omega) hs
  have wp := hp17.trans hpd
  have wq := hq19.trans hqe
  have wr := hr23.trans hrf
  have ws := (show 29 ≤ s by omega).trans hsg
  have hp0 := max_le hp17 hkp
  have hq1 := max_le hq19 hq0
  have hmin4 : p^4 ≤ p^d * (q^e * (r^f * s^g)) := by
    rw [show p^4 = p * (p * (p * p)) by ring]
    exact Nat.mul_le_mul hpd (Nat.mul_le_mul ((show p ≤ q by omega).trans hqe)
      (Nat.mul_le_mul ((show p ≤ r by omega).trans hrf) ((show p ≤ s by omega).trans hsg)))
  have hmin : (max 17 (k+2))^4 ≤ p^d * (q^e * (r^f * s^g)) :=
    (Nat.pow_le_pow_left hp0 4).trans hmin4
  have hbound := lt_of_le_of_lt (Nat.mul_le_mul_left (first i w j k b) hmin) hlt
  have hcap5 : seed i w j * k^5 < 10^21 := by
    rw [show seed i w j * k^5 = seed i w j * k * k^4 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow
      (by omega : b ≠ 0) k)) (Nat.pow_le_pow_left (show k ≤ max 17 (k+2) by omega) 4)) hbound
  have htot : ∑ x ∈ (A * p^d * q^e * r^f * s^g).divisors, x =
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g := by
    change ∑ x ∈ (seed i w j * k^b * p^d * q^e * r^f * s^g).divisors, x = _
    rw [sig_mul_pow hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (seed_free hw' hw0 hs (by omega) i j) (ndvd_pow hs hk (by omega)))
        (ndvd_pow hs hp (by omega)))
        (ndvd_pow hs hq (by omega)))
        (ndvd_pow hs hr (by omega))),
      sig_mul_pow hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (seed_free hw' hw0 hr (by omega) i j) (ndvd_pow hr hk (by omega)))
        (ndvd_pow hr hp (by omega)))
        (ndvd_pow hr hq (by omega))),
      sig_mul_pow hq (ndvd_mul2 hq (ndvd_mul2 hq (seed_free hw' hw0 hq (by omega) i j) (ndvd_pow hq hk (by omega)))
        (ndvd_pow hq hp (by omega))),
      sig_mul_pow hp (ndvd_mul2 hp (seed_free hw' hw0 hp (by omega) i j) (ndvd_pow hp hk (by omega))),
      sig_mul_pow hk (seed_free hw' hw0 hk (by omega) i j), seed_sum hw' hw0]
    rfl
  have hbig : 2 * (A * p^d * q^e * r^f * s^g) <
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g := by
    have hz : (A * p^d * q^e * r^f * s^g).Weird := by
      simpa only [A,mul_assoc] using hw
    have hsum := sum_div_split (show 0 < A * p^d * q^e * r^f * s^g by
      have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos
      have ha : 0 < A := by omega
      positivity)
    have ha : A * p^d * q^e * r^f * s^g <
        ∑ y ∈ (A * p^d * q^e * r^f * s^g).properDivisors, y := hz.1
    omega
  have hmem := first_choices hw' hw0 hk hp hq hr hs hkw hkp hq0 hr0 hs0 hbig
  have hgeo5 : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 5 v = false := by
    intro v hv hvk
    obtain ⟨t,ht,hpos⟩ : ∃ t, 0 < t ∧
        firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g =
        2 * (A * p^d * q^e * r^f * s^g) + t := by
      exact ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
    refine possible5 (p := k) (q := p) (r := q) (s := r) (u := s)
      (d := b) (e := d) (f := e) (g := f) (h := g)
      hv hvk (by omega) (by omega) (by omega) (by omega) ht ?_
    simpa only [A,seed,seedSum,first,firstSum,mul_assoc] using hpos
  have hminProd : first i w j k b * (17*19*23*29) < 10^21 := by
    rw [show (17*19*23*29 : ℕ) = 17*(19*(23*29)) by decide]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul wp
      (Nat.mul_le_mul wq (Nat.mul_le_mul wr ws)))) hlt
  have hsum1 := deficient_prefix (show 0 < A by omega)
    (show 1 < p^d * (q^e * (r^f * s^g)) by
      exact lt_of_lt_of_le (by decide : 1 < 17^4)
        ((Nat.pow_le_pow_left hp17 4).trans hmin4))
    (first_sum hw' hw0 hk (by omega) i j b) hdef
  have hsize1 := lt_of_le_of_lt (Nat.mul_le_mul_left (first i w j k b)
    (Nat.pow_le_pow_left (show k ≤ max 17 (k+2) by omega) 4)) hbound
  obtain ⟨hor,hkGrow,hrow⟩ := choose p hmem hw0 hkw hk hks hi hj hb hcap5 hminProd hsum1 hsize1 hgeo5
  have hseed := start_covered hw' hw0 hmem hi hj hor
  have h0 : Covered w A (firstSum i w j k b) := extend hseed hk (seed_free hw' hw0 hk (by omega) i j)
    hks hkGrow b
  have hdMax : d ≤ 9 := by
    by_contra! hc
    have hz : 17^10 ≤ p^d := (Nat.pow_le_pow_left (by omega : 17 ≤ p) 10).trans
      (Nat.pow_le_pow_right hp.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul hz (Nat.mul_le_mul wq (Nat.mul_le_mul wr ws)))) hlt
    exact absurd hn (by decide)
  have hc4 : A * p^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin4) (by simpa only [A,mul_assoc] using hlt)
  have hpmax : p < 11464 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.pow_le_pow_left hc 4)) hc4) (by decide)
  have h1 := extend h0 hp (ndvd_mul2 hp (seed_free hw' hw0 hp (by omega) i j) (ndvd_pow hp hk (by omega)))
    (by omega) (show 5*p+300 ≤ A by omega) d
  have hA1 : 984555 ≤ A * p^d := Nat.mul_le_mul hA0 wp
  have heMax : e ≤ 9 := by
    by_contra! hc
    have hz : 19^10 ≤ q^e := (Nat.pow_le_pow_left (by omega : 19 ≤ q) 10).trans
      (Nat.pow_le_pow_right hq.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul hz (Nat.mul_le_mul wr ws)))) hlt
    exact absurd hn (by decide)
  have hmin3 : q^3 ≤ q^e * (r^f * s^g) := by
    rw [show q^3 = q * (q * q) by ring]
    exact Nat.mul_le_mul hqe (Nat.mul_le_mul ((show q ≤ r by omega).trans hrf) ((show q ≤ s by omega).trans hsg))
  have hc3 : A * p^d * q^3 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin3) (by simpa only [A,mul_assoc] using hlt)
  have hqmax : q < 100521 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA1 (Nat.pow_le_pow_left hc 3)) hc3) (by decide)
  have h2 := extend h1 hq (ndvd_mul2 hq (ndvd_mul2 hq (seed_free hw' hw0 hq (by omega) i j) (ndvd_pow hq hk (by omega)))
    (ndvd_pow hq hp (by omega)))
    (by omega) (show 5*q+300 ≤ A * p^d by omega) e
  -- Small simultaneous choices for w and k violate prefix deficiency.
  have hstrong : 102465 ≤ A := by
    have hi5 : 5 ≤ 5^i := Nat.le_self_pow (by omega) _
    have hjw : w ≤ w^j := Nat.le_self_pow (by omega) _
    have hbk : k ≤ k^b := Nat.le_self_pow (by omega) _
    by_cases hw15 : 15 ≤ w
    · exact le_trans (by decide : 102465 ≤ 81*5*15*17)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 hi5) (hw15.trans hjw))
          ((show 17 ≤ k by omega).trans hbk))
    have hk23 : 23 ≤ k := by
      by_contra! hn
      have hrat := Nat.mul_le_mul (Nat.mul_le_mul (sigma_lower (p := 5) hi le_rfl)
        (sigma_lower (p := w) (c := 14) hj (by omega)))
        (sigma_lower (p := k) (c := 22) hb (by omega))
      have heq : 250470 * first i w j k b ≤ 124740 * firstSum i w j k b := by
        unfold first firstSum
        convert Nat.mul_le_mul_left (81*121) hrat using 1 <;> ring
      omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81 hi5) (hw0.trans hjw))
      (hk23.trans hbk)
  have hA2 : 33096195 ≤ A * p^d * q^e := Nat.mul_le_mul (Nat.mul_le_mul hstrong wp) wq
  have hfMax : f ≤ 9 := by
    by_contra! hc
    have hz : 23^10 ≤ r^f := (Nat.pow_le_pow_left (by omega : 23 ≤ r) 10).trans
      (Nat.pow_le_pow_right hr.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp
      (Nat.mul_le_mul wq (Nat.mul_le_mul hz ws)))) hlt
    exact absurd hn (by decide)
  have hmin2 : r^2 ≤ r^f * s^g := by
    rw [pow_two]
    exact Nat.mul_le_mul hrf ((show r ≤ s by omega).trans hsg)
  have hc2 : A * p^d * q^e * r^2 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin2) (by simpa only [A,mul_assoc] using hlt)
  have hrmax : r < 5600000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA2 (Nat.pow_le_pow_left hc 2)) hc2) (by decide)
  have h3 := extend h2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (seed_free hw' hw0 hr (by omega) i j) (ndvd_pow hr hk (by omega)))
    (ndvd_pow hr hp (by omega)))
    (ndvd_pow hr hq (by omega)))
    (by omega) (show 5*r+300 ≤ A * p^d * q^e by omega) f
  have hsum3 := deficient_prefix (show 0 < A * p^d * q^e * r^f from
      Nat.mul_pos (by omega) (pow_pos hr.pos f)) (show 1 < s^g by omega) h3.total
      (by simpa only [A,mul_assoc] using hdef)
  have hA3 : 76000000000 ≤ A * p^d * q^e * r^f :=
    prefix_mass hw' hk hp hq hr hw0 hkw hkp hq0 hr0 hi hj hb hd he hf hsum3
  have hmin1 : s^1 ≤ s^g := by simpa only [pow_one] using hsg
  have hc1 : A * p^d * q^e * r^f * s^1 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin1) (by simpa only [A,mul_assoc] using hlt)
  have hsmax : s < 14000000000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA3 (Nat.pow_le_pow_left hc 1)) hc1) (by decide)
  have h4 := extend h3 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (seed_free hw' hw0 hs (by omega) i j) (ndvd_pow hs hk (by omega)))
    (ndvd_pow hs hp (by omega)))
    (ndvd_pow hs hq (by omega)))
    (ndvd_pow hs hr (by omega)))
    (by omega) (show 5*s+300 ≤ A * p^d * q^e * r^f by omega) g

  obtain ⟨t,ht,hex⟩ := small_gap h4.member h4.lower h4.factor
    (by simpa only [A,mul_assoc] using hw) h4.interval
  have heq := h4.total.symm.trans hex
  have ht0 : 0 < t := holes_pos hmem ht
  have wrs := clean_mul (clean_power hr (by omega) f) (clean_power hs (by omega) g)
  have wqrs := clean_mul (clean_power hq (by omega) e) wrs
  have wpqrs := clean_mul (clean_power hp (by omega) d) wqrs
  have hr1 := max_le hr23 hr0
  refine no_row hp hq hp0 hq1 hd he hdMax heMax hrow ht hc4 hc3 ?_ ?_ ?_ ?_ ?_ ?_
  · intro v hv hvp
    refine possible4 (q := p) (r := q) (s := r) (u := s) (e := d) (f := e) (g := f) (h := g)
      hv hvp (by omega) (by omega) (by omega) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · intro v hv hvq
    refine possible3 (r := q) (s := r) (u := s) (f := e) (g := f) (h := g)
      hv hvq (by omega) (by omega) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · refine possible2 (s := r) (u := s) (g := f) (h := g)
      (by omega) hr1 (by omega) ht0 ?_
    simpa only [A,mul_assoc] using heq
  · have hl : (max 17 (k+2))^4 ≤ (p^d * (q^e * (r^f * s^g))) := hmin
    have hpos : 1 < (p^d * (q^e * (r^f * s^g))) := lt_of_lt_of_le (by decide : 1 < 17^4)
      (le_trans (Nat.pow_le_pow_left (by omega) 4) hl)
    refine cut_false h0 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wpqrs ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 19 (p+2))^3 ≤ (q^e * (r^f * s^g)) := (Nat.pow_le_pow_left hq1 3).trans hmin3
    have hpos : 1 < (q^e * (r^f * s^g)) := lt_of_lt_of_le (by decide : 1 < 19^3)
      (le_trans (Nat.pow_le_pow_left (by omega) 3) hl)
    refine cut_false h1 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wqrs ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 23 (q+2))^2 ≤ (r^f * s^g) := (Nat.pow_le_pow_left hr1 2).trans hmin2
    have hpos : 1 < (r^f * s^g) := lt_of_lt_of_le (by decide : 1 < 23^2)
      (le_trans (Nat.pow_le_pow_left (by omega) 2) hl)
    refine cut_false h2 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wrs ?_
      (by simpa only [A,mul_assoc] using hdef)
      (extra_two_false (lo := max 23 (q+2)) hr hs (le_max_left _ _) hr1 (by omega) hf hfMax hg)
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

end WeirdEightWithFive4

open WeirdEightWithFive4

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2]
  intro n hlt ho ha hdef h3 hc h5 h7 hv
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,4) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, hv.symm⟩
  have h5m : (5,n.factorization 5) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h7
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw h3m h5m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨l,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hl,ol,nl,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := next_pair hpw oz oy
  have h5y : 5 ≤ y := by
    have hy0 : 3+2 ≤ y := hpw1.1
    have := Nat.odd_iff.mp oy
    omega
  have h5m' := (List.mem_cons.mp h5m).resolve_left (by simp)
  have hm5 := first_of_pairwise hpw1.2 h5m' h5y
  have hy5 : y = 5 := (Prod.mk.inj hm5).1
  subst y
  have hpw2 := next_pair hpw1.2 oy ol
  have hl0 : 5+2 ≤ l := hpw2.1
  have hpw3 := next_pair hpw2.2 ol ok
  have hk0 : l+2 ≤ k := hpw3.1
  have hpw4 := next_pair hpw3.2 ok op
  have hp0 : k+2 ≤ p := hpw4.1
  have hpw5 := next_pair hpw4.2 op oq
  have hq0 : p+2 ≤ q := hpw5.1
  have hpw6 := next_pair hpw5.2 oq or
  have hr0 : q+2 ≤ r := hpw6.1
  have hpw7 := next_pair hpw6.2 or os
  have hs0 : r+2 ≤ s := hpw7.1
  have hl11 : 11 ≤ l := by
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 11 → 7 ≤ z → z ≠ 7 → ¬ z.Prime) l h hl0 nl hl
  have hfinish : first i l j k b * (p^d * (q^e * (r^f * s^g))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    rw [show (3 : ℕ)^4 = 81 by decide]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hl hl11 hk0 hi hj hb hk (by omega) hp hq hr hs hp0 hq0 hr0 hs0
    hd he hf hg hlt hw hdef
