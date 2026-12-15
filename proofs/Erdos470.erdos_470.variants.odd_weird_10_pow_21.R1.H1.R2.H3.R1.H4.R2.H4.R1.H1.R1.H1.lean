import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1

/-!
Fang, Theorem 1.1. Nine distinct primes, exact exponent 3 at 3, divisible by 5.

Order the nine prime powers and bound the third prime by geometric sums.
Use the first three or four primes to initialize a central interval of
representable divisor sums. Extend it across the remaining prime powers,
using deficiency to bound the product of the first eight from below.
Resolve the residual small excesses by congruences and explicit sums.
All finite tests are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the possible third primes.
namespace WeirdNineWithFive3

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


/- ### Subset sums grow along a coprime prime power (threshold 162) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 162 ≤ t → t + 162 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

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
  | 37 => [2,7,11,22,26,34,71,108]
  | 41 => [2,7,11,22,26,34,38,67,79,108,112,120,157,161]
  | 43 => [2,7,11,22,26,34,38,110,114,122,126]
  | 47 => [2,7,11,22,26,34,38,114,118,126,130]
  | 53 => [2,7,11,22,26,34,38,79,120,124,132,161]
  | 59 => [2,7,11,22,26,34,38,126,130,142,157]
  | 61 => [2,7,11,22,26,34,38,83,128,132]
  | 67 => [2,7,11,22,26,34,38,134,146,161]
  | 71 => [2,7,11,22,26,34,38,67,109,142]
  | _ => [2,7,11,22,26,34,38,67,71,107,111]

private def bad (w b : ℕ) : Bool := (holes w).contains b

private def shf (w b : ℕ) : ℕ := if bad w (b-1) then 2 else 1

private def short (w : ℕ) : List ℕ := [1,3,5,9,15,27,45,135,w,3*w,5*w,9*w]

private def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (fun d => decide (135*w % d = 0 ∧ d < 1485)) &&
    (List.range 162).all (fun b => if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w)))

set_option maxHeartbeats 16000000 in
private lemma small_table : choices.all smallOK = true := by decide +kernel

private lemma small_row {w : ℕ} (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, 135*w % d = 0 ∧ d < 1485) ∧
    ∀ b < 162, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w))) = true := by
  have hx := List.all_eq_true.mp small_table w hw
  simpa only [smallOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] using hx

private lemma shift_ok {w : ℕ} (hw : w ∈ choices) (b : ℕ) (hb : b < 162) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2 := by
  simpa only [hh, if_true, decide_eq_true_eq] using (small_row hw).2 b hb

private lemma small_rep {w B b : ℕ} (hw : w ∈ choices) (hP0 : 135*w ∣ B) (hB : 1485 ≤ B)
    (hb : b < 162) (hbad : bad w b = false) :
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

private lemma half_core {w A q B : ℕ} (hw : w ∈ choices) (hA : 1485 ≤ A) (hP0 : 135*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 323 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 324 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 162 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 162) q
  have hml := Nat.mod_lt (t - 162) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 162 ≤ a ∧ a ≤ 3 * q + 161 ∧
      (b < 162 → bad w b = false) ∧ q * b + 162 ≤ t := by
    by_cases hbad : (t - 162) / q < 162 ∧ bad w ((t - 162) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok hw _ hbad.1 hbad.2
      have hqs : q * shf w ((t - 162) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf w ((t - 162) / q) ≤ q * ((t - 162) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 162) / q - shf w ((t - 162) / q)) =
          q * ((t - 162) / q) - q * shf w ((t - 162) / q) := Nat.mul_sub _ _ _
      exact ⟨162 + (t - 162) % q + q * shf w ((t - 162) / q), (t - 162) / q - shf w ((t - 162) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨162 + (t - 162) % q, (t - 162) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad w ((t - 162) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 162 with hb | hb
    · exact small_rep hw (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 162 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {w A q : ℕ} (hw : w ∈ choices) (hA : 1485 ≤ A) (hP0 : 135*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 323 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 324 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

private lemma grow' {w A q : ℕ} (hw : w ∈ choices) (hA : 1485 ≤ A) (hP0 : 135*w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 323 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 324 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1770 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 13 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 1485 ≤ q * A := Nat.mul_le_mul_left q hA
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

private lemma grow {w A q : ℕ} (hw : w ∈ choices) (hA : 1485 ≤ A) (hP0 : 135*w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 5 * q + 500 ≤ A) (e : ℕ) :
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
    if x ≤ 500 then containedB [(162,high)] (subsetSumIvs (x::xs))
    else decide (162+x ≤ high-x+1) && buildInterval xs (high-x)

private lemma buildInterval_ok {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : buildInterval xs high = true) :
    ∀ t, 162 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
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
  (decide (S < P + 324) ||
    buildInterval ((divsS fs).filter (fun d => decide (d < P))) (S - P - 162)) &&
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
  lower : 1485 ≤ A
  member : w ∈ choices
  factor : 135*w ∣ A
  total : ∑ d ∈ A.divisors, d = S
  interval : PP A
  ratio : 1770 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma extend {w A S p : ℕ} (h : Covered w A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 5*p+500 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {w n : ℕ} (hc : w ∈ choices) (hn : 1485 ≤ n) (hd : 135*w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, ∑ d ∈ n.divisors, d = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 162 with h | h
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

private def first (i w j k b : ℕ) := 27 * 5^i * w^j * k^b
private def firstSum (i w j k b : ℕ) :=
  40 * sigmaPE 5 i * sigmaPE w j * sigmaPE k b

private def seed (i w j : ℕ) := 27 * 5^i * w^j
private def seedSum (i w j : ℕ) := 40 * sigmaPE 5 i * sigmaPE w j

private def trial (i w j : ℕ) := baseOK (seed i w j) (seedSum i w j) [(3,3),(5,i),(w,j)]

private lemma seed_sum {w : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (i j : ℕ) :
    ∑ d ∈ (seed i w j).divisors, d = seedSum i w j := by
  have h5 : Nat.Prime 5 := by decide
  have hnw : ¬ w ∣ 27 * 5^i := by
    rw [show (27 : ℕ) = 3^3 by decide]
    exact ndvd_mul2 hw (ndvd_pow hw (by decide : Nat.Prime 3) (by omega))
      (ndvd_pow hw h5 (by omega))
  have hpow : ∑ d ∈ (27 : ℕ).divisors, d = 40 := by
    rw [show (27 : ℕ) = 3^3 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
    decide
  rw [seed, seedSum, sig_mul_pow hw hnw j, sig_mul_pow (A := 27) h5 (by decide) i, hpow]

private lemma seed_free {w p : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (hp : p.Prime)
    (hl : w < p) (i j : ℕ) : ¬ p ∣ seed i w j := by
  unfold seed
  rw [show (27 : ℕ) = 3^3 by decide]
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
  have hd : 135*w ∣ seed i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 5 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hpos : 0 < seed i w j := by unfold seed; positivity
  exact ⟨(Nat.mul_le_mul_left 135 hw0).trans (Nat.le_of_dvd hpos hd),hmem,hd,hs,hp.1,hp.2⟩

private def trial4 (i w j k b : ℕ) := baseOK (first i w j k b)
  (firstSum i w j k b) [(3,3),(5,i),(w,j),(k,b)]

private lemma fourth_covered {i w j k b : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w)
    (hk : k.Prime) (hkw : w < k) (hm : w ∈ choices) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (ht : trial4 i w j k b = true) :
    Covered w (first i w j k b) (firstSum i w j k b) := by
  have hs := first_sum hw hw0 hk hkw i j b
  have hp := pp_of_baseOK hs ht
  have hd0 : 135*w ∣ seed i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 5 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hd : 135*w ∣ first i w j k b := hd0.mul_right _
  have hpos : 0 < first i w j k b := by
    have := hk.pos
    unfold first
    positivity
  exact ⟨(Nat.mul_le_mul_left 135 hw0).trans (Nat.le_of_dvd hpos hd),hm,hd,hs,hp.1,hp.2⟩

private def below (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

private def smallFourth : List ℕ := [13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]

private def firstUncovered (A : ℕ) := (A-500)/5+1

-- Prove coverage through three primes if possible. Otherwise
-- use the fourth prime as well, bounded via the geometric estimate.
private def initial (i w j : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  let v := firstUncovered A
  decide (10^21 ≤ A * (13*17*19*23*29*31) ∨ 2*A ≤ S ∨ 10^21 ≤ A * (w+2)^6) ||
  below A S 6 (w+2) ||
  ((decide (10^21 ≤ A * v^6) || below A S 6 v) && trial i w j) ||
  (below A S 6 73 && smallFourth.all (fun k =>
    decide (k < w+2) || below A S 6 k ||
    scan (fun z =>
      let b := z+1
      decide (10^21 ≤ first i w j k b * k^5 ∨
        10^21 ≤ first i w j k b * (17*19*23*29*31) ∨
        2 * first i w j k b ≤ firstSum i w j k b) || trial4 i w j k b) 9))

private def initialEntry (w i j : ℕ) : Bool := initial i w (j+1)

private def seedsFor (w i : ℕ) : Bool := scan (initialEntry w i) 10

private def seedBlock (w : ℕ) : Bool := scan (fun i => seedsFor w (i+1)) 15

private lemma scan_intro {f : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → f i = true) :
    scan f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, Bool.and_eq_true]
    exact ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩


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

private lemma seedBlock11 : seedBlock 11 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock13 : seedBlock 13 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock17 : seedBlock 17 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock19 : seedBlock 19 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock23 : seedBlock 23 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock29 : seedBlock 29 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock31 : seedBlock 31 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock37 : seedBlock 37 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_0 : initialEntry 41 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_1 : initialEntry 41 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_2 : initialEntry 41 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_3 : initialEntry 41 1 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_4 : initialEntry 41 1 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_5 : initialEntry 41 1 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_6 : initialEntry 41 1 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_7 : initialEntry 41 1 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_8 : initialEntry 41 1 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start41_9 : initialEntry 41 1 9 = true := by decide +kernel

private lemma seedsFor41_1 : seedsFor 41 1 = true := by
  unfold seedsFor
  apply scan_intro
  intro r hr
  change r < 10 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start41_0
  · exact start41_1
  · exact start41_2
  · exact start41_3
  · exact start41_4
  · exact start41_5
  · exact start41_6
  · exact start41_7
  · exact start41_8
  · exact start41_9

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

private lemma seedBlock41 : seedBlock 41 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_0 : initialEntry 43 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_1 : initialEntry 43 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_2 : initialEntry 43 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_3 : initialEntry 43 1 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_4 : initialEntry 43 1 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_5 : initialEntry 43 1 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_6 : initialEntry 43 1 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_7 : initialEntry 43 1 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_8 : initialEntry 43 1 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start43_9 : initialEntry 43 1 9 = true := by decide +kernel

private lemma seedsFor43_1 : seedsFor 43 1 = true := by
  unfold seedsFor
  apply scan_intro
  intro r hr
  change r < 10 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start43_0
  · exact start43_1
  · exact start43_2
  · exact start43_3
  · exact start43_4
  · exact start43_5
  · exact start43_6
  · exact start43_7
  · exact start43_8
  · exact start43_9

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

private lemma seedBlock43 : seedBlock 43 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_0 : initialEntry 47 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_1 : initialEntry 47 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_2 : initialEntry 47 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_3 : initialEntry 47 1 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_4 : initialEntry 47 1 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_5 : initialEntry 47 1 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_6 : initialEntry 47 1 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_7 : initialEntry 47 1 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_8 : initialEntry 47 1 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start47_9 : initialEntry 47 1 9 = true := by decide +kernel

private lemma seedsFor47_1 : seedsFor 47 1 = true := by
  unfold seedsFor
  apply scan_intro
  intro r hr
  change r < 10 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start47_0
  · exact start47_1
  · exact start47_2
  · exact start47_3
  · exact start47_4
  · exact start47_5
  · exact start47_6
  · exact start47_7
  · exact start47_8
  · exact start47_9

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

private lemma seedBlock47 : seedBlock 47 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_0 : initialEntry 53 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_1 : initialEntry 53 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_2 : initialEntry 53 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_3 : initialEntry 53 1 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_4 : initialEntry 53 1 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_5 : initialEntry 53 1 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_6 : initialEntry 53 1 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_7 : initialEntry 53 1 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_8 : initialEntry 53 1 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma start53_9 : initialEntry 53 1 9 = true := by decide +kernel

private lemma seedsFor53_1 : seedsFor 53 1 = true := by
  unfold seedsFor
  apply scan_intro
  intro r hr
  change r < 10 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start53_0
  · exact start53_1
  · exact start53_2
  · exact start53_3
  · exact start53_4
  · exact start53_5
  · exact start53_6
  · exact start53_7
  · exact start53_8
  · exact start53_9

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

private lemma seedBlock53 : seedBlock 53 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock59 : seedBlock 59 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock61 : seedBlock 61 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock67 : seedBlock 67 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock71 : seedBlock 71 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma seedBlock73 : seedBlock 73 = true := by
  unfold seedBlock
  apply scan_intro
  intro r hr
  change r < 15 at hr
  have hs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

private lemma deficient_prefix {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : ∑ x ∈ A.divisors, x = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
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


private lemma possible6 {A S k p q r s u b d e f g h v : ℕ}
    (hv : 2 ≤ v) (hk : v ≤ k) (hp : v ≤ p) (hq : v ≤ q)
    (hr : v ≤ r) (hs : v ≤ s) (hu : v ≤ u)
    (heq : 2 * A * (k^b * (p^d * (q^e * (r^f * (s^g * u^h))))) <
      S * (sigmaPE k b * (sigmaPE p d * (sigmaPE q e *
        (sigmaPE r f * (sigmaPE s g * sigmaPE u h)))))) :
    below A S 6 v = false := by
  let N := k^b * (p^d * (q^e * (r^f * (s^g * u^h))))
  let T := sigmaPE k b * (sigmaPE p d * (sigmaPE q e *
      (sigmaPE r f * (sigmaPE s g * sigmaPE u h))))
  have wk := Nat.le_of_succ_le (geom_bound hv hk b)
  have wp := Nat.le_of_succ_le (geom_bound hv hp d)
  have wq := Nat.le_of_succ_le (geom_bound hv hq e)
  have wr := Nat.le_of_succ_le (geom_bound hv hr f)
  have ws := Nat.le_of_succ_le (geom_bound hv hs g)
  have wu := Nat.le_of_succ_le (geom_bound hv hu h)
  have hprod := Nat.mul_le_mul wk (Nat.mul_le_mul wp
    (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))))
  have hgt : (2*A*(v-1)^6)*N < (S*v^6)*N := by
    calc
      _ = 2*A*N * (v-1)^6 := by ring
      _ < S*T * (v-1)^6 := Nat.mul_lt_mul_of_pos_right heq (pow_pos (by omega) _)
      _ ≤ _ := by
        unfold N T
        convert Nat.mul_le_mul_left S hprod using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (Nat.lt_of_mul_lt_mul_right hgt))

-- At 79 or above the geometric bounds for seven consecutive
-- possible primes already give a total ratio strictly less than 2.
set_option maxHeartbeats 1800000 in
private lemma first_choices {i w j k b p q r s u d e f g h : ℕ}
    (hw : w.Prime) (hw0 : 11 ≤ w) (hk : k.Prime)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (_hs : s.Prime) (hu : u.Prime)
    (hkw : w+2 ≤ k) (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q)
    (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) <
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h) :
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
    have hu107 : 107 ≤ u := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 107 → 105 ≤ n → ¬ Nat.Prime n) u hl (by omega) hu
    have t5 := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 5) (by omega : 5 ≤ 5) i)
    have tw := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 79) (by omega : 79 ≤ w) j)
    have tk := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 83) (by omega : 83 ≤ k) b)
    have tp := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 89) (by omega : 89 ≤ p) d)
    have tq := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 97) (by omega : 97 ≤ q) e)
    have tr := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 101) (by omega : 101 ≤ r) f)
    have ts := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 103) (by omega : 103 ≤ s) g)
    have tu := Nat.le_of_succ_le (geom_bound (by decide : 2 ≤ 107) (by omega : 107 ≤ u) h)
    have hprod := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul t5 tw) tk) tp) tq) tr) ts) tu)
    have hupper : 6309459438796800 * (firstSum i w j k b * sigmaPE p d * sigmaPE q e *
        sigmaPE r f * sigmaPE s g * sigmaPE u h) ≤
        12601994809860200 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) := by
      unfold firstSum first
      convert Nat.mul_le_mul_left (27*40) hprod using 1 <;> ring
    omega
  exact (by decide +kernel : ∀ n, n < 79 → 11 ≤ n → n.Prime → n ∈ choices) w hwLimit hw0 hw

private lemma holes_pos {w t : ℕ} (hw : w ∈ choices) (ht : t ∈ holes w) : 0 < t := by
  have h : choices.all (fun x => (holes x).all (fun d => decide (0 < d))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h w hw) t ht)

private lemma choose {i w j k b : ℕ}
    (hm : w ∈ choices) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hk : k.Prime) (hks : 13 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : seed i w j * k^6 < 10^21)
    (hp : first i w j k b * (17*19*23*29*31) < 10^21)
    (hnext : firstSum i w j k b < 2 * first i w j k b)
    (hsize : first i w j k b * k^5 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 6 v = false) :
    (trial i w j = true ∧ 5*k+500 ≤ seed i w j) ∨ trial4 i w j k b = true := by
  have hlim : seed i w j * (13*17*19*23*29*31) < 10^21 := by
    rw [show 13*17*19*23*29*31 = 13*(17*19*23*29*31) by decide, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (seed i w j)
      (hks.trans (Nat.le_self_pow (by omega : b ≠ 0) k)))) hp
  have h5 := Nat.le_self_pow (by omega : i ≠ 0) 5
  have h11 := hw0.trans (Nat.le_self_pow (by omega : j ≠ 0) w)
  have hi' : i ≤ 15 := by
    by_contra! h
    have hlow := Nat.mul_le_mul (Nat.mul_le_mul_left 27
      (Nat.pow_le_pow_right (by decide : 0 < 5) h)) h11
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hlow) hlim) (by decide)
  have hj' : j ≤ 10 := by
    by_contra! h
    have hlow := Nat.mul_le_mul (Nat.mul_le_mul_left 27 h5)
      ((Nat.pow_le_pow_left hw0 11).trans (Nat.pow_le_pow_right (by omega : 0 < w) h))
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hlow) hlim) (by decide)
  have hb' : b ≤ 9 := by
    by_contra! h
    have ha := Nat.mul_le_mul (Nat.mul_le_mul_left 27 h5) h11
    have h13 := (Nat.pow_le_pow_left hks 10).trans (Nat.pow_le_pow_right hk.pos h)
    have hm := Nat.mul_le_mul_right (17*19*23*29*31) (Nat.mul_le_mul ha h13)
    exact absurd (lt_of_le_of_lt hm hp) (by decide)
  have hs := scan_ok (scan_ok (seedBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  have hseed : 1485 ≤ seed i w j := Nat.mul_le_mul (Nat.mul_le_mul_left 27 h5) h11
  have hdef : seedSum i w j < 2*seed i w j := by
    have hh : seedSum i w j * k^b ≤ firstSum i w j k b :=
      Nat.mul_le_mul_left _ (sigmaPE_ge_pow k b)
    have hlt : seedSum i w j * k^b < 2*seed i w j * k^b := by
      rw [mul_assoc 2]
      exact lt_of_le_of_lt hh hnext
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hlow := lt_of_le_of_lt (Nat.mul_le_mul_left (seed i w j) (Nat.pow_le_pow_left hkw 6)) hcap
  have hinit : ¬ (10^21 ≤ seed i w j * (13*17*19*23*29*31) ∨ 2*seed i w j ≤ seedSum i w j ∨
      10^21 ≤ seed i w j * (w+2)^6) := by omega
  simp only [initialEntry, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, initial,
    decide_eq_false hinit, geo (w+2) (by omega) hkw, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hs
  rcases hs with ⟨hcap',ht⟩|⟨hc,ht⟩
  · left
    refine ⟨ht,?_⟩
    have hsmall : k < firstUncovered (seed i w j) := by
      by_contra! hh
      rcases hcap' with h|h
      · have hlt := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 6)) hcap
        exact not_le.mpr hlt (of_decide_eq_true h)
      · exact Bool.false_ne_true ((geo _ (by unfold firstUncovered; omega) hh).symm.trans h)
    unfold firstUncovered at hsmall
    omega
  · right
    have hmax : k < 73 := by
      by_contra! h
      exact Bool.false_ne_true ((geo 73 (by decide) h).symm.trans hc)
    have hkr := (by decide +kernel : ∀ n, n < 73 → 13 ≤ n → n.Prime → n ∈ smallFourth)
      k hmax hks hk
    have hx := List.all_eq_true.mp ht k hkr
    simp only [decide_eq_false (Nat.not_lt.mpr hkw), geo k (by omega) le_rfl,
      Bool.false_or] at hx
    have htest := scan_ok hx (i := b-1) (by omega)
    have hfalse : ¬ (10^21 ≤ first i w j k b * k^5 ∨
        10^21 ≤ first i w j k b * (17*19*23*29*31) ∨ 2 * first i w j k b ≤ firstSum i w j k b) := by omega
    simpa only [Nat.sub_add_cancel hb, decide_eq_false hfalse, Bool.false_or] using htest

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

-- An eight-prime proper divisor stays deficient even after all
-- its exponents except the first are reduced to one. Bound its size.
private def below80 : List ℕ :=
  [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]

private def mass : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, A, S, _ => decide (76000000000 ≤ A ∨ 2*A ≤ S)
  | d+1, A, S, l =>
    decide (76000000000 ≤ A*l^(d+1) ∨ 2*A ≤ S) ||
    (decide (76000000000 ≤ A*80^(d+1)) &&
      below80.all (fun p => decide (p < l) || mass d (A*p) (S*(p+1)) (p+2)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
private lemma mass_start : mass 6 135 240 11 = true := by decide +kernel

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
  · by_cases h80 : 80 ≤ p
    · exact enough (hcap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h80 _)))
    have hm := (by decide +kernel : ∀ x, x < 80 → 11 ≤ x → x.Prime → x ∈ below80)
      p (by omega) (by omega) hp
    have hh := h p hm
    exact hh.resolve_left (by omega)

private lemma prefix_mass {i w j k b p d q e r f s g : ℕ}
    (hw : w.Prime) (hk : k.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hkp : k+2 ≤ p)
    (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hσ : firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g <
      2*(first i w j k b * p^d * q^e * r^f * s^g)) :
    76000000000 ≤ first i w j k b * p^d * q^e * r^f * s^g := by
  have h0 := mass_next hw le_rfl hw0 mass_start
  have h1 := mass_next hk (by omega) hkw h0
  have h2 := mass_next hp (by omega) hkp h1
  have h3 := mass_next hq (by omega) hpq h2
  have h4 := mass_next hr (by omega) hqr h3
  have h5 := mass_next hs (by omega) hrs h4
  rw [mass, decide_eq_true_eq] at h5
  rcases h5 with h5|h5
  · exact h5.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 (Nat.le_self_pow (by omega : i ≠ 0) 5))
        (Nat.le_self_pow (by omega : j ≠ 0) w)) (Nat.le_self_pow (by omega : b ≠ 0) k))
        (Nat.le_self_pow (by omega : d ≠ 0) p)) (Nat.le_self_pow (by omega : e ≠ 0) q))
        (Nat.le_self_pow (by omega : f ≠ 0) r)) (Nat.le_self_pow (by omega : g ≠ 0) s))
  · let A := first i w j k b * p^d * q^e * r^f * s^g
    let S := firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g
    let D := 135*w*k*p*q*r*s
    have hD : 0 < D := by
      have := hw.pos; have := hk.pos; have := hp.pos
      have := hq.pos; have := hr.pos; have := hs.pos
      unfold D
      positivity
    have t := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (sigma_lower (p := 5) hi le_rfl)
        (sigma_lower (p := w) hj le_rfl)) (sigma_lower (p := k) hb le_rfl))
        (sigma_lower (p := p) hd le_rfl)) (sigma_lower (p := q) he le_rfl))
        (sigma_lower (p := r) hf le_rfl)) (sigma_lower (p := s) hg le_rfl)
    have hbound : 240*(w+1)*(k+1)*(p+1)*(q+1)*(r+1)*(s+1) * A ≤ D * S := by
      unfold A S D firstSum first
      convert Nat.mul_le_mul_left (27*40) t using 1 <;> ring
    have bad : D * (2*A) ≤ D * S := by
      rw [← mul_assoc, mul_comm D 2]
      exact le_trans (Nat.mul_le_mul_right A h5) hbound
    exact absurd bad (not_le.mpr (Nat.mul_lt_mul_of_pos_left hσ hD))

private lemma small_end {n w t : ℕ} (hm : w ∈ choices) (ht : t ∈ holes w)
    (ho : Odd n) (hdef : n.Weird) (hl : 1485 ≤ n) (hd : 135 ∣ n)
    (h40 : 40 ∣ 2*n+t) (heither : 240 ∣ 2*n+t ∨ 675 ∣ n)
    (hex : ∑ d ∈ n.divisors, d = 2*n+t) : False := by
  have htable : choices.all (fun x => (holes x).all (fun v =>
      decide (¬ 10 ∣ v ∨ v%4 = 0 ∨ v = 110 ∨ v = 130))) = true := by decide +kernel
  have hx := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp htable w hm) t ht)
  have hodd := Nat.odd_iff.mp ho
  have h10 : 10 ∣ t := by omega
  have h4 : t%4 ≠ 0 := by omega
  have hab := (hx.resolve_left (not_not.mpr h10)).resolve_left h4
  have h675 : 675 ∣ n := heither.resolve_left (by omega)
  have hsub : ∃ V : Finset ℕ, (∀ d ∈ V, d ∣ 675) ∧ ∑ d ∈ V, d = t := by
    rcases hab with rfl|rfl
    · exact ⟨{3,5,27,75},by decide +kernel⟩
    · exact ⟨{1,9,45,75},by decide +kernel⟩
  obtain ⟨V,hV,hT⟩ := hsub
  have hproper : V ⊆ n.properDivisors := by
    intro d h
    have hle := Nat.le_of_dvd (by decide : 0 < 675) (hV d h)
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans (hV d h) h675,by omega⟩
  apply hdef.2
  exact pseudoperfect_of_complement (by omega) (by omega) hproper (by omega)

set_option maxHeartbeats 5500000 in
private lemma ruled_out {i w j k b p q r s u d e f g h : ℕ}
    (hw' : w.Prime) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : k.Prime) (hks : 13 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (ho : Odd (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))))
    (hdef : ∀ x ∈ (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, x.Deficient) : False := by
  let A := first i w j k b
  have hA0 : 19305 ≤ A := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27
    (Nat.le_self_pow (by omega : i ≠ 0) 5)) (hw0.trans (Nat.le_self_pow (by omega : j ≠ 0) w)))
    (hks.trans (Nat.le_self_pow (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := Nat.le_self_pow (by omega) _
  have hqe : q ≤ q^e := Nat.le_self_pow (by omega) _
  have hrf : r ≤ r^f := Nat.le_self_pow (by omega) _
  have hsg : s ≤ s^g := Nat.le_self_pow (by omega) _
  have huh : u ≤ u^h := Nat.le_self_pow (by omega) _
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
  have hu31 : 31 ≤ u := by omega
  have wp := hp17.trans hpd
  have wq := hq19.trans hqe
  have wr := hr23.trans hrf
  have ws := (show 29 ≤ s by omega).trans hsg
  have wu := hu31.trans huh
  have hp0 := max_le hp17 hkp
  have hq1 := max_le hq19 hq0
  have hmin5 : p^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := by
    rw [show p^5 = p * (p * (p * (p * p))) by ring]
    exact Nat.mul_le_mul hpd (Nat.mul_le_mul ((show p ≤ q by omega).trans hqe)
      (Nat.mul_le_mul ((show p ≤ r by omega).trans hrf)
        (Nat.mul_le_mul ((show p ≤ s by omega).trans hsg) ((show p ≤ u by omega).trans huh))))
  have hmin : (max 17 (k+2))^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) :=
    (Nat.pow_le_pow_left hp0 5).trans hmin5
  have hbound := lt_of_le_of_lt (Nat.mul_le_mul_left (first i w j k b) hmin) hlt
  have hcap6 : seed i w j * k^6 < 10^21 := by
    rw [show seed i w j * k^6 = seed i w j * k * k^5 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow
      (by omega : b ≠ 0) k)) (Nat.pow_le_pow_left (show k ≤ max 17 (k+2) by omega) 5)) hbound
  have htot : ∑ x ∈ (A * p^d * q^e * r^f * s^g * u^h).divisors, x =
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    change ∑ x ∈ (seed i w j * k^b * p^d * q^e * r^f * s^g * u^h).divisors, x = _
    rw [sig_mul_pow hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (seed_free hw' hw0 hu (by omega) i j) (ndvd_pow hu hk (by omega)))
        (ndvd_pow hu hp (by omega)))
        (ndvd_pow hu hq (by omega)))
        (ndvd_pow hu hr (by omega)))
        (ndvd_pow hu hs (by omega))),
      sig_mul_pow hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (seed_free hw' hw0 hs (by omega) i j) (ndvd_pow hs hk (by omega)))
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
  have hbig : 2 * (A * p^d * q^e * r^f * s^g * u^h) <
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g * sigmaPE u h := by
    have hz : (A * p^d * q^e * r^f * s^g * u^h).Weird := by
      simpa only [A,mul_assoc] using hw
    have hsum := sum_div_split (show 0 < A * p^d * q^e * r^f * s^g * u^h by
      have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; have := hu.pos
      have ha : 0 < A := by omega
      positivity)
    have ha : A * p^d * q^e * r^f * s^g * u^h <
        ∑ y ∈ (A * p^d * q^e * r^f * s^g * u^h).properDivisors, y := hz.1
    omega
  have hmem := first_choices hw' hw0 hk hp hq hr hs hu hkw hkp hq0 hr0 hs0 hu0 hbig
  have hgeo6 : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 6 v = false := by
    intro v hv hvk
    refine possible6 (k := k) (p := p) (q := q) (r := r) (s := s) (u := u)
      (b := b) (d := d) (e := e) (f := f) (g := g) (h := h)
      hv hvk (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    simpa only [A,seed,seedSum,first,firstSum,mul_assoc] using hbig
  have hminProd : first i w j k b * (17*19*23*29*31) < 10^21 := by
    rw [show (17*19*23*29*31 : ℕ) = 17*(19*(23*(29*31))) by decide]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul wp
      (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))))) hlt
  have hsum1 := deficient_prefix (show 0 < A by omega)
    (show 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) by
      exact lt_of_lt_of_le (by decide : 1 < 17^5)
        ((Nat.pow_le_pow_left hp17 5).trans hmin5))
    (first_sum hw' hw0 hk (by omega) i j b) hdef
  have hsize1 := lt_of_le_of_lt (Nat.mul_le_mul_left (first i w j k b)
    (Nat.pow_le_pow_left (show k ≤ max 17 (k+2) by omega) 5)) hbound
  have hor := choose hmem hw0 hkw hk hks hi hj hb hcap6 hminProd hsum1 hsize1 hgeo6
  have h0 : Covered w A (firstSum i w j k b) := by
    rcases hor with ⟨ht,hbound⟩|ht
    · exact extend (start_covered hw' hw0 hmem hi hj ht) hk (seed_free hw' hw0 hk (by omega) i j)
        hks hbound b
    · exact fourth_covered hw' hw0 hk (by omega) hmem hi hj ht
  have hc5 : A * p^5 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin5) (by simpa only [A,mul_assoc] using hlt)
  have hpmax : p < 2300 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.pow_le_pow_left hc 5)) hc5) (by decide)
  have h1 := extend h0 hp (ndvd_mul2 hp (seed_free hw' hw0 hp (by omega) i j) (ndvd_pow hp hk (by omega)))
    (by omega) (show 5*p+500 ≤ A by omega) d
  have hA1 : 328185 ≤ A * p^d := Nat.mul_le_mul hA0 wp
  have hmin4 : q^4 ≤ (q^e * (r^f * (s^g * u^h))) := by
    rw [show q^4 = (q * (q * (q * q))) by ring]
    exact (Nat.mul_le_mul hqe (Nat.mul_le_mul ((show q ≤ r by omega).trans hrf) (Nat.mul_le_mul ((show q ≤ s by omega).trans hsg) ((show q ≤ u by omega).trans huh))))
  have hc4 : A * p^d * q^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin4) (by simpa only [A,mul_assoc] using hlt)
  have hqmax : q < 9000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA1 (Nat.pow_le_pow_left hc 4)) hc4) (by decide)
  have h2 := extend h1 hq (ndvd_mul2 hq (ndvd_mul2 hq (seed_free hw' hw0 hq (by omega) i j) (ndvd_pow hq hk (by omega)))
    (ndvd_pow hq hp (by omega)))
    (by omega) (show 5*q+500 ≤ A * p^d by omega) e
  have hA2 : 6235515 ≤ A * p^d * q^e := Nat.mul_le_mul hA1 wq
  have hmin3 : r^3 ≤ (r^f * (s^g * u^h)) := by
    rw [show r^3 = (r * (r * r)) by ring]
    exact (Nat.mul_le_mul hrf (Nat.mul_le_mul ((show r ≤ s by omega).trans hsg) ((show r ≤ u by omega).trans huh)))
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin3) (by simpa only [A,mul_assoc] using hlt)
  have hrmax : r < 60000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA2 (Nat.pow_le_pow_left hc 3)) hc3) (by decide)
  have h3 := extend h2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (seed_free hw' hw0 hr (by omega) i j) (ndvd_pow hr hk (by omega)))
    (ndvd_pow hr hp (by omega)))
    (ndvd_pow hr hq (by omega)))
    (by omega) (show 5*r+500 ≤ A * p^d * q^e by omega) f
  have hA3 : 143416845 ≤ A * p^d * q^e * r^f := Nat.mul_le_mul hA2 wr
  have hmin2 : s^2 ≤ (s^g * u^h) := by
    rw [show s^2 = (s * s) by ring]
    exact (Nat.mul_le_mul hsg ((show s ≤ u by omega).trans huh))
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin2) (by simpa only [A,mul_assoc] using hlt)
  have hsmax : s < 3000000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA3 (Nat.pow_le_pow_left hc 2)) hc2) (by decide)
  have h4 := extend h3 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (seed_free hw' hw0 hs (by omega) i j) (ndvd_pow hs hk (by omega)))
    (ndvd_pow hs hp (by omega)))
    (ndvd_pow hs hq (by omega)))
    (ndvd_pow hs hr (by omega)))
    (by omega) (show 5*s+500 ≤ A * p^d * q^e * r^f by omega) g
  have hsum4 := deficient_prefix (show 0 < A * p^d * q^e * r^f * s^g from
      Nat.mul_pos (by omega) (pow_pos hs.pos g)) (show 1 < u^h by omega) h4.total
      (by simpa only [A,mul_assoc] using hdef)
  have hA4 : 76000000000 ≤ A * p^d * q^e * r^f * s^g :=
    prefix_mass hw' hk hp hq hr hs hw0 hkw hkp hq0 hr0 hs0 hi hj hb hd he hf hg hsum4
  have hmin1 : u^1 ≤ u^h := by
    rw [show u^1 = u by ring]
    exact huh
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin1) (by simpa only [A,mul_assoc] using hlt)
  have humax : u < 14000000000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA4 (Nat.pow_le_pow_left hc 1)) hc1) (by decide)
  have h5 := extend h4 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (seed_free hw' hw0 hu (by omega) i j) (ndvd_pow hu hk (by omega)))
    (ndvd_pow hu hp (by omega)))
    (ndvd_pow hu hq (by omega)))
    (ndvd_pow hu hr (by omega)))
    (ndvd_pow hu hs (by omega)))
    (by omega) (show 5*u+500 ≤ A * p^d * q^e * r^f * s^g by omega) h

  obtain ⟨t,ht,hex⟩ := small_gap h5.member h5.lower h5.factor
    (by simpa only [A,mul_assoc] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have hd135 := dvd_trans (dvd_mul_right 135 w) h5.factor
  refine small_end hmem ht (by simpa only [A,mul_assoc] using ho)
    (by simpa only [A,mul_assoc] using hw) h5.lower hd135 ?_ ?_ hex
  · rw [← heq]
    unfold firstSum
    have hbase : 40 ∣ 40 := dvd_refl _
    exact (((((((hbase.mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · rcases Nat.eq_or_lt_of_le hi with hi1 | hi2
    · left
      rw [← heq, ← hi1, firstSum, show sigmaPE 5 1 = 6 by decide]
      have hbase : 240 ∣ 40*6 := by decide
      exact ((((((hbase.mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
    · right
      have hh5 : 5^2 ∣ 5^i := pow_dvd_pow 5 hi2
      have hbase : 675 ∣ 27*5^i := Nat.mul_dvd_mul (dvd_refl 27) hh5
      exact ((((((hbase.mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _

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

end WeirdNineWithFive3

open WeirdNineWithFive3

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1.H1]
  intro n hlt ho ha hdef h3 hc h5 hv
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h7 : ¬ 7 ∣ n := by
    intro hseven
    have h27 : 27 ∣ n := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hn0).mpr
      (show 3 ≤ n.factorization 3 by omega)
    have h135 := (by decide : Nat.Coprime 27 5).mul_dvd_of_dvd_of_dvd h27 h5
    have h945 : 945 ∣ n := (by decide : Nat.Coprime 135 7).mul_dvd_of_dvd_of_dvd h135 hseven
    have hne : 945 ≠ n := by
      intro h
      rw [← h] at hc
      exact (by decide +kernel : (945:ℕ).primeFactors.card ≠ 9) hc
    exact (by decide +kernel : ¬ (945:ℕ).Deficient)
      (hdef 945 (Nat.mem_properDivisors.mpr ⟨h945,lt_of_le_of_ne
        (Nat.le_of_dvd (by omega) h945) hne⟩))
  have h3m : (3,3) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, hv.symm⟩
  have h5m : (5,n.factorization 5) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h5,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h7
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw h3m h5m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨l,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hl,ol,nl,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩,⟨hu,ou,nu,hh⟩⟩ := hdata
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
  have hpw8 := next_pair hpw7.2 os ou
  have hu0 : s+2 ≤ u := hpw8.1
  have hl11 : 11 ≤ l := by
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 11 → 7 ≤ z → z ≠ 7 → ¬ z.Prime) l h hl0 nl hl
  have hfinish : first i l j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    rw [show (3 : ℕ)^3 = 27 by decide]
    ring
  rw [← hfinish] at hlt hw hdef ho
  exact ruled_out hl hl11 hk0 hi hj hb hk (by omega) hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
    hd he hf hg hh hlt hw ho hdef
