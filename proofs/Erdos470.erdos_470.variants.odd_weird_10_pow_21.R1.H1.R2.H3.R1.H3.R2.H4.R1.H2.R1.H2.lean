import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1

/-!
Fang, Theorem 1.1. Eight distinct prime factors with 3, 7 and 13 present, 5 and 11 absent, and exponent of 3 from 2 through 21.

Order the eight prime powers and bound the exponents and the first varying prime.
Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the fixed prime prefix.
namespace WeirdEightSevenThirteen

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


/- ### Subset sums grow along a coprime prime power (threshold 135) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 135 ≤ t → t + 135 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

-- The exponent of 3 is in the range of the assigned step.
private def choices : List ℕ := [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

-- Every prefix contains 819. Its proper divisors cover the integers
-- below 135 except the following nine values.
private def holes (_w : ℕ) : List ℕ := [2,5,6,15,18,27,36,57,78]

private def anchor (_w : ℕ) : ℕ := 819

private def bad (w b : ℕ) : Bool := (holes w).contains b

private def shf (w b : ℕ) : ℕ := if bad w (b-1) then 2 else 1

private def short (_w : ℕ) : List ℕ := [1,3,7,9,13,21,39,63,91,117,273]

private def smallOK (w : ℕ) : Bool :=
  decide (short w).Nodup &&
    (short w).all (fun d => decide (anchor w % d = 0 ∧ d < 495)) &&
    (List.range 135).all (fun b => if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w)))

private lemma small_table : choices.all smallOK = true := by
  have ht : smallOK 2 = true := by decide +kernel
  exact List.all_eq_true.mpr (fun _ _ => ht)

private lemma small_row {w : ℕ} (hw : w ∈ choices) :
    ((short w).Nodup ∧ ∀ d ∈ short w, anchor w % d = 0 ∧ d < 495) ∧
    ∀ b < 135, (if bad w b then
      decide (bad w (b-shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2)
    else containedB [(b,b)] (subsetSumIvs (short w))) = true := by
  have hx := List.all_eq_true.mp small_table w hw
  simpa only [smallOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] using hx

private lemma shift_ok {w : ℕ} (hw : w ∈ choices) (b : ℕ) (hb : b < 135) (hh : bad w b = true) :
    bad w (b - shf w b) = false ∧ shf w b ≤ b ∧ shf w b ≤ 2 := by
  simpa only [hh, if_true, decide_eq_true_eq] using (small_row hw).2 b hb

private lemma small_rep {w B b : ℕ} (hw : w ∈ choices) (hP0 : anchor w ∣ B) (hB : 495 ≤ B)
    (hb : b < 135) (hbad : bad w b = false) :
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

private lemma half_core {w A q B : ℕ} (hw : w ∈ choices) (hA : 495 ≤ A) (hP0 : anchor w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 269 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 270 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 135 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 135) q
  have hml := Nat.mod_lt (t - 135) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 135 ≤ a ∧ a ≤ 3 * q + 134 ∧
      (b < 135 → bad w b = false) ∧ q * b + 135 ≤ t := by
    by_cases hbad : (t - 135) / q < 135 ∧ bad w ((t - 135) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok hw _ hbad.1 hbad.2
      have hqs : q * shf w ((t - 135) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf w ((t - 135) / q) ≤ q * ((t - 135) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 135) / q - shf w ((t - 135) / q)) =
          q * ((t - 135) / q) - q * shf w ((t - 135) / q) := Nat.mul_sub _ _ _
      exact ⟨135 + (t - 135) % q + q * shf w ((t - 135) / q), (t - 135) / q - shf w ((t - 135) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨135 + (t - 135) % q, (t - 135) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad w ((t - 135) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 135 with hb | hb
    · exact small_rep hw (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 135 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {w A q : ℕ} (hw : w ∈ choices) (hA : 495 ≤ A) (hP0 : anchor w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 269 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 270 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

private lemma grow' {w A q : ℕ} (hw : w ∈ choices) (hA : 495 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 269 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1770 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 270 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1770 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 13 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 495 ≤ q * A := Nat.mul_le_mul_left q hA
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

private lemma grow {w A q : ℕ} (hw : w ∈ choices) (hA : 495 ≤ A) (hP0 : anchor w ∣ A) (hP : PP A)
    (hr : 1770 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 5 * q + 400 ≤ A) (e : ℕ) :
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
    if x ≤ 500 then containedB [(135,high)] (subsetSumIvs (x::xs))
    else decide (135+x ≤ high-x+1) && buildInterval xs (high-x)

private lemma buildInterval_ok {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : buildInterval xs high = true) :
    ∀ t, 135 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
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
  (decide (S < P + 270) ||
    buildInterval ((divsS fs).filter (fun d => decide (d < P))) (S - P - 135)) &&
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
  lower : 495 ≤ A
  member : w ∈ choices
  factor : anchor w ∣ A
  total : ∑ d ∈ A.divisors, d = S
  interval : PP A
  ratio : 1770 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma extend {w A S p : ℕ} (h : Covered w A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 5*p+400 ≤ A) (e : ℕ) :
    Covered w (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {w n : ℕ} (hc : w ∈ choices) (hn : 495 ≤ n) (hd : anchor w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes w, ∑ d ∈ n.divisors, d = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 135 with h | h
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



-- Here w is the exponent of 3. The fixed factors are 3, 7 and 13.
private def seed (i w j : ℕ) := 3^w * 7^i * 13^j
private def seedSum (i w j : ℕ) := sigmaPE 3 w * sigmaPE 7 i * sigmaPE 13 j
private def first (i w j k b : ℕ) := seed i w j * k^b
private def firstSum (i w j k b : ℕ) := seedSum i w j * sigmaPE k b
private def trial (i w j : ℕ) := baseOK (seed i w j) (seedSum i w j) [(3,w),(7,i),(13,j)]

private lemma seed_sum (i w j : ℕ) :
    ∑ d ∈ (seed i w j).divisors, d = seedSum i w j := by
  have h3 : Nat.Prime 3 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h13 : Nat.Prime 13 := by decide
  have hn : ¬ 13 ∣ 3^w * 7^i := ndvd_mul2 h13 (ndvd_pow h13 h3 (by decide)) (ndvd_pow h13 h7 (by decide))
  rw [seed,seedSum,sig_mul_pow h13 hn j,sig_mul_pow h7 (ndvd_pow h7 h3 (by decide)) i,
    sum_divisors_prime_pow_eq_sigmaPE h3]

private lemma seed_free {p : ℕ} (hp : p.Prime) (hl : 17 ≤ p) (i w j : ℕ) : ¬ p ∣ seed i w j :=
  ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 7) (by omega))) (ndvd_pow hp (by decide : Nat.Prime 13) (by omega))

private lemma first_sum {k : ℕ} (hk : k.Prime) (hl : 17 ≤ k) (i w j b : ℕ) :
    ∑ d ∈ (first i w j k b).divisors, d = firstSum i w j k b := by
  rw [first, firstSum, sig_mul_pow hk (seed_free hk hl i w j) b, seed_sum]

private lemma seed_min {i w j : ℕ} (hw : 2 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    819 ≤ seed i w j :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hw)
    (Nat.le_self_pow (by omega : i ≠ 0) 7)) (Nat.le_self_pow (by omega : j ≠ 0) 13)

private lemma start_covered {i w j : ℕ} (hm : w ∈ choices)
    (hw : 2 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j) (ht : trial i w j = true) :
    Covered w (seed i w j) (seedSum i w j) := by
  have hs := seed_sum i w j
  have hp := pp_of_baseOK hs ht
  have hd : anchor w ∣ seed i w j := Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 hw)
    (dvd_pow_self 7 (by omega : i ≠ 0))) (dvd_pow_self 13 (by omega : j ≠ 0))
  exact ⟨(by decide : 495 ≤ 819).trans (seed_min hw hi hj),hm,hd,hs,hp.1,hp.2⟩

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

private def afterQ (z c t q A S : ℕ) : Bool :=
  let l := max 29 (q+2)
  q/2 % c != z || below A S 2 l || cut A S t 2 l || expand A S 2 l (finalTest t)

-- A case selects a residue for each of k, p and q. This separates
-- the longer finite checks into independent kernel decisions.
private def groupsK (w i : ℕ) : ℕ :=
  (if w = 3 ∧ i = 1 then 7 else
   if w = 4 ∧ i = 1 then 7 else
   if w = 4 ∧ i = 3 then 7 else
   if w = 3 ∧ i = 3 then 7 else
   if w = 6 ∧ i = 1 then 7 else
   if w = 7 ∧ i = 1 then 7 else
   if w = 3 ∧ i = 4 then 7 else
   if w = 3 ∧ i = 2 then 7 else
   if w = 4 ∧ i = 2 then 4 else
   if w = 4 ∧ i = 4 then 4 else
   if w = 9 ∧ i = 1 then 4 else
   if w = 6 ∧ i = 2 then 3 else
   if w = 6 ∧ i = 3 then 3 else
   if w = 10 ∧ i = 1 then 3 else
   if w = 7 ∧ i = 2 then 2 else
   if w = 6 ∧ i = 4 then 1 else
   0) + 1

private def groupsP (w i u : ℕ) : ℕ :=
  (if w = 3 ∧ i = 1 ∧ u = 1 then 10 else
   if w = 3 ∧ i = 1 ∧ u = 3 then 4 else
   if w = 3 ∧ i = 1 ∧ u = 7 then 4 else
   if w = 3 ∧ i = 1 ∧ u = 6 then 2 else
   if w = 4 ∧ i = 1 ∧ u = 1 then 10 else
   if w = 4 ∧ i = 1 ∧ u = 3 then 6 else
   if w = 4 ∧ i = 1 ∧ u = 7 then 4 else
   if w = 4 ∧ i = 1 ∧ u = 6 then 2 else
   if w = 4 ∧ i = 3 ∧ u = 1 then 4 else
   if w = 3 ∧ i = 3 ∧ u = 1 then 4 else
   if w = 6 ∧ i = 1 ∧ u = 1 then 3 else
   if w = 7 ∧ i = 1 ∧ u = 1 then 2 else
   if w = 3 ∧ i = 4 ∧ u = 1 then 2 else
   if w = 3 ∧ i = 2 ∧ u = 1 then 2 else
   if w = 3 ∧ i = 1 ∧ u = 0 then 1 else
   if w = 3 ∧ i = 1 ∧ u = 2 then 1 else
   if w = 3 ∧ i = 1 ∧ u = 4 then 1 else
   if w = 3 ∧ i = 1 ∧ u = 5 then 1 else
   if w = 4 ∧ i = 1 ∧ u = 0 then 1 else
   if w = 4 ∧ i = 1 ∧ u = 2 then 1 else
   if w = 4 ∧ i = 1 ∧ u = 4 then 1 else
   if w = 4 ∧ i = 1 ∧ u = 5 then 1 else
   if w = 4 ∧ i = 3 ∧ u = 0 then 1 else
   if w = 4 ∧ i = 3 ∧ u = 2 then 1 else
   if w = 4 ∧ i = 3 ∧ u = 3 then 1 else
   if w = 4 ∧ i = 3 ∧ u = 4 then 1 else
   if w = 4 ∧ i = 3 ∧ u = 5 then 1 else
   if w = 4 ∧ i = 3 ∧ u = 6 then 1 else
   if w = 4 ∧ i = 3 ∧ u = 7 then 1 else
   if w = 3 ∧ i = 3 ∧ u = 0 then 1 else
   if w = 3 ∧ i = 3 ∧ u = 2 then 1 else
   if w = 3 ∧ i = 3 ∧ u = 3 then 1 else
   if w = 3 ∧ i = 3 ∧ u = 4 then 1 else
   if w = 3 ∧ i = 3 ∧ u = 5 then 1 else
   if w = 3 ∧ i = 3 ∧ u = 6 then 1 else
   if w = 3 ∧ i = 3 ∧ u = 7 then 1 else
   if w = 6 ∧ i = 1 ∧ u = 0 then 1 else
   if w = 6 ∧ i = 1 ∧ u = 2 then 1 else
   if w = 6 ∧ i = 1 ∧ u = 3 then 1 else
   if w = 6 ∧ i = 1 ∧ u = 4 then 1 else
   if w = 6 ∧ i = 1 ∧ u = 5 then 1 else
   if w = 6 ∧ i = 1 ∧ u = 6 then 1 else
   if w = 6 ∧ i = 1 ∧ u = 7 then 1 else
   0) + 1

private def groupsQ (w i u v : ℕ) : ℕ :=
  (if w = 3 ∧ i = 1 ∧ u = 1 ∧ v = 3 then 6 else
   if w = 3 ∧ i = 1 ∧ u = 1 ∧ v = 4 then 6 else
   if w = 3 ∧ i = 1 ∧ u = 1 ∧ v = 10 then 2 else
   if w = 4 ∧ i = 1 ∧ u = 1 ∧ v = 10 then 3 else
   if w = 4 ∧ i = 1 ∧ u = 1 ∧ v = 1 then 1 else
   0) + 1

private def afterP (v z b c t p A S : ℕ) : Bool :=
  let l := max 23 (p+2)
  p/2 % b != v || below A S 3 l || cut A S t 3 l || expand A S 3 l (afterQ z c t)

private def row (w u v z a b c k A S : ℕ) : Bool :=
  let l := max 19 (k+2)
  k/2 % a != u || (holes w).all (fun t => decide (3 ≤ w ∧ 27 ≤ t ∧ bad w (t-27) = false) ||
    decide (k ≤ t ∧ bad w (t-k) = false) || below A S 4 l ||
    cut A S t 4 l || expand A S 4 l (afterP v z b c t))

private def startRow (i w j u v z : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  decide (10^21 ≤ A * (17*19*23*29*31) ∨ 2*A ≤ S) || below A S 5 17 ||
    expand A S 5 17 (row w u v z (groupsK w i) (groupsP w i u) (groupsQ w i u v))

private def sectionRow (w i u v z : ℕ) : Bool :=
  scan (fun j => startRow i w (j+1) u v z) 11

private def forQ (w i u v : ℕ) := scan (sectionRow w i u v) (groupsQ w i u v)
private def forP (w i u : ℕ) := scan (forQ w i u) (groupsP w i u)
private def rowsFor (w i : ℕ) := scan (forP w i) (groupsK w i)

private def initial (w i j : ℕ) : Bool :=
  let A := seed i w j
  let S := seedSum i w j
  decide (10^21 ≤ A * (17*19*23*29*31) ∨ 2*A ≤ S) || below A S 5 17 ||
    (outside A S 5 ((A-400)/5+1) && trial i w j)

private def seedsFor (w i : ℕ) : Bool := scan (fun j => initial w i (j+1)) 11

private def seedBlock (w : ℕ) : Bool :=
  scan (fun i => seedsFor w (i+1)) 14

private def searchBlock (w : ℕ) : Bool :=
  scan (fun i => rowsFor w (i+1)) 14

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
private lemma seedsFor2_1 : seedsFor 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_2 : seedsFor 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_3 : seedsFor 2 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_4 : seedsFor 2 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_5 : seedsFor 2 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_6 : seedsFor 2 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_7 : seedsFor 2 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_8 : seedsFor 2 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_9 : seedsFor 2 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_10 : seedsFor 2 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_11 : seedsFor 2 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_12 : seedsFor 2 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_13 : seedsFor 2 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor2_14 : seedsFor 2 14 = true := by decide +kernel

private lemma seedBlock2 : seedBlock 2 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor2_1
  · exact seedsFor2_2
  · exact seedsFor2_3
  · exact seedsFor2_4
  · exact seedsFor2_5
  · exact seedsFor2_6
  · exact seedsFor2_7
  · exact seedsFor2_8
  · exact seedsFor2_9
  · exact seedsFor2_10
  · exact seedsFor2_11
  · exact seedsFor2_12
  · exact seedsFor2_13
  · exact seedsFor2_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_1 : seedsFor 3 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_2 : seedsFor 3 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_3 : seedsFor 3 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_4 : seedsFor 3 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_5 : seedsFor 3 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_6 : seedsFor 3 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_7 : seedsFor 3 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_8 : seedsFor 3 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_9 : seedsFor 3 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_10 : seedsFor 3 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_11 : seedsFor 3 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_12 : seedsFor 3 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_13 : seedsFor 3 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor3_14 : seedsFor 3 14 = true := by decide +kernel

private lemma seedBlock3 : seedBlock 3 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor3_1
  · exact seedsFor3_2
  · exact seedsFor3_3
  · exact seedsFor3_4
  · exact seedsFor3_5
  · exact seedsFor3_6
  · exact seedsFor3_7
  · exact seedsFor3_8
  · exact seedsFor3_9
  · exact seedsFor3_10
  · exact seedsFor3_11
  · exact seedsFor3_12
  · exact seedsFor3_13
  · exact seedsFor3_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_1 : seedsFor 4 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_2 : seedsFor 4 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_3 : seedsFor 4 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_4 : seedsFor 4 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_5 : seedsFor 4 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_6 : seedsFor 4 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_7 : seedsFor 4 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_8 : seedsFor 4 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_9 : seedsFor 4 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_10 : seedsFor 4 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_11 : seedsFor 4 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_12 : seedsFor 4 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_13 : seedsFor 4 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor4_14 : seedsFor 4 14 = true := by decide +kernel

private lemma seedBlock4 : seedBlock 4 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor4_1
  · exact seedsFor4_2
  · exact seedsFor4_3
  · exact seedsFor4_4
  · exact seedsFor4_5
  · exact seedsFor4_6
  · exact seedsFor4_7
  · exact seedsFor4_8
  · exact seedsFor4_9
  · exact seedsFor4_10
  · exact seedsFor4_11
  · exact seedsFor4_12
  · exact seedsFor4_13
  · exact seedsFor4_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_1 : seedsFor 5 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_2 : seedsFor 5 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_3 : seedsFor 5 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_4 : seedsFor 5 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_5 : seedsFor 5 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_6 : seedsFor 5 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_7 : seedsFor 5 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_8 : seedsFor 5 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_9 : seedsFor 5 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_10 : seedsFor 5 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_11 : seedsFor 5 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_12 : seedsFor 5 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_13 : seedsFor 5 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor5_14 : seedsFor 5 14 = true := by decide +kernel

private lemma seedBlock5 : seedBlock 5 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor5_1
  · exact seedsFor5_2
  · exact seedsFor5_3
  · exact seedsFor5_4
  · exact seedsFor5_5
  · exact seedsFor5_6
  · exact seedsFor5_7
  · exact seedsFor5_8
  · exact seedsFor5_9
  · exact seedsFor5_10
  · exact seedsFor5_11
  · exact seedsFor5_12
  · exact seedsFor5_13
  · exact seedsFor5_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_1 : seedsFor 6 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_2 : seedsFor 6 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_3 : seedsFor 6 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_4 : seedsFor 6 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_5 : seedsFor 6 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_6 : seedsFor 6 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_7 : seedsFor 6 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_8 : seedsFor 6 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_9 : seedsFor 6 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_10 : seedsFor 6 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_11 : seedsFor 6 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_12 : seedsFor 6 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_13 : seedsFor 6 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor6_14 : seedsFor 6 14 = true := by decide +kernel

private lemma seedBlock6 : seedBlock 6 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor6_1
  · exact seedsFor6_2
  · exact seedsFor6_3
  · exact seedsFor6_4
  · exact seedsFor6_5
  · exact seedsFor6_6
  · exact seedsFor6_7
  · exact seedsFor6_8
  · exact seedsFor6_9
  · exact seedsFor6_10
  · exact seedsFor6_11
  · exact seedsFor6_12
  · exact seedsFor6_13
  · exact seedsFor6_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_1 : seedsFor 7 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_2 : seedsFor 7 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_3 : seedsFor 7 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_4 : seedsFor 7 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_5 : seedsFor 7 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_6 : seedsFor 7 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_7 : seedsFor 7 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_8 : seedsFor 7 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_9 : seedsFor 7 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_10 : seedsFor 7 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_11 : seedsFor 7 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_12 : seedsFor 7 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_13 : seedsFor 7 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor7_14 : seedsFor 7 14 = true := by decide +kernel

private lemma seedBlock7 : seedBlock 7 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor7_1
  · exact seedsFor7_2
  · exact seedsFor7_3
  · exact seedsFor7_4
  · exact seedsFor7_5
  · exact seedsFor7_6
  · exact seedsFor7_7
  · exact seedsFor7_8
  · exact seedsFor7_9
  · exact seedsFor7_10
  · exact seedsFor7_11
  · exact seedsFor7_12
  · exact seedsFor7_13
  · exact seedsFor7_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_1 : seedsFor 8 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_2 : seedsFor 8 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_3 : seedsFor 8 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_4 : seedsFor 8 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_5 : seedsFor 8 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_6 : seedsFor 8 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_7 : seedsFor 8 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_8 : seedsFor 8 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_9 : seedsFor 8 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_10 : seedsFor 8 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_11 : seedsFor 8 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_12 : seedsFor 8 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_13 : seedsFor 8 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor8_14 : seedsFor 8 14 = true := by decide +kernel

private lemma seedBlock8 : seedBlock 8 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor8_1
  · exact seedsFor8_2
  · exact seedsFor8_3
  · exact seedsFor8_4
  · exact seedsFor8_5
  · exact seedsFor8_6
  · exact seedsFor8_7
  · exact seedsFor8_8
  · exact seedsFor8_9
  · exact seedsFor8_10
  · exact seedsFor8_11
  · exact seedsFor8_12
  · exact seedsFor8_13
  · exact seedsFor8_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_1 : seedsFor 9 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_2 : seedsFor 9 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_3 : seedsFor 9 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_4 : seedsFor 9 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_5 : seedsFor 9 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_6 : seedsFor 9 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_7 : seedsFor 9 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_8 : seedsFor 9 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_9 : seedsFor 9 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_10 : seedsFor 9 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_11 : seedsFor 9 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_12 : seedsFor 9 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_13 : seedsFor 9 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor9_14 : seedsFor 9 14 = true := by decide +kernel

private lemma seedBlock9 : seedBlock 9 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor9_1
  · exact seedsFor9_2
  · exact seedsFor9_3
  · exact seedsFor9_4
  · exact seedsFor9_5
  · exact seedsFor9_6
  · exact seedsFor9_7
  · exact seedsFor9_8
  · exact seedsFor9_9
  · exact seedsFor9_10
  · exact seedsFor9_11
  · exact seedsFor9_12
  · exact seedsFor9_13
  · exact seedsFor9_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_1 : seedsFor 10 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_2 : seedsFor 10 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_3 : seedsFor 10 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_4 : seedsFor 10 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_5 : seedsFor 10 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_6 : seedsFor 10 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_7 : seedsFor 10 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_8 : seedsFor 10 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_9 : seedsFor 10 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_10 : seedsFor 10 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_11 : seedsFor 10 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_12 : seedsFor 10 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_13 : seedsFor 10 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor10_14 : seedsFor 10 14 = true := by decide +kernel

private lemma seedBlock10 : seedBlock 10 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor10_1
  · exact seedsFor10_2
  · exact seedsFor10_3
  · exact seedsFor10_4
  · exact seedsFor10_5
  · exact seedsFor10_6
  · exact seedsFor10_7
  · exact seedsFor10_8
  · exact seedsFor10_9
  · exact seedsFor10_10
  · exact seedsFor10_11
  · exact seedsFor10_12
  · exact seedsFor10_13
  · exact seedsFor10_14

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

private lemma seedBlock11 : seedBlock 11 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_1 : seedsFor 12 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_2 : seedsFor 12 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_3 : seedsFor 12 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_4 : seedsFor 12 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_5 : seedsFor 12 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_6 : seedsFor 12 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_7 : seedsFor 12 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_8 : seedsFor 12 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_9 : seedsFor 12 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_10 : seedsFor 12 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_11 : seedsFor 12 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_12 : seedsFor 12 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_13 : seedsFor 12 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor12_14 : seedsFor 12 14 = true := by decide +kernel

private lemma seedBlock12 : seedBlock 12 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor12_1
  · exact seedsFor12_2
  · exact seedsFor12_3
  · exact seedsFor12_4
  · exact seedsFor12_5
  · exact seedsFor12_6
  · exact seedsFor12_7
  · exact seedsFor12_8
  · exact seedsFor12_9
  · exact seedsFor12_10
  · exact seedsFor12_11
  · exact seedsFor12_12
  · exact seedsFor12_13
  · exact seedsFor12_14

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

private lemma seedBlock13 : seedBlock 13 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_1 : seedsFor 14 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_2 : seedsFor 14 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_3 : seedsFor 14 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_4 : seedsFor 14 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_5 : seedsFor 14 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_6 : seedsFor 14 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_7 : seedsFor 14 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_8 : seedsFor 14 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_9 : seedsFor 14 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_10 : seedsFor 14 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_11 : seedsFor 14 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_12 : seedsFor 14 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_13 : seedsFor 14 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor14_14 : seedsFor 14 14 = true := by decide +kernel

private lemma seedBlock14 : seedBlock 14 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor14_1
  · exact seedsFor14_2
  · exact seedsFor14_3
  · exact seedsFor14_4
  · exact seedsFor14_5
  · exact seedsFor14_6
  · exact seedsFor14_7
  · exact seedsFor14_8
  · exact seedsFor14_9
  · exact seedsFor14_10
  · exact seedsFor14_11
  · exact seedsFor14_12
  · exact seedsFor14_13
  · exact seedsFor14_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_1 : seedsFor 15 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_2 : seedsFor 15 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_3 : seedsFor 15 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_4 : seedsFor 15 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_5 : seedsFor 15 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_6 : seedsFor 15 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_7 : seedsFor 15 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_8 : seedsFor 15 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_9 : seedsFor 15 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_10 : seedsFor 15 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_11 : seedsFor 15 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_12 : seedsFor 15 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_13 : seedsFor 15 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor15_14 : seedsFor 15 14 = true := by decide +kernel

private lemma seedBlock15 : seedBlock 15 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor15_1
  · exact seedsFor15_2
  · exact seedsFor15_3
  · exact seedsFor15_4
  · exact seedsFor15_5
  · exact seedsFor15_6
  · exact seedsFor15_7
  · exact seedsFor15_8
  · exact seedsFor15_9
  · exact seedsFor15_10
  · exact seedsFor15_11
  · exact seedsFor15_12
  · exact seedsFor15_13
  · exact seedsFor15_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_1 : seedsFor 16 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_2 : seedsFor 16 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_3 : seedsFor 16 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_4 : seedsFor 16 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_5 : seedsFor 16 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_6 : seedsFor 16 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_7 : seedsFor 16 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_8 : seedsFor 16 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_9 : seedsFor 16 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_10 : seedsFor 16 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_11 : seedsFor 16 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_12 : seedsFor 16 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_13 : seedsFor 16 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor16_14 : seedsFor 16 14 = true := by decide +kernel

private lemma seedBlock16 : seedBlock 16 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor16_1
  · exact seedsFor16_2
  · exact seedsFor16_3
  · exact seedsFor16_4
  · exact seedsFor16_5
  · exact seedsFor16_6
  · exact seedsFor16_7
  · exact seedsFor16_8
  · exact seedsFor16_9
  · exact seedsFor16_10
  · exact seedsFor16_11
  · exact seedsFor16_12
  · exact seedsFor16_13
  · exact seedsFor16_14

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

private lemma seedBlock17 : seedBlock 17 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_1 : seedsFor 18 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_2 : seedsFor 18 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_3 : seedsFor 18 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_4 : seedsFor 18 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_5 : seedsFor 18 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_6 : seedsFor 18 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_7 : seedsFor 18 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_8 : seedsFor 18 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_9 : seedsFor 18 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_10 : seedsFor 18 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_11 : seedsFor 18 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_12 : seedsFor 18 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_13 : seedsFor 18 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor18_14 : seedsFor 18 14 = true := by decide +kernel

private lemma seedBlock18 : seedBlock 18 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor18_1
  · exact seedsFor18_2
  · exact seedsFor18_3
  · exact seedsFor18_4
  · exact seedsFor18_5
  · exact seedsFor18_6
  · exact seedsFor18_7
  · exact seedsFor18_8
  · exact seedsFor18_9
  · exact seedsFor18_10
  · exact seedsFor18_11
  · exact seedsFor18_12
  · exact seedsFor18_13
  · exact seedsFor18_14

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

private lemma seedBlock19 : seedBlock 19 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_1 : seedsFor 20 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_2 : seedsFor 20 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_3 : seedsFor 20 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_4 : seedsFor 20 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_5 : seedsFor 20 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_6 : seedsFor 20 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_7 : seedsFor 20 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_8 : seedsFor 20 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_9 : seedsFor 20 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_10 : seedsFor 20 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_11 : seedsFor 20 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_12 : seedsFor 20 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_13 : seedsFor 20 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor20_14 : seedsFor 20 14 = true := by decide +kernel

private lemma seedBlock20 : seedBlock 20 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor20_1
  · exact seedsFor20_2
  · exact seedsFor20_3
  · exact seedsFor20_4
  · exact seedsFor20_5
  · exact seedsFor20_6
  · exact seedsFor20_7
  · exact seedsFor20_8
  · exact seedsFor20_9
  · exact seedsFor20_10
  · exact seedsFor20_11
  · exact seedsFor20_12
  · exact seedsFor20_13
  · exact seedsFor20_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_1 : seedsFor 21 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_2 : seedsFor 21 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_3 : seedsFor 21 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_4 : seedsFor 21 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_5 : seedsFor 21 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_6 : seedsFor 21 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_7 : seedsFor 21 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_8 : seedsFor 21 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_9 : seedsFor 21 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_10 : seedsFor 21 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_11 : seedsFor 21 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_12 : seedsFor 21 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_13 : seedsFor 21 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma seedsFor21_14 : seedsFor 21 14 = true := by decide +kernel

private lemma seedBlock21 : seedBlock 21 = true := by
  unfold seedBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedsFor21_1
  · exact seedsFor21_2
  · exact seedsFor21_3
  · exact seedsFor21_4
  · exact seedsFor21_5
  · exact seedsFor21_6
  · exact seedsFor21_7
  · exact seedsFor21_8
  · exact seedsFor21_9
  · exact seedsFor21_10
  · exact seedsFor21_11
  · exact seedsFor21_12
  · exact seedsFor21_13
  · exact seedsFor21_14

private lemma seedBlock_ok {w : ℕ} (hm : w ∈ choices) : seedBlock w = true := by
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedBlock2
  · exact seedBlock3
  · exact seedBlock4
  · exact seedBlock5
  · exact seedBlock6
  · exact seedBlock7
  · exact seedBlock8
  · exact seedBlock9
  · exact seedBlock10
  · exact seedBlock11
  · exact seedBlock12
  · exact seedBlock13
  · exact seedBlock14
  · exact seedBlock15
  · exact seedBlock16
  · exact seedBlock17
  · exact seedBlock18
  · exact seedBlock19
  · exact seedBlock20
  · exact seedBlock21

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_1 : rowsFor 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_2 : rowsFor 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_3 : rowsFor 2 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_4 : rowsFor 2 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_5 : rowsFor 2 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_6 : rowsFor 2 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_7 : rowsFor 2 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_8 : rowsFor 2 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_9 : rowsFor 2 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_10 : rowsFor 2 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_11 : rowsFor 2 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_12 : rowsFor 2 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_13 : rowsFor 2 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor2_14 : rowsFor 2 14 = true := by decide +kernel

private lemma searchBlock2 : searchBlock 2 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor2_1
  · exact rowsFor2_2
  · exact rowsFor2_3
  · exact rowsFor2_4
  · exact rowsFor2_5
  · exact rowsFor2_6
  · exact rowsFor2_7
  · exact rowsFor2_8
  · exact rowsFor2_9
  · exact rowsFor2_10
  · exact rowsFor2_11
  · exact rowsFor2_12
  · exact rowsFor2_13
  · exact rowsFor2_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_0_0 : forQ 3 1 0 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_0_1 : forQ 3 1 0 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_1_0 : forP 3 1 0 = true := by
  unfold forP
  change scan (forQ 3 1 0) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_1_0_1,forQ3_1_0_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_1_0 : forQ 3 1 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_1_1 : forQ 3 1 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_1_2 : forQ 3 1 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_3_0 : sectionRow 3 1 1 3 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_3_1 : sectionRow 3 1 1 3 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_3_2 : sectionRow 3 1 1 3 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_3_3 : sectionRow 3 1 1 3 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_3_4 : sectionRow 3 1 1 3 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_3_5 : sectionRow 3 1 1 3 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_3_6 : sectionRow 3 1 1 3 6 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forQ3_1_1_3 : forQ 3 1 1 3 = true := by
  unfold forQ
  change scan (sectionRow 3 1 1 3) 7 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨sectionRow3_1_1_3_6,sectionRow3_1_1_3_5,sectionRow3_1_1_3_4,sectionRow3_1_1_3_3,sectionRow3_1_1_3_2,sectionRow3_1_1_3_1,sectionRow3_1_1_3_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_4_0 : sectionRow 3 1 1 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_4_1 : sectionRow 3 1 1 4 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_4_2 : sectionRow 3 1 1 4 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_4_3 : sectionRow 3 1 1 4 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_4_4 : sectionRow 3 1 1 4 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_4_5 : sectionRow 3 1 1 4 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_4_6 : sectionRow 3 1 1 4 6 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forQ3_1_1_4 : forQ 3 1 1 4 = true := by
  unfold forQ
  change scan (sectionRow 3 1 1 4) 7 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨sectionRow3_1_1_4_6,sectionRow3_1_1_4_5,sectionRow3_1_1_4_4,sectionRow3_1_1_4_3,sectionRow3_1_1_4_2,sectionRow3_1_1_4_1,sectionRow3_1_1_4_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_1_5 : forQ 3 1 1 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_1_6 : forQ 3 1 1 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_1_7 : forQ 3 1 1 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_1_8 : forQ 3 1 1 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_1_9 : forQ 3 1 1 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_10_0 : sectionRow 3 1 1 10 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_10_1 : sectionRow 3 1 1 10 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow3_1_1_10_2 : sectionRow 3 1 1 10 2 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forQ3_1_1_10 : forQ 3 1 1 10 = true := by
  unfold forQ
  change scan (sectionRow 3 1 1 10) 3 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨sectionRow3_1_1_10_2,sectionRow3_1_1_10_1,sectionRow3_1_1_10_0,True.intro⟩

set_option maxHeartbeats 1200000 in
private lemma forP3_1_1 : forP 3 1 1 = true := by
  unfold forP
  change scan (forQ 3 1 1) 11 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_1_1_10,forQ3_1_1_9,forQ3_1_1_8,forQ3_1_1_7,forQ3_1_1_6,forQ3_1_1_5,forQ3_1_1_4,forQ3_1_1_3,forQ3_1_1_2,forQ3_1_1_1,forQ3_1_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_2_0 : forQ 3 1 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_2_1 : forQ 3 1 2 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_1_2 : forP 3 1 2 = true := by
  unfold forP
  change scan (forQ 3 1 2) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_1_2_1,forQ3_1_2_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_3_0 : forQ 3 1 3 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_3_1 : forQ 3 1 3 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_3_2 : forQ 3 1 3 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_3_3 : forQ 3 1 3 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_3_4 : forQ 3 1 3 4 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_1_3 : forP 3 1 3 = true := by
  unfold forP
  change scan (forQ 3 1 3) 5 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_1_3_4,forQ3_1_3_3,forQ3_1_3_2,forQ3_1_3_1,forQ3_1_3_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_4_0 : forQ 3 1 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_4_1 : forQ 3 1 4 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_1_4 : forP 3 1 4 = true := by
  unfold forP
  change scan (forQ 3 1 4) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_1_4_1,forQ3_1_4_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_5_0 : forQ 3 1 5 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_5_1 : forQ 3 1 5 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_1_5 : forP 3 1 5 = true := by
  unfold forP
  change scan (forQ 3 1 5) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_1_5_1,forQ3_1_5_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_6_0 : forQ 3 1 6 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_6_1 : forQ 3 1 6 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_6_2 : forQ 3 1 6 2 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_1_6 : forP 3 1 6 = true := by
  unfold forP
  change scan (forQ 3 1 6) 3 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_1_6_2,forQ3_1_6_1,forQ3_1_6_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_7_0 : forQ 3 1 7 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_7_1 : forQ 3 1 7 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_7_2 : forQ 3 1 7 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_7_3 : forQ 3 1 7 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_1_7_4 : forQ 3 1 7 4 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_1_7 : forP 3 1 7 = true := by
  unfold forP
  change scan (forQ 3 1 7) 5 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_1_7_4,forQ3_1_7_3,forQ3_1_7_2,forQ3_1_7_1,forQ3_1_7_0,True.intro⟩

set_option maxHeartbeats 1200000 in
private lemma rowsFor3_1 : rowsFor 3 1 = true := by
  unfold rowsFor
  change scan (forP 3 1) 8 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP3_1_7,forP3_1_6,forP3_1_5,forP3_1_4,forP3_1_3,forP3_1_2,forP3_1_1,forP3_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_2_0 : forP 3 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_2_1_0 : forQ 3 2 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_2_1_1 : forQ 3 2 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_2_1_2 : forQ 3 2 1 2 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_2_1 : forP 3 2 1 = true := by
  unfold forP
  change scan (forQ 3 2 1) 3 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_2_1_2,forQ3_2_1_1,forQ3_2_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_2_2 : forP 3 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_2_3 : forP 3 2 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_2_4 : forP 3 2 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_2_5 : forP 3 2 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_2_6 : forP 3 2 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_2_7 : forP 3 2 7 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor3_2 : rowsFor 3 2 = true := by
  unfold rowsFor
  change scan (forP 3 2) 8 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP3_2_7,forP3_2_6,forP3_2_5,forP3_2_4,forP3_2_3,forP3_2_2,forP3_2_1,forP3_2_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_0_0 : forQ 3 3 0 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_0_1 : forQ 3 3 0 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_3_0 : forP 3 3 0 = true := by
  unfold forP
  change scan (forQ 3 3 0) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_3_0_1,forQ3_3_0_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_1_0 : forQ 3 3 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_1_1 : forQ 3 3 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_1_2 : forQ 3 3 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_1_3 : forQ 3 3 1 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_1_4 : forQ 3 3 1 4 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_3_1 : forP 3 3 1 = true := by
  unfold forP
  change scan (forQ 3 3 1) 5 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_3_1_4,forQ3_3_1_3,forQ3_3_1_2,forQ3_3_1_1,forQ3_3_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_2_0 : forQ 3 3 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_2_1 : forQ 3 3 2 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_3_2 : forP 3 3 2 = true := by
  unfold forP
  change scan (forQ 3 3 2) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_3_2_1,forQ3_3_2_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_3_0 : forQ 3 3 3 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_3_1 : forQ 3 3 3 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_3_3 : forP 3 3 3 = true := by
  unfold forP
  change scan (forQ 3 3 3) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_3_3_1,forQ3_3_3_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_4_0 : forQ 3 3 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_4_1 : forQ 3 3 4 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_3_4 : forP 3 3 4 = true := by
  unfold forP
  change scan (forQ 3 3 4) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_3_4_1,forQ3_3_4_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_5_0 : forQ 3 3 5 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_5_1 : forQ 3 3 5 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_3_5 : forP 3 3 5 = true := by
  unfold forP
  change scan (forQ 3 3 5) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_3_5_1,forQ3_3_5_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_6_0 : forQ 3 3 6 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_6_1 : forQ 3 3 6 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_3_6 : forP 3 3 6 = true := by
  unfold forP
  change scan (forQ 3 3 6) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_3_6_1,forQ3_3_6_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_7_0 : forQ 3 3 7 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_3_7_1 : forQ 3 3 7 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_3_7 : forP 3 3 7 = true := by
  unfold forP
  change scan (forQ 3 3 7) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_3_7_1,forQ3_3_7_0,True.intro⟩

set_option maxHeartbeats 1200000 in
private lemma rowsFor3_3 : rowsFor 3 3 = true := by
  unfold rowsFor
  change scan (forP 3 3) 8 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP3_3_7,forP3_3_6,forP3_3_5,forP3_3_4,forP3_3_3,forP3_3_2,forP3_3_1,forP3_3_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_4_0 : forP 3 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_4_1_0 : forQ 3 4 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_4_1_1 : forQ 3 4 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ3_4_1_2 : forQ 3 4 1 2 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP3_4_1 : forP 3 4 1 = true := by
  unfold forP
  change scan (forQ 3 4 1) 3 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ3_4_1_2,forQ3_4_1_1,forQ3_4_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_4_2 : forP 3 4 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_4_3 : forP 3 4 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_4_4 : forP 3 4 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_4_5 : forP 3 4 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_4_6 : forP 3 4 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP3_4_7 : forP 3 4 7 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor3_4 : rowsFor 3 4 = true := by
  unfold rowsFor
  change scan (forP 3 4) 8 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP3_4_7,forP3_4_6,forP3_4_5,forP3_4_4,forP3_4_3,forP3_4_2,forP3_4_1,forP3_4_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_5 : rowsFor 3 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_6 : rowsFor 3 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_7 : rowsFor 3 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_8 : rowsFor 3 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_9 : rowsFor 3 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_10 : rowsFor 3 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_11 : rowsFor 3 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_12 : rowsFor 3 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_13 : rowsFor 3 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor3_14 : rowsFor 3 14 = true := by decide +kernel

private lemma searchBlock3 : searchBlock 3 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor3_1
  · exact rowsFor3_2
  · exact rowsFor3_3
  · exact rowsFor3_4
  · exact rowsFor3_5
  · exact rowsFor3_6
  · exact rowsFor3_7
  · exact rowsFor3_8
  · exact rowsFor3_9
  · exact rowsFor3_10
  · exact rowsFor3_11
  · exact rowsFor3_12
  · exact rowsFor3_13
  · exact rowsFor3_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_0_0 : forQ 4 1 0 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_0_1 : forQ 4 1 0 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_1_0 : forP 4 1 0 = true := by
  unfold forP
  change scan (forQ 4 1 0) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_1_0_1,forQ4_1_0_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_1_0 : forQ 4 1 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow4_1_1_1_0 : sectionRow 4 1 1 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow4_1_1_1_1 : sectionRow 4 1 1 1 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forQ4_1_1_1 : forQ 4 1 1 1 = true := by
  unfold forQ
  change scan (sectionRow 4 1 1 1) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨sectionRow4_1_1_1_1,sectionRow4_1_1_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_1_2 : forQ 4 1 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_1_3 : forQ 4 1 1 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_1_4 : forQ 4 1 1 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_1_5 : forQ 4 1 1 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_1_6 : forQ 4 1 1 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_1_7 : forQ 4 1 1 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_1_8 : forQ 4 1 1 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_1_9 : forQ 4 1 1 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow4_1_1_10_0 : sectionRow 4 1 1 10 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow4_1_1_10_1 : sectionRow 4 1 1 10 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow4_1_1_10_2 : sectionRow 4 1 1 10 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma sectionRow4_1_1_10_3 : sectionRow 4 1 1 10 3 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forQ4_1_1_10 : forQ 4 1 1 10 = true := by
  unfold forQ
  change scan (sectionRow 4 1 1 10) 4 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨sectionRow4_1_1_10_3,sectionRow4_1_1_10_2,sectionRow4_1_1_10_1,sectionRow4_1_1_10_0,True.intro⟩

set_option maxHeartbeats 1200000 in
private lemma forP4_1_1 : forP 4 1 1 = true := by
  unfold forP
  change scan (forQ 4 1 1) 11 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_1_1_10,forQ4_1_1_9,forQ4_1_1_8,forQ4_1_1_7,forQ4_1_1_6,forQ4_1_1_5,forQ4_1_1_4,forQ4_1_1_3,forQ4_1_1_2,forQ4_1_1_1,forQ4_1_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_2_0 : forQ 4 1 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_2_1 : forQ 4 1 2 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_1_2 : forP 4 1 2 = true := by
  unfold forP
  change scan (forQ 4 1 2) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_1_2_1,forQ4_1_2_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_3_0 : forQ 4 1 3 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_3_1 : forQ 4 1 3 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_3_2 : forQ 4 1 3 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_3_3 : forQ 4 1 3 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_3_4 : forQ 4 1 3 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_3_5 : forQ 4 1 3 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_3_6 : forQ 4 1 3 6 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_1_3 : forP 4 1 3 = true := by
  unfold forP
  change scan (forQ 4 1 3) 7 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_1_3_6,forQ4_1_3_5,forQ4_1_3_4,forQ4_1_3_3,forQ4_1_3_2,forQ4_1_3_1,forQ4_1_3_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_4_0 : forQ 4 1 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_4_1 : forQ 4 1 4 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_1_4 : forP 4 1 4 = true := by
  unfold forP
  change scan (forQ 4 1 4) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_1_4_1,forQ4_1_4_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_5_0 : forQ 4 1 5 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_5_1 : forQ 4 1 5 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_1_5 : forP 4 1 5 = true := by
  unfold forP
  change scan (forQ 4 1 5) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_1_5_1,forQ4_1_5_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_6_0 : forQ 4 1 6 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_6_1 : forQ 4 1 6 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_6_2 : forQ 4 1 6 2 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_1_6 : forP 4 1 6 = true := by
  unfold forP
  change scan (forQ 4 1 6) 3 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_1_6_2,forQ4_1_6_1,forQ4_1_6_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_7_0 : forQ 4 1 7 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_7_1 : forQ 4 1 7 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_7_2 : forQ 4 1 7 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_7_3 : forQ 4 1 7 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_1_7_4 : forQ 4 1 7 4 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_1_7 : forP 4 1 7 = true := by
  unfold forP
  change scan (forQ 4 1 7) 5 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_1_7_4,forQ4_1_7_3,forQ4_1_7_2,forQ4_1_7_1,forQ4_1_7_0,True.intro⟩

set_option maxHeartbeats 1200000 in
private lemma rowsFor4_1 : rowsFor 4 1 = true := by
  unfold rowsFor
  change scan (forP 4 1) 8 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP4_1_7,forP4_1_6,forP4_1_5,forP4_1_4,forP4_1_3,forP4_1_2,forP4_1_1,forP4_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_2_0 : forP 4 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_2_1 : forP 4 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_2_2 : forP 4 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_2_3 : forP 4 2 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_2_4 : forP 4 2 4 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor4_2 : rowsFor 4 2 = true := by
  unfold rowsFor
  change scan (forP 4 2) 5 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP4_2_4,forP4_2_3,forP4_2_2,forP4_2_1,forP4_2_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_0_0 : forQ 4 3 0 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_0_1 : forQ 4 3 0 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_3_0 : forP 4 3 0 = true := by
  unfold forP
  change scan (forQ 4 3 0) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_3_0_1,forQ4_3_0_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_1_0 : forQ 4 3 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_1_1 : forQ 4 3 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_1_2 : forQ 4 3 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_1_3 : forQ 4 3 1 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_1_4 : forQ 4 3 1 4 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_3_1 : forP 4 3 1 = true := by
  unfold forP
  change scan (forQ 4 3 1) 5 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_3_1_4,forQ4_3_1_3,forQ4_3_1_2,forQ4_3_1_1,forQ4_3_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_2_0 : forQ 4 3 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_2_1 : forQ 4 3 2 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_3_2 : forP 4 3 2 = true := by
  unfold forP
  change scan (forQ 4 3 2) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_3_2_1,forQ4_3_2_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_3_0 : forQ 4 3 3 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_3_1 : forQ 4 3 3 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_3_3 : forP 4 3 3 = true := by
  unfold forP
  change scan (forQ 4 3 3) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_3_3_1,forQ4_3_3_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_4_0 : forQ 4 3 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_4_1 : forQ 4 3 4 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_3_4 : forP 4 3 4 = true := by
  unfold forP
  change scan (forQ 4 3 4) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_3_4_1,forQ4_3_4_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_5_0 : forQ 4 3 5 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_5_1 : forQ 4 3 5 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_3_5 : forP 4 3 5 = true := by
  unfold forP
  change scan (forQ 4 3 5) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_3_5_1,forQ4_3_5_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_6_0 : forQ 4 3 6 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_6_1 : forQ 4 3 6 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_3_6 : forP 4 3 6 = true := by
  unfold forP
  change scan (forQ 4 3 6) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_3_6_1,forQ4_3_6_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_7_0 : forQ 4 3 7 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ4_3_7_1 : forQ 4 3 7 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP4_3_7 : forP 4 3 7 = true := by
  unfold forP
  change scan (forQ 4 3 7) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ4_3_7_1,forQ4_3_7_0,True.intro⟩

set_option maxHeartbeats 1200000 in
private lemma rowsFor4_3 : rowsFor 4 3 = true := by
  unfold rowsFor
  change scan (forP 4 3) 8 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP4_3_7,forP4_3_6,forP4_3_5,forP4_3_4,forP4_3_3,forP4_3_2,forP4_3_1,forP4_3_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_4_0 : forP 4 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_4_1 : forP 4 4 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_4_2 : forP 4 4 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_4_3 : forP 4 4 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP4_4_4 : forP 4 4 4 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor4_4 : rowsFor 4 4 = true := by
  unfold rowsFor
  change scan (forP 4 4) 5 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP4_4_4,forP4_4_3,forP4_4_2,forP4_4_1,forP4_4_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_5 : rowsFor 4 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_6 : rowsFor 4 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_7 : rowsFor 4 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_8 : rowsFor 4 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_9 : rowsFor 4 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_10 : rowsFor 4 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_11 : rowsFor 4 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_12 : rowsFor 4 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_13 : rowsFor 4 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor4_14 : rowsFor 4 14 = true := by decide +kernel

private lemma searchBlock4 : searchBlock 4 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor4_1
  · exact rowsFor4_2
  · exact rowsFor4_3
  · exact rowsFor4_4
  · exact rowsFor4_5
  · exact rowsFor4_6
  · exact rowsFor4_7
  · exact rowsFor4_8
  · exact rowsFor4_9
  · exact rowsFor4_10
  · exact rowsFor4_11
  · exact rowsFor4_12
  · exact rowsFor4_13
  · exact rowsFor4_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_1 : rowsFor 5 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_2 : rowsFor 5 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_3 : rowsFor 5 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_4 : rowsFor 5 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_5 : rowsFor 5 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_6 : rowsFor 5 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_7 : rowsFor 5 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_8 : rowsFor 5 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_9 : rowsFor 5 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_10 : rowsFor 5 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_11 : rowsFor 5 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_12 : rowsFor 5 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_13 : rowsFor 5 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor5_14 : rowsFor 5 14 = true := by decide +kernel

private lemma searchBlock5 : searchBlock 5 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor5_1
  · exact rowsFor5_2
  · exact rowsFor5_3
  · exact rowsFor5_4
  · exact rowsFor5_5
  · exact rowsFor5_6
  · exact rowsFor5_7
  · exact rowsFor5_8
  · exact rowsFor5_9
  · exact rowsFor5_10
  · exact rowsFor5_11
  · exact rowsFor5_12
  · exact rowsFor5_13
  · exact rowsFor5_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_0_0 : forQ 6 1 0 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_0_1 : forQ 6 1 0 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP6_1_0 : forP 6 1 0 = true := by
  unfold forP
  change scan (forQ 6 1 0) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ6_1_0_1,forQ6_1_0_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_1_0 : forQ 6 1 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_1_1 : forQ 6 1 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_1_2 : forQ 6 1 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_1_3 : forQ 6 1 1 3 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP6_1_1 : forP 6 1 1 = true := by
  unfold forP
  change scan (forQ 6 1 1) 4 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ6_1_1_3,forQ6_1_1_2,forQ6_1_1_1,forQ6_1_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_2_0 : forQ 6 1 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_2_1 : forQ 6 1 2 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP6_1_2 : forP 6 1 2 = true := by
  unfold forP
  change scan (forQ 6 1 2) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ6_1_2_1,forQ6_1_2_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_3_0 : forQ 6 1 3 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_3_1 : forQ 6 1 3 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP6_1_3 : forP 6 1 3 = true := by
  unfold forP
  change scan (forQ 6 1 3) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ6_1_3_1,forQ6_1_3_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_4_0 : forQ 6 1 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_4_1 : forQ 6 1 4 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP6_1_4 : forP 6 1 4 = true := by
  unfold forP
  change scan (forQ 6 1 4) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ6_1_4_1,forQ6_1_4_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_5_0 : forQ 6 1 5 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_5_1 : forQ 6 1 5 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP6_1_5 : forP 6 1 5 = true := by
  unfold forP
  change scan (forQ 6 1 5) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ6_1_5_1,forQ6_1_5_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_6_0 : forQ 6 1 6 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_6_1 : forQ 6 1 6 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP6_1_6 : forP 6 1 6 = true := by
  unfold forP
  change scan (forQ 6 1 6) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ6_1_6_1,forQ6_1_6_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_7_0 : forQ 6 1 7 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ6_1_7_1 : forQ 6 1 7 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP6_1_7 : forP 6 1 7 = true := by
  unfold forP
  change scan (forQ 6 1 7) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ6_1_7_1,forQ6_1_7_0,True.intro⟩

set_option maxHeartbeats 1200000 in
private lemma rowsFor6_1 : rowsFor 6 1 = true := by
  unfold rowsFor
  change scan (forP 6 1) 8 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP6_1_7,forP6_1_6,forP6_1_5,forP6_1_4,forP6_1_3,forP6_1_2,forP6_1_1,forP6_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_2_0 : forP 6 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_2_1 : forP 6 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_2_2 : forP 6 2 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_2_3 : forP 6 2 3 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor6_2 : rowsFor 6 2 = true := by
  unfold rowsFor
  change scan (forP 6 2) 4 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP6_2_3,forP6_2_2,forP6_2_1,forP6_2_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_3_0 : forP 6 3 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_3_1 : forP 6 3 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_3_2 : forP 6 3 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_3_3 : forP 6 3 3 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor6_3 : rowsFor 6 3 = true := by
  unfold rowsFor
  change scan (forP 6 3) 4 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP6_3_3,forP6_3_2,forP6_3_1,forP6_3_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_4_0 : forP 6 4 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP6_4_1 : forP 6 4 1 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor6_4 : rowsFor 6 4 = true := by
  unfold rowsFor
  change scan (forP 6 4) 2 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP6_4_1,forP6_4_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_5 : rowsFor 6 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_6 : rowsFor 6 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_7 : rowsFor 6 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_8 : rowsFor 6 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_9 : rowsFor 6 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_10 : rowsFor 6 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_11 : rowsFor 6 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_12 : rowsFor 6 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_13 : rowsFor 6 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor6_14 : rowsFor 6 14 = true := by decide +kernel

private lemma searchBlock6 : searchBlock 6 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor6_1
  · exact rowsFor6_2
  · exact rowsFor6_3
  · exact rowsFor6_4
  · exact rowsFor6_5
  · exact rowsFor6_6
  · exact rowsFor6_7
  · exact rowsFor6_8
  · exact rowsFor6_9
  · exact rowsFor6_10
  · exact rowsFor6_11
  · exact rowsFor6_12
  · exact rowsFor6_13
  · exact rowsFor6_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_1_0 : forP 7 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ7_1_1_0 : forQ 7 1 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ7_1_1_1 : forQ 7 1 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forQ7_1_1_2 : forQ 7 1 1 2 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma forP7_1_1 : forP 7 1 1 = true := by
  unfold forP
  change scan (forQ 7 1 1) 3 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forQ7_1_1_2,forQ7_1_1_1,forQ7_1_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_1_2 : forP 7 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_1_3 : forP 7 1 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_1_4 : forP 7 1 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_1_5 : forP 7 1 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_1_6 : forP 7 1 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_1_7 : forP 7 1 7 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor7_1 : rowsFor 7 1 = true := by
  unfold rowsFor
  change scan (forP 7 1) 8 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP7_1_7,forP7_1_6,forP7_1_5,forP7_1_4,forP7_1_3,forP7_1_2,forP7_1_1,forP7_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_2_0 : forP 7 2 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_2_1 : forP 7 2 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP7_2_2 : forP 7 2 2 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor7_2 : rowsFor 7 2 = true := by
  unfold rowsFor
  change scan (forP 7 2) 3 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP7_2_2,forP7_2_1,forP7_2_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_3 : rowsFor 7 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_4 : rowsFor 7 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_5 : rowsFor 7 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_6 : rowsFor 7 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_7 : rowsFor 7 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_8 : rowsFor 7 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_9 : rowsFor 7 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_10 : rowsFor 7 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_11 : rowsFor 7 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_12 : rowsFor 7 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_13 : rowsFor 7 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor7_14 : rowsFor 7 14 = true := by decide +kernel

private lemma searchBlock7 : searchBlock 7 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor7_1
  · exact rowsFor7_2
  · exact rowsFor7_3
  · exact rowsFor7_4
  · exact rowsFor7_5
  · exact rowsFor7_6
  · exact rowsFor7_7
  · exact rowsFor7_8
  · exact rowsFor7_9
  · exact rowsFor7_10
  · exact rowsFor7_11
  · exact rowsFor7_12
  · exact rowsFor7_13
  · exact rowsFor7_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_1 : rowsFor 8 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_2 : rowsFor 8 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_3 : rowsFor 8 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_4 : rowsFor 8 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_5 : rowsFor 8 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_6 : rowsFor 8 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_7 : rowsFor 8 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_8 : rowsFor 8 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_9 : rowsFor 8 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_10 : rowsFor 8 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_11 : rowsFor 8 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_12 : rowsFor 8 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_13 : rowsFor 8 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor8_14 : rowsFor 8 14 = true := by decide +kernel

private lemma searchBlock8 : searchBlock 8 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor8_1
  · exact rowsFor8_2
  · exact rowsFor8_3
  · exact rowsFor8_4
  · exact rowsFor8_5
  · exact rowsFor8_6
  · exact rowsFor8_7
  · exact rowsFor8_8
  · exact rowsFor8_9
  · exact rowsFor8_10
  · exact rowsFor8_11
  · exact rowsFor8_12
  · exact rowsFor8_13
  · exact rowsFor8_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP9_1_0 : forP 9 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP9_1_1 : forP 9 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP9_1_2 : forP 9 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP9_1_3 : forP 9 1 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP9_1_4 : forP 9 1 4 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor9_1 : rowsFor 9 1 = true := by
  unfold rowsFor
  change scan (forP 9 1) 5 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP9_1_4,forP9_1_3,forP9_1_2,forP9_1_1,forP9_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_2 : rowsFor 9 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_3 : rowsFor 9 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_4 : rowsFor 9 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_5 : rowsFor 9 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_6 : rowsFor 9 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_7 : rowsFor 9 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_8 : rowsFor 9 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_9 : rowsFor 9 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_10 : rowsFor 9 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_11 : rowsFor 9 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_12 : rowsFor 9 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_13 : rowsFor 9 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor9_14 : rowsFor 9 14 = true := by decide +kernel

private lemma searchBlock9 : searchBlock 9 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor9_1
  · exact rowsFor9_2
  · exact rowsFor9_3
  · exact rowsFor9_4
  · exact rowsFor9_5
  · exact rowsFor9_6
  · exact rowsFor9_7
  · exact rowsFor9_8
  · exact rowsFor9_9
  · exact rowsFor9_10
  · exact rowsFor9_11
  · exact rowsFor9_12
  · exact rowsFor9_13
  · exact rowsFor9_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP10_1_0 : forP 10 1 0 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP10_1_1 : forP 10 1 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP10_1_2 : forP 10 1 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma forP10_1_3 : forP 10 1 3 = true := by decide +kernel

set_option maxHeartbeats 1200000 in
private lemma rowsFor10_1 : rowsFor 10 1 = true := by
  unfold rowsFor
  change scan (forP 10 1) 4 = true
  simp only [scan, Bool.and_eq_true]
  exact ⟨forP10_1_3,forP10_1_2,forP10_1_1,forP10_1_0,True.intro⟩

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_2 : rowsFor 10 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_3 : rowsFor 10 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_4 : rowsFor 10 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_5 : rowsFor 10 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_6 : rowsFor 10 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_7 : rowsFor 10 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_8 : rowsFor 10 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_9 : rowsFor 10 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_10 : rowsFor 10 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_11 : rowsFor 10 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_12 : rowsFor 10 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_13 : rowsFor 10 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor10_14 : rowsFor 10 14 = true := by decide +kernel

private lemma searchBlock10 : searchBlock 10 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor10_1
  · exact rowsFor10_2
  · exact rowsFor10_3
  · exact rowsFor10_4
  · exact rowsFor10_5
  · exact rowsFor10_6
  · exact rowsFor10_7
  · exact rowsFor10_8
  · exact rowsFor10_9
  · exact rowsFor10_10
  · exact rowsFor10_11
  · exact rowsFor10_12
  · exact rowsFor10_13
  · exact rowsFor10_14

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

private lemma searchBlock11 : searchBlock 11 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_1 : rowsFor 12 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_2 : rowsFor 12 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_3 : rowsFor 12 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_4 : rowsFor 12 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_5 : rowsFor 12 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_6 : rowsFor 12 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_7 : rowsFor 12 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_8 : rowsFor 12 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_9 : rowsFor 12 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_10 : rowsFor 12 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_11 : rowsFor 12 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_12 : rowsFor 12 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_13 : rowsFor 12 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor12_14 : rowsFor 12 14 = true := by decide +kernel

private lemma searchBlock12 : searchBlock 12 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor12_1
  · exact rowsFor12_2
  · exact rowsFor12_3
  · exact rowsFor12_4
  · exact rowsFor12_5
  · exact rowsFor12_6
  · exact rowsFor12_7
  · exact rowsFor12_8
  · exact rowsFor12_9
  · exact rowsFor12_10
  · exact rowsFor12_11
  · exact rowsFor12_12
  · exact rowsFor12_13
  · exact rowsFor12_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_1 : rowsFor 13 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor13_2 : rowsFor 13 2 = true := by decide +kernel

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

private lemma searchBlock13 : searchBlock 13 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_1 : rowsFor 14 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_2 : rowsFor 14 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_3 : rowsFor 14 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_4 : rowsFor 14 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_5 : rowsFor 14 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_6 : rowsFor 14 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_7 : rowsFor 14 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_8 : rowsFor 14 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_9 : rowsFor 14 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_10 : rowsFor 14 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_11 : rowsFor 14 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_12 : rowsFor 14 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_13 : rowsFor 14 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor14_14 : rowsFor 14 14 = true := by decide +kernel

private lemma searchBlock14 : searchBlock 14 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor14_1
  · exact rowsFor14_2
  · exact rowsFor14_3
  · exact rowsFor14_4
  · exact rowsFor14_5
  · exact rowsFor14_6
  · exact rowsFor14_7
  · exact rowsFor14_8
  · exact rowsFor14_9
  · exact rowsFor14_10
  · exact rowsFor14_11
  · exact rowsFor14_12
  · exact rowsFor14_13
  · exact rowsFor14_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_1 : rowsFor 15 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_2 : rowsFor 15 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_3 : rowsFor 15 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_4 : rowsFor 15 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_5 : rowsFor 15 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_6 : rowsFor 15 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_7 : rowsFor 15 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_8 : rowsFor 15 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_9 : rowsFor 15 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_10 : rowsFor 15 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_11 : rowsFor 15 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_12 : rowsFor 15 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_13 : rowsFor 15 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor15_14 : rowsFor 15 14 = true := by decide +kernel

private lemma searchBlock15 : searchBlock 15 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor15_1
  · exact rowsFor15_2
  · exact rowsFor15_3
  · exact rowsFor15_4
  · exact rowsFor15_5
  · exact rowsFor15_6
  · exact rowsFor15_7
  · exact rowsFor15_8
  · exact rowsFor15_9
  · exact rowsFor15_10
  · exact rowsFor15_11
  · exact rowsFor15_12
  · exact rowsFor15_13
  · exact rowsFor15_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_1 : rowsFor 16 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_2 : rowsFor 16 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_3 : rowsFor 16 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_4 : rowsFor 16 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_5 : rowsFor 16 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_6 : rowsFor 16 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_7 : rowsFor 16 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_8 : rowsFor 16 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_9 : rowsFor 16 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_10 : rowsFor 16 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_11 : rowsFor 16 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_12 : rowsFor 16 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_13 : rowsFor 16 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor16_14 : rowsFor 16 14 = true := by decide +kernel

private lemma searchBlock16 : searchBlock 16 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor16_1
  · exact rowsFor16_2
  · exact rowsFor16_3
  · exact rowsFor16_4
  · exact rowsFor16_5
  · exact rowsFor16_6
  · exact rowsFor16_7
  · exact rowsFor16_8
  · exact rowsFor16_9
  · exact rowsFor16_10
  · exact rowsFor16_11
  · exact rowsFor16_12
  · exact rowsFor16_13
  · exact rowsFor16_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_1 : rowsFor 17 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor17_2 : rowsFor 17 2 = true := by decide +kernel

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

private lemma searchBlock17 : searchBlock 17 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_1 : rowsFor 18 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_2 : rowsFor 18 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_3 : rowsFor 18 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_4 : rowsFor 18 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_5 : rowsFor 18 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_6 : rowsFor 18 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_7 : rowsFor 18 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_8 : rowsFor 18 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_9 : rowsFor 18 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_10 : rowsFor 18 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_11 : rowsFor 18 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_12 : rowsFor 18 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_13 : rowsFor 18 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor18_14 : rowsFor 18 14 = true := by decide +kernel

private lemma searchBlock18 : searchBlock 18 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor18_1
  · exact rowsFor18_2
  · exact rowsFor18_3
  · exact rowsFor18_4
  · exact rowsFor18_5
  · exact rowsFor18_6
  · exact rowsFor18_7
  · exact rowsFor18_8
  · exact rowsFor18_9
  · exact rowsFor18_10
  · exact rowsFor18_11
  · exact rowsFor18_12
  · exact rowsFor18_13
  · exact rowsFor18_14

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

private lemma searchBlock19 : searchBlock 19 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_1 : rowsFor 20 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_2 : rowsFor 20 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_3 : rowsFor 20 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_4 : rowsFor 20 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_5 : rowsFor 20 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_6 : rowsFor 20 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_7 : rowsFor 20 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_8 : rowsFor 20 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_9 : rowsFor 20 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_10 : rowsFor 20 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_11 : rowsFor 20 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_12 : rowsFor 20 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_13 : rowsFor 20 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor20_14 : rowsFor 20 14 = true := by decide +kernel

private lemma searchBlock20 : searchBlock 20 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor20_1
  · exact rowsFor20_2
  · exact rowsFor20_3
  · exact rowsFor20_4
  · exact rowsFor20_5
  · exact rowsFor20_6
  · exact rowsFor20_7
  · exact rowsFor20_8
  · exact rowsFor20_9
  · exact rowsFor20_10
  · exact rowsFor20_11
  · exact rowsFor20_12
  · exact rowsFor20_13
  · exact rowsFor20_14

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_1 : rowsFor 21 1 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_2 : rowsFor 21 2 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_3 : rowsFor 21 3 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_4 : rowsFor 21 4 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_5 : rowsFor 21 5 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_6 : rowsFor 21 6 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_7 : rowsFor 21 7 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_8 : rowsFor 21 8 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_9 : rowsFor 21 9 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_10 : rowsFor 21 10 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_11 : rowsFor 21 11 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_12 : rowsFor 21 12 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_13 : rowsFor 21 13 = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
private lemma rowsFor21_14 : rowsFor 21 14 = true := by decide +kernel

private lemma searchBlock21 : searchBlock 21 = true := by
  unfold searchBlock
  apply scan_intro
  intro i hi
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowsFor21_1
  · exact rowsFor21_2
  · exact rowsFor21_3
  · exact rowsFor21_4
  · exact rowsFor21_5
  · exact rowsFor21_6
  · exact rowsFor21_7
  · exact rowsFor21_8
  · exact rowsFor21_9
  · exact rowsFor21_10
  · exact rowsFor21_11
  · exact rowsFor21_12
  · exact rowsFor21_13
  · exact rowsFor21_14

private lemma searchBlock_ok {w : ℕ} (hm : w ∈ choices) : searchBlock w = true := by
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact searchBlock2
  · exact searchBlock3
  · exact searchBlock4
  · exact searchBlock5
  · exact searchBlock6
  · exact searchBlock7
  · exact searchBlock8
  · exact searchBlock9
  · exact searchBlock10
  · exact searchBlock11
  · exact searchBlock12
  · exact searchBlock13
  · exact searchBlock14
  · exact searchBlock15
  · exact searchBlock16
  · exact searchBlock17
  · exact searchBlock18
  · exact searchBlock19
  · exact searchBlock20
  · exact searchBlock21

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
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 495) hA.lower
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

private lemma grow_bound {A S m p : ℕ} (ha : 495 ≤ A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (h : outside A S m ((A-400)/5+1) = true) : 5*p+400 ≤ A := by
  let v := (A-400)/5+1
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

private def following (A S lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  prefixPrimes.all (fun p => decide (p < lo) || f (A*p) (S*sigmaPE p 1) (p+2))

private def safeStep (A S m limit : ℕ) (next : Bool) : Bool :=
  decide (limit ≤ A ∨ 2*A ≤ S) || (outside A S m ((A-400)/5+1) && next)

private def safe2 (A S _lo : ℕ) : Bool := safeStep A S 2 30000000 true
private def safe3 (A S lo : ℕ) : Bool := safeStep A S 3 1310000 (following A S lo safe2)
private def safe4 (A S lo : ℕ) : Bool := safeStep A S 4 70000 (following A S lo safe3)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private lemma start_small : following 819 1456 17 safe4 = true ∧
    following 2457 4480 17 safe4 = true := by decide +kernel

private lemma safe_large {m L A S : ℕ} {step : Bool} (h : L ≤ A) :
    safeStep A S m L step = true := by simp [safeStep,h]

private lemma follow_ok {A S lo p e D u L : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (hp : p.Prime) (hp0 : 17 ≤ p) (hl : lo ≤ p) (he : 1 ≤ e)
    (ha : D ≤ A) (hu : u ≤ p) (hcap : L ≤ D*115) (hsq : L ≤ D*u^2)
    (large : ∀ {X Y l}, L ≤ X → f X Y l = true)
    (h : L ≤ A*p^e ∨ following A S lo f = true) :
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

private lemma growth_begin {i w j k b : ℕ} (hw : 2 ≤ w) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hk : k.Prime) (hk0 : 17 ≤ k) (hb : 1 ≤ b) :
    safe4 (first i w j k b) (firstSum i w j k b) (k+2) = true := by
  refine follow_ok (L := 70000) hk hk0 hk0 hb (seed_min hw hi hj) hk0
    (by decide) (by decide) (fun h => safe_large h) ?_
  have hk1 := hk0.trans (Nat.le_self_pow (by omega : b ≠ 0) k)
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hw
  have h7 := Nat.le_self_pow (by omega : i ≠ 0) 7
  have h13 := Nat.le_self_pow (by omega : j ≠ 0) 13
  by_cases hw4 : 4 ≤ w
  · have h := Nat.pow_le_pow_right (by decide : 0 < 3) hw4
    exact Or.inl ((by decide : 70000 ≤ 3^4*7*13*17).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h7) h13) hk1))
  by_cases hi2 : 2 ≤ i
  · have h := Nat.pow_le_pow_right (by decide : 0 < 7) hi2
    exact Or.inl ((by decide : 70000 ≤ 3^2*7^2*13*17).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h) h13) hk1))
  by_cases hj2 : 2 ≤ j
  · have h := Nat.pow_le_pow_right (by decide : 0 < 13) hj2
    exact Or.inl ((by decide : 70000 ≤ 3^2*7*13^2*17).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h7) h) hk1))
  right
  rw [show i = 1 by omega,show j = 1 by omega]
  rcases (show w = 2 ∨ w = 3 by omega) with rfl|rfl
  · exact start_small.1
  · exact start_small.2

private lemma step_ok {A S m L p : ℕ} {step : Bool}
    (ha : 495 ≤ A) (hd : S < 2*A) (hc : A*p^m < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ p → below A S m v = false)
    (limit : 10^21 ≤ L*((L-400)/5+1)^m) (hs : safeStep A S m L step = true) :
    5*p+400 ≤ A ∧ (L ≤ A ∨ step = true) := by
  by_cases hl : L ≤ A
  · have hp : p < (L-400)/5+1 := by
      by_contra! hn
      exact absurd (limit.trans (Nat.mul_le_mul hl (Nat.pow_le_pow_left hn m))) (not_le.mpr hc)
    exact ⟨by omega, Or.inl hl⟩
  have hbad : ¬ (L ≤ A ∨ 2*A ≤ S) := by omega
  simp only [safeStep,decide_eq_false hbad,Bool.false_or,Bool.and_eq_true] at hs
  exact ⟨grow_bound ha hc geo hs.1,Or.inr hs.2⟩

private lemma choose (p q : ℕ) {i w j k b : ℕ}
    (hm : w ∈ choices) (hw : 2 ≤ w) (hk : k.Prime) (hks : 17 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : seed i w j * k^5 < 10^21)
    (hp : first i w j k b * (19*23*29*31) < 10^21)
    (hnext : firstSum i w j k b < 2 * first i w j k b)
    (hsize : first i w j k b * k^4 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 5 v = false) :
    trial i w j = true ∧ 5*k+400 ≤ seed i w j ∧
    row w (k/2 % groupsK w i)
      (p/2 % groupsP w i (k/2 % groupsK w i))
      (q/2 % groupsQ w i (k/2 % groupsK w i) (p/2 % groupsP w i (k/2 % groupsK w i)))
      (groupsK w i) (groupsP w i (k/2 % groupsK w i))
      (groupsQ w i (k/2 % groupsK w i) (p/2 % groupsP w i (k/2 % groupsK w i))) k (first i w j k b) (firstSum i w j k b) = true := by
  have hlim : seed i w j * (17*19*23*29*31) < 10^21 := by
    rw [show 17*19*23*29*31 = 17*(19*23*29*31) by decide, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (seed i w j)
      (hks.trans (Nat.le_self_pow (by omega : b ≠ 0) k)))) hp
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hw
  have h7 := Nat.le_self_pow (by omega : i ≠ 0) 7
  have h13 := Nat.le_self_pow (by omega : j ≠ 0) 13
  have hi' : i ≤ 14 := by
    by_contra! h
    have hlow := Nat.mul_le_mul (Nat.mul_le_mul h3
      (Nat.pow_le_pow_right (by decide : 0 < 7) h)) h13
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hlow) hlim) (by decide)
  have hj' : j ≤ 11 := by
    by_contra! h
    have hlow := Nat.mul_le_mul (Nat.mul_le_mul h3 h7)
      (Nat.pow_le_pow_right (by decide : 0 < 13) h)
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul_right _ hlow) hlim) (by decide)
  have hb' : b ≤ 10 := by
    by_contra! h
    have h17 := (Nat.pow_le_pow_left hks 11).trans (Nat.pow_le_pow_right hk.pos h)
    have hlow := Nat.mul_le_mul_right (19*23*29*31) (Nat.mul_le_mul (seed_min hw hi hj) h17)
    exact absurd (lt_of_le_of_lt hlow hp) (by decide)
  have hdef : seedSum i w j < 2*seed i w j := by
    have hh : seedSum i w j * k^b ≤ firstSum i w j k b :=
      Nat.mul_le_mul_left _ (sigmaPE_ge_pow k b)
    have hlt : seedSum i w j * k^b < 2*seed i w j * k^b := by
      rw [mul_assoc 2]
      exact lt_of_le_of_lt hh hnext
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hinit : ¬ (10^21 ≤ seed i w j * (17*19*23*29*31) ∨ 2*seed i w j ≤ seedSum i w j) := by omega
  have hs := scan_ok (scan_ok (seedBlock_ok hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  have hs0 := scan_ok (searchBlock_ok hm) (i := i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at hs0
  have hs1 := scan_ok hs0 (i := (k/2 % groupsK w i)) (Nat.mod_lt _ (Nat.succ_pos _))
  have hs2 := scan_ok hs1 (i := (p/2 % groupsP w i (k/2 % groupsK w i))) (Nat.mod_lt _ (Nat.succ_pos _))
  have hs3 := scan_ok hs2 (i := (q/2 % groupsQ w i (k/2 % groupsK w i) (p/2 % groupsP w i (k/2 % groupsK w i)))) (Nat.mod_lt _ (Nat.succ_pos _))
  have hh := scan_ok hs3 (i := j-1) (by omega)
  simp only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, initial, startRow,
    decide_eq_false hinit, geo 17 (by decide) hks, Bool.false_or] at hs hh
  rw [Bool.and_eq_true] at hs
  exact ⟨hs.2,grow_bound ((by decide : 495 ≤ 819).trans (seed_min hw hi hj)) hcap geo hs.1,
    expand_ok hh hk hks hks hcap (by decide) geo hb hb' hnext hsize⟩

private lemma not_shifted {w A k n t : ℕ} (hm : w ∈ choices) (ha : 495 ≤ A)
    (hf : anchor w ∣ A) (hdiv : A ∣ n) (hk : k ∈ n.properDivisors) (hnk : ¬ k ∣ A)
    (hw : n.Weird) (ht : t ∈ holes w) (hs : ∑ d ∈ n.divisors, d = 2*n+t) :
    ¬ (k ≤ t ∧ bad w (t-k) = false) := by
  rintro ⟨hkt,hbad⟩
  have ht0 : 0 < t ∧ t < 135 := (by decide +kernel :
    ∀ x ∈ ([2,5,6,15,18,27,36,57,78] : List ℕ), 0 < x ∧ x < 135) t ht
  have hn := (Nat.mem_properDivisors.mp hk).2
  have hle := Nat.le_of_dvd (show 0 < n by omega) hdiv
  obtain ⟨U,hu,hu'⟩ := small_rep hm hf ha (by omega : t-k < 135) hbad
  have hsub : U ⊆ n.properDivisors := by
    intro d h
    obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hu h)
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd hdiv,by omega⟩
  have hnot : k ∉ U := fun h => hnk (Nat.mem_properDivisors.mp (hu h)).1
  apply hw.2
  refine pseudoperfect_of_complement (by omega) (by omega) (Finset.insert_subset hk hsub) ?_
  rw [Finset.sum_insert hnot,hu']
  omega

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

set_option maxHeartbeats 1400000 in
private lemma no_row {i w j k b p q r s d e f g t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hrMin : max 29 (q+2) ≤ r) (hrs : r+2 ≤ s)
    (hf : 1 ≤ f) (hfMax : f ≤ 8) (hg : 1 ≤ g) (hgMax : g ≤ 8)
    (hp0 : max 19 (k+2) ≤ p) (hq0 : max 23 (p+2) ≤ q)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hd' : d ≤ 10) (he' : e ≤ 10)
    (hrow : row w (k/2 % groupsK w i)
      (p/2 % groupsP w i (k/2 % groupsK w i))
      (q/2 % groupsQ w i (k/2 % groupsK w i) (p/2 % groupsP w i (k/2 % groupsK w i)))
      (groupsK w i) (groupsP w i (k/2 % groupsK w i))
      (groupsQ w i (k/2 % groupsK w i) (p/2 % groupsP w i (k/2 % groupsK w i))) k (first i w j k b) (firstSum i w j k b) = true) (ht : t ∈ holes w)
    (h27 : ¬ (3 ≤ w ∧ 27 ≤ t ∧ bad w (t-27) = false))
    (hshift : ¬ (k ≤ t ∧ bad w (t-k) = false))
    (h4 : first i w j k b * p^4 < 10^21)
    (h3 : first i w j k b * p^d * q^3 < 10^21)
    (g4 : ∀ v, 2 ≤ v → v ≤ p → below (first i w j k b) (firstSum i w j k b) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ q → below (first i w j k b * p^d)
      (firstSum i w j k b * sigmaPE p d) 3 v = false)
    (g2 : ∀ v, 2 ≤ v → v ≤ r → below (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) 2 v = false)
    (hc2 : first i w j k b * p^d*q^e*r^2 < 10^21)
    (hd3 : firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f <
      2*(first i w j k b * p^d*q^e*r^f))
    (hsize : first i w j k b * p^d*q^e*r^f*s^g < 10^21)
    (heq : firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g =
      2*(first i w j k b * p^d*q^e*r^f)*s^g+t)
    (h0 : cut (first i w j k b) (firstSum i w j k b) t 4 (max 19 (k+2)) = false)
    (h1 : cut (first i w j k b * p^d) (firstSum i w j k b * sigmaPE p d) t 3 (max 23 (p+2)) = false)
    (h2 : cut (first i w j k b * p^d * q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) t 2 (max 29 (q+2)) = false) :
    False := by
  simp only [row,bne_self_eq_false,Bool.false_or] at hrow
  have hbr := List.all_eq_true.mp hrow t ht
  simp only [decide_eq_false h27, decide_eq_false hshift, g4 _ (by omega) hp0, h0, Bool.false_or] at hbr
  have hp' := next_data (p := p) (by omega) h1
  have hq' := next_data (p := q) (by omega) h2
  have hpc := expand_ok hbr hp (by omega) hp0 h4 (by decide) g4 hd (by omega) hp'.1 hp'.2
  simp only [afterP, bne_self_eq_false, g3 _ (by omega) hq0, h1, Bool.false_or] at hpc
  have hqc := expand_ok hpc hq (by omega) hq0 h3 (by decide) g3 he (by omega) hq'.1 hq'.2
  simp only [afterQ,bne_self_eq_false,g2 _ (by omega) hrMin,h2,Bool.false_or] at hqc
  have hlast : first i w j k b * p^d * q^e * r^f * r < 10^21 := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ ((show r ≤ s by omega).trans (Nat.le_self_pow (by omega : g ≠ 0) _))) hsize
  have hrc := expand_ok hqc hr (by omega) hrMin hc2 (by decide) g2 hf (by omega) hd3
    (by simpa using hlast)
  exact Bool.false_ne_true ((finalTest_false hs hrs hg hgMax hd3 hsize heq).symm.trans hrc)

private lemma odd_pair {x y : ℕ} (h : ¬ 2 ∣ x*y) : ¬ 2 ∣ x ∧ ¬ 2 ∣ y :=
  ⟨fun hd => h (hd.mul_right y),fun hd => h (hd.mul_left x)⟩

private lemma odd_exponent {p e : ℕ} (hp : p.Prime) (hp0 : 3 ≤ p) (he : 1 ≤ e)
    (h : ¬ 2 ∣ sigmaPE p e) : 2 ≤ e := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  by_contra! hn
  rw [show e = 1 by omega, show sigmaPE p 1 = 1+p by rw [sigmaPE, pow_one]; rfl] at h
  omega

private lemma even_total {i w j k b p d q e r f : ℕ}
    (hw : 2 ≤ w) (hk : k.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hk0 : 17 ≤ k) (hp0 : 19 ≤ p) (hq0 : 23 ≤ q) (hr0 : 29 ≤ r)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hlt : first i w j k b * p^d * q^e * r^f < 40000000000000) :
    2 ∣ firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f := by
  by_contra hn
  unfold firstSum seedSum at hn
  obtain ⟨hn,hfr⟩ := odd_pair hn
  obtain ⟨hn,heq⟩ := odd_pair hn
  obtain ⟨hn,hdp⟩ := odd_pair hn
  obtain ⟨hn,hbk⟩ := odd_pair hn
  obtain ⟨hn,hjw⟩ := odd_pair hn
  have hi7 := odd_exponent (by decide : Nat.Prime 7) (by decide) hi (odd_pair hn).2
  have hj13 := odd_exponent (by decide : Nat.Prime 13) (by decide) hj hjw
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 3) hw
  have h7 := Nat.pow_le_pow_right (by decide : 0 < 7) hi7
  have h13 := Nat.pow_le_pow_right (by decide : 0 < 13) hj13
  have h17 := (Nat.pow_le_pow_left hk0 2).trans (Nat.pow_le_pow_right hk.pos (odd_exponent hk (by omega) hb hbk))
  have h19 := (Nat.pow_le_pow_left hp0 2).trans (Nat.pow_le_pow_right hp.pos (odd_exponent hp (by omega) hd hdp))
  have h23 := (Nat.pow_le_pow_left hq0 2).trans (Nat.pow_le_pow_right hq.pos (odd_exponent hq (by omega) he heq))
  have h29 := (Nat.pow_le_pow_left hr0 2).trans (Nat.pow_le_pow_right hr.pos (odd_exponent hr (by omega) hf hfr))
  have hl := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul h3 h7) h13) h17) h19) h23) h29
  exact absurd (lt_of_le_of_lt hl hlt) (by decide)

-- When s is too large for interval propagation, its exponent is one.
-- Use the prefix interval directly, translating it by C or s at the edges.
set_option maxHeartbeats 1200000 in
private lemma last_gap {C S w s : ℕ} (h : Covered w C S) (hC : 170000000 ≤ C)
    (hnd : ¬ s ∣ C) (hl : C < 5*s+400) (he : 2 ∣ S) (hd : S < 2*C)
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
  have near : 2*C ≤ S+11 := by
    by_contra! hn
    have hz := Nat.mul_le_mul_right s (show S+11 ≤ 2*C by omega)
    rw [add_mul] at hz
    omega
  have hlt : C < C*s := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < s by omega) (show 0 < C by omega)
  have hsub : C.properDivisors ⊆ (C*s).properDivisors := by
    intro d hm
    obtain ⟨hdv,hlt'⟩ := Nat.mem_properDivisors.mp hm
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hdv (dvd_mul_right _ _),by omega⟩
  have hi : ∀ x, 135 ≤ x → x+135+C ≤ S → ∃ U ⊆ C.properDivisors, ∑ d ∈ U, d = x := by
    rw [← h.total]
    exact h.interval
  have shift : ∀ x ∈ (C*s).properDivisors, x ∉ C.properDivisors →
      x+135 ≤ t → t-x+135+C ≤ S → ∃ U ⊆ (C*s).properDivisors, ∑ d ∈ U, d = t := by
    intro x hx hnot h1 h2
    obtain ⟨U,hu,hu'⟩ := hi (t-x) (by omega) h2
    refine ⟨insert x U, Finset.insert_subset hx (hu.trans hsub), ?_⟩
    rw [Finset.sum_insert (fun hmem => hnot (hu hmem)),hu']
    omega
  by_contra hn
  apply hw.2
  have hex : ∃ U ⊆ (C*s).properDivisors, ∑ d ∈ U, d = t := by
    by_cases hsmall : t < 135
    · have hbad : bad w t = false := by
        by_contra! hh
        exact hn (List.contains_iff_mem.mp (show bad w t = true by simpa using hh))
      obtain ⟨U,hu,hu'⟩ := small_rep h.member h.factor h.lower hsmall hbad
      exact ⟨U,hu.trans hsub,hu'⟩
    by_cases hfit : t+135+C ≤ S
    · obtain ⟨U,hu,hu'⟩ := hi t (by omega) hfit
      exact ⟨U,hu.trans hsub,hu'⟩
    by_cases hlarge : C+135 ≤ t
    · exact shift C (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,hlt⟩)
        Nat.self_notMem_properDivisors hlarge (by omega)
    have hlt' : s < C*s := by
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < C by omega) (show 0 < s by omega)
    exact shift s (Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,hlt'⟩)
      (fun hm => hnd (Nat.mem_properDivisors.mp hm).1) (by omega) (by omega)
  obtain ⟨U,hu,hu'⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hu (by omega)

set_option maxHeartbeats 7000000 in
private lemma ruled_out {i w j k b p q r s d e f g : ℕ}
    (hw0 : 2 ≤ w) (hw1 : w < 22)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : k.Prime) (hks : 17 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hlt : first i w j k b * (p^d * (q^e * (r^f * s^g))) < 10^21)
    (hw : (first i w j k b * (p^d * (q^e * (r^f * s^g)))).Weird)
    (hdef : ∀ x ∈ (first i w j k b * (p^d * (q^e * (r^f * s^g)))).properDivisors, x.Deficient) : False := by
  let A := first i w j k b
  have hA0 : 13923 ≤ A := Nat.mul_le_mul (seed_min hw0 hi hj)
    (hks.trans (Nat.le_self_pow (by omega : b ≠ 0) k))
  have hpd : p ≤ p^d := Nat.le_self_pow (by omega) _
  have hqe : q ≤ q^e := Nat.le_self_pow (by omega) _
  have hrf : r ≤ r^f := Nat.le_self_pow (by omega) _
  have hsg : s ≤ s^g := Nat.le_self_pow (by omega) _
  have hp19 : 19 ≤ p := by omega
  have hq23 : 23 ≤ q := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 23 → 21 ≤ n → ¬ Nat.Prime n) q h (by omega) hq
  have hr29 : 29 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 29 → 25 ≤ n → ¬ Nat.Prime n) r h (by omega) hr
  have hs31 : 31 ≤ s := by omega
  have wp := hp19.trans hpd
  have wq := hq23.trans hqe
  have wr := hr29.trans hrf
  have ws := hs31.trans hsg
  have hp0 := max_le hp19 hkp
  have hq1 := max_le hq23 hq0
  have hmin4 : p^4 ≤ p^d * (q^e * (r^f * s^g)) := by
    rw [show p^4 = p * (p * (p * p)) by ring]
    exact Nat.mul_le_mul hpd (Nat.mul_le_mul ((show p ≤ q by omega).trans hqe)
      (Nat.mul_le_mul ((show p ≤ r by omega).trans hrf) ((show p ≤ s by omega).trans hsg)))
  have hmin : (max 19 (k+2))^4 ≤ p^d * (q^e * (r^f * s^g)) :=
    (Nat.pow_le_pow_left hp0 4).trans hmin4
  have hbound := lt_of_le_of_lt (Nat.mul_le_mul_left (first i w j k b) hmin) hlt
  have hcap5 : seed i w j * k^5 < 10^21 := by
    rw [show seed i w j * k^5 = seed i w j * k * k^4 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow
      (by omega : b ≠ 0) k)) (Nat.pow_le_pow_left (show k ≤ max 19 (k+2) by omega) 4)) hbound
  have hfk := seed_free hk hks i w j
  have hpFree : ¬ p ∣ A := ndvd_mul2 hp (seed_free hp (by omega) i w j) (ndvd_pow hp hk (by omega))
  have hqFree : ¬ q ∣ A*p^d := ndvd_mul2 hq (ndvd_mul2 hq (seed_free hq (by omega) i w j)
    (ndvd_pow hq hk (by omega))) (ndvd_pow hq hp (by omega))
  have hrFree : ¬ r ∣ A*p^d*q^e := ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr
    (seed_free hr (by omega) i w j) (ndvd_pow hr hk (by omega))) (ndvd_pow hr hp (by omega)))
      (ndvd_pow hr hq (by omega))
  have hsfree : ¬ s ∣ A*p^d*q^e*r^f := ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs
    (seed_free hs (by omega) i w j) (ndvd_pow hs hk (by omega))) (ndvd_pow hs hp (by omega)))
      (ndvd_pow hs hq (by omega))) (ndvd_pow hs hr (by omega))
  have htot : ∑ x ∈ (A * p^d * q^e * r^f * s^g).divisors, x =
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g := by
    rw [sig_mul_pow hs hsfree g,sig_mul_pow hr hrFree f,sig_mul_pow hq hqFree e,
      sig_mul_pow hp hpFree d]
    unfold A
    rw [first_sum hk hks]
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
  have hmem := (by decide +kernel : ∀ n, n < 22 → 2 ≤ n → n ∈ choices) w hw1 hw0
  have hgeo5 : ∀ v, 2 ≤ v → v ≤ k → below (seed i w j) (seedSum i w j) 5 v = false := by
    intro v hv hvk
    obtain ⟨t,ht,hpos⟩ : ∃ t, 0 < t ∧
        firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g =
        2 * (A * p^d * q^e * r^f * s^g) + t := by
      exact ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
    refine possible5 (p := k) (q := p) (r := q) (s := r) (u := s)
      (d := b) (e := d) (f := e) (g := f) (h := g)
      hv hvk (by omega) (by omega) (by omega) (by omega) ht ?_
    simpa only [A,first,firstSum,mul_assoc] using hpos
  have hminProd : first i w j k b * (19*23*29*31) < 10^21 := by
    rw [show (19*23*29*31 : ℕ) = 19*(23*(29*31)) by decide]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul wp
      (Nat.mul_le_mul wq (Nat.mul_le_mul wr ws)))) hlt
  have hsum1 := deficient_prefix (show 0 < A by omega)
    (show 1 < p^d * (q^e * (r^f * s^g)) by
      exact lt_of_lt_of_le (by decide : 1 < 19^4)
        ((Nat.pow_le_pow_left hp19 4).trans hmin4))
    (first_sum hk hks i w j b) hdef
  have hsize1 := lt_of_le_of_lt (Nat.mul_le_mul_left (first i w j k b)
    (Nat.pow_le_pow_left (show k ≤ max 19 (k+2) by omega) 4)) hbound
  obtain ⟨hor,hkg,hrow⟩ := choose p q hmem hw0 hk hks hi hj hb hcap5 hminProd hsum1 hsize1 hgeo5
  have hseed := start_covered hmem hw0 hi hj hor
  have h0 : Covered w A (firstSum i w j k b) := extend hseed hk hfk (by omega) hkg b
  have hdMax : d ≤ 10 := by
    by_contra! hc
    have hz : 19^11 ≤ p^d := (Nat.pow_le_pow_left (by omega : 19 ≤ p) 11).trans
      (Nat.pow_le_pow_right hp.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul hz (Nat.mul_le_mul wq (Nat.mul_le_mul wr ws)))) hlt
    exact absurd hn (by decide)
  have hc4 : A * p^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin4) (by simpa only [A,mul_assoc] using hlt)
  have heMax : e ≤ 10 := by
    by_contra! hc
    have hz : 23^11 ≤ q^e := (Nat.pow_le_pow_left (by omega : 23 ≤ q) 11).trans
      (Nat.pow_le_pow_right hq.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul hz (Nat.mul_le_mul wr ws)))) hlt
    exact absurd hn (by decide)
  have hmin3 : q^3 ≤ q^e * (r^f * s^g) := by
    rw [show q^3 = q * (q * q) by ring]
    exact Nat.mul_le_mul hqe (Nat.mul_le_mul ((show q ≤ r by omega).trans hrf) ((show q ≤ s by omega).trans hsg))
  have hc3 : A * p^d * q^3 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin3) (by simpa only [A,mul_assoc] using hlt)
  obtain ⟨t0,ht0,hpos⟩ : ∃ t, 0 < t ∧
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g =
      2 * (A * p^d * q^e * r^f * s^g) + t := by
    exact ⟨_,Nat.sub_pos_of_lt hbig,(Nat.add_sub_of_le hbig.le).symm⟩
  have g4 : ∀ v, 2 ≤ v → v ≤ p → below A (firstSum i w j k b) 4 v = false := by
    intro v hv hvp
    refine possible4 (q := p) (r := q) (s := r) (u := s) (e := d) (f := e) (g := f) (h := g)
      hv hvp (by omega) (by omega) (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have g3 : ∀ v, 2 ≤ v → v ≤ q → below (A * p^d) (firstSum i w j k b * sigmaPE p d) 3 v = false := by
    intro v hv hvq
    refine possible3 (r := q) (s := r) (u := s) (f := e) (g := f) (h := g)
      hv hvq (by omega) (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have hA1 : 264537 ≤ A * p^d := Nat.mul_le_mul hA0 wp
  have hs1 := deficient_prefix (show 0 < A * p^d by omega)
    (show 1 < q^e * (r^f * s^g) from lt_of_lt_of_le (by decide : 1 < 23^3)
      ((Nat.pow_le_pow_left hq23 3).trans hmin3))
    ((sig_mul_pow hp hpFree d).trans (congrArg (· * sigmaPE p d) h0.total))
    (by simpa only [A,mul_assoc] using hdef)
  have safe₄ := growth_begin hw0 hi hj hk hks hb
  obtain ⟨hpg,hgo3⟩ := step_ok (L := 70000) (by omega) hsum1 hc4 g4 (by decide) safe₄
  have safe₃ : safe3 (A*p^d) (firstSum i w j k b * sigmaPE p d) (p+2) = true := by
    refine follow_ok (L := 1310000) hp (by omega) hkp hd hA0 hp19 (by decide) (by decide)
      (fun h => safe_large h) ?_
    exact hgo3.imp_left (fun h => (by decide : 1310000 ≤ 70000*19).trans (Nat.mul_le_mul h wp))
  obtain ⟨hqg,hgo2⟩ := step_ok (L := 1310000) (by omega) hs1 hc3 g3 (by decide) safe₃
  have safe₂ : safe2 (A*p^d*q^e) (firstSum i w j k b * sigmaPE p d * sigmaPE q e) (q+2) = true := by
    refine follow_ok (L := 30000000) hq (by omega) hq0 he hA1 hq23 (by decide) (by decide)
      (fun h => safe_large h) ?_
    exact hgo2.imp_left (fun h => (by decide : 30000000 ≤ 1310000*23).trans (Nat.mul_le_mul h wq))
  have h1 := extend h0 hp hpFree (by omega) hpg d
  have h2 := extend h1 hq hqFree (by omega) hqg e
  have hs2 := deficient_prefix (show 0 < A * p^d * q^e from
      Nat.mul_pos (by omega) (pow_pos hq.pos _))
    (show 1 < r^f * s^g from lt_of_lt_of_le (by decide : 1 < 29*31) (Nat.mul_le_mul wr ws))
    h2.total (by simpa only [A,mul_assoc] using hdef)
  have hA2 : 6084351 ≤ A * p^d * q^e := Nat.mul_le_mul hA1 wq
  have hfMax : f ≤ 8 := by
    by_contra! hc
    have hz : 29^9 ≤ r^f := (Nat.pow_le_pow_left hr29 9).trans (Nat.pow_le_pow_right hr.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp
      (Nat.mul_le_mul wq (Nat.mul_le_mul hz ws)))) hlt
    exact absurd hn (by decide)
  have hmin2 : r^2 ≤ r^f * s^g := by
    rw [pow_two]
    exact Nat.mul_le_mul hrf ((show r ≤ s by omega).trans hsg)
  have hc2 : A * p^d * q^e * r^2 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin2) (by simpa only [A,mul_assoc] using hlt)
  have g2 : ∀ v, 2 ≤ v → v ≤ r → below (A*p^d*q^e)
      (firstSum i w j k b * sigmaPE p d * sigmaPE q e) 2 v = false := by
    intro v hv hvr
    refine possible2 (s := r) (u := s) (g := f) (h := g) hv hvr (by omega) ht0 ?_
    simpa only [mul_assoc] using hpos
  have hrg := (step_ok (L := 30000000) (by omega) hs2 hc2 g2 (by decide) safe₂).1
  have h3 := extend h2 hr hrFree (by omega) hrg f
  have hA3 : 170000000 ≤ A * p^d * q^e * r^f :=
    (by decide : 170000000 ≤ 6084351*29).trans (Nat.mul_le_mul hA2 wr)
  obtain ⟨t,ht,heq⟩ : ∃ t ∈ holes w,
      firstSum i w j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f * sigmaPE s g =
        2*(A * p^d * q^e * r^f * s^g)+t := by
    by_cases hfit : 5*s+400 ≤ A * p^d * q^e * r^f
    · have h4 := extend h3 hs hsfree (by omega) hfit g
      obtain ⟨t,ht,hex⟩ := small_gap h4.member h4.lower h4.factor
        (by simpa only [A,mul_assoc] using hw) h4.interval
      exact ⟨t,ht,h4.total.symm.trans hex⟩
    have hlarge : 30000000 ≤ s := by omega
    have hsize : A * p^d * q^e * r^f * s^g < 10^21 := by simpa only [A,mul_assoc] using hlt
    have hg1 : g = 1 := by
      by_contra! hc
      have hz := (Nat.pow_le_pow_left hlarge 2).trans (Nat.pow_le_pow_right hs.pos (by omega : 2 ≤ g))
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA3 hz) hsize) (by decide)
    have hc : A * p^d * q^e * r^f < 40000000000000 := by
      by_contra! h
      exact absurd (lt_of_le_of_lt (Nat.mul_le_mul h (hlarge.trans hsg)) hsize) (by decide)
    have heven := even_total hw0 hk hp hq hr hks hp19 hq23 hr29 hi hj hb hd he hf hc
    have hs3 := deficient_prefix (show 0 < A * p^d * q^e * r^f by omega)
      (show 1 < s^g by omega) h3.total (by simpa only [A,mul_assoc] using hdef)
    subst g
    rw [pow_one] at hbig htot ⊢
    exact last_gap h3 hA3 hsfree (by omega) heven hs3
      (by simpa only [A,mul_assoc,pow_one] using hw) hbig htot
  have ht0 : 0 < t := (by decide +kernel :
    ∀ x ∈ ([2,5,6,15,18,27,36,57,78] : List ℕ), 0 < x) t ht
  have h27 : ¬ (3 ≤ w ∧ 27 ≤ t ∧ bad w (t-27) = false) := by
    rintro ⟨hw3,hrest⟩
    let R := p^d * (q^e * (r^f * s^g))
    have hR : 1 < R := lt_of_lt_of_le (by decide : 1 < 19^4)
      ((Nat.pow_le_pow_left hp19 4).trans hmin4)
    have hn : 27 ∣ A := (((show 27 ∣ 3^w from pow_dvd_pow 3 hw3).mul_right (7^i)).mul_right
      (13^j)).mul_right (k^b)
    have hsmall : 27 ∈ (A*R).properDivisors := by
      have hl := Nat.le_of_dvd (by omega : 0 < A) hn
      have hh : A < A*R := by simpa using Nat.mul_lt_mul_of_pos_left hR (by omega : 0 < A)
      exact Nat.mem_properDivisors.mpr ⟨hn.mul_right _,by omega⟩
    have h819 : 819 ∣ A*R := (hseed.factor.mul_right (k^b)).mul_right R
    refine not_shifted hmem (by decide : 495 ≤ 819) (dvd_refl _) h819 hsmall
      (by decide) hw ht ?_ hrest
    simpa only [R,mul_assoc] using htot.trans heq
  have hshift : ¬ (k ≤ t ∧ bad w (t-k) = false) := by
    let R := p^d * (q^e * (r^f * s^g))
    have hR : 1 < R := lt_of_lt_of_le (by decide : 1 < 19^4)
      ((Nat.pow_le_pow_left hp19 4).trans hmin4)
    have hkA : k ∣ A := (dvd_pow_self k (by omega : b ≠ 0)).mul_left _
    have hkn : k ∈ (A*R).properDivisors := by
      have hl := Nat.le_of_dvd (by omega : 0 < A) hkA
      have hh : A < A*R := by simpa using Nat.mul_lt_mul_of_pos_left hR (by omega : 0 < A)
      exact Nat.mem_properDivisors.mpr ⟨hkA.mul_right _,by omega⟩
    refine not_shifted hmem hseed.lower hseed.factor
      ((show seed i w j ∣ A from dvd_mul_right _ _).mul_right R) hkn hfk hw ht ?_
    simpa only [R,mul_assoc] using htot.trans heq
  have wrs := clean_mul (clean_power hr (by omega) f) (clean_power hs (by omega) g)
  have wqrs := clean_mul (clean_power hq (by omega) e) wrs
  have wpqrs := clean_mul (clean_power hp (by omega) d) wqrs
  have hr1 := max_le hr29 hr0
  have hgMax : g ≤ 8 := by
    by_contra! hc
    have hz : 31^9 ≤ s^g := (Nat.pow_le_pow_left hs31 9).trans (Nat.pow_le_pow_right hs.pos hc)
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp
      (Nat.mul_le_mul wq (Nat.mul_le_mul wr hz)))) hlt) (by decide)
  have hsize : A*p^d*q^e*r^f*s^g < 10^21 := by simpa only [A,mul_assoc] using hlt
  have hs3 := deficient_prefix (show 0 < A * p^d * q^e * r^f by omega)
    (show 1 < s^g by omega) h3.total (by simpa only [A,mul_assoc] using hdef)
  refine no_row hp hq hr hs hr1 hs0 hf hfMax hg hgMax hp0 hq1 hd he hdMax heMax hrow ht
    h27 hshift hc4 hc3 g4 g3 g2 hc2 hs3 hsize (by simpa only [A,mul_assoc] using heq) ?_ ?_ ?_
  · have hl : (max 19 (k+2))^4 ≤ (p^d * (q^e * (r^f * s^g))) := hmin
    have hpos : 1 < (p^d * (q^e * (r^f * s^g))) := lt_of_lt_of_le (by decide : 1 < 19^4)
      (le_trans (Nat.pow_le_pow_left (by omega) 4) hl)
    refine cut_false h0 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wpqrs ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 23 (p+2))^3 ≤ (q^e * (r^f * s^g)) := (Nat.pow_le_pow_left hq1 3).trans hmin3
    have hpos : 1 < (q^e * (r^f * s^g)) := lt_of_lt_of_le (by decide : 1 < 23^3)
      (le_trans (Nat.pow_le_pow_left (by omega) 3) hl)
    refine cut_false h1 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wqrs ?_
      (by simpa only [A,mul_assoc] using hdef) (by simp [extra])
    simpa only [A,mul_assoc] using heq
  · have hl : (max 29 (q+2))^2 ≤ (r^f * s^g) := (Nat.pow_le_pow_left hr1 2).trans hmin2
    have hpos : 1 < (r^f * s^g) := lt_of_lt_of_le (by decide : 1 < 29^2)
      (le_trans (Nat.pow_le_pow_left (by omega) 2) hl)
    refine cut_false h2 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wrs ?_
      (by simpa only [A,mul_assoc] using hdef)
      (extra_two_false (lo := max 29 (q+2)) hr hs (by omega) hr1 (by omega) hf hfMax hg)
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

private lemma data_of_mem {n : ℕ} (ho : Odd n) (h5 : ¬ 5 ∣ n) (h11 : ¬ 11 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ primeCoordinates n) :
    x.1.Prime ∧ Odd x.1 ∧ (x.1 ≠ 5 ∧ x.1 ≠ 11) ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := primeCoordinates_prime_pos hx
  refine ⟨hp,primeCoordinates_odd ho hx,?_,he⟩
  obtain ⟨p,e⟩ := x
  have h := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
  exact ⟨fun heq => h5 (heq ▸ h),fun heq => h11 (heq ▸ h)⟩

end WeirdEightSevenThirteen

open WeirdEightSevenThirteen

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1.H2]
  intro n hlt ho ha hdef h3 hc hlo hhi h5 h7 h11 h13
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,n.factorization 3) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, rfl⟩
  have h7m : (7,n.factorization 7) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h7,hn0⟩, rfl⟩
  have h13m : (13,n.factorization 13) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h13,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h5 h11
  have hpw := primeCoordinates_pairwise n
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw h3m h7m h13m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨l,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hl,ol,nl,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := next_pair hpw oz oy
  have h7y : 7 ≤ y := by
    have hy0 : 3+2 ≤ y := hpw1.1
    have := Nat.odd_iff.mp oy
    omega
  have h7m' := (List.mem_cons.mp h7m).resolve_left (by simp)
  have hm7 := first_of_pairwise hpw1.2 h7m' h7y
  have hy7 : y = 7 := (Prod.mk.inj hm7).1
  subst y
  have hpw2 := next_pair hpw1.2 oy ol
  have hl0 : 7+2 ≤ l := hpw2.1
  have h13l : 13 ≤ l := by
    by_contra! hs
    exact (by decide +kernel : ∀ x, x < 13 → 9 ≤ x → x ≠ 11 → ¬ x.Prime) l hs hl0 nl.2 hl
  have h13m' := (List.mem_cons.mp h13m).resolve_left (by simp)
  have h13m'' := (List.mem_cons.mp h13m').resolve_left (by simp)
  have hm13 := first_of_pairwise hpw2.2 h13m'' h13l
  have hl13 : l = 13 := (Prod.mk.inj hm13).1
  subst l
  have hpw3 := next_pair hpw2.2 ol ok
  have hk0 : 13+2 ≤ k := hpw3.1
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
    exact (by decide +kernel : ∀ z, z < 17 → 15 ≤ z → ¬ z.Prime) k h hk0 hk
  have hfinish : first i (n.factorization 3) j k b * (p^d * (q^e * (r^f * s^g))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,seed,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  rw [← hfinish] at hlt hw hdef
  exact ruled_out hlo hhi hi hj hb hk hks hp hq hr hs hp0 hq0 hr0 hs0 hd he hf hg hlt hw hdef
