import OMAReductions.R_oeis_a361301_R1

open OMA.S_oeis_a361301

/-!
For each of 24 candidate summands, the certificate checks practicality from a
descending divisor list and primitivity from explicit gaps in divisor subset
sums. Shifting the mask of odd primes by each even summand covers the interval.

The open sibling reduction in PR #160027 reports a C sieve through 10^9 for
a family of such representations. Here Lean checks every required instance
for 1 ≤ n ≤ 10,000 directly, including the primality of each certified prime.
-/
-- Credit: @Cameron-Lyons

-- A divisor at most one beyond the previous total extends the interval of subset sums.
private def covered : List ℕ → Bool
  | [] => true
  | d :: l => decide (d ≤ l.sum + 1) && covered l

private theorem subsets {l : List ℕ} (hn : l.Nodup) (hc : covered l = true) :
    ∀ k ≤ l.sum, ∃ s ⊆ l.toFinset, ∑ i ∈ s, i = k := by
  induction l with
  | nil => simp
  | cons d l ih =>
    obtain ⟨hnew, hu⟩ := List.nodup_cons.mp hn
    simp only [covered, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hd,hl⟩ := hc
    intro k hk
    rw [List.sum_cons] at hk
    by_cases h : k ≤ l.sum
    · obtain ⟨s, hs, he⟩ := ih hu hl k h
      exact ⟨s, hs.trans (by simp), he⟩
    · obtain ⟨s, hs, he⟩ := ih hu hl (k - d) (by omega)
      have hdmem : d ∉ s := fun hd => hnew (List.mem_toFinset.mp (hs hd))
      refine ⟨insert d s, ?_, ?_⟩
      · simpa only [List.toFinset_cons] using Finset.insert_subset_insert d hs
      · rw [Finset.sum_insert hdmem, he]; omega

private def sourceOK (r : ℕ) (l : List ℕ) : Bool :=
  decide (0 < r ∧ r ≤ l.sum ∧ l.Nodup) && l.all (fun d => decide (d ∣ r)) && covered l

private theorem practical_of_ok {r : ℕ} {l : List ℕ} (h : sourceOK r l = true) : IsPractical r := by
  simp only [sourceOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr,hsize,hnd⟩,hdiv⟩,hcov⟩ := h
  refine ⟨hr, fun k _ hk => ?_⟩
  obtain ⟨s,hs,he⟩ := subsets hnd hcov k (hk.trans hsize)
  exact ⟨s, fun d hd => Nat.mem_divisors.mpr
    ⟨of_decide_eq_true (List.all_eq_true.mp hdiv d (List.mem_toFinset.mp (hs hd))), hr.ne'⟩, he⟩

-- To rule out practicality at m, exhibit a k larger than the sum of all divisors ≤ k.
private def smallDivisors (m k : ℕ) := (Finset.range (k+1)).filter (fun d => d ∣ m)
private def gap (m k : ℕ) : Bool := decide (1 ≤ k ∧ k ≤ m ∧ (∑ d ∈ smallDivisors m k, d) < k)

private theorem gap_sound {m k : ℕ} (h : gap m k = true) : ¬ IsPractical m := by
  obtain ⟨hk,hm,hsmall⟩ := of_decide_eq_true h
  rintro ⟨_,hp⟩
  obtain ⟨s,hs,he⟩ := hp k hk hm
  have hsub : s ⊆ smallDivisors m k := by
    intro d hd
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, (Nat.mem_divisors.mp (hs hd)).1⟩
    have := Finset.single_le_sum (f := id) (fun x _ => Nat.zero_le x) hd
    change d ≤ ∑ x ∈ s, x at this
    omega
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun i _ _ => Nat.zero_le i)
  change (∑ d ∈ s, d) ≤ ∑ d ∈ smallDivisors m k, d at this
  omega

private def gaps : List ℕ := [4,8,13,16,29,32,40,43]

private def primesOK (r : ℕ) : Bool :=
  (List.range 80).all fun p =>
    if p.Prime ∧ p ^ 2 ∣ r then gaps.any (gap (r / p)) else true

private def ws : List (ℕ × List ℕ) := [
  (1, [1]),
  (2, [2, 1]),
  (6, [6, 3, 2, 1]),
  (364, [364, 182, 91, 52, 28, 26, 14, 13, 7, 4, 2, 1]),
  (620, [620, 310, 155, 124, 62, 31, 20, 10, 5, 4, 2, 1]),
  (558, [558, 279, 186, 93, 62, 31, 18, 9, 6, 3, 2, 1]),
  (220, [220, 110, 55, 44, 22, 20, 11, 10, 5, 4, 2, 1]),
  (2412, [2412, 1206, 804, 603, 402, 268, 201, 134, 67, 36, 18, 12, 9, 6, 4, 3, 2, 1]),
  (104, [104, 52, 26, 13, 8, 4, 2, 1]),
  (1888, [1888, 944, 472, 236, 118, 59, 32, 16, 8, 4, 2, 1]),
  (30, [30, 15, 10, 6, 5, 3, 2, 1]),
  (1148, [1148, 574, 287, 164, 82, 41, 28, 14, 7, 4, 2, 1]),
  (304, [304, 152, 76, 38, 19, 16, 8, 4, 2, 1]),
  (5916, [5916, 2958, 1972, 1479, 986, 493, 348, 204, 174, 116, 102, 87, 68, 58, 51, 34, 29, 17, 12, 6, 4, 3, 2, 1]),
  (28, [28, 14, 7, 4, 2, 1]),
  (308, [308, 154, 77, 44, 28, 22, 14, 11, 7, 4, 2, 1]),
  (2920, [2920, 1460, 730, 584, 365, 292, 146, 73, 40, 20, 10, 8, 5, 4, 2, 1]),
  (276, [276, 138, 92, 69, 46, 23, 12, 6, 4, 3, 2, 1]),
  (1880, [1880, 940, 470, 376, 235, 188, 94, 47, 40, 20, 10, 8, 5, 4, 2, 1]),
  (88, [88, 44, 22, 11, 8, 4, 2, 1]),
  (1218, [1218, 609, 406, 203, 174, 87, 58, 42, 29, 21, 14, 7, 6, 3, 2, 1]),
  (272, [272, 136, 68, 34, 17, 16, 8, 4, 2, 1]),
  (20, [20, 10, 5, 4, 2, 1]),
  (66, [66, 33, 22, 11, 6, 3, 2, 1])]

private def valid (a : ℕ × List ℕ) : Bool :=
  sourceOK a.1 a.2 && decide (a.1 < 6400) && primesOK a.1

set_option maxRecDepth 4096 in
private theorem valid_all : ws.all valid = true := by decide +kernel

private theorem practical_sound {a : ℕ × List ℕ} (ha : a ∈ ws) : IsPrimitivePractical a.1 := by
  obtain hv := List.all_eq_true.mp valid_all a ha
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hc, hs⟩,ht⟩ := hv
  have he := practical_of_ok hc
  refine ⟨he, fun p hp hd => ?_⟩
  have hh := Nat.le_of_dvd he.1 hd
  have hsmall : p < 80 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have h := List.all_eq_true.mp ht p (List.mem_range.mpr hsmall)
  simp only [if_pos (And.intro hp hd)] at h
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp h
  exact gap_sound hk

private def sieveProduct : ℕ := 1898143759076170969428526414110767793728175011895349373797246196996101911759765533248506853474785138972002542682916216702019230820297304827075914771733278062452780211579860725280286887880928321116599494314557440000000000000000000000000000000000

private theorem sieveProduct_eq : sieveProduct = Nat.factorial 141 := by decide +kernel

private def isPrimeFast (n : ℕ) : Bool :=
  if 141 < n ∧ n < 142 * 142 then decide (n.Coprime sieveProduct)
  else decide n.Prime

private theorem isPrimeFast_sound (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with h
  · rw [decide_eq_true_eq, sieveProduct_eq]
    constructor
    · intro hc
      apply Nat.prime_def_le_sqrt.mpr
      refine ⟨by omega, ?_⟩
      intro d hd hs hdvd
      have hmin := (Nat.coprime_factorial_iff (show n ≠ 1 by omega)).mp hc
      have hsmall : n.sqrt < 142 := Nat.sqrt_lt.mpr h.2
      have := Nat.minFac_le_of_dvd hd hdvd
      omega
    · exact fun hp => hp.coprime_factorial_of_lt h.1
  · simp

-- Bit i certifies that 2*i+1 is prime.
private def mask : ℕ := 6869046054595357522505996529097862953479994693465062222721378348771246323087092697222352662678344220037953885785798273378357478269746697504264089262046437405710604814334296000676435051778500198211036176600732935791609782701104795714678100399510845123565474919905854512086721426471783350877449872240066566039624387340772855134236224091821941112353528085179596025487223328681004649500315408075365512362295251228597096083722233513885457691935886273107428549326557277111889832106320695879709366646797350887283874168323239733560657058763826087602984017192424193209241221950647772899063301397830770069498359183323082137122003345546873892782274537934520698941991802882469794111371294493054841932296733757708023729019833440256268344863377823727506181827579768489016454884319596388778195822131904873314200566425914551670965148485772670744777148174692000883338480013647928200482609061061738273271853547365555020032598541495694279992585781126074408835981116312529511407530603041795035750712482443782246212004150225857044864552098212386670919281147930993659268368616075981877945167211800053816133828253469056922792067773485318613266697995443731574767165543577786442285622541343444124195905153187004912642238502146451705460058225982977514189275060477644251273572945550557518576165896131812307449442795121058804754388984335519366289783234604792769788229201092030137718601320956403038862300427639079732530633264938266169872626157714597533552845716475734745131485029353297370258812861114336144401245392044524834739278959262129493866285503936064652676941759087321917981352563569089441611759310380889711680548402557974758516199371561345523253879549038682742927186699119672441164719089200288537154753579909007626641366039992980384053269627873991972926770902893491752434495513830235938280117467275723113229010685029505915436759021657681600379180981910111657934300766583548111203650196282132830639286350539289631573486409027088815157275403529719705636495644563319006410683288423032259833629775688779844943589018045662702283390708086997264607126619830943039317420332803385506227003774907451442524430973644437313229529647449867745715229853498202935520866245377533579208921678780085417910653905880987909104304438564207802077589105668830902556400488205350496468148583328467117950781011606570637228455673692922440233476424292952492194032446079443871501162150697568976300976625953389126179517280125908441842838688894033757937034964300755054531084313687340852938804399597571975146207596006861344316222222626448897524953178440128730908864986043953670367257998451877761501912832802897049536269510800487419449960510839305566544443658940162189952325187243556417076353939748670317811566230558201795275883661090959798838028125755775621545284888009198923994017303072730217043571785072110738756077230446383861276089965621462701755373964691212496976288112038022951408820635077737147145491032221326815434924164914024275644320080908194064617204972412435406513022987811416197845001139314183785475798538667610967387645040207046664488988724266425174894

private def Certified (b : ℕ) : Prop := ∀ i : Fin 500,
  mask.testBit (500*b+i.val) = true → isPrimeFast (2*(500*b+i.val)+1) = true
private theorem primes0 : Certified 0 := by unfold Certified; decide +kernel
private theorem primes1 : Certified 1 := by unfold Certified; decide +kernel
private theorem primes2 : Certified 2 := by unfold Certified; decide +kernel
private theorem primes3 : Certified 3 := by unfold Certified; decide +kernel
private theorem primes4 : Certified 4 := by unfold Certified; decide +kernel
private theorem primes5 : Certified 5 := by unfold Certified; decide +kernel
private theorem primes6 : Certified 6 := by unfold Certified; decide +kernel
private theorem primes7 : Certified 7 := by unfold Certified; decide +kernel
private theorem primes8 : Certified 8 := by unfold Certified; decide +kernel
private theorem primes9 : Certified 9 := by unfold Certified; decide +kernel
private theorem primes10 : Certified 10 := by unfold Certified; decide +kernel
private theorem primes11 : Certified 11 := by unfold Certified; decide +kernel
private theorem primes12 : Certified 12 := by unfold Certified; decide +kernel
private theorem primes13 : Certified 13 := by unfold Certified; decide +kernel
private theorem primes14 : Certified 14 := by unfold Certified; decide +kernel
private theorem primes15 : Certified 15 := by unfold Certified; decide +kernel
private theorem primes16 : Certified 16 := by unfold Certified; decide +kernel
private theorem primes17 : Certified 17 := by unfold Certified; decide +kernel
private theorem primes18 : Certified 18 := by unfold Certified; decide +kernel
private theorem primes19 : Certified 19 := by unfold Certified; decide +kernel
private theorem primes20 : Certified 20 := by unfold Certified; decide +kernel

private theorem block_checked (b : Fin 21) : Certified b.val := by
  fin_cases b <;> first
    | exact primes0
    | exact primes1
    | exact primes2
    | exact primes3
    | exact primes4
    | exact primes5
    | exact primes6
    | exact primes7
    | exact primes8
    | exact primes9
    | exact primes10
    | exact primes11
    | exact primes12
    | exact primes13
    | exact primes14
    | exact primes15
    | exact primes16
    | exact primes17
    | exact primes18
    | exact primes19
    | exact primes20

private theorem bits_sound {n : ℕ} (hn : n ≤ 10000) (hbit : mask.testBit n = true) :
    (2*n+1).Prime := by
  have h := block_checked ⟨n/500, by omega⟩ ⟨n%500, by omega⟩
  change mask.testBit (500 * (n / 500) + n % 500) = true →
    isPrimeFast (2*(500 * (n / 500) + n % 500)+1) = true at h
  rw [Nat.div_add_mod] at h
  exact (isPrimeFast_sound _).mp (h hbit)

-- Shift the odd-prime bitmap by r/2 for each even primitive practical r.
private def sums (ls : List (ℕ × List ℕ)) : ℕ :=
  ls.foldr (fun a acc => if a.1 % 2 = 0 then (mask <<< (a.1/2)) ||| acc else acc) 0

private theorem extract {ls : List (ℕ × List ℕ)} {n : ℕ} (h : (sums ls).testBit n = true) :
    ∃ w ∈ ls, w.1 % 2 = 0 ∧ w.1 / 2 ≤ n ∧ mask.testBit (n - w.1/2) = true := by
  induction ls with
  | nil => simp [sums] at h
  | cons w ls ih =>
    change (if w.1 % 2 = 0 then (mask <<< (w.1/2)) ||| sums ls else sums ls).testBit n = true at h
    by_cases hw : w.1 % 2 = 0
    · rw [if_pos hw, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with ht | ht
      · rw [Nat.testBit_shiftLeft] at ht
        by_cases hle : w.1 / 2 ≤ n
        · exact ⟨w, List.mem_cons_self, hw, hle, by simpa [hle] using ht⟩
        · simp [hle] at ht
      · obtain ⟨a, ha, hg⟩ := ih ht
        exact ⟨a, List.mem_cons_of_mem _ ha, hg⟩
    · rw [if_neg hw] at h
      obtain ⟨a, ha, hg⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hg⟩

private theorem coveredOdds : (sums ws >>> 2) &&& (2 ^ 9999 - 1) = 2 ^ 9999 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a361301_R1.H1 := by
  intro n hn hmax
  by_cases h1 : n = 1
  · subst n
    exact ⟨1, 2, practical_sound (a := (1,[1])) (by decide), Nat.prime_two, rfl⟩
  have hk : n - 2 < 9999 := by omega
  have h := congrArg (fun x : ℕ => x.testBit (n - 2)) coveredOdds
  have hit : (sums ws).testBit n = true := by
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true hk, Bool.and_true, show 2 + (n-2) = n by omega] using h
  obtain ⟨w, hw, heven, hle, hb⟩ := extract hit
  exact ⟨w.1, 2*(n-w.1/2)+1, practical_sound hw, bits_sound (by omega) hb, by omega⟩
