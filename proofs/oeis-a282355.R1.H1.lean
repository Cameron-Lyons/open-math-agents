import OMAReductions.R_oeis_a282355_R1

-- Credit: @Cameron-Lyons

-- Test primality on this finite interval using a gcd with 100 factorial.
private def sieveProduct : ℕ := 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000

private theorem sieveProduct_eq : sieveProduct = Nat.factorial 100 := by decide +kernel

private def isPrimeFast (n : ℕ) : Bool :=
  if 100 < n ∧ n < 101 * 101 then decide (n.Coprime sieveProduct)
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
      have hsmall : n.sqrt < 101 := Nat.sqrt_lt.mpr h.2
      have := Nat.minFac_le_of_dvd hd hdvd
      omega
    · exact fun hp => hp.coprime_factorial_of_lt h.1
  · simp

private def countBlock (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countBlock start k + if isPrimeFast (start + k) then 1 else 0

private theorem count_add (start k : ℕ) :
    Nat.count Nat.Prime (start + k) = Nat.count Nat.Prime start + countBlock start k := by
  induction k with
  | zero => simp [countBlock]
  | succ k ih => simp only [Nat.add_succ, Nat.count_succ, ih, countBlock, Nat.add_assoc, isPrimeFast_sound]

-- Certified prime-indexed primes sufficient for the interval.
private def sources : List (ℕ × ℕ) := [
  (2, 3), (5, 11), (7, 17), (17, 59), (19, 67), (23, 83), (29, 109),
  (31, 127), (37, 157), (41, 179), (43, 191), (47, 211), (53, 241), (59, 277),
  (67, 331), (73, 367), (79, 401), (83, 431), (89, 461), (97, 509), (101, 547),
  (107, 587), (109, 599), (113, 617), (127, 709), (137, 773), (149, 859), (151, 877),
  (179, 1063), (191, 1153), (199, 1217), (211, 1297), (223, 1409), (257, 1621), (277, 1787),
  (293, 1913), (349, 2351), (421, 2909), (443, 3109), (467, 3319), (491, 3517)]

-- Count primes between adjacent entries once, sharing the prefix count.
private def checkSources (start count : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (j,r) :: xs =>
    decide (start ≤ r) && isPrimeFast j && isPrimeFast r &&
    decide (count + countBlock start (r - start) = j - 1) &&
    checkSources r (j - 1) xs

set_option maxRecDepth 8192 in
private theorem sources_checked : checkSources 0 0 sources = true := by decide +kernel

private theorem checkSources_sound {start count : ℕ} {xs : List (ℕ × ℕ)}
    (ha : checkSources start count xs = true) (hc : Nat.count Nat.Prime start = count) :
    ∀ a ∈ xs, a.1.Prime ∧ Nat.nth Nat.Prime (a.1 - 1) = a.2 := by
  induction xs generalizing start count with
  | nil => simp
  | cons b bs ih =>
    rcases b with ⟨j,r⟩
    simp only [checkSources, Bool.and_eq_true, decide_eq_true_eq, isPrimeFast_sound] at ha
    obtain ⟨⟨⟨⟨hle,hj⟩,hr⟩,hd⟩,hnext⟩ := ha
    have hcount : Nat.count Nat.Prime r = j - 1 := by
      have h := count_add start (r - start)
      rwa [show start + (r - start) = r by omega, hc, hd] at h
    intro a hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨hj, hcount ▸ Nat.nth_count hr⟩
    · exact ih hnext hcount a hmem

private theorem source_sound {a : ℕ × ℕ} (ha : a ∈ sources) :
    a.1.Prime ∧ Nat.nth Nat.Prime (a.1 - 1) = a.2 :=
  checkSources_sound sources_checked rfl a ha

private def smallPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

private theorem smallPrimes_checked : smallPrimes.all isPrimeFast = true := by decide +kernel

private def isSemiprime (n : ℕ) : Bool := smallPrimes.any fun p =>
  decide (n % p = 0) && isPrimeFast (n / p)

private theorem semi_sound {n : ℕ} (h : isSemiprime n = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeFast_sound] at h
  exact ⟨p, n / p, (isPrimeFast_sound _).mp (List.all_eq_true.mp smallPrimes_checked _ hp),
    h.2, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)).symm⟩

private def mask : ℕ := 8313942138524115720961867665851289983446417790881366330992325509418562172963131012791973978881675680860899274785362472964956676374974345491543277213022511333215406298088876784251249899327231937425164867684029579002718008581178951845729083026580628628057244789307073545023367582208206824415076946890086580214982271183232929885922352643502999390244951256851469912144125981269390249627934517269367450874844750949608060243874552966970042612361005128514166788714428568763888767852714963326557612543473926325935695803723420941743586454941391909492287567248154328452679144746659983963751889955518210976179379284180468902683501518444306525256315097301360493963172135839444634857807636245378260632393377655191808283383156984152480677348284678321690865865297381588138137575484686346655193284693411505832541807059041568444672395750760239363971047428229587354067913401157647014461566266369117557512313231775472465285636067672823515135458708157931421747688434721184484080234943844076020351468123888033976299442099872421394868360251430145812361918539511877742470712261865431892469732178869509417431262760756777608658528219880150054742453223600571317919063153868013782727139583214133707280714327274884036845376168039324943343555419089545255016222630536637983608201290695094489690601859022105749420364521259470255432623520730955580994029213597033968066782088802766660687734954728039719341325410775153222787729850431365775235821701432648617841451092096613847821606721317404698874846476280295936598984494970250519960786829903080352009097418296148262110099113381341601530551001687588083066720267835468549663156779681725067605324850256040803228915487820295383381185116711325706564246001787742758502922720466274460914646972643146268833272607633269661309628327538328217608464563539247565311712334588808386487441978078969156067954456285013090647072772877651504733703551155565133357985519530357094736502723923541557626382271232674561773909619812585456797328662087948617773682683981473900529104411109311415185665108854501388611079456601672413349087097759053045029867700606547695156023727824172862329879891331708257675625374614083513586273137614453412812477533999332283604300426141393296416771298701037140723335368603416377448796524804334637563524337800269641537544744914951103372848942289199323280818935869703720466163936035536595999480847765976560506963185838600187327442722214627970961315537853855221690534771792624085444403774445402828936180470786878361787831280948216562104831266469792120294161798740588754811684343192798599997726838277262978217358963810573297283939870416306392520052211633694147727643193263978450515705907333497921456668687891488269021690542998378904652056381610240878818935812630995893188844735262245231670603631329988390671070622477912850583863845536968836170023079237240189445220105112920334210080011112089676928296432164833875365136484175714331560242230763261676778730754139769413649813346345244209207945377804809994608655372030480940058945702067793693510814973065280928947638927537769348860589778449589126736
-- Every set bit has a certified semiprime witness. Check in blocks to limit memory.
private def Certified (b : ℕ) : Prop := ∀ i : Fin 500,
  mask.testBit (500 * b + i.val) = true → isSemiprime (500 * b + i.val) = true

private theorem block0 : Certified 0 := by unfold Certified; decide +kernel
private theorem block1 : Certified 1 := by unfold Certified; decide +kernel
private theorem block2 : Certified 2 := by unfold Certified; decide +kernel
private theorem block3 : Certified 3 := by unfold Certified; decide +kernel
private theorem block4 : Certified 4 := by unfold Certified; decide +kernel
private theorem block5 : Certified 5 := by unfold Certified; decide +kernel
private theorem block6 : Certified 6 := by unfold Certified; decide +kernel
private theorem block7 : Certified 7 := by unfold Certified; decide +kernel
private theorem block8 : Certified 8 := by unfold Certified; decide +kernel
private theorem block9 : Certified 9 := by unfold Certified; decide +kernel
private theorem block10 : Certified 10 := by unfold Certified; decide +kernel
private theorem block11 : Certified 11 := by unfold Certified; decide +kernel
private theorem block12 : Certified 12 := by unfold Certified; decide +kernel
private theorem block13 : Certified 13 := by unfold Certified; decide +kernel
private theorem block14 : Certified 14 := by unfold Certified; decide +kernel
private theorem block15 : Certified 15 := by unfold Certified; decide +kernel
private theorem block16 : Certified 16 := by unfold Certified; decide +kernel
private theorem block17 : Certified 17 := by unfold Certified; decide +kernel
private theorem block18 : Certified 18 := by unfold Certified; decide +kernel
private theorem block19 : Certified 19 := by unfold Certified; decide +kernel
private theorem block20 : Certified 20 := by unfold Certified; decide +kernel

private theorem block_checked (b : Fin 21) : Certified b.val := by
  fin_cases b <;> first
    | exact block0
    | exact block1
    | exact block2
    | exact block3
    | exact block4
    | exact block5
    | exact block6
    | exact block7
    | exact block8
    | exact block9
    | exact block10
    | exact block11
    | exact block12
    | exact block13
    | exact block14
    | exact block15
    | exact block16
    | exact block17
    | exact block18
    | exact block19
    | exact block20

private theorem bits_sound {n : ℕ} (hn : n ≤ 10000) (hbit : mask.testBit n = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q := by
  have h := block_checked ⟨n / 500, by omega⟩ ⟨n % 500, by omega⟩
  change mask.testBit (500 * (n / 500) + n % 500) = true →
    isSemiprime (500 * (n / 500) + n % 500) = true at h
  rw [Nat.div_add_mod] at h
  exact semi_sound (h hbit)

private def sums (ws : List (ℕ × ℕ)) : ℕ :=
  ws.foldr (fun w acc => (mask <<< w.2) ||| acc) 0

private theorem extract {ws : List (ℕ × ℕ)} {n : ℕ} (h : (sums ws).testBit n = true) :
    ∃ w ∈ ws, w.2 ≤ n ∧ mask.testBit (n - w.2) = true := by
  induction ws with
  | nil => simp [sums] at h
  | cons w ws ih =>
    change ((mask <<< w.2) ||| sums ws).testBit n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ht | ht
    · rw [Nat.testBit_shiftLeft] at ht
      by_cases hw : w.2 ≤ n
      · exact ⟨w, List.mem_cons_self, hw, by simpa [hw] using ht⟩
      · simp [hw] at ht
    · obtain ⟨v, hv, hk, hp⟩ := ih ht
      exact ⟨v, List.mem_cons_of_mem _ hv, hk, hp⟩

private theorem covered : (sums sources >>> 528) &&& (2 ^ 9473 - 1) = 2 ^ 9473 - 1 := by
  decide +kernel


theorem OMA.solution : OMA.R_oeis_a282355_R1.H1 := by
  intro n hn hmax
  have hk : n - 528 < 9473 := by omega
  have h := congrArg (fun x : ℕ => x.testBit (n - 528)) covered
  have hit : (sums sources).testBit n = true := by
    simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true hk, Bool.and_true,
      show 528 + (n - 528) = n by omega, show n - 528 + 528 = n by omega] using h
  obtain ⟨a, ha, hle, hb⟩ := extract hit
  obtain ⟨hj, he⟩ := source_sound ha
  obtain ⟨p, q, hp, hq, hprod⟩ := bits_sound (by omega) hb
  exact ⟨a.1, p, q, hj, hp, hq, by rw [he, ← hprod]; omega⟩
