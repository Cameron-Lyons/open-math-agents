import OMAReductions.R_oeis_a237643_R1

/-! Every residue is certified for 1 ≤ n ≤ 300. The segmented Eratosthenes sieve and bit-count lemmas are adapted from the merged proof of OeisA238281.conjecture_3.R1.H1. The witnesses are 12-bit positive multipliers, stored in residue order. -/

namespace OMA.PrimeProgression

abbrev Bit (word i : ℕ) := word.testBit i = true

def repeatMarks (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, k =>
      if k = 0 then 0 else
        let h := k/2
        let lower := repeatMarks p d h
        let upper := lower <<< (p*h)
        let extra := if k%2 = 1 then 1 <<< (p*(2*h)) else 0
        lower ||| (upper ||| extra)

private theorem or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by simp [Bit]

private theorem shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i-s) := by simp [Bit]

private theorem one_mark {s i : ℕ} : Bit (1 <<< s) i ↔ i = s := by
  rw [shift_bit]
  by_cases h : s ≤ i
  · simp only [h, true_and, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  · simp [h]
    omega

theorem repeatMarks_bit (p d k i : ℕ) (hk : k < 2^d) :
    Bit (repeatMarks p d k) i ↔ ∃ j < k, i = p*j := by
  induction d generalizing k i with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    simp [Bit, repeatMarks]
  | succ d ih =>
    by_cases hz : k = 0
    · subst k; simp [repeatMarks, Bit]
    rw [repeatMarks, if_neg hz]
    dsimp only
    have hd : k/2 < 2^d := by rw [Nat.pow_succ] at hk; omega
    rw [or_bit, or_bit, shift_bit, ih (k/2) i hd]
    have sec : Bit (repeatMarks p d (k/2)) (i-p*(k/2)) ↔
        ∃ j < k/2, i-p*(k/2) = p*j := ih _ _ hd
    rw [sec]
    constructor
    · rintro (⟨j, hj, eq⟩ | (⟨hle, j, hj, hq⟩ | tail))
      · exact ⟨j, by omega, eq⟩
      · refine ⟨k/2+j, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
      · by_cases h : k%2 = 1
        · rw [if_pos h, one_mark] at tail
          exact ⟨2*(k/2), by omega, tail⟩
        · rw [if_neg h] at tail
          simp [Bit] at tail
    · rintro ⟨j,hj,rfl⟩
      by_cases hj' : j < k/2
      · exact Or.inl ⟨j,hj',rfl⟩
      · right
        by_cases hhigh : j < 2*(k/2)
        · left
          exact ⟨Nat.mul_le_mul_left p (by omega), j-k/2, by omega, (Nat.mul_sub p j (k/2)).symm⟩
        · right
          have h0 : k%2 = 1 := by omega
          have h1 : j = 2*(k/2) := by omega
          rw [if_pos h0, one_mark, h1]

def firstOffset (p base : ℕ) : ℕ :=
  p*p/2 + p*((base-p*p/2 +(p-1))/p) - base

def primeMarks (p depth base width : ℕ) : ℕ :=
  let offset := firstOffset p base
  if offset < width then
    repeatMarks p depth (1+(width-1-offset)/p) <<< offset
  else 0

def composite (ps : List ℕ) (depth base width : ℕ) : ℕ :=
  ps.foldr (fun p mask => primeMarks p depth base width ||| mask)
    (if base=0 then 1 else 0)

private theorem mark_contains {p d base width i j : ℕ} (hp : 0 < p)
    (hw : width < 2^d) (hi : i < width)
    (hj : base+i = p*p/2 + p*j) : Bit (primeMarks p d base width) i := by
  let start := p*p/2
  let need := base-start
  let q := (need+(p-1))/p
  change base+i = start+p*j at hj
  have hbase : base ≤ start+p*q := by
    have hmod := Nat.mod_lt (need+(p-1)) hp
    have hdiv := Nat.div_add_mod (need+(p-1)) p
    change p*q+(need+(p-1))%p=need+(p-1) at hdiv
    dsimp [need] at hdiv hmod
    omega
  have hq : q ≤ j := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul, Nat.mul_comm j p]
    dsimp [need]
    omega
  let t := j-q
  let offset := firstOffset p base
  have ht : p*t = p*j-p*q := Nat.mul_sub p j q
  have hoff : offset = start+p*q-base := rfl
  have he : i = offset+p*t := by
    rw [ht,hoff]
    have hmul := Nat.mul_le_mul_left p hq
    omega
  have hinside : offset < width := by omega
  have hcount : t < 1+(width-1-offset)/p := by
    have hm : p*t ≤ width-1-offset := by omega
    have hdiv := (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using hm : t*p ≤ width-1-offset)
    omega
  have hdepth : 1+(width-1-offset)/p < 2^d := by
    have hd := Nat.div_le_self (width-1-offset) p
    omega
  unfold primeMarks
  rw [if_pos hinside, shift_bit]
  refine ⟨by omega, (repeatMarks_bit _ _ _ _ hdepth).mpr ⟨t,hcount,?_⟩⟩
  omega

private theorem marked_if_mem {ps : List ℕ} {p depth base width i : ℕ}
    (hp : p ∈ ps) (hm : Bit (primeMarks p depth base width) i) :
    Bit (composite ps depth base width) i := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    change Bit (primeMarks q depth base width ||| composite ps depth base width) i
    rw [or_bit]
    rcases List.mem_cons.mp hp with rfl|h
    · exact Or.inl hm
    · exact Or.inr (ih h)

private theorem unit_marked (ps : List ℕ) (depth width : ℕ) :
    Bit (composite ps depth 0 width) 0 := by
  induction ps with
  | nil => simp [composite, Bit]
  | cons p ps ih =>
    change Bit (primeMarks p depth 0 width ||| composite ps depth 0 width) 0
    exact or_bit.mpr (Or.inr ih)

private theorem odd_factor {p q x : ℕ} (he : x=p*q) (odd : x%2=1) :
    p%2=1 ∧ q%2=1 := by
  rw [he, Nat.mul_mod] at odd
  have hp := Nat.mod_lt p (by decide : 0<2)
  have hq := Nat.mod_lt q (by decide : 0<2)
  have notp : p%2≠0 := by intro h; simp [h] at odd
  have notq : q%2≠0 := by intro h; simp [h] at odd
  omega

theorem unmarked_prime {ps : List ℕ} {bound depth base width i : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hwidth : width < 2^depth) (hi : i<width)
    (hxbound : 2*(base+i)+1 < (bound+1)^2)
    (hx : (composite ps depth base width).testBit i = false) :
    (2*(base+i)+1).Prime := by
  let x := 2*(base+i)+1
  have hpos : 0<x := by dsimp [x]; omega
  have hn : x ≠ 1 := by
    intro eq
    have hb : base=0 := by dsimp [x] at eq; omega
    have hz : i=0 := by dsimp [x] at eq; omega
    rw [hb,hz] at hx
    have hu := unit_marked ps depth width
    change (composite ps depth 0 width).testBit 0 = true at hu
    rw [hx] at hu
    contradiction
  by_contra notPrime
  let p := x.minFac
  have prime : p.Prime := Nat.minFac_prime hn
  have sq : p^2 ≤ x := Nat.minFac_sq_le_self hpos notPrime
  have small : p ≤ bound := by
    by_contra! h
    have hs : (bound+1)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
    change x < (bound+1)^2 at hxbound
    omega
  obtain ⟨q, eq⟩ := Nat.minFac_dvd x
  change x = p*q at eq
  have odd : x%2=1 := by dsimp [x]; omega
  obtain ⟨op, oq⟩ := odd_factor eq odd
  have hp := prime.pos
  have order : p ≤ q := by
    rw [eq, pow_two] at sq
    exact Nat.le_of_mul_le_mul_left sq hp
  let j := (q-p)/2
  have qp : q=p+2*j := by dsimp [j]; omega
  have mul : p*q = p*p + 2*(p*j) := by rw [qp]; ring
  have oddSquare : (p*p)%2=1 := by rw [Nat.mul_mod,op]
  have hline : base+i = p*p/2+p*j := by dsimp [x] at eq; omega
  have hh := marked_if_mem (complete p small prime op) (mark_contains hp hwidth hi hline)
  change (composite ps depth base width).testBit i = true at hh
  rw [hx] at hh
  contradiction

end OMA.PrimeProgression

namespace OMA.PrimePopulation

def population (width word : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, (word.testBit i).toNat

private theorem divide (left right word : ℕ) :
    population (left+right) word = population left word + population right (word >>> left) := by
  unfold population
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_shiftRight]

private theorem crop (width word : ℕ) :
    population width (word % (1 <<< width)) = population width word := by
  unfold population
  apply Finset.sum_congr rfl
  intro i member
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow]
  simp [Finset.mem_range.mp member]

private def octet (word : ℕ) : ℕ := (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256)))%16

set_option maxRecDepth 30000 in
private theorem octet_table : ∀ i : Fin 256, octet i.val = population 8 i.val := by decide +kernel

private theorem octet_exact (word : ℕ) : octet word = population 8 word := by
  have exact_table := octet_table ⟨word%256, Nat.mod_lt _ (by decide)⟩
  have lookup : octet (word%256) = octet word := by simp [octet]
  rw [lookup] at exact_table
  exact exact_table.trans (crop 8 word)

private def pop32 (word : ℕ) : ℕ :=
  octet word + (octet (word >>> 8) + (octet (word >>> 16) + octet (word >>> 24)))

private theorem pop32_exact (word : ℕ) : pop32 word = population 32 word := by
  rw [show (32 : ℕ) = 8+(8+(8+8)) by decide, divide 8 24, divide 8 16, divide 8 8]
  simp only [pop32, octet_exact, ← Nat.shiftRight_add]

private def width (n : ℕ) : ℕ := 32*2^n

private theorem double_width (n : ℕ) : width (n+1) = width n + width n := by
  simp [width, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

private theorem population_full (n : ℕ) : population n ((1 <<< n)-1) = n := by
  unfold population
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      simp [Finset.mem_range.mp hi]
    _ = _ := by simp

def countBlock : ℕ → ℕ → ℕ
  | 0, word => if word = 0 then 0 else
      if word = (1 <<< width 0)-1 then width 0 else pop32 word
  | step+1, word =>
    if word = 0 then 0 else if word = (1 <<< width (step+1))-1 then width (step+1) else
      let half := width step
      countBlock step (word % (1 <<< half)) + countBlock step (word >>> half)

theorem exactCount (depth word : ℕ) : countBlock depth word = population (width depth) word := by
  induction depth generalizing word with
  | zero =>
    by_cases empty : word = 0
    · subst word
      simp [countBlock, population]
    · by_cases full : word = (1 <<< width 0)-1
      · rw [countBlock, if_neg empty, if_pos full, full, population_full]
      · rw [countBlock, if_neg empty, if_neg full]
        exact pop32_exact word
  | succ depth ih =>
    by_cases empty : word = 0
    · subst word
      simp [countBlock, population]
    · by_cases full : word = (1 <<< width (depth+1))-1
      · rw [countBlock, if_neg empty, if_pos full, full, population_full]
      · rw [countBlock, if_neg empty, if_neg full]
        dsimp only
        rw [ih, ih, double_width, divide, crop]

theorem boundedCount (left right word : ℕ) (fit : word < 2^left) :
    population (left+right) word = population left word := by
  have zero : word >>> left = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt fit
  rw [divide, zero]
  simp [population]

theorem card_eq (width word : ℕ) :
    population width word = ((Finset.range width).filter (fun i => word.testBit i)).card := by
  classical
  calc
    population width word = ∑ i ∈ Finset.range width, (if word.testBit i then (1:ℕ) else 0) := by
      unfold population
      apply Finset.sum_congr rfl
      intro i _
      cases word.testBit i <;> decide
    _ = _ := by simp

def prefixPop (depth width word : ℕ) : ℕ :=
  countBlock depth (word % (1 <<< width))

theorem prefixPop_exact {depth width word : ℕ} (h : width ≤ 32*2^depth) :
    prefixPop depth width word = population width word := by
  unfold prefixPop
  rw [exactCount]
  have hw : PrimePopulation.width depth = width+(PrimePopulation.width depth-width) := by
    change width ≤ PrimePopulation.width depth at h
    omega
  conv_lhs => rw [hw,divide,crop]
  have hz : (word % (1 <<< width)) >>> width = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
  simp [hz,population]

def oddCount (width : ℕ) : ℕ :=
  Nat.count (fun i => (2*i+1).Prime) width

def checkedSegment (ps : List ℕ) (markDepth popDepth base width : ℕ) : ℕ :=
  width - prefixPop popDepth width (OMA.PrimeProgression.composite ps markDepth base width)

theorem checkedSegment_lower {ps : List ℕ} {bound markDepth popDepth base width : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (hw : width < 2^markDepth)
    (hpop : width ≤ 32*2^popDepth)
    (limit : 2*(base+width) ≤ (bound+1)^2) :
    checkedSegment ps markDepth popDepth base width ≤
      Nat.count (fun i => (2*(base+i)+1).Prime) width := by
  let word := OMA.PrimeProgression.composite ps markDepth base width
  unfold checkedSegment
  change width - prefixPop popDepth width word ≤ _
  rw [prefixPop_exact hpop,card_eq,Nat.count_eq_card_filter_range]
  have all := Finset.card_filter_add_card_filter_not (s:=Finset.range width) (fun i => word.testBit i = true)
  rw [Finset.card_range] at all
  have decomp : width-((Finset.range width).filter fun i => word.testBit i = true).card =
      ((Finset.range width).filter fun i => ¬word.testBit i = true).card := by omega
  rw [decomp]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hin,hzero⟩ := Finset.mem_filter.mp hi
  have hlt := Finset.mem_range.mp hin
  exact Finset.mem_filter.mpr ⟨hin,OMA.PrimeProgression.unmarked_prime complete hw hlt
    (by omega) (Bool.eq_false_iff.mpr hzero)⟩

theorem checkedSegment_add {ps : List ℕ} {bound markDepth popDepth base width current : ℕ}
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p∈ps)
    (hw : width<2^markDepth) (hpop : width≤32*2^popDepth)
    (limit : 2*(base+width)≤(bound+1)^2) (hc : current ≤ oddCount base) :
    current + checkedSegment ps markDepth popDepth base width ≤ oddCount (base+width) := by
  unfold oddCount at hc ⊢
  rw [Nat.count_add]
  exact Nat.add_le_add hc (checkedSegment_lower complete hw hpop limit)

theorem oddCount_le_primeCounting {n slots : ℕ} (lo : 2 ≤ n) (hi : slots ≤ (n+1)/2) :
    1+oddCount slots ≤ n.primeCounting := by
  let f : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by intro i j eq; change 2*i+1 = 2*j+1 at eq; omega⟩
  let odd := ((Finset.range slots).filter (fun i => (2*i+1).Prime)).map f
  have two : 2 ∉ odd := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
    change 2*i+1 = 2 at eq
    omega
  have incl : insert 2 odd ⊆ Nat.primesLE n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primesLE.mpr ⟨lo,Nat.prime_two⟩
    · obtain ⟨i,hi',eq⟩ := Finset.mem_map.mp hx
      obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hi'
      have hlt := Finset.mem_range.mp hr
      change 2*i+1 = x at eq
      exact Nat.mem_primesLE.mpr ⟨by omega,eq ▸ hp⟩
  have h := Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem two,Nat.primesLE_card_eq_primeCounting] at h
  have hc : odd.card = oddCount slots := by
    unfold odd oddCount
    rw [Finset.card_map,Nat.count_eq_card_filter_range]
  omega

end OMA.PrimePopulation

namespace OMA.PrimePopulation

theorem oddCount_eq_primeCounting {n : ℕ} (hn : 2≤n) :
    n.primeCounting = 1+oddCount ((n+1)/2) := by
  apply le_antisymm ?_ (oddCount_le_primeCounting hn (slots := (n+1)/2) (le_refl _))
  let f : ℕ ↪ ℕ := ⟨fun i => 2*i+1, by
    intro i j eq
    change 2*i+1=2*j+1 at eq
    omega⟩
  let odd := ((Finset.range ((n+1)/2)).filter (fun i => (2*i+1).Prime)).map f
  have two : 2 ∉ odd := by
    intro has
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp has
    change 2*i+1=2 at eq
    omega
  have covers : Nat.primesLE n ⊆ insert 2 odd := by
    intro p hp
    obtain ⟨hpn,prime⟩ := Nat.mem_primesLE.mp hp
    apply Finset.mem_insert.mpr
    rcases prime.eq_two_or_odd with e|r
    · exact Or.inl e
    · right
      have value : 2*(p/2)+1=p := by omega
      have hlt : p/2<(n+1)/2 := by omega
      exact Finset.mem_map.mpr ⟨p/2,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt,value.symm ▸ prime⟩,value⟩
  have h := Finset.card_le_card covers
  rw [Finset.card_insert_of_notMem two,Nat.primesLE_card_eq_primeCounting] at h
  have eq : odd.card=oddCount ((n+1)/2) := by
    unfold odd oddCount
    rw [Finset.card_map,Nat.count_eq_card_filter_range]
  omega

end OMA.PrimePopulation

/- The test uses each odd trial divisor up through the relevant square root. -/
namespace OMA.PrimeSieveBase

private def checks (trial q : ℕ) : Bool :=
  decide (3≤q ∧ q%2=1) &&
  (List.range' 3 (trial-2)).all (fun k => decide (q≤k ∨ q%k≠0))

def smallPrimes (bound trial : ℕ) : List ℕ :=
  (List.range (bound+1)).filter (checks trial)

theorem mem_smallPrimes {q bound trial : ℕ} (hq : q≤bound) (prime : q.Prime) (odd : q%2=1) :
    q ∈ smallPrimes bound trial := by
  unfold smallPrimes checks
  simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨by omega,⟨by have := prime.two_le; omega,odd⟩,?_⟩
  intro k member
  have lower := (List.mem_range'_1.mp member).1
  by_cases order : q≤k
  · exact Or.inl order
  · right
    intro zero
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero zero) (by omega) (by omega) prime

theorem prime_of_mem_smallPrimes {q bound trial : ℕ} (stop : bound<(trial+1)^2)
    (member : q ∈ smallPrimes bound trial) : q.Prime := by
  unfold smallPrimes checks at member
  simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at member
  obtain ⟨within,⟨large,odd⟩,filter⟩ := member
  by_contra hn
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dvd : p∣q := Nat.minFac_dvd q
  have podd : p%2=1 := hp.eq_two_or_odd.resolve_left (by
    intro h
    rw [h] at dvd
    have zero := Nat.mod_eq_zero_of_dvd dvd
    omega)
  have plarge : 3≤p := by have := hp.two_le; omega
  have psmall : p≤trial := by
    by_contra! ht
    have hpow : (trial+1)^2≤p^2 := Nat.pow_le_pow_left ht 2
    have hl := Nat.minFac_sq_le_self (by omega : 0<q) hn
    change p^2≤q at hl
    omega
  have lt : p<q := (Nat.not_prime_iff_minFac_lt (by omega : 2≤q)).mp hn
  have hb : p ∈ List.range' 3 (trial-2) := List.mem_range'_1.mpr ⟨plarge,by omega⟩
  exact (filter p hb).elim (fun h => (Nat.not_le_of_lt lt) h) (fun h => h (Nat.mod_eq_zero_of_dvd dvd))

end OMA.PrimeSieveBase

namespace OMA.PrimePopulation

abbrev Row := ℕ × ℕ × ℕ × ℕ

def popDepth (span : ℕ) : ℕ :=
  if span ≤ 32 then 0 else (span/32).log2+1

private theorem depth_bound (span : ℕ) : span ≤ 32*2^(popDepth span) := by
  unfold popDepth
  split
  · simpa
  · have h : span/32 < 2^((span/32).log2+1) := Nat.lt_log2_self
    omega

def sliceOdd (word left span : ℕ) : ℕ :=
  span - prefixPop (popDepth span) span (word >>> left)

end OMA.PrimePopulation

namespace OMA.PrimeProgression

private theorem prime_of_no_mark {ps : List ℕ} {depth base width i : ℕ}
    (roster : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (hw : width<2^depth)
    (prime : (2*(base+i)+1).Prime) : (composite ps depth base width).testBit i = false := by
  induction ps with
  | nil =>
    by_cases hb : base=0
    · subst base
      have hi : i≠0 := by intro hz; subst i; exact Nat.not_prime_one prime
      change (1 : ℕ).testBit i = false
      exact Bool.eq_false_iff.mpr fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht)
    · simp [composite, hb]
  | cons p ps ih =>
    obtain ⟨hp, odd⟩ := roster p (by simp)
    have tail : (composite ps depth base width).testBit i = false :=
      ih (fun q hq => roster q (List.mem_cons_of_mem _ hq))
    change (primeMarks p depth base width ||| composite ps depth base width).testBit i = false
    rw [Nat.testBit_or, tail, Bool.or_false]
    by_contra hm
    have flagged : Bit (primeMarks p depth base width) i := by
      cases h : (primeMarks p depth base width).testBit i <;> simp_all [Bit]
    let s := p*p/2
    let k := (base-s+(p-1))/p
    let offset := firstOffset p base
    have hoff : offset = s+p*k-base := rfl
    have hbase : base ≤ s+p*k := by
      have hmod := Nat.mod_lt (base-s+(p-1)) hp.pos
      have hdiv := Nat.div_add_mod (base-s+(p-1)) p
      change p*k+(base-s+(p-1))%p=base-s+(p-1) at hdiv
      omega
    change Bit (if offset < width then repeatMarks p depth (1+(width-1-offset)/p) <<< offset else 0) i at flagged
    split at flagged
    · rename_i hinside
      rw [shift_bit] at flagged
      have hdepth : 1+(width-1-offset)/p < 2^depth := by
        have hd := Nat.div_le_self (width-1-offset) p
        omega
      obtain ⟨j, _, hj⟩ := (repeatMarks_bit _ _ _ _ hdepth).mp flagged.2
      have hrow : base+i=s+p*(k+j) := by rw [Nat.mul_add]; omega
      have parity : (p*p)%2=1 := by rw [Nat.mul_mod, odd]
      have hs : 2*s+1=p*p := by dsimp [s]; omega
      have factor : 2*(base+i)+1=p*(p+2*(k+j)) := by
        rw [hrow]
        calc
          2 * (s + p * (k + j)) + 1 = (2*s+1)+2*(p*(k+j)) := by ring
          _ = _ := by rw [hs]; ring
      have lt : p < 2*(base+i)+1 := by
        rw [factor]
        calc
          p < p*2 := by have := hp.pos; omega
          _ ≤ p*(p+2*(k+j)) := Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
      exact (Nat.not_prime_of_dvd_of_lt ⟨_, factor⟩ hp.two_le lt) prime
    · simp [Bit] at flagged

theorem unmarked_iff_prime {ps : List ℕ} {bound depth base width i : ℕ}
    (roster : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hw : width<2^depth) (hi : i<width) (cap : 2*(base+width)≤(bound+1)^2) :
    (composite ps depth base width).testBit i = false ↔ (2*(base+i)+1).Prime :=
  ⟨unmarked_prime complete hw hi (by omega), prime_of_no_mark roster hw⟩

end OMA.PrimeProgression

namespace OMA.PrimePopulation

theorem sliceOdd_exact {ps : List ℕ} {bound markDepth base width left span : ℕ}
    (roster : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hw : width<2^markDepth) (cap : 2*(base+width)≤(bound+1)^2)
    (inside : left+span ≤ width) :
    sliceOdd (OMA.PrimeProgression.composite ps markDepth base width) left span =
      Nat.count (fun i => (2*(base+left+i)+1).Prime) span := by
  let word := OMA.PrimeProgression.composite ps markDepth base width
  unfold sliceOdd
  change span-prefixPop (popDepth span) span (word >>> left) = _
  rw [prefixPop_exact (depth_bound span), card_eq, Nat.count_eq_card_filter_range]
  have all := Finset.card_filter_add_card_filter_not (s:=Finset.range span)
    (fun i => (word >>> left).testBit i = true)
  rw [Finset.card_range] at all
  have decomp : span-((Finset.range span).filter fun i => (word >>> left).testBit i = true).card =
      ((Finset.range span).filter fun i => ¬(word >>> left).testBit i = true).card := by omega
  rw [decomp]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Bool.not_eq_true, Nat.testBit_shiftRight]
  constructor
  · intro ⟨hi, hm⟩
    exact ⟨hi, by simpa only [Nat.add_assoc] using
      (OMA.PrimeProgression.unmarked_iff_prime roster complete hw (by omega) cap).mp hm⟩
  · intro ⟨hi, hp⟩
    exact ⟨hi, (OMA.PrimeProgression.unmarked_iff_prime roster complete hw (by omega) cap).mpr
      (by simpa only [Nat.add_assoc] using hp)⟩

theorem from_two_endpoints {a b : ℕ} (ha : 2≤a) (hab : a≤b) :
    b.primeCounting-a.primeCounting =
      Nat.count (fun i => (2*((a+1)/2+i)+1).Prime) ((b+1)/2-(a+1)/2) := by
  let x := (a+1)/2
  let y := (b+1)/2
  rw [oddCount_eq_primeCounting ha, oddCount_eq_primeCounting (ha.trans hab)]
  let f : ℕ → Prop := fun i => (2*i+1).Prime
  change 1+Nat.count f y-(1+Nat.count f x) = Nat.count (fun i => f (x+i)) (y-x)
  have hsplit : Nat.count f y = Nat.count f x+Nat.count (fun i => f (x+i)) (y-x) := by
    conv_lhs => rw [show y=x+(y-x) by dsimp [x,y]; omega]
    exact Nat.count_add f x (y-x)
  omega

theorem index_bound {n k : ℕ} (hn : 0<n) (h : k.primeCounting<n) : k<Nat.nth Nat.Prime (n-1) := by
  by_contra! hk
  have hp := Nat.prime_nth_prime (n-1)
  have count : (Nat.nth Nat.Prime (n-1)).primeCounting = n := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    unfold Nat.primeCounting'
    rw [Nat.count_succ]
    simp only [hp, if_true]
    rw [show Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1)) = n-1 from Nat.primeCounting'_nth_eq _]
    omega
  have := Nat.monotone_primeCounting hk
  omega

end OMA.PrimePopulation

namespace OMA.ResidueCensus
open OMA.PrimeProgression OMA.PrimePopulation

/-- A composite mask for 4096 odd-number slots and the odd-prime counts at its
65 endpoints spaced 64 slots apart. The two fields use independent checks. -/
abbrev Page := ℕ × ℕ

private def anchor (p : Page) (i : ℕ) := (p.2 >>> (16*i)) % 65536
private def localRank (p : Page) (x : ℕ) :=
  anchor p (x/64) + sliceOdd p.1 (64*(x/64)) (x%64)

private def valid (p : Page) : Prop :=
  ∀ i : Fin 64, anchor p i.val + sliceOdd p.1 (64*i.val) 64 = anchor p (i.val+1)

private instance (p : Page) : Decidable (valid p) := by unfold valid; infer_instance

private def Good (base : ℕ) (p : Page) : Prop :=
  (∀ x < 4096, oddCount (base+x) = localRank p x) ∧
  oddCount (base+4096) = anchor p 64

private theorem buildPage {ps : List ℕ} {bound base : ℕ} {p : Page}
    (roster : ∀ q ∈ ps, q.Prime ∧ q%2=1)
    (complete : ∀ q ≤ bound, q.Prime → q%2=1 → q ∈ ps)
    (cap : 2*(base+4096)≤(bound+1)^2)
    (start : oddCount base = anchor p 0)
    (mask : composite ps 13 base 4096 = p.1)
    (checked : valid p) : Good base p := by
  have step (left span : ℕ) (inside : left+span ≤ 4096) :
      oddCount (base+left+span) = oddCount (base+left) + sliceOdd p.1 left span := by
    have h := sliceOdd_exact roster complete (markDepth:=13) (by decide) cap inside
    rw [mask] at h
    rw [h]
    exact Nat.count_add _ _ _
  have landmarks (i : ℕ) (hi : i ≤ 64) : oddCount (base+64*i) = anchor p i := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have prev := ih (by omega)
      have move := step (64*i) 64 (by omega)
      rw [prev,checked ⟨i,by omega⟩] at move
      simpa [Nat.mul_succ,Nat.add_assoc] using move
  constructor
  · intro x hx
    have h := step (64*(x/64)) (x%64) (by omega)
    rw [landmarks (x/64) (by omega)] at h
    have eq : base+64*(x/64)+x%64 = base+x := by omega
    rw [eq] at h
    exact h
  · exact landmarks 64 (by decide)

private def atPage (pages : Array Page) (slots : ℕ) :=
  localRank (pages[slots/4096]!) (slots%4096)

private def TablesOK (pages : Array Page) (size : ℕ) : Prop :=
  ∀ j < size, Good (4096*j) (pages[j]!)

private theorem atPage_sound {pages : Array Page} {size slots : ℕ}
    (good : TablesOK pages size) (inside : slots < size*4096) :
    oddCount slots = atPage pages slots := by
  have h := (good (slots/4096) (by omega)).1 (slots%4096) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at h

private def GoodResidue (n r : ℕ) : Prop := ∃ k : ℕ,
  1 ≤ k ∧ k ≤ 2*Nat.nth Nat.Prime (n-1) ∧ (k*n).primeCounting%n = r

private def checkRank (pages : Array Page) (size : ℕ) (n p : ℕ) :=
  decide (3 ≤ p ∧ p/2 < size*4096 ∧ 1+atPage pages (p/2) < n)

private theorem checkRank_sound {pages : Array Page} {size n p : ℕ}
    (tables : TablesOK pages size) (checked : checkRank pages size n p = true) :
    p ≤ Nat.nth Nat.Prime (n-1) := by
  obtain ⟨hp, hf, hn⟩ := of_decide_eq_true checked
  have hr := atPage_sound tables hf
  have hpc : (p-1).primeCounting < n := by
    rw [oddCount_eq_primeCounting (by omega),show (p-1+1)/2=p/2 by omega,hr]
    exact hn
  have h := index_bound (by omega) hpc
  omega

private def checkResidue (pages : Array Page) (size n p r k : ℕ) :=
  let slots := (k*n+1)/2
  decide (1 ≤ k ∧ k ≤ 2*p ∧ slots < size*4096 ∧ (1+atPage pages slots)%n = r)

private theorem checkResidue_sound {pages : Array Page} {size n p r k : ℕ} (hn : 2 ≤ n)
    (tables : TablesOK pages size) (hpr : p ≤ Nat.nth Nat.Prime (n-1))
    (checked : checkResidue pages size n p r k = true) : GoodResidue n r := by
  obtain ⟨hk, htop, hf, hmod⟩ := of_decide_eq_true checked
  have hp : 2 ≤ k*n := hn.trans (by simpa using Nat.mul_le_mul_right n hk)
  exact ⟨k,hk,by omega,by rwa [oddCount_eq_primeCounting hp,atPage_sound tables hf]⟩

private def walk (pages : Array Page) (size n p r word : ℕ) : ℕ → Bool
  | 0 => true
  | count+1 => checkResidue pages size n p r (word%4096) &&
      walk pages size n p (r+1) (word >>> 12) count

private theorem walk_sound {pages : Array Page} {size n p start word count : ℕ} (hn : 2 ≤ n)
    (tables : TablesOK pages size) (hpr : p ≤ Nat.nth Nat.Prime (n-1))
    (checked : walk pages size n p start word count = true) :
    ∀ r, start ≤ r → r < start+count → GoodResidue n r := by
  induction count generalizing word start with
  | zero => omega
  | succ count ih =>
    rw [walk,Bool.and_eq_true_iff] at checked
    intro r lo hi
    by_cases eq : start=r
    · exact eq ▸ checkResidue_sound hn tables hpr checked.1
    · exact ih checked.2 _ (by omega) (by omega)

private def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem primes_exact : primes = OMA.PrimeSieveBase.smallPrimes 849 29 := by decide +kernel

private theorem primes_prime : ∀ p ∈ primes, p.Prime ∧ p%2=1 := by
  intro p hp
  rw [primes_exact] at hp
  exact ⟨OMA.PrimeSieveBase.prime_of_mem_smallPrimes (by decide) hp,
    by unfold OMA.PrimeSieveBase.smallPrimes OMA.PrimeSieveBase.checks at hp
       simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hp
       exact hp.2.1.2⟩

private theorem primes_complete : ∀ p ≤ 849, p.Prime → p%2=1 → p ∈ primes := by
  rw [primes_exact]
  intro p hp hprime hodd
  exact OMA.PrimeSieveBase.mem_smallPrimes hp hprime hodd

private def page0 : Page := (0x7dd6fdffdb7ba6fbdbf7fecfefffdf3eb77dbfd2dfbefb6ffebfff2fbf5bf5d6ebfed7fbf5f36be79aedbdde6bfcdfefedfeffeff3f9ef9efdfffb5bbd97edeff77fe6fb7ff7befd7ddbeb76d679fffb5dfdf36fee97fde79fcffebf7b3cf6f9bfbfdf77facde5feefffdeebfcffdbffbbdb66f6edb79f7b36f7fbadd3ffbdf779eefbcf6dfb5bbfd7fdbffefdf5ff6fe79acd7dbb6f75fffb2ffb7badfbc967f7fff7badbffd67d3fd37fecb7cb76dbfff5fbdfb6fe6fbffa5fefbbdd7edfff6d9f6bfddf7f3cd6dfa7b769f7b7efb7bfff7ebe697ff77facff7df6f6cd3fbfdb77f6f9ffd2dfbcff6d6ff3efb7fbdbbcf7ffeede79bcf3cdeffeff2fda7f7d9f6fecffd9b4fbff7fd7cd35feebf797ef3fdafde6ffdb77badfa7dfdb76b7ef3df3d9a7b7ddff92efeffb7f3f9e7d7cd6d9fff7c9ffbaedf5be5ffefe7bfed7dbeebf5de7ffcdafdf7bb6f77faddafdfcb3ef7ebbcf65da5b74f7efaefe7dffb35deff7ffaddf6bf6df6b2dfb59bff3eb6e9fdd3fbb5ffdfeef2cfe7de4fb7bf79edd2ddbff3f9fedbef25bf7f77def96ff6dbbcfbcbff96ffbd9a6bf5d76b7ddf7da4f7d97697ef7fbb6ffff67d2cd3fdefb36beedbdde7fedbb697fb3cf679afb76d7edaef75ff4bf4bf793cfbdfaeb75b77bbddaf9b4f7cb66decdbdbfcfb5d77d2ed679eebb5b769edfa5fbcb36de697df279b5b3cd7e92ed659b4b3491, 0x40303f403e903da03cc03bd03ac03a003930388037803680358034a0341032f03200310030602f402e202d602c302b802ac029a028a027e026e025e02510241023302240213020501f501e101d301c301b601a7019801850176016701550145013401240115010400f100dd00ce00bd00ab0099008600720060004b0035001e0000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask0 : PLift (composite primes 13 0 4096 = page0.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts0 : PLift (valid page0) := ⟨by decide +kernel⟩
private theorem good0 : Good 0 page0 := buildPage primes_prime primes_complete (by decide) (by rfl) mask0.down counts0.down
private def page1 : Page := (0xbecfbdbf7fbffedfaff36ffe97ffff9f7f76d7e92ffefff6f7f9f7fefd6dbe6bfdffff6edb5fb6fbc97ffffd75be4fbdf6ff3ef77bf7f7ebfedbdd7dfbef76be7bfcf6dde7b35feedeff6dfbefbcdefdbddafbbff7ebfff7efb5dedffed779fddf5bbfbf5d76daddafdfdfbebf69bffe7ffcb36bf7f7ef7fbe7b75d6f9feffdbf4ff7befffcdffbf7bfebf6b7fffdff4f7edfebfcf3fff5fff9eed3fd2fdfef3ff77bbfd37fecf3e967bfefeddbfb7ef7efefdefdf7bb6deffadf3fbf7ffcd7ebedffddeefbcfffd6dd75ff6fb5bfff7edaffe4ff5b76fbfd35daffffbefb3ef77bfdbf5feef6eff7db6bfd9efb6efed9f7b76d76fedfafbaef7cbffd7edffbeebb79e7dfddbfffcbb7ff69affe7fecbffd7fdbcf6f9b5fb6f7fd7ff65bb6fb4ffff7df3f9eebfeffefaffaddfff3ff77f6cdf5ff5bf7df6f7efe7feeb7df76fadd7ffbfbfe9e7bfdf2ffb5f3cf7fdffdeddbfbbcfffb7cdfd9b7b7fff7bbdfefdadf3fd7fd6df75fb6bbff77ffcfef9f7bf4bfe9fff77fefbf69eef3efe5db5ff7dfefaed779bff759f79bff3ffe7fffb7fbbcdfdbf5f7cdf6beddf5be7fb5be7feef3fbedf35befdffff5dbef7edf6d3ff279bdb7edffb2fd77fbcbfefe7dbed7dbbeb7eb7fb7dffddecfbf967ffcdf7badfffb7fd3ef379f5ff5feedadf6ddaebb7f6f97ef3fbbdff4f6efbfffdbf5f35fff9eedeffefb7e97eb7fda79eff, 0x76b0760075407450737072b071b070f070106f006e306d806ca06b906ac069f06900686067a066f0660065206440637062b06200612060305f505e905d905c905bc05ae059f059105800576056c055d0551054405370529051d050e050204f604e504d904cc04be04ae049f04940484047504660458044b043b042b042004130403)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask1 : PLift (composite primes 13 4096 4096 = page1.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts1 : PLift (valid page1) := ⟨by decide +kernel⟩
private theorem good1 : Good 4096 page1 := buildPage primes_prime primes_complete (by decide) (by exact good0.2.trans (by decide +kernel)) mask1.down counts1.down
private def page2 : Page := (0xdff5fb7bbdfeebffd7f9b7f7d9f7feefbfffefffd77b7fdbf9eff7ebee96ddb7bedfb5f6efadfbffefb3db76beffe5dbefbfb6ed3ff7ffe7b37ffe97ed6fbf4bbcdffbeffefdf7f7eff7ffcfbfdb6f7e9f7bfdffdfecbbfb77f7dfbfdf6f74be79addeffbcff6fefdbffb79bfffed7fd6eff79f6bbcdf7bfdd3f9bffff97fb3dff7bfcfbfb6effefb7be7fb7fffd7dd27df7fbfffebfdf2dfadf3f9f6d7df35fbdb7efeff6eff7fbef75de7fafd7dfb7b7cf7efbfdefbe7ffe9e79eed3ffecbf596fdfffefdf6b74fffdbfd2fffdbbff7fdbdfe5dedbb5fefdbeffd9fff749eff3fd7ddeeff4f76feeffffe7fbf9f697df3dfbeff7fe7dfdf6fffdf37bef9ffd3fffcf7fd76bfef2dbb5ffef7fbbefe7dfeff6bef97edadbeff77d7fb3dfa7dbcfbef76ffcffdbbcffdbeefefd67df7bbcf6ffbfffffedbf6df6f3dffdbedb36f6e92fdf59bffffbf7bbefeddefb7d97ff3fdbf9feffff66bfdfb7faeffdbf7dfff27dfffbdff7fffdadfbfbb7df6fbdf77bffbfeffed7ffef9fcbf7beffadd6dfbebfdd7efbefe5be7fbe9feb6df77beffb7967feefbf9e4fffbff9adf3fdecf37deff7df3dff7f37fef9eefedffcfbcfffd7ef3f9aff7dff7becdb5fedf7cfee96ff77bb6bfd9fffeff77fe5f37f77fefdbddbfbffb6e9bdfed9fdff6d6ff3ed77ffdf37dffdffd7dbefff59fefacfe7df5fffb6edfef7ffb6bff97edadfff, 0xaa40a990a8c0a830a730a660a560a4a0a390a2f0a240a180a0a09fc09f109e209d409ca09bc09b109a109960988097c096c095c0953094409370929091d0912090708f908ed08de08d008c208b608ad089c088d087f0874086908610854084c083d083008210813080407f907ec07df07d107c107b607a9079b079107830777076b)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask2 : PLift (composite primes 13 8192 4096 = page2.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts2 : PLift (valid page2) := ⟨by decide +kernel⟩
private theorem good2 : Good 8192 page2 := buildPage primes_prime primes_complete (by decide) (by exact good1.2.trans (by decide +kernel)) mask2.down counts2.down
private def page3 : Page := (0xffbfff2dfb7fffb7efbcdfddacffe9ffd6df7dffcfb79effacd6fbf4fb4ffffadfaffbdf37bf7f3ff3fdedbb4dff9fedf7bbdbfffffdfddefde7ffeff6ffcff7be4ffdf7fd6edfdff6ff7b7fd3dfa7feebbffffffffa5dffbfeb67dfffb5da7b75ffeb2ff65dfcfffde7b7df6fdbfff6dffbadff7fbef3d9e7beedffbbdbfff7ed6efb7bedb7fffefeff2fdefbbe9ff9feff5ffdf3ff7fdbfd6dfbff3dbeff7ddbdbeeffcbf6b6cff7df7fbf9ffb7ff7dff6bfffe6d7dfafdfdfbffe6fbfdbfffdf37feebfdf7dba7ffed7ffbfdeffbdbb7de797fdfddb7f76f7fbfddf7be6f7db7edecdffbffbf5ffed2efffdfefbfb6fbbff75dfdbfeb7ebfdf67fedf76f7fb2edf59f5b7d9f79affafdbfbf7f76bfcdedffff3fff79eed3fffffbddeff3fdf7ffdf3cf6fbedff5dfebf7f6ed3ff3fbbdfffd7fd6ed67db5f34bfffacfeffb7f7edfff3fff79e7fbff67feefb5fe7bfff6ffeefffdfcb7dbe7ffdfb7dffff7f7f97dfad9fdf7edfedbff65ff6ff79e7f3ef6fbbeff6ff7fecda79b4fbff6edfffb7fbebfdffefaef7fdefb76f76dfdfbddfebbebffd3cfbdfedfb6deefbff65dfdfffbefbafd3fbeff759f6f7efedfe6ffdfe6ffdd7dbbfbf7bf6defd6fbecfb4feffafdffffff36b77f7cff7fb7bb5fef93ffffbb5bbdfffb7cdedff6b7ef7efeffa7fbffbcd7ef7fd3dfefbfdd6ffbef6fbf5fbfbffbeddb7dfff77dfeff, 0xdb70dae0da00d930d820d760d670d5e0d550d480d3b0d330d240d150d090cfc0cf10ce40cd70cce0cc20cb20ca90c9d0c940c870c7e0c700c630c560c4c0c3f0c330c1f0c130c070bfd0bf20be40bd60bc70bbc0bb00ba70b9e0b900b830b770b650b5c0b4f0b420b350b290b1c0b0f0b010af90aea0adc0ad00ac40ab80aae0aa4)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask3 : PLift (composite primes 13 12288 4096 = page3.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts3 : PLift (valid page3) := ⟨by decide +kernel⟩
private theorem good3 : Good 12288 page3 := buildPage primes_prime primes_complete (by decide) (by exact good2.2.trans (by decide +kernel)) mask3.down counts3.down
private def page4 : Page := (0xfbdb7ff6fd7dfa6fb5befdfdd77dfffbcbffffff3dfefb76ff7f7cf7ddb5f7dffe97fffdffeb77fffffedbffbeb7fbfebeede7fe5f7db7ff7ff37faffb5dfefeefffbf5bb6f679bff77deefbfb77b7ff75dfff75f7ffbedf7bfef35ffffbdd7fdefbf7977f3fdafbbffffde69eef77bfcbfdbf6d6ef7fff4ff5ffefedf6ffbcbf7dfedbdf6fbfdf77f7f9eede5dbfb3f9f7bfcdeffe6bf7ffffbffff9a7f7fffefedff7fa6bf5f6efbff37dfebb6f7ebfff6fffdfbfb77ffdfa5ff5b7ffffdeef77bb7f7f9f7f3fffdfffbfd9fff6edefdf7f3d96f9eefb5badff7f6ff7efbfdecbfcfee9fffaffbdff6fe7bbdf7fdfdbfef7ffaef7f9bdbfdbffd7cd6f9f7b7ef7efbefe59f6fbdfeebeddb7fbdbbff77d7dd77be5ffebf69edfefffffb7bfef3ff6ddbfbb7defbeeff5ffef7edff9efdedbffbfe976f6edf7fbdf7cff7b7df37fecbffdf6dfcffffffb7fffffefda7fafff696f9fdfffbe7bf5f6efbfdefdf5b7fde7dedffdbfefffdf6bbefb5decfbd9ffd7ffffbfcfbdff6fefdb7fe4ffdf7ffbfd3ddeeff7b76dfcff7fb5f37fffb6ff679f5f3eff7bbfdffbe6f7ef76f2fded9bff7e9fff7df3dbe5fffffffaff67dffbfff6ffaddf7faff76dff9fcfb7fa7b3dfeef7ff7fff6bb4be79aedfdfaeff7b77bafffdfadf7eff697cfb7be7ffff7ff7dd779fef3fff6dfdde7fafbb7bf6d7cfbf9bfb3ff7fbffd67ffcbb5d, 0x10bf10b210a6109b108f1086107d107010641056104b104010351027101b100c10010ff60fe70fda0fd30fc50fb80fb10fa50f9a0f900f800f750f680f5d0f510f430f350f290f1b0f100f030ef80eea0edf0ed20ecb0ebf0eb30ea60e990e8f0e830e780e6b0e5d0e510e430e390e2e0e220e160e050df80de90de00dd30dc40db7)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask4 : PLift (composite primes 13 16384 4096 = page4.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts4 : PLift (valid page4) := ⟨by decide +kernel⟩
private theorem good4 : Good 16384 page4 := buildPage primes_prime primes_complete (by decide) (by exact good3.2.trans (by decide +kernel)) mask4.down counts4.down
private def page5 : Page := (0xfdfcbb7fefbefda7dedf3fbfedffffdfedf3cf7ff2ef7d9f6b7f9ffffff2fbe7ff5dfebfddff9b5ffed66f7efbffa7bf7dfefaffe7dfef7df77fbffaddfdbffde7bfdf6ffeffb6ffffaedf5dbfb77fefbefdbfde7b7cffff2ffa79feffcbf7b7ef77bedff7b6edadfffdfef7cf7f9bfde7dffbb6b77bfdfbfbf7fbffef96ed77fb7ffcdeffeffaffffbffbf7fbefbdbbff3cd7fffcfb5ff5ff7d67f7ed6fdfef3fb77bffdf5defb7ed67ffdf7fbfff3ef7f9bff67bffbbdff7d3dfedbbfff59fefbcffdbfffbddf6b7fffffb7fb7beed2ffffdf5b7efffdedfaddfef7fbf79fefafbbdff6defffff6dfbdfbefeff2ef3dfaeff5f7effffb79feffcd67fffdbfbbffffb7fd7dd6fdf7bbfb77dfdd7fdefbbe9fefbeff79f5ffed6ef2fffddfdfb69f7daddfffafffefffb3dfb7ffffffbe696efffbf4fbddf7ffcd77be7f7dbef9affb5facf77bfeffcffdfbfffffee92ff6fffeb7fdffbbcfedfa7b7cbfff3ffbfdf6ffedefdfdd37ffffffde6ffddf7bffbf7f6fbeff77fbfbf7bffd7cfbfdbdfbdf6ef6edff9ffff5be7bbffadfb7f76f77b2edbdfecfffdffbecfbffbffbdd7ed2ddaffe5b7dbf7beddfddbcffeff7d3efad9efbfddfffbede7bfdff4bf7f3ef2dbf7f76b77f7cdfffaeffede7feef7fff6fbdd6fdacdafdfffb5fe6dfdf7dfbdfff9f79bffb7bbfffdfefb6fde5bbcfb4fefb3dfafffebfed77f6dfeffbe, 0x13ba13ad13a413951389137d13701365135b13511345133a132b131c1312130512f912f012e712da12ce12c112b612ab129e12931289127e12721269125b12511245123b122f122212161209120211f311e611d711cc11c211b611aa11a21199118e118211761166115d114b1140113211261116110a10fc10f010e510d910cb10bf)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask5 : PLift (composite primes 13 20480 4096 = page5.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts5 : PLift (valid page5) := ⟨by decide +kernel⟩
private theorem good5 : Good 20480 page5 := buildPage primes_prime primes_complete (by decide) (by exact good4.2.trans (by decide +kernel)) mask5.down counts5.down
private def page6 : Page := (0xfcfffbf5f3ddeff3fde7dbdfb5df7deefafdf6bffff6b7fdb7becf3e9fefefdfdba7ff5b7fdedfe7bf6f75ffebfdf37fefff7977b3ef2dfbdb7efeef6ef7ffbff7dfff97ef3ffe7bfdd7fbfddef9b6fffbe7ffedbdff7fbf96ff2eff7fedbb4b76dffdfffbeb7edeed3ff679edfbdfffdbeff7bf7fbefe7ffdf7fbbff749feffdfffdedfbcb6fffddfdff7bb7ff6facfffbeeff5bf7bbff3dffebbfdfebfff7ddb7f7ff6ebfff6dff7f36feff2fd7d9febf4bffbfedbf9acffed6fdfdd77fb7bbfdfffeffefbf5f7dbeffbddffdefbff9eedfff77df5bfcd6ffaeff7dbff76bf7ffdf3fdbeffebf6b6cfa7feff3ff7fd7ff7ffbebfdd6ffaff6fff5fbdfe79fff67ffebbf9ef9fefafba7bbfd7ffefd7fbb5b7eff7f3ed7f9ffbfeb7ff7efbdfb6f3edfedfff75fefff5d6ef3efb7befffebfefffff5decffffeefbcffddafbf7fefb2fdedff6ff7fef9edffdbeff7e9ffbbefeddbff3dbf79efdbdfe7fbffe6ffdd6fdf7b7fb76fafdf7dfeb77f66fbef359b7ff7fef93effdff5ff6fe7befd2ffefb7e9ffbffff79f5f7ffeebfcfb7fedfbf9fedeef6fbfffbeb7efbfdfdffdf7fd7fdfff65bfff35f7ef6ffff9feff6dffd6fd7fbaef7fd7ef3fff5bf7ffeff6dfcd77bb7bbf97ef3ff67fffbf4f67ffdfb7fbdf77d6f97ffbd9f7f7efef97ff6dfbdbffff79ecdffdfebf5dfebecfe7fe5ffd9ffdeff3fbbfff7d66fecfb, 0x16b516a9169b16901682167416681659164e16431637162e161d1611160415fa15ef15e415d815cd15c415b915ab159b158f1587157e157015641559154c15411537152b151e1511150714fa14ed14e414da14ce14c214b714aa149e149014801476146c145f1453144b144114361429141f1410140313f813eb13e013d213c813ba)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask6 : PLift (composite primes 13 24576 4096 = page6.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts6 : PLift (valid page6) := ⟨by decide +kernel⟩
private theorem good6 : Good 24576 page6 := buildPage primes_prime primes_complete (by decide) (by exact good5.2.trans (by decide +kernel)) mask6.down counts6.down
private def page7 : Page := (0xfe7feff7ffe7bf5b7efbdfafff5fbfb7f9eff7ffbdff597fdbed779eff77bfe9fddbffeff7ef67fbdf37fafffedfef3fdfdfffbbfbf7d3ffedbaef7cf7effffefdedfff9f6fffd7fbbffffb77f3fd77fffb76fff9fdfa7ffdfbfdefd7ffafdb7bfefffbfefedbffff6be7f7ed6fbbeff6f77b6cff5de7fbed679eff7fbb6ffdb7ed7fd7f9efb3ef6ededfa7dfebfff6fffdf3fdfffbfd7ef6ff6ddfff3ffff93cfffde6ff6ffebbdffddfef7fbeef7ddffbf5ffdbf6defdb7bfdfbdbffdafdaddffff6feff7fff5ff5f74ffeffffefdb6f3fdfff2cf7fdfef7eb77feddf59f6fbfb7fbfff77bfdbfdbfffbffb7fedbf7f6ededdb5fadff7fe6d7ff75fb5f37feffeedff9fdbf59fffeddffbbff77dffffefe7beeffddfffeddf5ff6ffffeef6fd2f9e7fbdffffbdfefdbcbfeb77f7ef7f9e7b76d6fbfffffdf6fbebfffeedfdfbfbf7bfef6dfbffaff7cdfff6effffe6fbdb7fd3cdbfffebbebf7fbdfb7feeffff77f7ffeffefb7ddfed7edfddbff35dff9adfffbf6bfdffebeffe5fb4ffcf76deef37bbfffffeef7fd6f9e7bf7f77bbfd6dfbdbb79ffb3cfb7df5ff6fee9aefffffff7ffff9fddbfbb7f7db77fafff7fbcffdb7fb6fff7ffebff9e7dedde7de5ffefeebffff7ffdb3ed76bfcfe5feff3dffedaedf5fbff7ebffd7fdbf9feffdb77bfede5bbff7ed76beef7dfaebfffeedfdf3ffe7ff7b7fdefffdfbfbb7b7f9, 0x198d19831978196d195e1954194919401934192b19211917190c190518f818e818da18cb18bf18b718ab189f1895188a187d1876186c185f18511848183f183118221817180f180617fc17f017e317d717cd17c217b817ab17a11799178b178117721768175a174a173c1736172b17211713170b16fc16ef16e516d716ca16c016b5)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask7 : PLift (composite primes 13 28672 4096 = page7.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts7 : PLift (valid page7) := ⟨by decide +kernel⟩
private theorem good7 : Good 28672 page7 := buildPage primes_prime primes_complete (by decide) (by exact good6.2.trans (by decide +kernel)) mask7.down counts7.down
private def page8 : Page := (0x6fbdbe6ffddbffa7bb7deedfedbfffdb7dbfefafffddecf7fd7fb7dfbfdfdbfffffbbffffbb6fffdf7f3fd3fdafbfebf6beddf5badf3dffff6ffbfff5ffdb77dbef67be5ff6bfffeff75fbfff6bef9bfff7bffff5f7efaffedff7b3f9ff93dffffa6ffdfffb3cfaffb5f7dff6d7ddfdbbfbbdf67dbedbfbe7fbefeffbff65dbff77f7effffaffedf3ef7ff7fd67fbdbbd9f79ffd6d9a7bffb7ff2efaffeff7fd6ed7ef7ffeefbdff7f7df379efb3efe6fbdf3dfacff7ffef7efeffefbbff7fd6ff7d9f7fb79ffbeeffdbe6ffcdf7b7ffef9bff7ff6ebeeff7feebb7f67f2fdbf9fcb7dff7dbdf7fdecb7fff7fbcff7dffbfcf7e9befffdf4ffcfffbedfbfbbfff7ffeffffbfdffffc9eed6ff75ffcfb5dfffaffaffffff4f76fbfda7ffdf37f77bfffedbfff3ddeefffdfdff7bb4de7f7ffff9bff7ed7fb6efe7df5fbdff6ffdfbfbf7ff5defdbcdaffe5bffff7bfdff7feff7ffe7fbff7dda7fffdefdbffe7df7f7dbeff7ffeddf6bf597ffbddfdfbdfbdf6fb6fd37bbdfbdff7ffdff7df6fbcf77deddf7daebffb7e9bcf77feffb5fffdfefe7bf7f7c9ff9befaf9eeff7ff6faedefbfdffebf797dd7ffedbf79effbefb7ffdf3dbeefafdfffbdfbefeedfcfefbadfbddffd6eff7fbdff6be7d6ffffbbff7fff7fbfff7daeffefff97edf5ff6bbfffef3fdb7fe6ffdfefdfdd35feffbefefffcf2d9f7bfed7ebeef7d9fdb74, 0x1c701c621c561c4a1c411c3a1c2e1c1f1c151c081bfd1bf51be81bdc1bcf1bc11bb61bae1ba11b911b861b7b1b6b1b601b561b4a1b3f1b341b261b191b0e1b011af91af51ae41adc1acf1ac41ab91aae1aa31a971a8e1a861a7b1a721a641a561a4d1a3f1a311a261a191a0d1a0119f519eb19df19d419cd19c219b519ab199e198d)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask8 : PLift (composite primes 13 32768 4096 = page8.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts8 : PLift (valid page8) := ⟨by decide +kernel⟩
private theorem good8 : Good 32768 page8 := buildPage primes_prime primes_complete (by decide) (by exact good7.2.trans (by decide +kernel)) mask8.down counts8.down
private def page9 : Page := (0x7f9fdfbfb77feff7ffaefbef7fd3efb5fe7bbddffffed65fb7bbfffff6ff7fbeefff9f6b7dffddbcfffff6f7fd3fbbdbffdf7fafdb7fe4f74befbffdeffadb3effff7efe7dedfb4fef9effefbf4b3edff9bdd7fff7bfef7effcfe7fe7fbff7fdfedfdbefbbff76f7df67be7f7eb7e9bfff5fffb7fdf7fbff3ddb7ff5fffd3efedbf4fb69effeefbffffffc97fbeffe5baefbdfe7bedffffbefffdfed7df2fdf7bbebf7bbfd6fdfef3ffeedbff65dbff77f7ff7fd77ffffbcffffbef7fba7bfebf7f7edb59ffffefeededffffadff7f7ef6cfef9ffb3ef77dfff3dffeffff7fdbffb5bfdbfdfeebffde7db5bfcfeffbff7fdeef7ef77f6eff7fafffdbffd7ef7ffbebf7befd7dd67de6ffdf6ffadff5fadb37f6ebfcf37ff7f7cffff6ef75dfdbffdf793ed3ffbef7fd7efaffffbbefbff6fb6fdf7ffcfb7ff6dffde7ff7b3dfeffadfaffbfbfeff6dfcff7ff5bfdfeff2ff75fb6f77feff3fdfdde7ff7bfff7edff9adf7fb7ffffd3dfedff5de7ffff77ffcb35f7ffadfefffdfbfbfefbffadbb7ff7def97ed7fdbefbcdfff6dfaf9b6f77ff7ffffb7ff4f3ef7edeedfdfefbbfbf7d6cfefbe6fbfbffbffd7fffebbe9ffffff7fbadff6d7ebafdf5bffbfdde7dfcf2ddf7fffbfff7cfbdfb6f7fd6f9feff7faeffd9fff2fdafffdb7eb77fefff7decbbef67b7dfff9bfb7fd7fdaff7ffbef75fffdefdbdde7ff5ffff7dfb7ff, 0x1f481f3e1f311f251f1c1f0f1f051ef91eea1edf1ed11ec61ebd1eb21ea31e9c1e8f1e811e761e6b1e601e541e471e3e1e341e291e1f1e111e0a1e001df41de91de01dd21dc51db61daa1d9d1d941d891d7d1d731d6a1d5c1d531d491d3e1d311d281d1b1d0c1d041cf71cea1ce01cd71cca1cc01cb21ca71c9c1c8e1c831c781c70)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask9 : PLift (composite primes 13 36864 4096 = page9.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts9 : PLift (valid page9) := ⟨by decide +kernel⟩
private theorem good9 : Good 36864 page9 := buildPage primes_prime primes_complete (by decide) (by exact good8.2.trans (by decide +kernel)) mask9.down counts9.down
private def page10 : Page := (0xdfefe5dbff74d6fb6fd7fdfdbbcdffdfef6f9efbf5f76fffffffeef3cbfedfdd37ff4fffb66fbdfbfdedf7ebf6dbddfffefbf7bfebbffb5fadfbfffefefd6dbf5f3edeffaedaffeff7eff7f6fdedbbdffc966bfdffdbeeffffefd2ddfffe7f3ffffdffdefdbff37fffd7dfbfdffffcf6ffbefff9febf7dfffeeffffefbffbf7bfffbfdf4f7ebe7f7dfb7ff6bbfbfeffddafff7f75fe7fadd77fecf37bff97ff2d9fdb3fdeefffdedbf5ff7ff7fefdafdbebfe9fff3dffd9fff3fbe7d7fdf7feebff9fefbef77de5ffffffbaddbffbfff7d7ef7ef77fafbfffff9fff7ddbeffd9ffbbdfbdbbeff7bf7bbcfa7bfdf7e97fb6ed7ffeebf5deff6dfa7ffdbbffff9edf77ffffff9ffb7effffb5b3cffefbfff7fbfb77dff9bfd7d9f6bfedffbfddafff7fbf9779fdfffbecfff9fef6ffffdf5bb7be6ffff7dfbefb796ffbefbdbeff7cf6fdfff6fffff3cfffdfcfedffef7edf6fadfefdaff3ffffbfff77fbcfb5fefd6edb7bf6f3efff9fff2ddffff7f77b3df779fdff6d6fffeffd9b7ffedffd7efffdbef77dfebefdeffbff7ebeffeff3fbefff7be7faefb7dfcbfeffffeffb7dedb76f67b7ffbf9fff7dffe9efde59f5ffeffffeffbfbafb75f7ff7edbfbfdffdffef7cdffff7bff9f6dbfd3ffe4ffdffffedfefdaef7fd67bfcffddb5f36ffffbffedfbef3dfffdbff7dbfeb74f7eb7ddef9effffffedfdf37ba5fff97ef6cf, 0x2216220721fb21ef21e421d621ca21c021b521a7219c218e2183217b2172216a21632158214e214121322125211b210f210420f820f120e620dc20d220c320b620aa20a22098208d20802076206d20602054204a20402034202a201d201220051ffa1ff01fe71fdc1fd31fc51fb71fb01fa61f9e1f901f851f781f6f1f611f581f48)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask10 : PLift (composite primes 13 40960 4096 = page10.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts10 : PLift (valid page10) := ⟨by decide +kernel⟩
private theorem good10 : Good 40960 page10 := buildPage primes_prime primes_complete (by decide) (by exact good9.2.trans (by decide +kernel)) mask10.down counts10.down
private def page11 : Page := (0xcfffbedffdbb7ffdffff7edffbfeffef6ffecffdfb6ff7d77fffd779e4fbfbff9edffffeff7ff7effcffffa7ff4dee9ffdf79ffff5befb7ffbd9a7ffff7ff3fdffdfef7fbffdecf37ff7bf7feeffff7fbf4bbdbf6ffdff5fbfffed7fd3ff3ddedbbcdfff6fff5bfdffffef9bffafff7bfeb77baddf7dfeffeffefecdfffaefb5ffef3df7f9f7bbeffffeff7fdbdffebef9fdf3dfedb7fdeebeffffdbcf37bffdeddadbfffffdfebafdbfbeefbdd7fdffd75bfcfbdbeef7efffdf7b7ff76daff67dbdf3effef7dff5ba5f77fffdbed6fffef3fbffd7efeffe6bf5dfebadffdff5fbfb7fffcfffbbdbf7be7d3cfefffdbf7f66dbff3fdfff37d6f9fdfefbbffbdf6fffefe7ffeb3dff7f6efeffe7bf5d7fbafde7ba7f7fdffdfcffdffcffdff7f3fdfffffbbff6ffbfd2ffedff6967f7fffddf7ff6dfffeed7dff4ff69e7bfff7ddeff7d9fef6edbfdb7ffffeedfff37bf6ffdbffd2eff7beef3df6efefdbddbcf3ef67d7ffefbe7b7ffffd7ef7d9fff7dbe7d2edadfbfb7efffbfddad9fdfbcbfef7ff75ffdbffdeeffedbffe6b75fefbfffedffebf796ffbdfaffbff77dfeffff77bfff769fffbefefdbfff4bfef7dfadba7fffdffb6ddfffadbbfff6f7fd679e6ffcfe7ffffefdefbbedffdfdfb5bf7ff7f6ef3fdedffffbfdffb6ff3fdf6f7cff7f7fffdfa5f7dfeebfff3fff4bfd9f6ffffeffeef77f77defd35fbdfbff6f, 0x24de24d424ce24c224b624ae24a12497248c2482247b246e24622456244e24422436242b24232416240b23ff23f523e723db23cf23c223b923ab23a223962389237e23742368235b2352234c233e23342327231a2311230422f622e822df22cf22c222b822ac22a2229a229022842279226b22612256224d22422237222b22232216)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask11 : PLift (composite primes 13 45056 4096 = page11.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts11 : PLift (valid page11) := ⟨by decide +kernel⟩
private theorem good11 : Good 45056 page11 := buildPage primes_prime primes_complete (by decide) (by exact good10.2.trans (by decide +kernel)) mask11.down counts11.down
private def page12 : Page := (0xf7fff9eededfb7fb5bbfde7d6df2fbfdffcb7f9bfdfffecfb7f7fffffe7dbfbf6d7ef7efeddfdf77fffbefffffe6f7fb7ffbddedfafffdb6ffffdbfba7bb5dffdfefbfff6bbdb67fadd7ffffbb79f79fdf7ffb7ff6fffdefff7fffb75ff7dfdf6dfbfb7fdf7bfcff5ffcfbdbe7f7edb5bbcbfddf7f7ffafdfef36f7effdf67dffffeff6f3effdff5f3ef6ffffd67ff7ff5bef9ffd6dfe7ffdb7efbeda79e5f7fff6f7effdffcbff9efdfefffffdff5f6fbeddffdbff76b6ebfeff7ffdf7edfff3ef65fffbbfbf7dfcffffffb7effff6dfffbfdffd9779fedffff6ff7f7effcfe7ffeb7dfefbfdfaffecfffffffbff2dfb5fffd7edffd75dbdff4feffbdfaffe7bfff77feefbf9bfffd9eebefd37bfefbdfefd3ff379fdf75be7defdbfdeebffdf6b7ff2fff7bbfdff9afd7fbbeff7befdfdd7fbbeffe97ef3edbdfeffbddf7f6fd7dbbdfffb66dfffffbe5bf7be7bbff25feeff7dffdbef7dbffbf6d7edffffffb7fb7de7dfeffdbbfff5bfebfefffbaff7fff79efd37bbdfbdf7ffedde7dfcbf7bfefedf75fffbffb7eb7efe7feffb7fffbeedffdfdf3fdefffedfdbfeb7dff6b6efedff6fffbe69fef7dbfdff7d7ffadd77fe5ffef7fbfff77feeb7ed7f9fffbffefbfcdeef7fff7bbffbc9f7b7ed7ffbeff6bf6fbfdedde7f3cb7e9fefbffe6ffdbfffecfa7feffb7fe7dbffbffbcff7bf7dfdf6ddbdfbdd7f9eeffdff4bf, 0x27a6279b278b27802778276b27642758274d27412734272c27242719270a26fe26f226e926df26d326c326b926b126a4269d26912689267e2676266c26642657264c264326352627261b2610260425f825eb25df25d425c725be25b325a9259d25912588257d2574256b255d25532547253c25332525251a250c250024f624eb24de)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask12 : PLift (composite primes 13 49152 4096 = page12.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts12 : PLift (valid page12) := ⟨by decide +kernel⟩
private theorem good12 : Good 49152 page12 := buildPage primes_prime primes_complete (by decide) (by exact good11.2.trans (by decide +kernel)) mask12.down counts12.down
private def page13 : Page := (0xf779ecffebe6fedfedffffffb76dfdfffdf7ffedfff7ef77dfebbdfffbafd2fff6bf7ffeffedadffcf7fbefb7edbdfbefb5dfffffdbfdefbf4fe7bfdd3fffdffef7ff3fff7ff7bfcffefaeffdfbfbfeffff3dd3fbe7ffff77ffffedfaffbe96697ddb7facff7de7d2dfbfdf7f7df66bbffbfdfdf7ff77dfdf3fbfffffd7ff6fdffbfcfb69f7f7fffdbfeffdfffbffdbfffcfbcd7ff6cf7fba6bf7b77fbfdefdeef76f7f9bfff7dffbfebf6bfff6ffbff36f7e9bff779b7f7f9effefffddbebf7df6faffffdbefbe97fdffd75feffffbffdafdbfbfff37bff9edff5ffffb7f67b7dffffadf3ffffbeeff5db4bbdfe7f7efff9b7ffedfebfcff7ffefffd6fb7edbdba5bf7b7ff3df3fdfeb7dfffffff7fdfcf7fdeebbdfafbffff7fefffef7fffdfb5df7f6fffdffeff6ff6f6ddefde4f3df7ebffff7bfebffffef3ff7f9efbb5f7fdaff3dffef3f9eef7ffb5df5bffdeef6ff7dfbffbfde7ffcf7d9bef76ffef7efbffbef7fd6797edbdfb4bb7fffdbfd67feef7df7f9fffbffedb7ffffdfdfafbafbf4ffff2ff7fbbeffcff7d7ffffba7f77f7ef6dde5dfeffdd7f9fef7fbfebf7977fbdff7bf5ff6feedefd3dffff7ebefdbff2fdb7f7ff6ffbed7fbfdffffff9fffedfaefffffffeffb5dfdfbfff6bfddfdfeebf7dfffefd7f9efb3ebfefbffefdfcbbefefd7ffb59bfff7fefd3ff65df6ff5befb2efbd9fff7fffff2dfffb, 0x2a5d2a4f2a472a3f2a332a292a1c2a132a0829ff29f729ed29e029d029c129b929b129a729a029932985297b297229622958294c2944293a292e29252916290c290228f328ec28e028db28d228c228ba28af28a22896288d288028732866285b28532847283d282f2825281a280e280327fb27f427ea27e127d527cb27be27ae27a6)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask13 : PLift (composite primes 13 53248 4096 = page13.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts13 : PLift (valid page13) := ⟨by decide +kernel⟩
private theorem good13 : Good 53248 page13 := buildPage primes_prime primes_complete (by decide) (by exact good12.2.trans (by decide +kernel)) mask13.down counts13.down
private def page14 : Page := (0xf9bef6ddfffbefeef3ff7fbbfff79ffffcf3fdfebffb7fb2efb7fadffffe69ffdfdff4ffdff6d7dff7de4fffb7f9fdfbfdfefbf9e69bdfafff5f3edefbfedfdfbdffffff9ffdffff6f7ef7ffbffa7be7f7cdf6dfddfdbb7fbfb67fbfdffde7b37b6ebfddf5dfffbffffbbcfb7dfdffffefd3ff7f9b6bfefffd2ef3ddefb77d7eb6dfffdf5fbcfeebfcfb7bf6ff5f7fdeedb7dfff77ffefffff5fbeb77dffbfdf7fdbdbfff7ef7ef6fbf5bfffeff6df3dfe6ffedfef3ddeffecfffdefbfcf75fafbf79f7defdff9e7b7cbfededff7fedb3fbfef7efffff7fbcfffbffd7fffef7c9ffdffdadffff75bf7ffcffd9e5fbef76dffffffb7fffd7ed2dfefbfdf7dfe7dfffb5dffbbfd6ebbffef9fdfb7dffb7effffbff76bffb7cf7dfaeff7ffffeffafda7ffd9ffbfcdfdff7fffbeffaddafffff3cbf7feffb7decbffde6ffcfbddbdb7fd6fb3ff67dfdffcffffeddff9efb74ffffffdb5fbffbf9eeffcf7dffefbdde7f7ede7ff5fffb77bbfff7fbcbf6ffebbef6ffa5f77fefdfefeddfdb3ffffdbdf7dfe6ff6ff7ffffefdfffbc9ffdfddf7bf5bf7dffdbdf77beffffbf6befd7fffef3ef77fbdfed9efffff6fdfeffd9fdfff9fff3dd2f9afb77d7ef2cdb7bb7fffbf7f6ffb7fbcbbfdeedffdefdfff3dfffbbff7fffcff6d67b3ff7fdefbf7deff7fde7fb5bfdff7daffff9bebffb7ffbffefbedffdf7edfef3fbaebb7ffeffc, 0x2d212d152d0d2d002cf52cea2cde2cd02cc52cc02cb42ca72c9a2c8e2c862c7a2c6a2c5d2c512c492c3f2c342c292c1e2c112c052bf82bf02be72bdc2bd02bc82bbb2baf2ba52b9c2b932b872b7e2b732b652b582b4e2b452b392b2e2b232b162b0c2b032af92aee2ae42ad82ad02ac22ab12aa62a9c2a942a872a7d2a732a6a2a5d)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask14 : PLift (composite primes 13 57344 4096 = page14.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts14 : PLift (valid page14) := ⟨by decide +kernel⟩
private theorem good14 : Good 57344 page14 := buildPage primes_prime primes_complete (by decide) (by exact good13.2.trans (by decide +kernel)) mask14.down counts14.down
private def page15 : Page := (0x75feff7cffdbafbfff7fffffefdfcfbed7fd7effffefffdb6ffecd679fffbdffedfddaffedbbef77f7cf7fde5fb6fffd7ff7d9beff7de7f7dffdff6ffdf76beddfdbfdfffd76feff3fbb7fffbeffffdeffedbbebf7dffff7ffcf3ff7e9bffefda7bbcdffbaed7fdfcffdfefdbffeffa6bf7fffb3efadfefffff66feedffbefbf7deed3cf779fdff7ff6faffa7dbfffff6f9fffbffbdbb4fffbbfd77ffdf3ffe7bfedadbefb7f9f6befff59f6f7fd7efeff3fbbcfbfbf6dfff67dfffffb7efbffbfdbff7fdeeffffaddedbfcf7ffbfdfddb7b37de7b6edbffe6b75fffbbeffdfb6fffb7ff7fd7ffbdff7deffacfb7be6ffcf7fbffdbfdbdff7fe7ffdfa7ffffbff6fb7fdeffffffcdf7d7ffffbfeb75bf6f7ddfffbef7f9eff7fff5bffbfd96efafdefbffbffff7bafdb5ffff7efee97df7ffbff77d7fdeff7dff6b759effffd7fba6ffcf7ff7ffffbbdf3effef6dfb5fb5fbdde7daffb7ffff7df7f9efff7fbefb7f77d7dfefdeff75f7fbbfdf79f6bf7fffbbdf2dbbfff7bffbefdf59fff7fff79efffffb7ff5ff6f2cf6fdfebf5bf6bffdefffeffef6ff3efeffafb7df7e9fffffff5f34fffb2dfbffe7f7fbf6f3dfeddbcffef7fdfffffbfebb5bfefbddf7ff7ff7bfebafdf5fffbfe977dbffbdbbfb7dfeef3ffe5ff7bf59f7feef6ddf6bfcbfffbfdf5feffbdff7beedf7fefff7f6effddbfdeff7ef6fffddafdeefffd7, 0x2fda2fce2fc72fbf2fb22fa52f992f8d2f822f792f702f672f5c2f4d2f422f382f2e2f1f2f162f0a2f002ef12ee52eda2ed22ec92ebe2eae2ea22e992e8c2e832e7b2e722e682e5d2e522e482e3c2e342e272e1e2e112e042dfb2df12de42dd92dd02dc82db72db02da32d972d8d2d842d782d6e2d622d572d482d3f2d362d2c2d21)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask15 : PLift (composite primes 13 61440 4096 = page15.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts15 : PLift (valid page15) := ⟨by decide +kernel⟩
private theorem good15 : Good 61440 page15 := buildPage primes_prime primes_complete (by decide) (by exact good14.2.trans (by decide +kernel)) mask15.down counts15.down
private def page16 : Page := (0xffeffffe7deeffffbcfbfdf7dfffefbffffef77fefdbfdadfb7fefbbff2fffdffdd7ffffd7fbf6bbeff7dacd7dfffb7ebffbbcfedff4fbf9ffbefd77fedfffd67ffefb79fdbf5ffedbff37dbeffff76f7ffbdbb7f3fffe9feff5ffdf7edfff6fdeddffffdbf6f7ffadfb7ffeff7dfddbffb5bffbf6d7ed6f9feff7ff6ffdf7fdeeb76ffed7df3ffe7bfffffbfff65dbdf37ffffeed7f9eefff9fffeefe7db7f3f9fffecfffbf4fffbf7dadd77bfcf77b7fbafd2fdbef76b77b7ffafbf7bf6f7ebefdffdbff7dbff9efdedfbfffcffffeefe7db7ffddefbfff7dbffbf7d67fafff7be7bf6b66bbdf7ffbff7eff793efe5fedf3ff7e9fef7fbfcb7efeffbcfafbbff7fdf7fbefbfdedfbcf77bffff5ffcbbff7ededf3fff7fbeffefbdffddfcbbfff7ffefa5bfffffffed7eff7ffdbfefe7ffcd6f9b7fff97fb6fdfddb7f7edeeffeffffa6bfdb76ffff6f9f5fbfff7ffffaffbdf7f9effbeffffbdb3edfebeefe7fffbf7df7f3ff7fdbefffd77fefdf5dfff3ef67f7fd37bbefffbefd7efafffebb6f7ebfdf6ffbffbfd6e9feff7fb7ff4dfefeffffffcb3dfef9aef7dbf7b75d7fbffffdba5f7ddffbfff3fbedff7d6fdfcfefdf5ff6f6ebfff7ffafb7effeb7fff7de7ffdfefffef7d9b7fbd9fffbef3ffffbf4df7b7dfe5bf7f7ffe7dedff7bfeff7ff7daef3ffe6b7fbfffbddbfffeb76bffdfcff7bbdfffdffb7efe7bfff, 0x328c3286327d3273326a326032533246323c32313226321b3212320931fe31f131e831db31d131c631bb31b231a331933187317d3175316b3160315031443139312c31233118310e310430fd30f430e730da30cf30c730bd30b130a9309e30913088307d307230663057304c30423035302c30253019300d30022ff82fee2fe12fda)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask16 : PLift (composite primes 13 65536 4096 = page16.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts16 : PLift (valid page16) := ⟨by decide +kernel⟩
private theorem good16 : Good 65536 page16 := buildPage primes_prime primes_complete (by decide) (by exact good15.2.trans (by decide +kernel)) mask16.down counts16.down
private def page17 : Page := (0xcfffdeeb7effedbdf77dadff7bff9bcfbfdfdf7cfffdeedefff7f3fdff96ffefbbebff9fffeedafdf6ffef7fb7ff7fbfcbbff77feedffbfdff5f66ffffbffefbf6f7fb3ef7dffdbbcdfeffef7fbbdb7fbeffbffbfdbfbf4dfef3cff5fe5fbf9fff6ff7fbfffb5f77fedf2fffcfb7f67fbfdafffcfbefff97dfa7bf7b75deef6ff77bfefbffffd7edfddbfffdb7efeffffdbefbfdffb7fdb7be7ff7b6ffbdfbfde5ffff77befff7dbdb7edf7bbfff5dfffbfdfeb6edff9fff7efe7fbdf7dfa7ff5fffbbfdf5deff7db6ff7fdfffa4ffdffff7ffe7bffb7fbf7fadfedffffbffe6ffffe5bb7b7dffff7ef77df7bbf9ffbeefeffa7f7ef76b3edbdbfdffdbefdfffbffaffffd6ff2ed7ffffbfeff7faffe5fbfff7bffffffef9adfbdfffd6ffe5ffebffdf79fdf3ffbff7cffefeffffde6f3fb76d6efffbfffbfbfedbfdf7befbfff77fefff7fffb76dfeb7ef37ffdf7cfffdaef77df7f7fde7fadfbdffff779febfddeffa6fffdf79eef35fafbb5befdffff7deff3cfeffbfd7ffbdbffdf6ffff75bfdbb6feef3ef7f9febffdefdbff6dbfeff7fffb6ffffdeffbe9ff97ff35fbfbfdbe7fbcfbffecbf5ff79eddedfffb3fb6fffffaffadff4d6ffbfdf7dbebfefefb7efbdbf7b7ed77f7fdf7ffff3ebffffef75be7ff5fefdbddf7bffb7fbefdfff6ddeefb6feff3fffddefb3fdffdefff7bb5ffcff7b7efadfe6ff5bfeb2dfed, 0x353e35323525351a3511350534fd34f234e934dd34d234c734ba34b134a5349a348b3482347a34703465345b34503446343b34303425341e3414340b33ff33f133e833dc33d433ce33c333b933b033a4339b33923387337b337033643356334c33443336332a33233317330a32fd32f232e732da32d232c732bd32b132a8329b328c)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask17 : PLift (composite primes 13 69632 4096 = page17.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts17 : PLift (valid page17) := ⟨by decide +kernel⟩
private theorem good17 : Good 69632 page17 := buildPage primes_prime primes_complete (by decide) (by exact good16.2.trans (by decide +kernel)) mask17.down counts17.down
private def page18 : Page := (0xffdbef6f9efbfcfefbbffefbbdff7bf7d2dffffb7bf5dffbfdff7decf7fd6efeff7fff4fbff7fdeedf7bffff6b7ffefda7feeff7f779fefedfb5ffddef9ffdff9bff3d9fff7fdffbb7ffdff7f6effdfaff7dbeef7df3dff5fbf9fff3ff2fff7f7ef66dafdfdffeb7fffe9befe7fe7b7ffeffeffffffdbb5bf7fbeffffeeff7d7fbffdbffacf3df7fbeedbdbe7ffddf6f6ff6fff6b3df7ffffff7ffff7ebfedfefa5dffffffeebbff6d9fffbcff7fedd2f9eff76f7effedbfffef7efe7b6ff3fff5ffd9f7fbffff9fcfb4f7ebafdffffff7eb7fdfef77dbdbb7fffdffdf7fbcbf7fe79efdfffe7ffcfffb2fdf7fe6ffebf7d7cffffafbf7b6edfddb7fe5bfdbeebeddbddfdb7fdfeb7ffb79ffbf4ffff7ef6ffb4bffbefbfcdafbfefffdfffecffdfa7f3df67ffef7dbacfbff7edfffb7de7ff7fefdeffffdefffed7f97df77fbdbf6ffeffff75fb6ff4bfff7edff9f7ffff77f2cdaffeff7fdffdecdbdbbefffdeeffcfefdfef3dbfedbff3dffdf7fd77bfcfa7fefffffff97fdffdfcf779e7f6cfffdfeff4df6fadff7bbdfbef7fbecf7ffbfbf7be6f7ff679f7bbcbfedbdfb7ffebbf96effdfed9bffbeffef3fdfdff4f7f9ff97ff6dfefffdbffbedfafbfdf3eff7bfdd7dbf6ffddfff3ff7ffedfbff66ffdfa5dfdfffdf6f3ffffbbfbfefffbeff7fffeff5bffdfdf6ddaeff5f7fb7efe7bf7fbeb7ff7dfb5bffbf7f6ffe, 0x37f637ea37e137d537c937c037b737ab37a13796378c378037773769375e3756374e37433736372b3724371b370c370136f736ee36e236d636cd36c236b736ab369d36903686367936703664365836503645363a363036243619360d360335fb35ee35e035d435cb35bb35af35a53598358f3583357b35703567356035543549353e)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask18 : PLift (composite primes 13 73728 4096 = page18.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts18 : PLift (valid page18) := ⟨by decide +kernel⟩
private theorem good18 : Good 73728 page18 := buildPage primes_prime primes_complete (by decide) (by exact good17.2.trans (by decide +kernel)) mask18.down counts18.down
private def page19 : Page := (0xffddffbbdfefbafffeff6fbfdadbbefffb6ff7ffbfff4bbfffefecdefff5f7ef6f9fffffdedff7df6fbcff5fe7bbfffff3fffd9fdbbf9ffdeffbdbeeffdb77b3fff5dfff3dd7eb7ddb7feefb7deefefdaffe5bfdbfefedf7fdbff3fff7f7fffffa7bb6dffbbeffffffff7ff7bfdf7fdbfffed77f6cfbdffcf7ffe6bfff77ff7ff59eef3cfbfffdffdfe7dfdf77facff7d6fd7fff79bffffd7fdefdff9bdfb7fefd7ffafbfeffff77bafdfffb7f7db76feefbfbe7fffbffd7fd3fbfefbeb7fbbffa7dfdf3ef6fb7cf3d9fdf75ffefbfffddfcfffbeff7edbdfb7bf7ff6bffffffbdf7ef6ff7ed7fbffbff966ffefe7deeffcffffedff7dfff3ebf6ffdf65dadffcfefdafde5ffff36fffbfcdef9feff5dfeb6ffb7bf5fbffef9eff77fb7fffffed7ef67de6bffff6feff6fdffff6bfefbff7fbf5fbffefd7edffffdf7ede79fdfffdffff6f7efadfb7bb5f7ef77dfeffffedfbdf7effdd37befff7bffbbfde5feefbffeff3efeffffb7ff7fbeed77ffff7f9ffdaefbdffeb77bf6ffcffddbefffff79fef3dfffffdde7f7fd6ffedbfeffe9fdfefffdf3ff6fd7df27db5f3cd7fbafdffbb7fb7feffacfbfdb7ffdd7ff3ffef9f7ffffeef6ff3fbfffbfb77d7dd37dfef75feebeffffdfef7f97fdfffbf9fffffdeedfef7dffffbcbef9efffffffb7dd77bfeff79feffdd7fffffffffefff97ff3cfefbeebf6bffdbdd3ddaff76b, 0x3a963a8d3a823a783a6e3a653a5a3a4f3a423a363a2a3a1e3a183a0d3a0639fa39f239e639da39d039c539bd39b139a8399d398f3984397939723967395a395439453937392c39213919390c390338fa38f038e738dc38d038c638bf38b638aa38a03897388d388338713866385b38533846383c3832382b382338173813380537f6)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask19 : PLift (composite primes 13 77824 4096 = page19.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts19 : PLift (valid page19) := ⟨by decide +kernel⟩
private theorem good19 : Good 77824 page19 := buildPage primes_prime primes_complete (by decide) (by exact good18.2.trans (by decide +kernel)) mask19.down counts19.down
private def page20 : Page := (0x5beeffffffdeedbffeebb7dffd7dd6fffcbffbf6deff67dbebbeffff7df6f9efbffdee9fef7dffcff7ffffbefbfdbff779fefffdffde4fffdfff7df3ffa5fb7f7fffdfafff6ffdf6efeddbdfaeffeb67bbfff5beffbff6edfedffdffb7cfffb6fdefff6fffbfeb7cde5bf7ffdbf7d7ed75fb7bbdf7ffbfdf79feff6f7fbbfdf5fffb76bf6bfcfffdfdb76fffb6efe7fbffbf9efdaef6dff7f77f7effddffbadf7efffdfef7ffaeff5f66dffdffdecffcff7faff77feff7ebf797efffde5f7effff6ffef9b7fb7dfffffdffbeeff6df6feffafffdf3efe7ffff7fbb5ffddeff6cfeffeff7fffedfddfffbebb7b7fdfdfafffff77f7fbfedf5ffdbb7bffdfdfeffffb7dd76f3fffffeeffcdf7dfeff7ffdbf7feed3dfaffffff6fefffddf7fecbb7b7efbffff9efb3ffff9befffbbfb7ebf7bfff2ddf6b7fd76f2effddb7fbfdf7bffff5ba4ff7f77f3ffff9fdff7bf79efdf5dacbffd6ffbffffff7f7efffbeed6fffdb3fff7f2efefdf7bfdf7fb7efb5fffffdfeff7fdf5bbfff7fefdbdfffbf5bfeffebedf7fdfffbffe693ffedfbfffedef9fef67bb5f7fff7b6edbffffb75f7fb7dfa7fb7ffff7ebfddffbbefffbfff7ed7fde6bfffe7dffdefffff7fbefffff37beffbfd7ff7effdbfdbf7bffd2ff7dbeffffdfef7ffb7fe5f3dbffdeddbfbfefbddf7dfcf67feef77bff9fffaffaff7edf7f7dfa59bfffff7fbbfdf79b6, 0x3d353d2b3d1f3d123d073cfc3cf53ceb3ce03cd73cc93cbe3cb43caa3c9d3c923c863c7b3c6f3c633c593c513c433c3a3c2f3c253c1c3c133c073c003bf53bed3be53bdb3bd23bc83bbd3bb23ba83b9b3b8e3b823b773b6a3b633b573b4c3b453b3e3b343b293b1b3b103b073afe3af33aed3ae43ad93ad23ac43ab83aaf3aa03a96)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask20 : PLift (composite primes 13 81920 4096 = page20.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts20 : PLift (valid page20) := ⟨by decide +kernel⟩
private theorem good20 : Good 81920 page20 := buildPage primes_prime primes_complete (by decide) (by exact good19.2.trans (by decide +kernel)) mask20.down counts20.down
private def page21 : Page := (0xbdfff9feffeffffeffa7fbdff7f67bbefa5dfdbb4fffffefed9b6ffdfffb6ff3ffa7f7cdfef7fde79bdfbfb77fefd77bbebbfd7ef3efb7ff6bfff6fbbfdeffadfffb6ff7ff75dedffedeebbfffdfbff7d9ef96efafdbff7cb76fbffaffffffe9effffd7dbacbffd67fedfefbe6fbff67fefdafffef3fb7fdbefff9e7f77f7fd7eff7bf7bf79ff9fff3fbfeffdf7eb7efadfa5ffffe7f7dfb5ffcff5fffffdf3fff7ff7fefbfffefdbff7fb6edfffe5befff5fffdefd7fbfdfbeff7f6cffffb7fffd7ebbdfffffdffd97fb6fff7fb4ff5f7ffeefffde7b3cffedbffe7dffbffdefbfcf37fbfb3edef96effd9fff7cbefb7efadfa6bf5ffffbfdbdbb6f7dfe6ffedfffe6ff796ff2ffe7dfcfbcff7bedfefdbdbbfdfff3ff2fff5fbdd7ef7efe7bfefffbfff7fd7fdbeff7b7effdde7ffefbfb7fb7dfbdbfffbfdffffffffbefff7fe79bff7ffbdf3fff7f7cfbdbbfbfddffbbff7ffb4fbefeff7ff6fdafb7ebf7f7cffffb7fffd6f9efdf7fb7fbff7fdecff7deeff4feffbffbffefbb6feffbdf35be7ffcf7efaeffffbdbbedffdbdf7ddf7ff4bfff3efeddf5f3dd7fbeff7ffbefb5dfffaddefffff3ffffffff3dffffbe9fed7efffde7f36fffbaffffdf6ffdbf7f3ff6dbaffffbfffffdb5daffbff6fdfff77bfebbff6ef6edefdf5bb7beefbff3dfefffffe6d3df7ffbfb77deedefd7fdfdff4bf7fbcfadff7ffebf7bfeff, 0x3fe43fdd3fd13fc53fb83fac3f9f3f933f873f7d3f743f643f5a3f4d3f413f373f2c3f223f183f0c3f033efd3ef13ee93ee03ed93ecb3ec03eb73eaa3e9c3e8f3e823e763e693e5e3e523e4b3e413e383e343e293e1e3e143e093dff3df63deb3de23dd43dc93dbd3db23da83da33d963d8d3d823d783d6e3d603d553d4a3d3e3d35)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask21 : PLift (composite primes 13 86016 4096 = page21.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts21 : PLift (valid page21) := ⟨by decide +kernel⟩
private theorem good21 : Good 86016 page21 := buildPage primes_prime primes_complete (by decide) (by exact good20.2.trans (by decide +kernel)) mask21.down counts21.down
private def page22 : Page := (0xf6fbfef77fbdb75deefbeffffffbbddf7d6fffdfffffffffbadffdfbdf7fd6f9efdb7bfdff7ffedffdf7ffef7df7fbbdf27fffbffbf7dfdfedfffb37feef6efeddb6fbcffff7ffaffffbf4dfebaddff9a5f7fdee9fedfdfedfffff7dfffbffedb3dfefffff6ffbcbf7b7f9bef77fa7fbdfefd3eff7fffffffe7bfdfbfdffb7cffff7ffb79fdf7db779fdff5ffcbbfff6d6fff7feebf5b7edfdf35ffdbf6bfebfefe79bfbbff7e9efdf5dbcbffdeffbff6ffe7b75977ffddbdffefbffefffcd7fff5fb5dffdffdefbfffb6f6ebeddffdefb36dffdbff2ffe7bbfffef3ff7fdfdb37ffffeffeffb6f77b7fbfcfe5fe7ffed76fffdb7fe7bf7f6ffeeffffeff7ebefbfdf67dfef7fdf79bffaffbfb7ff6efefd77fb5ffd9f7b7ff3dffeb7ffffb7efbfffcfffffe9eddffbffbffdfedacfffff5f34f76fbdf3ffffbb6befb7ef3d9edff5f7ffffdf7ff7f7fff7ffcffddf6bf7ff7fbefaffa6ffdb7fdedf7fbbdfbdbffdfffe7bf6ffcbe7defd6ddfefbeff7b7efe5fbdf76fff9fffef9bffbeff7fbfd6ffeeffcf77fbcdf59efffcf6f9fcfbfbf7bf7d76f7cfe7fffbffbff9efd37deeb7fbff9fff7fde5fffffebefdef9ffffcff7fbef3dffefffffff2fdaffbdffd9e6f7ffbfbfdffff6ff3ff77dfcfffff7bffffdffdf7ff7fffdf2fdbff3fdfffbff7dff7fb6fffffedfd9bff76dfef7ffbfdbff7ddefdedfb5fe6ff5f66f, 0x4287427a4272426d42604257424e42454239422e42214213420d420241f541ee41e441da41ce41c141b541a8419d418e4186417c41704163415a41514145413a41314127411c410f410640fd40f440e640d840d140c840bd40b240a8409b408f4086407c406d405f4057404b4042403840304025401c4017400e40063ffc3ff33fe4)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask22 : PLift (composite primes 13 90112 4096 = page22.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts22 : PLift (valid page22) := ⟨by decide +kernel⟩
private theorem good22 : Good 90112 page22 := buildPage primes_prime primes_complete (by decide) (by exact good21.2.trans (by decide +kernel)) mask22.down counts22.down
private def page23 : Page := (0xfbf5fefb3fd7f9ffbfdbf7bffffddffffedffd7df37ff7ffffeedacf7fdffb7ff6effdd6fffdb7e97fffcf6dfb5fb7ffffeeff5bfef749ffbedfbfdfffffff6fbffff9f7f7ebf7befdfdfb6fbfff6f3ef77ffeb7dbefbffdafffcbfed6ff7efb7fa5fb7fffbafdfffbfb7ddff93ff7ddaffffd7fbfedadff4f7db7fffeff7befff7f6fdffd77ffdf7fbfffedfefffdfbffff97ff7fffdbfdf7fbbff6fbb5f3efffdefdefdffb74fffffdda79f6fff9f6bfddb7bf5ff7ff7f7efffdf4bfebf7bbffedfbffb7d6ef7ffed9b7bfef7ffbfdffbf5ffffefb3fdeddbffffbfefeddf7fadf7cdefbfddbffe5bfdb7efedf77bf7bb6ffffeffbdfffb3e9efd3dfaddefffcffff3fff7ff7f76bffd3fd3dffff75df6bfffe5fbefbfbeef6dffffb5bbfb77feefeffeff75ffffbffa5ffcf77bff9fffbddafb3efffdbff7fdfcf7e9f79edfed9a6fffbffffffef9ffffcfefffcfb5ffffbfbeff2fd7fdeff7ef76dbffbfdffffffeebbcff7ffdbb7d7ed7ed6ffffb3dfff9eef6ffb7f74bfff6edfdffff7ffffffedf5fe7bfddeefafdf7bedffff7ffbff7dfeeffebfff7dff5fffbb6f6f9fefefbf6bfd9fff6ff3fff7bf7bfefadff7bbdffcbf6f7ff7dfedbbf9f6d7ff2fbf6f3efee9efff5ffff7e9f7b7ff7dfeff3df7ffffffdbfcffcdf7f7ffaf9b7f7fdffb2fde5ffef7df7effef75bb6bffbfefbedffdfdfffb77ffddefdfdb7e, 0x4527451c4515450c450144f444e944dd44d644cc44c144b744ab44a04494448a447f447744704469445d44534446443c44304426441b4412440943fd43f043e843d843d143c443b943ad43a54399438e43814378436f4365435a43534346433a432f4327431d4315430b430042f542ea42de42d042c542be42b242a6429942924287)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask23 : PLift (composite primes 13 94208 4096 = page23.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts23 : PLift (valid page23) := ⟨by decide +kernel⟩
private theorem good23 : Good 94208 page23 := buildPage primes_prime primes_complete (by decide) (by exact good22.2.trans (by decide +kernel)) mask23.down counts23.down
private def page24 : Page := (0xa7bfff3fbf7dfff7dffeff7be7d7fdbfffeb3ff6ffbfd35fffbfed66ffcf779fffffdfefffffffbcf76bffdbfffddf7ff5b77becfedffef3effebefdffbe7fbf96fffffefffffb4befdefff7dedfbfdffffffff9eff3cffed3fde79fcb3fbf7ffefedba7ff7bfffbffbffffffedf7f6df7dbb7fbf9efdfef3fdfeff6ff7feffa5fafbffbf7dbff3dbbff7ef7fbfef7ffbef7ffefffededbfebf5f7fbfcfbfffdf7dfefd7fffffe6fbdf7fd3eff7bfebfdbeedefd75faeffff7e93efb5be7bf7dffbbfdedbbffb7df7baffbdfffb7c9feffcfbffbcfbfff7feeffdff6fffd7effcdefff5f7dfe7dbffeffefb7fd7f97dffffe7fb5def9bfdffff7bbddffffddefdeff7eff7ffefb5daffffffefffdfdbfdbfff6ff3ddb7bedffebfefeffb5ffef76df6ffdfbfff7ff7feeb6ed7fff6fff9efbfefaffbff7d977f6ffe79eeffef76beffbfbfcff7f77fffdff9e5ffeb7fbedd7fdbfbf6feeffeffdbf7fffd7efbffe7ffffb7fefffef2fbffbfed76f2efff9ffffdde696dffffeefffbf7fbefefdf6bf7bf6bfdfeffafff7df7b3ff3dfafb7efff9efdefbfebfcdeff3ffafdbfffdf7fbeddefff5f7ebffffcd3dfb6fbf97fffffb7ff5ffdb76fbffe7dedbffd6ffbef3ffa7f7dfefdfff7ffbeff5fffb3cf7d9fff7cbf6bafdefbf5ffffe7defdbfbedbf5ffef7ede7ffeffff77dbff67fbfb7eff7ffcff7df7bbdf6ff2fdfffb, 0x47be47b447aa479e4791478c47834775476c4762475947514742473847314726471c4710470846ff46f546ed46e246d546c546bb46ae46a6469e46924688467d4675466b4665465846504647463c463046244619460f460445fc45f645e845dc45d445c845bd45b245a8459d45904588457c45714569455a45504544453b45324527)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask24 : PLift (composite primes 13 98304 4096 = page24.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts24 : PLift (valid page24) := ⟨by decide +kernel⟩
private theorem good24 : Good 98304 page24 := buildPage primes_prime primes_complete (by decide) (by exact good23.2.trans (by decide +kernel)) mask24.down counts24.down
private def page25 : Page := (0xdbefffffdbb6fee9fddbdffef7efffffffffbfdb3fdfedfffeddbebfffffdbff7dbb7bf5dfff7efeffffffebeffffd7dfe5ff7f6ffbddbfdfeffeff7bfffbfdeffb797fffcf2ddffffedefbafffdbf5f7f9eff2fd7fdffbf79f7f7fffd9bffbefeedffdfffaffbdbf6feddf7ff6f3cbf6deffe7fefffebfed3cf7fff7ffff6ff7ede5bfffbebf7d7cdfffbeffddf6bffff7dfdf7dfe7ffffbffb5ffdd6fdbffbfbf4f7ffe7dffd3fdfdbf6f6ebfefe5fafbf5d7ebafff7fbfb7ddffd6df6fde7bfff7ffadfbf9aefbfd7ff7ff3dbf7fbdf77f3ffbf9e5fb7bf7feffb7deef7ffeefbdf2dfb7b7dfff96efedbbcfbdbf7dffdfffeff77ff7bbffa7ffcfff97fdfcfbfffdbfff77dfff7fdeeffcf7edefff5feff3effeffef679affb4feeffefe5df7ffebf7bfdd3fbbff76b7fbffffd9eef7dffedeefbffecbff97edbddfffffbbff7efbdf3ffedff7fe7bfff67bbdfbdffebfedf5bfcb3ede7b6fdeffeeffed7ff3cffdbb7fbefe7dfff35fefffdf6effff6fbfebbebfeffffe7dbdb3ef77fffffd9b5ff5fffbfffffdfffffde7d7fdafffff77f77fbedbdbf7ffd977f7eff5bffff5de6f7cfafbedb74ffefffdffffcbbfd76dbefe7bf5b3effefffd7fff7bf6ffff7fd7fffeff7ffff2dfeddf5fbfff6beef7dfb5bf7beed2ff37fffbfdf77defffdfbfbf79efdfdfb7baff76fefb7fde7dffff5bffdfddafff7f7cffffbfd, 0x4a644a584a514a494a414a354a2f4a244a1d4a114a0749fc49f149e849db49d149c849bb49b149aa499f49944987497a496d49624958494b494249354926491f4915490d490348f948ea48df48d448c948bf48b648aa489c48904884487a48714866485d4854484b483f4832482848194811480a480047f247e647dc47d047c747be)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask25 : PLift (composite primes 13 102400 4096 = page25.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts25 : PLift (valid page25) := ⟨by decide +kernel⟩
private theorem good25 : Good 102400 page25 := buildPage primes_prime primes_complete (by decide) (by exact good24.2.trans (by decide +kernel)) mask25.down counts25.down
private def page26 : Page := (0xf9f7ffffffbb5b3df7ffbfffffbfffd9f7d2ef2f9fefffd7eb7dfbdffefbdf6ed7fffffbffbdbf6f6efe7ffff3ff7ffbdd77faeb7fb7fdbdf7fffdffefffbeedf5bfdfffffff6ffff9afff4df6f2dfb7feef7fd77b7ef3dff4bbfd6fdfed3ffe7fbdb77defffdfadbf7dffd7dfaffe7fbedeeffffe7bbebffdfff6fffdfefff7bf7f6ddf7dbef7cfee9fcdfdbfdffff7efeed6fdefbf7fefbefd37ffebfedef97df77dfff3fd6ebfff7f9b7bf4fefbbddbffffffff77ffefedfbff7fdffb6dfb5ff4bbff7ffbfdff9efffebff9bffffdeffb7ffefbdffddb7bfed6fdbfdffdffffcbe7ffff3fdefff6ff7bbcfbdfe4f7cbf69ffff7fbefb5f67ffedbfffeb7ffefbeffedffcf7fb7fdfff379ffbfddefbffdf59feb77df7f7ff7fba6ffef7ffecfe7ffdfbfbefffdff7bfebfd9ffdfef3ffefff5ffefedfffdbfbbfb76d7dff7bffbf7ffff3ff6fdf6fbdbfff6ddedffebffd7efefdfffa6ffdbfffefffdfbdfffdefd6fdf79f5ffeff6bbff67fefbbeff6fbef7ffffb75feef3fdffff7bf7dffffffedff7ff5ffeffddfdfaff7ed7f97dd7fbadfffdfed6df77ff5fbffe7fbdf3ddfcfb6df6ffff77bbdf7ffffbefdffdfdbfd9ffbefdfdbaffffd7fb7dde7be5fbebfe97ef7fbf6ffdf7edbff77ffff7ef6effffffdeebf79f7bfffafdbdfffdefdbefffff7b77fe7beef7dfe6ff7b7fb6edefbbffbd9f7fedf7dffdfb5ff7, 0x4cfc4cf14ceb4cdd4cd14cc94cc04cb24cab4ca54c954c894c7b4c6f4c654c5a4c544c474c3c4c314c244c184c0b4c064bfc4bf24be94be04bd64bcd4bbf4bb24ba94b9f4b954b894b7f4b764b6d4b654b594b514b464b3b4b354b2a4b1e4b154b0c4b064afb4aee4ae44ad84acf4ac54ab94aac4aa34a9a4a904a874a7b4a6e4a64)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask26 : PLift (composite primes 13 106496 4096 = page26.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts26 : PLift (valid page26) := ⟨by decide +kernel⟩
private theorem good26 : Good 106496 page26 := buildPage primes_prime primes_complete (by decide) (by exact good25.2.trans (by decide +kernel)) mask26.down counts26.down
private def page27 : Page := (0xbff77fefbffdfdba7bf6bf7bbdfafdb5fffbefffffbdffdfb7fe6ffede7bf4fbdb6fbfff2ffbfb7e9fedfffbfff7bfcdeedaff7fdfcb3fff7baddfd9efff7ff6fadff59feffedfef7dd3fbffffdd7ef6ffbfbefff7bfebefff5ffffffbfebfeffdfffbbfffff7ef7ddbff779ff9fcdafbe6ffe9f7faefe5dbff7df76deddfffffff5fefdedfe7df7f3ef76dfdfe7faefffbffdfdff7fffff6ffed3fff7ffdff4bf7b6efefbffffedffb6edb7beefffdfe9fdff7ff5ff79fedfefbf9f7bfeffedffdfdffef7efe7b7efffbadff5f7ff7fffdfb6fb6fefb3df7ffeff7dff7bbefff9e7f3fbeffeedf7fffbbd9eff3effffe5fb5bf7fafff5fffff79fe93fffdde7ff6fefd2ffffff4bb7bf7bfef3dbffbf7ffefeeff5feef3edefb7fff7fbfbffdf7f6efb7dfdbbfffebeddf7dedffff7efbdfedbedfb7feffffd77ff7bb5dffdbdf6fbeebfedfebfcfefbfff3ef6edfdf7ffedffdfe7f7fffffecb37ffffbff2dffff7efe7dfffafbfffbefff97effdfbefb7fe7b7fdffbf6ffcdf6f7ddafdb4fbcd7ffffff7fafff5f7ff3cfbfde7f7cf7edbdf6fffdbf6fe7f7ff65dbffffdfedfff7fdf5ffdbefdfffaffb7f7dbfffbffbfdfdfbdf6f9eedb7faffbff7fffff2fffcf3ef7e9fffeddfcfb7d779fffa7bfffbfdfeffeff5fb7bffbffdeed2dfffb7cbfff3fdfdbf7fbcfffbeefb7bb7fff9e6ffffffff7b77feffbdf6ddecbf, 0x4f9a4f904f814f7c4f6e4f624f584f4c4f3f4f344f284f204f1a4f144f064ef74eed4ee34ed64ed24ec74ebd4eb24ea74e9d4e944e8b4e7f4e774e6b4e624e564e4a4e3f4e344e294e214e174e0c4e024df74dea4de04dd94dcd4dc54dbd4db24da34d9b4d8d4d824d784d6f4d674d5c4d544d484d3a4d324d264d1c4d104d094cfc)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask27 : PLift (composite primes 13 110592 4096 = page27.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts27 : PLift (valid page27) := ⟨by decide +kernel⟩
private theorem good27 : Good 110592 page27 := buildPage primes_prime primes_complete (by decide) (by exact good26.2.trans (by decide +kernel)) mask27.down counts27.down
private def page28 : Page := (0xdfdffffbff7fdffffffeeffdbeff7df6fbf5b7effefefdffdbcb76fffffcfe5fbdffddfef3fffdfffbbe9e79ffffffb7ff59ffbeeded9feffdbefdfeffffbdfbff77d7ff37beffbff77daffffdadffeb7ffbfff7de7ffff7ef7eff5ff7bb7bfffaffbfdf7f7ff77fbcfb7feffff9fe97fff5ffdffdff6f3ffffbf6f7eff6fafd6ffadffff67ffffbffeffbefff9fefefffcf7fdf7fadf7ffffb7ddffbeddfffa5fbcf67dfdfbdfbffb7d7effcd77beffb7b6efffdefdbffbfbf79fdffd9e7f7dffed2fff7fffff7feff3dd3ffb6f7dff7fedda5bf6fbddeff7edfdffdfbff7ef7efff9fcb7ffe7fbdfbffffffeff7d7ffeffa5fb7feffaef77fffb3ffffbfefbffffbf4f7fffdfadbe5ffebf7dfdf77bfeff7be7f3ffafffdf3fffffbfffdffcffeff7dbdfb7bb7ff5deffeffe7bfff3dfefb7fdefbf7b7fd7fbffdefdf7ffcdf6fecff7bf5bffbffd7ffffdffffef7f9fdfeffefbb7de6ffcffffb5ffff6fd7fd7fbbfb7dfe7d3ef7fdfffffff7bbffbfbfdf7f977bfdd75fafff7be7f3fde7defffdf779fddbfdafb3ffeff7ffbffeffffdff9fff7dfbef7cfe7feef7f9affffdfef3efeddf7ffd96ff7ef7ffbdff7b7fffdfbfff4f7dfffdbff75faff7fffe97efaf9f7f37deefeff6dbbdfbffffb6fdbdbeebf5f7ffefdff9fcfbcffff6fffffe6bfdbf7facd67df7b75befffff35fbef37fee9fef7ddf7fbdffef7ed6ff, 0x521d5218520f520651f951f151e651d951d151c751bc51b551ab51a35197518f5185517c5175516c516251555149513e5132512b511f5110510850fd50f750ec50e450db50cf50c650bf50b550ab50a15097508c5087507b50725065506050545047503c5033502c50205017500c50034ffb4feb4fe24fd54fcb4fbf4fb24fa44f9a)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask28 : PLift (composite primes 13 114688 4096 = page28.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts28 : PLift (valid page28) := ⟨by decide +kernel⟩
private theorem good28 : Good 114688 page28 := buildPage primes_prime primes_complete (by decide) (by exact good27.2.trans (by decide +kernel)) mask28.down counts28.down
private def page29 : Page := (0x6dbfd77ffcf7fbf79bffe5ffcfffb66fbffa7fffbfcd7fb7ffffdfebfddf7badffffefff69ffbfcffdff5f7fff6b7ffbffffbf5ffffaefaf9fcbffbffdbff6dfbef77d7f9fff2fdfdbb7f6edfeffdfbef76dffb7dd6f9f7b7dbfef2dfffbb5ffcff7feff3dbeefbfd7ffffdefbedfbfbfeffdfb7feff76df7bfef7dbefffffff93ffe7ff5f77bff96ffefdb6bfff76bbffa7bfcf7ff7ff7fff7bffff5ff6dfedbfff6bbefe7bbdfafffff7fdf7bfdfffff5f7ff7ed7ffffdb7bbdbffdfcfeffeebfdf76bafdf7ffff7fbe7bfdd7dfa6ffdbf6fedfbffeffbfff6fafdfdffebff9efdfef7fbbdfbcfffffefef9bdf7dde7d7fdadbf7ff6d7ef3dfffdf7f7fd77d7dd7fffcbbff67f6ffa7feffb7befbbffe7ffcff6b6ef7dff79affbff7ff6efffbf7bffbf79bcfbdfbfbfff76f7ffefdbcfbdbefbfdfbffedff5b77dbffbfdfef77f779fdff7fffbb7df6ffffafbffffddfe9bff7fff5f74fffffedbffaff7ddfebbefefde4ffed77fefdbdfaffffbf6fecdf7ff5ff5ffefedfe7deff7ffeef7dfbddf7bf5d6fbfefffbfef36fff97ffbdfafffef7ef7dda7ffeffdd7fdeff7fff6fbfbffd6fff7ff7fb5fe7fefd3fdbebbffefbbff7dfe5fb7deefeef7dffff7fbffdfcf7fdfeb77df7f6ffbffacffddeedfdffdbf7bb7b6ffbdd37bfffb5be7ffff37deebfe977ffeff7bfdbfcdfffbfff7bf5fbebffdbcdefffff7df7ffbd, 0x54be54b254a5549a54905488547f5477546c546054545446543a542f5426541d5416540953fc53f353ea53dd53d853d053c553ba53ad53a4539c539053865378536e53615357534b53415335532d53225317530e530652f952f152e452da52d052c652b952b052a4529c52945288527d5274526a525f52535245523852305226521d)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask29 : PLift (composite primes 13 118784 4096 = page29.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts29 : PLift (valid page29) := ⟨by decide +kernel⟩
private theorem good29 : Good 118784 page29 := buildPage primes_prime primes_complete (by decide) (by exact good28.2.trans (by decide +kernel)) mask29.down counts29.down
private def page30 : Page := (0x3eff79bff75fbfff5def9eedf7bbfbf7fe7fbdf2ffa6fffb7ef6dffdbbefbff76d6fffdbe6fb7fefdfffefff5fbffffffff2ffbffb7feff7effffbdff5dffbeff67db6bbffff96ffffdf6ffed7ebfdffdffeffed7fb7ff7fbbffbffeff6edf7deef77ff7fbfd6ffadbffbfef7efefbadb75ffffbff7ffffbbebeff7cffd9ffbf6b77fafde7feff3ffeffefffdbffbf7bf7f3cfffff6ff5b76fbddadffdb3effedfff6dffdffed7ff2ffe79fcb7cdf7b7ffbfdf6f74dfefffdefde5f3fff7ffeff5fbebbfb76deffe79f6fb7b6efffdffdffff7ffff7ffff9effffdeef7edffffeff7fffdbff7ddbffffff7ffefedffdfbfdfefecdb5fb7fbf97fd7fdf7ffef74bfedfdfbfdfdfbef6ff7ffb7df7ffff7eb7fdff9bebf4ffff7ef2d9ffbf6f7ffbefb7ff7ffebfebedf7dbffff797fd6ef7fdffbfefffdbdfffffffb79779bdf7dbbfbb5ffebefd7dbfdffefe7dbefaddefff6bffbffdafbf6f7ff6fbfdfb7ffdbbd9ffdefdf7ffcfbcf6ffaff3fdefb76deefbff27fffbf5ffefbef6ffb7fbf9f7fbcf7fdefb7e9ffffcfeffa4f7dffedfcf7fbffff7df6fbefe7bedff4fffbbff7fdeefb7feef7ffffbffffdf7e9ffff7ff6ffddffdacd6ddeffffff6fecdedbafffddfe9fedffbfcbff977feefbfdf5f3effebfff7fffdf7fdefb7ef3ffefb7fd6ff6ededfb7f7f9e7feffeffefffedffb2fdffbfff3cfeff7cfffbfffb7df, 0x5755574a573c5730572557185713570b570356f656ed56e556db56d056c556be56b356a6569f56945686567e566d56635659564c5640563b5634562c5627561a560e560555fd55f155e555db55cf55c855bd55b055a4559b559155865579556c55625556554b55425536552d5527551a550f550454f954f054e654d954d154c654be)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask30 : PLift (composite primes 13 122880 4096 = page30.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts30 : PLift (valid page30) := ⟨by decide +kernel⟩
private theorem good30 : Good 122880 page30 := buildPage primes_prime primes_complete (by decide) (by exact good29.2.trans (by decide +kernel)) mask30.down counts30.down
private def page31 : Page := (0xdb6f37ff7bfcffdff7ff69f7ffffbfff6ffff7ff7ff75fbebfdfeedeffefffcb7dfeedafdbffedfbffffd7df65ff7fbdffedeedffbfef7fdefb7fffffe7ffff7ffbefb79fdf7e9f7d7ef77bfefffbf6f2effffe7f7fbeedffdaffffb7fd7fbfeffdbaff35f7fffedfdbbeffc9f7dffdffdefbfffffb7fff7fa6f3ddfffefff7feeffff7ff6cde7ff7fb6bffdffffdffebb7beff3dff7fbdbfedefdefd759fdff6fffdedfbddffffd9ffbbdfbd9ffffdfefbfffb7ffffbd9eff6ed37ffcffdfffffffefdeef76d77bfff3fff7f7ff7fdfedfddfdff6befd6dfafdffb7697ffbedf7df6ffdd7fbfedbfbb5fbfbfefecf3fdfdbffbeeffdfbffbebf7d769bfffdbfff75ffe9bffedffeff7bf792ffbffffb77fffffdfa5fe7f7eff7dfdff7ffeffdff7f2efefdf5bfff67fbdfe7dfef7eb6ef7ef7f9fffbedeffbfdfddbfbbfbfffefdffbf7bfddfff3efafffff7fbe7ffdfbfffcffdf7ffbdd7ffedfbcf6ffbffbfdadf3ffeff7ffe7fedfbeffedbff7ffffffddf79bedfdfaebffbf7feefe79fffbe9efdffd3dff7bbdd67fffdffff5bf7bfebfff7ddaebfebff9fdff7ffdb75f7e9efdffdbfff7defbfefeffffffd977feefa79bffbeb6fdefdb7fadff5f7ededd7fbe7f7df76beffe5ffdf76bfedbcfefdffff5f7fd7ffeffffbfeff7ffcfffbf7bffb7fb6effffefffdde7feeffffa7bfdfefdbff7fffdf7fb67dbfd6dfeff, 0x59d759cb59c459bb59b159a5599b5992598c59805976596b59625957594c5946593c5932592a591e5912590958ff58f658ec58e158db58ce58c158b658aa58a25895588b58815877587058665858584e5846583d5835582d582358195811580657fc57f057e657da57d057c557bd57af57a2579557885780577b5772576957615755)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask31 : PLift (composite primes 13 126976 4096 = page31.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts31 : PLift (valid page31) := ⟨by decide +kernel⟩
private theorem good31 : Good 126976 page31 := buildPage primes_prime primes_complete (by decide) (by exact good30.2.trans (by decide +kernel)) mask31.down counts31.down
private def page32 : Page := (0xedf5df7f3ffe7b6eff7ff5bf79effeffe7dffb3ffefdbffeddfdffed77ffdfffffff75fefbbfd6fbfdff7deff6ffbfdbeff5f76ffffefbfef3dbfe96fff7bb7bfffeffedfb79eefb4f7ffbdfbffeffb6fe7b7ff2fdafffef6ebefdffbfcff49ffb2df3dfaefffbfffbfdbffb7fffbffdecf3dbb7ffdff7fffdfffffff7ffffeddf5fbfbffd77bfdfeffbdfffdffb7edfffbdffffe7fbefed9b7bf6ffebfddb7bfdfbcf66ffff35be5bbf9eedbefb7bfcb7ebe7bfdf67dbcf3fbfefbffbd9ffb7dffe9efd6dff7ff59fffefffffefbfeff6f6dfadfb6fbcdffd7ff3fbfebfff77ffff77be4b77f6efffd7dffffbffefffcf3ffe7ffedeffbef67fbfffe9efbbff7fbffff6ff6feefb7dacffd97f97edfdffebfffefffdde7bf6f7db7fdbffbddefb37fffffffff9b7ffdd6fd3ffe7fbdf7ddffd6fd7fbffffcbfeffffa7be6f7ff7effedb7bedbff9f7ffffbfbf5b7efe7bfdf7fdaef7fff79fdfe5dedbb5dfffeffffdfdb7dfe7faff6ffe7ffff7ff7fdbfffdf7fdf6b7ddffbedfb7ffffbdfffde7ffcb7efbddf7dbff3fb7ff7ffa7bb7f3dfef97edfd9fdffffe7feedfffffbfed7ffbcfb7fb6ffebe6f7cfffffdbb7de7d7efffffdff7b7e9eff7dfaef77d7fffef77bedb77f7ff7efffbffbbefffbafdbffbfffdf7ff3fffd9bdfbebeffecdfdbffbf7f7ef3ff67beffbdffeffdf75feff3edeef7fff7bbfb7effedfffe5, 0x5c775c695c605c565c4e5c445c3b5c325c245c1a5c0f5c045bf65bea5be35bd85bd45bca5bc25bba5bac5b9e5b8e5b7f5b745b685b625b535b4a5b3d5b385b2d5b235b1a5b0a5b025af65aee5ae35ada5ace5ac25ab95aaf5aa15a975a915a865a7f5a735a685a5a5a545a485a3d5a345a265a1b5a155a0d5a0159f659ed59e259d7)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask32 : PLift (composite primes 13 131072 4096 = page32.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts32 : PLift (valid page32) := ⟨by decide +kernel⟩
private theorem good32 : Good 131072 page32 := buildPage primes_prime primes_complete (by decide) (by exact good31.2.trans (by decide +kernel)) mask32.down counts32.down
private def page33 : Page := (0xfff2cf7fdffbffbfedffdedfeefffff7bbffadde7f7efff97fd77ff7f77defbeff6fffefffff7f6cdffdf7fbfbfe9fffb5bffff7d7ff6fd3fffcbfcf7f9fdfefdbdffffff9bdffffbdfffdffbaff6f9f7f76bfff6edbffffffcf7ef7dfffbf5ffefeebfef3dbfdfbff76d2ffff9f5ffdfefdfffe7fffbb7ff69bffafff7bf5f7fdbed7fffefbf9f7d6fd7ffbfbfed77bfeff5bbff7effeffdd7ffe4bfdd77dbedff9ecb7efefffffbdfbfff7b7ffbef77dffbbedeff7ff679bffb7deff7cfff9a7ff5ff6bfdfbfdfcfbdfffb7dffdff6ff7f66dfcfffff5ffdb77dffdeffbeb77dffbfeff5bb5b3edffd6fff7dfdf3ebf7dbfffdfeff75fffffefbffeff7e9eff7fdffffebbfbfffbfdb7dfdbf7be7deddfddfcbf7befbbffefdf7bfdd7ff3ef6f9feffefffdbfdbdfbfffdf77befffffbcfbebefffeff7ff6bf7ffefeffeffffffff77bffde7fecf3fbfeffffedbffbbfd7edffded9f5fbffe7b3df7ffb7b77f77f7fffffa7ffede7feff3ffbdffddfffbfdffbf5fbcbffdfffbffafff6d77f3ef65bafbfdf7f96eff5ffcf35dfffbdffffbfffdbf7bfcdffbe7ffdf77f6ff7dbaefbfd7fdfcfeffedff7bfffedf3fdfdbff9febfffbf9edf77dffbfefefff5b7fbffffef2fbbef7edfffaedfffe7fbeff7defdfdbbdfffb6efeddefdffffdfeefbff37ffcfbeff7bbef7ddbff7dfeed6fde5df7fbfbfff3ddbfbf7ffddfff6, 0x5efd5ef45eec5ee05ed55ecd5ec55eb95eaf5ea85e9e5e945e8b5e805e745e6d5e615e575e4b5e435e345e2a5e215e165e0a5dff5df55deb5de05dd25dc75dbf5db75db15da45d985d8e5d845d7d5d745d6d5d645d5c5d4f5d435d3b5d325d295d205d0f5d035cfb5cf25ce65cdd5cd35cca5cc05cb65cad5ca35c995c8d5c825c77)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask33 : PLift (composite primes 13 135168 4096 = page33.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts33 : PLift (valid page33) := ⟨by decide +kernel⟩
private theorem good33 : Good 135168 page33 := buildPage primes_prime primes_complete (by decide) (by exact good32.2.trans (by decide +kernel)) mask33.down counts33.down
private def page34 : Page := (0xf76f7effdfefdaff3fffed3ff6fdb5bbcbffdbdfafbe7fffbfffbeffffedfffff7ffddfffefff7ffef3edffdeebf4ffebeffffffff7ffe7d7ffffbb5bbfdef9effedbfcf3f9f7ffef2fdbebfeffeb6dfefbffffeffff7ffbfbe4fffdffdbff77dfef7dfe6fbdf77feff77f7fbfefbfff7bfcfeffeff67db5ff6ff792cdfdbeeffcdfef7ffe5fbef7df6f9fedbdff7fb7b7fdeefbfbfff7fbff9bfda5ffef7fbe6bfcfb7fbdffcdeff7fdffdfebbefffbfffef9ffb7eb76ffcdffbfeffef7fbfff37fe6ff59fefbff77be7ff7f7fffddbffeffffffff7efbdffffffd7ef3fd7fdbeb7cbf7ffdffdfe6f7ebf7ffffa5feefbfd7edfefbffa7fffffed6dd37bffffeff7bedd7fffffffb6ffbff7dfa7f36fffbfffe5df6fffbe7bbffffff7bf7f7ff2cff7dbfffddeebfdf7dfb4fffb7fdeef2fff5b76f6fdeff3fffdfb796fd3efff9fdb3dd7fbfffffffff35ffffbfdafdf6bfedf6ffcdedff7f3ff76ffdfbfffefb7bfef7ffbfdf5bbdb6ebefd77dfdbfedffffcf77fefb74feeffff7dfb5b37fef9affeddf7ff7dffffcffffbff7cf6ff6ffbffadfb5f77d7ffffdeeff4fffbbffb7faef7ef7fbbff6fffdff6f7ff6ffffdf6f7fdff9fef7fdeebfdb7ef6dfa7bfdf7ffe7ffddf7bb7bffffefeefb7ffffbfffffbddfddbfff6d67bfffefff7fb7f6ffbfffdfffb37de7dfedfdda6ffff7ef3ffbfbe7f7fdf7d6cff7bfcbb7f, 0x618c6182617461696164615f6152614c61406135612861236119610e610760fa60eb60e060d460cb60bf60b260aa60a06098608c6082607d6075606a605e6054604a60436036602d60266019600e60005ff35fe95fe15fd45fcc5fc25fb35faa5f9c5f915f895f7e5f755f6a5f625f5a5f4c5f435f3a5f335f2a5f235f145f0b5efd)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask34 : PLift (composite primes 13 139264 4096 = page34.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts34 : PLift (valid page34) := ⟨by decide +kernel⟩
private theorem good34 : Good 139264 page34 := buildPage primes_prime primes_complete (by decide) (by exact good33.2.trans (by decide +kernel)) mask34.down counts34.down
private def page35 : Page := (0x7fb7fbdfffbbed6dbbeb7fdfff7ffefde6fbfffffffdf7fedfbdff7dbff77ffdb77ffedaff27fafbbfd6fd7df7f9e7bbfd7ff7fffddbdfb7be7b7ffbfbffffdbfff3fff5ffdf7fb7fbfedbfbfebfddf6fafd7ffffff7fffdffdeddbef7fbf7ffffb7deff7ffffb2ffffbb6ffcbff9fedfddb6f7fffffbffefdaffffbefbfff7dfeebfdf6efeff6fff7b37bf6dbfff5ffeffebefbbdfbffadb3dfefdfffefbf5f77ff7bbfdfdfeef77ffff3ffbdbbffff9e7beffbdbffbf5dfffffdff9f7bbebfebefff7dfff77f6ffbcfbfbe7ffdfffffed7ddfefb7deffefd3fdffffe977bedfffdb7f7ebfffeef77fa7ff7ffed3efbfffcbffb76dfdd7fffdffeff7bbff3dbfdf7ff6ffefff5bffb34fffd2dfaffffbfd97fbeefe7ff4fbdff6f7ef75ff7bfffffffedefdeefb7feffaff6dffdffef66d3df7dfb7b7effffeeff7db4bfffffbfdd7fbb6bfffffbefdbfff5fbebf7f7fff7fefbb7bf7f6ffbfbeefb7ff7beddeffacfffbfebbcff79e7f35fffd7ef679feb3dbffdfcfedfffbff9f6f6fdfffb7f7f9fffeed7fba7fffffff6df77de7ffdbefdbffedfbdfb7fe7bfffadfbdffef6fdfed779ffffefffbfefbfbafff7f7ffeffffdbeffff7ed6cfffbbefb7fffdfdfffbeef3ffffbfdfbfdffbbeffff3dffffefbffffed7fffdbb6ffede7bedf2fdfff7db77baffbddb7ffcf7ffffd7dbbfffff7fffffefdfff7fbefbedde7fbe, 0x640663fa63f163ea63e163d363c563bc63b363ab63a0639a63916388637d6375636d63636357634c6342633863316324631c6313630b630062f462ec62e062d562cc62c462b762aa629f6297628f62806277626d6263625a624f624462356228621f6213620b620161f761ed61e561df61d461cd61c461bf61b061a5619b6197618c)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask35 : PLift (composite primes 13 143360 4096 = page35.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts35 : PLift (valid page35) := ⟨by decide +kernel⟩
private theorem good35 : Good 143360 page35 := buildPage primes_prime primes_complete (by decide) (by exact good34.2.trans (by decide +kernel)) mask35.down counts35.down
private def page36 : Page := (0xecfeffaffbd977b6cf7fbf6fb7dfefedda7ffef7df77dffdf7ffeff7f7fbfefad9b5f7fffedffdffdfdfbedf7fffffffefbfcf76fbfffdbbff3f97ff7fdf7ffffffbffffef27dfffb7b7edaffbdffcf7fbfebfff65ffff77feebeedfddfef74fffffdfffba7f75f7fb7edffbfcfbf9f7f7fffdff4bfddfff2ff6fbf5fffff6fedf7dfbfbfeb6effcffffafbbedfff3ef7ddfebb5be7ffddedbe7f77ffeb3efbfffff7c9eff7ff75fbfbfff7fd7dd3f9ffbfff76bbffe5ffdf3eff7bfefefffdff6f7ef6eff7bbffb7deffafdffff7ffedffb7ddf79fcf7fbfff6fdfffe7ffdf6efbff27ff7ffcfeebfdd3ffafb7ff6ffbff7ffbfb7ddffdeffeddf7ff5bff9edf6ffffff6ffffeffffbb6ffcfe7feff3ffbdfbf967dfdff7bf6fb5ff7ffffefffdbffdffdfcf7ffaffb5f7fd7fdffbf7bf79efdfcf2ffffffdb7ff7edf7bbff3fd7effdff5faefffbeeffcfafdffbfff77dfddffdfefb6b6fbbfffffbdfb7f6f9eff7fbfdb7edf7ffffbffefff6d7efffff7feef7fbfefefd7dbefff5fffd3cfffbeef3fffffffde5dfebff97ebbcf6ffb5fb7dffdffff59fcb7fff797ef2fffebffffffeededfffffdf76bfcdbfbbeff7ff7feefbfdfdf7ff6fdedfeffbef36fffb3ff27bb5b7dfffdeef77ff7ff5bfff7ffffffef7fd7efbffaffffffdfe6bedffdffdbffbf6ffddb7df7bfdfe7dfffeffedf7ffe6ffef2fff7b3dffe9ffd7, 0x66876678666c66616659664f6649663e6636662f66226619660c660365f865f065e565d965d065c265b665ac65a16597658f6584657c65706568655d65526549653e6539652e6523651b6512650964fe64f364ea64e164d464cc64c164ba64b364a764a064916486647a64736467645f64536445643c6436642e6426641b64136406)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask36 : PLift (composite primes 13 147456 4096 = page36.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts36 : PLift (valid page36) := ⟨by decide +kernel⟩
private theorem good36 : Good 147456 page36 := buildPage primes_prime primes_complete (by decide) (by exact good35.2.trans (by decide +kernel)) mask36.down counts36.down
private def page37 : Page := (0x9f7ffffbfffdbb6bfefefdf7dffffffeedbefbdfeffbfd7ffbedfdbfff35fefbbdffdba6f7ebfff7fdfdffff7ed76dffff5beeff5f76f7ffbfdfcbffbfeffddefffdb37fffdbeffffe7b7fd6fffedfd9fffbeffffecfffdffbfe9fff7dfbf9efffedfedfffb5fffbb7ff7f6df7f9fcff7be7baffafffdf7fd77ffffa7fafb3ddeff7ffeffb7bfedef9fdd7fdffb7d977bffff7da5ffdf7ffecffdfaefffbeffffdefbfeff7fe7fbffbdfaff7ef679bcffdff7bf7dfff7ff7ffb5b379fff7efffdbffffffebaefbdbbefffdefdefdfffefffdff7f7dfe7dfdf76fffffff7ffbff7f97fbfdf65feffb6ffff6edf7ffef7fdfff7ef3fbf6ffcffffbedad9bdffffef9fcdfdfeeff79f7dfffe7deff7fffe9bff6fdbdb7eb7f9befffbfdfbdf7fd3efffbbdffffff9efdffbafb77df6f6ffb79f7fbef779fcfffbffff5b77ffefe7fe7bbdbefffddfffeefb7df7ffdffdfb7bffffedaef7fbfdff7de7b3ff3ffffff7ff6fbddafbfdf7fbeffeed37feeff596ffeede7defffefefdffdb7defffffffd7df67bbffbff7eb2ffff9fefb6bffd2fd7dfe7f7fb7fbbddb7dedfbff7ff7ddf7fefbfffe6fafdb7beebfcff6bedfe7fbdbbfdfff3ff7fdbfff6dfeffede7ff7ffddef97ef6fbafbf7ff7fedfbdfeff7dff7defdffbf7fbfd7ef7cd7ffe5ffcbfedbdfe5defffe9feb7fff7beffbcd6ffafdeddb5f7effffefffdfffb75ff7f, 0x69126908690268f868ed68e168d868cd68c368bb68af68a9689f6897688c68816874686b685e6855684c68446836682f6824681a6812680a680567f967f067e667db67cf67c667b867ae67a7679b678f6786677c6773676a676167566748673d6737672b671d6712670766fd66ef66e666dd66d066c866bf66b266a56699668e6687)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask37 : PLift (composite primes 13 151552 4096 = page37.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts37 : PLift (valid page37) := ⟨by decide +kernel⟩
private theorem good37 : Good 151552 page37 := buildPage primes_prime primes_complete (by decide) (by exact good36.2.trans (by decide +kernel)) mask37.down counts37.down
private def page38 : Page := (0xdbbfbe6dfdf75fffb75f6effef7fdffbf7deff7ef7dfa7bfebffbaefb5ffeffdfffbfff35fecff7feef6cfefbfff36ffefbdd37fbefbffefbbef3fffdff7ffedefdf7df5ffefff9efd6f9e6f7df7ebfcdf79beffef7fd7ffbffffff7f6fd7cd3fffcff7f7ffeff75fffbb69fff3cfb7bbff77dfffaef65ffdbfdffff7cdffdbfb7ddf7ffdde7fb4fffff796fffdfefbbddf7fffdfffe7b77f7fbbddf7ffeb7eff7d7df7f9b7ffcfeef6ef6ffffbf4deff3efafbffff6d7fffdffd9bff3fbf7b7fdf7fbdff5feffadff7dfcff5beebeffefdbffbef7edfdfa7ffdffef6fbefffddbcffedffbfddffdfff75ffff2dfb7ffdf7ebf6bfef75fe6bffbefdbcfbfbe7fbebefbfffefffefbed7ff7ff6f9ffffff7fb6fdfddf7bff9ffb7ffaffb7bf7ff7ffdffdfb7ffcdefdffd75fbffffdefd7fd37beffb7f7efedffdfbeff7f67ffff37defffdfffd2fd6ddbffbfbe7feefadfffbf5ffffbfda59eefbf9efbeed7ffaffbfffff6fdff9f6b7dff7bbff3fdbdbb7d6eb7ffbdfffb7ffffffef7dbbff779efdaefedfeeffdd7ffffde5fa7fbff6fffffb7fedfbdd7ff2cfffdf7ff6fe7ffff7fdbfbf6f7fb3ff2fffdff4fefb3fde7ff7bbffffbfdffdfb6bf7dfeb7dfe7fecfbf9eebecd3fffeffffefdbede7ff5f37f7ffbfdb7fffffefef9ffffdbf5f7ffff96ffe7ff4bfdbffffedfffe6b7cbffffffeffb7ffdf7effdf7dbedff5, 0x6bad6ba16b966b8b6b806b776b6b6b606b576b4d6b3e6b346b296b216b146b096b006af36aea6ae16ad76acb6abf6ab56aaa6aa06a956a8a6a826a786a6f6a616a566a4e6a466a3b6a336a2a6a216a156a0d6a0269f569eb69de69d669c969bd69b669a9699f6995698a69826975696d696269516949693f6939692d6924691d6912)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask38 : PLift (composite primes 13 155648 4096 = page38.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts38 : PLift (valid page38) := ⟨by decide +kernel⟩
private theorem good38 : Good 155648 page38 := buildPage primes_prime primes_complete (by decide) (by exact good37.2.trans (by decide +kernel)) mask38.down counts38.down
private def page39 : Page := (0xedbf7fbdff7f3df2ffefb7d9f6b7fdef9e6ffffffd6df35fefbf7d7fffcdefdfdfffb7fffff77dffff6d66f7fff59fdff7fee97fff7fffffdbfffafffdbb6ff4ffefecfafbf4fbcffff6ff7dfeebfffffffefe7ffdfbfffffedfffdfdfbfdf693ff6f9f5ff6ffff7ff6dfffb75feffbcdbfbeffffb7ff2efe5fedfbe9eedffdf5ff7bffdfff2ffafff7bf5b77fbdfffdfffb7bf79bfff7feff3cfef9bfdeffbffffbe7f7ddfd9eeb74ffebbdfffbaff3ff77ffcf77bbdbf7bffdeefefbf6bfcffe9fffbffedbf6dfebfcf35dfdb7ffeffbef7f9bffffdf7f6cf7fdfef77df6faefedfbff7fdffdfffb7fb5ff5ff7ffffbfdfcbbff77ffffb5dfffffd6ff7ff379f7fbefff9fffe5ffcffdbfff2cf7f9bffffffeffcdefff6ffffffbeddffbb5bffbffdfed3ffedf7dfe7fbdfb7defffff7ff3cfbdff7fbffffbfefe5fb7f379f7befd6fbffff5ffebeedbfffff3df77fffff7be5bbfbfeffcfffdfff3ebf6dedf3ffaef77fef9ffff7beffffd7eb2ff7fdffb77bef9fff7fbf7f7cdfefecfedffffbffff9fedfdfbdbf7d77fbcd67befffff77dbfd6dfedff7fffbfdfaffb7b7ef7fffffef9f5f7dfffdbdd6fbfff7ff77fbffefdb7fbcf7fdfcff7ffcffdbeefffdb7feff7efef9effffdefbf79fe9fff3fdafffdffeb3ff6dbfcff6be7dfcfefbb7ffed77fafdfffeff3cdfffffdbdfa7ffdd66ffff7fff6f3ef7fdbff77de, 0x6e3e6e316e256e186e0e6e086dfb6df46de86ddb6dd46dcf6dc56dba6daf6da56d986d8e6d846d7b6d706d646d576d4c6d416d376d2a6d226d146d0d6d056cfc6cf26ce86cdb6cd46ccb6cc26cb96cb06ca46c9a6c906c876c7b6c716c666c5d6c516c4a6c3b6c316c286c1f6c176c0c6c026bf96bef6be56bd76bcc6bc36bb96bad)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask39 : PLift (composite primes 13 159744 4096 = page39.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts39 : PLift (valid page39) := ⟨by decide +kernel⟩
private theorem good39 : Good 159744 page39 := buildPage primes_prime primes_complete (by decide) (by exact good38.2.trans (by decide +kernel)) mask39.down counts39.down
private def page40 : Page := (0xfefdefba7fffdffd7ef7ffaefb7beeffeff7df7bfdf77dfffafdaffbedfff3fffdbfdffdfeefbefffbb7fff9efbfddadfeebfed7ebbefe5fbdfffdfffecfbfbfdfffffed6df67ff6bfdbefdbddbfdfdffffef9bffe5fb7ffff7f93fdeddfdfbf9f7feefffbf7f7fff7b6dfbffb7ffdbffbeedf7bffbbfbf7fbedf7ffff7effffbfde5defbfefe6fbdf6dff7f77fffbbfdffdbfbf69f7fecf6ddffbf7f7fbaddffdf5f3fbfedfefbdffeffddffd2fff7feef35ffe9ffff5fbeff7f6effdfbfffdf7df7fb7eff7df7ffffeff6dffffa6fffffebfefa5bf6ffedf6fffffffffbb7f7ef7dfff9f4f75fe7dfffafdfefbfbf7ffcf3ffb7bf6fef9eedf7ffcffdfeffaefefdfff7e9fff7dffffadfbcffe96fd77beffffd7ff7ff77fe7fbcbf7dbfdbfdeef7eb7ff7df6dbf7ffdfeff7fdf5fbfbf7ffff7ffbddf7bfcbf7f3ffe5ff7fbfde7f6ed7fbbcff7d7fdfedbfffffbffffbfff65faffb7ff7dfcfe7fe7f7ff6e9efd7fff7fbd9fff6fffdbb6bfcff6feefb5bffffddfed7ffffffcfbdbefffedb7ff5b76ff79efdb5fffb7fbf7f7efe7ffff7dfeedffffdfbebbcbef9efdeffe6f7ef7ff7fdf7becffdbffdfefffbfefffde7faddfffe7bbfbff9affefffefbff7fdfdf2f9fff3dffff7ff67ffefffff7bbdfbf9bfbf797ff7ddb7fedfffbfffedffffe6fb7bffd3ddbfff7ff5f7efbfdbffeef3f9f797ef3fdffbfcfefdfef, 0x70c070b770ac70a3709970917085707870707065705a70517046703e7034702a70247017700e70026ff66feb6fe36fd76fcf6fc66fbe6fb36fad6fa06f976f8b6f816f786f6c6f646f586f4b6f436f3c6f316f246f1c6f136f086efd6ef16ee66edf6ed16ec76ec06eb36ea86ea06e966e8d6e826e7d6e706e686e5f6e546e476e3e)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask40 : PLift (composite primes 13 163840 4096 = page40.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts40 : PLift (valid page40) := ⟨by decide +kernel⟩
private theorem good40 : Good 163840 page40 := buildPage primes_prime primes_complete (by decide) (by exact good39.2.trans (by decide +kernel)) mask40.down counts40.down
private def page41 : Page := (0xfbf7faffbfffdf75bfefadfffffff36be7dfcfffff7fbff7fdbef75ffef35fe7d7cfbffeefffffef7dfe79bfffeb7e97effdbbdbfdff6feedefbf7ffff6efbdfbfdfffbfdffbfefffdeff37f6efbfd77ffebffbfffedf6fdb7ffff76ffefedff6ffefef9fcfffbbffbd9f7d2ff7fdfcffefe6ffddb5dffff7dffdbffa79e7bffffef7fd65ff7f7fff7f7df7dbbfffe9ffb7efffbf6ffdf6fb6fdbdfefbf7fefdbdfbf9f5ff7fffffffbddbcf77b6ebfffeddfdf7ddfffbfdffff5ff4fefdeff7fdffbfc976b6efbfdefffddee9effbfffdfbfb7ffaedefdfef74bf7fbff7fffebff97fbfefadbefffcfeffefdfdbffbffdeff7effffe6b77ff6f2efb5ff7f7fff7f7fffdff7ff7fe7dadf7ffeef3ff7fdfff67dafb7ebefb7ffbfdf7bffdffdfffeffbffbfbfffbddfdfefff6f77f7dffdfbef7cf6fd7dff5fefff7ff6ffff7fff7fbfbffdedf7fffdf7ebeedfdfbdff5fbdfffffefff9b5ff7dfffeffafbeff7797fb7effd9fcfbeb7797dfb7fb5bf7d66faff7fffffffffedeff7ffafbbfff7d3dfe59bfbfeffefbff77bfeffedefbbdf6dfe7ff7ffff2efb7fe7ffebffdfdfbffe6fb5f7efbdd3fbffff4befbfffefffeffedefbfef77bbfbb6fefffeff79f7f76fff97fd6ffa6bfff7ff7edf5fadf7fbf6deddf7fa6ff5dfff7ffbfdfdbffbeeffffbdfffff7977d3df7fbfdb77feeb3ff7fdfef3fff7ffffafbffbfebf7, 0x733f7336732c73247317730f730172f672ed72e772db72d372cb72c172b472aa729e7295728b72827277726f72627259725072427238722e722472197211720771fc71f671eb71de71d771d171c871bd71b671af71a5719b719471867177716f7167715971507145713c71307126711e7113710770fb70ee70e670e070d270c870c0)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask41 : PLift (composite primes 13 167936 4096 = page41.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts41 : PLift (valid page41) := ⟨by decide +kernel⟩
private theorem good41 : Good 167936 page41 := buildPage primes_prime primes_complete (by decide) (by exact good40.2.trans (by decide +kernel)) mask41.down counts41.down
private def page42 : Page := (0xefbbefeefbfffffbdf3efeebeedffbf7f7fdf7ffcf6fff7ff5d7fbfddbfdbdf3f97fdfdffdbbdfffff7dffdf7fefbf6ff7beffbdfbeb77fe7d3fff7ba7fbcfffb6ffffdffb7fbeffeff3f9b6b77dffb3ddfdbffffdd6fbfddfffedfb7d7fdacf77dffbf6fffbaffedffcfbffeff7ffffdb5b37dfffafff5ffffffbeffeefbfdbff7dff7fefff5fa7fffff6bffdffbf5fbd976d7fff7feeb3dbeedfff6ffefbbefffd7ffbfffdfbdf7effef7ddbdb7fffff7cd3d9afbf6dfef7dfffffefffd77d6dffffbefbdbe7ffdd7fff7f3ffffbefd37fedfffdf6dfdfffdedbfddffbffff7bfdbbefffd7dd6dff7ffff7ff2dda79f6fbff7efffdfdff7fbdb67faeff7bfdfbfffffefdbffbdf7edee93ef37fafffdd7effefffbbeffd9f7dfcfbdffff7fdffbbeff5dfcffdbf6bfefffffdbffdefffff7fbefbfcf7ffedf6dfeebf6b6ff3cfffdfff34deefffdffffcff5bfff7dfadfeff7fffefffdf7dfef7dfff9ecf7dff6fbffe6d7efffbfffbfb66baff27faefbedefb7ffbf9ffff6f6fdfeffd9bfb7edf7ffdd7ffbfbfdffefefdfdfe6fbfbfff6ddf7fafbbd97fdbef6fdf5bfff67fadff5fbfb7ff76f3dff7fbfffdfffffeff5ffff75fff9bffefbffff5bffbfeffdff6ffcdefdfed3fbfebbfb7ef6fdff9f6b7fff6bfff7ffbcf7fbf7bbdf7dff7ff7ffffefd7ffbffb6fffffddedff6fff9feb6cdb7ba7fbe96effffb7ffdff, 0x75c775bf75b375ab759e7595758d75827576756e755f75557549753f7539752c7525751c7515750674fb74f574eb74db74d474ca74c274b774b074a3749774907483747d746e7465745b7451744974427433742874207419740d740373f473ea73df73d673cd73c073b473a873a2739973927388737c73727367736173587349733f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask42 : PLift (composite primes 13 172032 4096 = page42.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts42 : PLift (valid page42) := ⟨by decide +kernel⟩
private theorem good42 : Good 172032 page42 := buildPage primes_prime primes_complete (by decide) (by exact good41.2.trans (by decide +kernel)) mask42.down counts42.down
private def page43 : Page := (0xf7fbf7f7fffffefdbdfa7b7effeb7ffadbe5ffffffffcff7fafbf7f7fdbfffffeff7efffbfdfbffffff7f6edfdf6fbffff6feefbff7dbfcfbdfffbbfd3ffeeffcf7fbeffafff5f7cdf7d7fdf7fe7fffd7ed6eff7bfffb7fefdefd6ddbff7fdff93ff3d9f7fbfdfef7efedfb5f76def9fffbffb6b7f9fffbdfffdf5f7df6f9efffffbffbfd7efacf2fffdfb5beffbff2fffffb7ff6bfdff7fffbb6f7fffffefffdffdff7b6efed9f7ffcb7ff7edb59afffd9fed7cd77fffbb7ffeffffb7bfffbeff69fff7ffbcf77fe7bfdf3fdefffddff97fd6fff7f7fff7baef7dfa7fffb7fbffff79fdffffefbedfffbbfff7f7ffbfff7df4fbfbffbbff7dfacfffff7dffff7fb7f7df7ff3fdffdffbff9fff2edefbbfbffff7f7fffffe7f7cbfebfdffdfb6ffddf7f6fdefffcbfeff7bfddeffeff7f9f7bbef2d9fdff6fefdeffffdfcff5defdeffffbfffffdfeffdfffdf7f3db7ef6ef35fe7bf59eefffff7ffcbbff76bfff77dfdf76f7ff3efbdbf5ffdfffdbffe7dbffffff7b3dd7fbfef769fefeedadbfff7c97fffefffbedfb5feffedfefff4b76f6ffffdffdeeb7edf79fffefdb7bf6f7fdefff7df6bfebef9bddffff7bffd7ffbefe7dbdfbfdefbfff7fbaebffbfff7ffbfffcffdbef9efdbfdfefbeb7ffbdff7fbff3ddff9ffdfdfbeb7cbffffdfaf9fff7fdfffbffafdf6fbdfffb7fdf7facff5feff3cd7fbe6bbfb7fbbffe5f, 0x7844783e783178297822781c78137809780077f477eb77e077d677c977bb77b177a7779b7791778a77847778776a775d7756774c77427739772d772677207717770f770676fb76f676ea76e076d876c976c076bb76b176a17698768d7685767a766c7663765a764d76417637762d762276197612760775fd75f375ec75e275d475c7)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask43 : PLift (composite primes 13 176128 4096 = page43.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts43 : PLift (valid page43) := ⟨by decide +kernel⟩
private theorem good43 : Good 176128 page43 := buildPage primes_prime primes_complete (by decide) (by exact good42.2.trans (by decide +kernel)) mask43.down counts43.down
private def page44 : Page := (0xeffefafdfff7ddeedfdff7fb5fffdf7ffed7fff5fffb76fffde5fffbbfdfebbefb5dedbfdf7fbbfffffffbbffffbfed7dfaef75fffbadff7dbef7df7ef7cfbfbbdbffbe7dbdf7fbfffbebffdfffb7fefbfffee9fffaf9fdf3df6fbbfdffdf4ffefffbfefed9f6bf7b7efbfdbdbeefbd9efbfdff5ffffffb6ef2fdbfffff7ff76fffffdffeb7eff7d3ff2fdefbf7fffd3efedfb7bbdff7dadf6fba6ffdb7ff6ffbffbff3dbeff7efffbafff7fffffdf3ffefb7dbf79fffffdedfbffe7dfdff5fe7bfed7e9fef65bfeff59fffeefbffb7ff69fffecff7fbeffdbf7deef7dfeffb7ff7fafdafdfeff6fe7bfdd6ffbffbffefffff65dffbfdd7fbefdfdbf6ff7dfff2fdefdfff7dd7ef6dfefdbffbebeef7cff5ffeff7bfed7dfffbe7ff7ff6bffff5ffffbef779bffb7be7f7ffeebfef7ffb6b7fdf7ffddbfdffffddffbaedb7badffedeff7ff37ffcbfd967f7efaffffb3effffedf7fdbeb3fff7fffffd9f5bfcfffd6efe7bf7f76fffd7dfffffefffff6b3fdbdfbfffeffebfff7fbeeffffefffffefdedf3df7efaddaddbffb79efffffafbbdf7efefd6fffddbefbd9ffdffdefdb6ff7f77b3ffa7ffdffff769fedfdff5ffff77f7cdbffffffefefbbddf5dfefb7d6efbcffffbdb3ef6effff77ffebf49fff7ff7fffff7f9ffbfffeffbcfbcbf69ffffdbfffb79ffd2fdff9effbfffffffffffafbffdfebffff7bfff3effffaf, 0x7ac67abc7ab47aab7aa07a957a8f7a837a777a6c7a657a5b7a4f7a447a367a2e7a247a1d7a117a0479f879ef79e879df79d579c679bd79b379a8799e7994798b79827975796979607959794e7945793a792d79237916790c790378f878f278e878e378d778cc78c178b678a978a07897788d787f7874786d7864785a7851784b7844)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask44 : PLift (composite primes 13 180224 4096 = page44.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts44 : PLift (valid page44) := ⟨by decide +kernel⟩
private theorem good44 : Good 180224 page44 := buildPage primes_prime primes_complete (by decide) (by exact good43.2.trans (by decide +kernel)) mask44.down counts44.down
private def page45 : Page := (0xf5d6edfef3ffeefbdf77feff65fedfb6bffdfcff7bfdb37ffffeff6ffbff7ffffdeddffffeb7fff7f7dfedfb7ffcfeff7ef7fbecbf5d7fffddff9ffffefeeffff7ddbebf7fff97ffedff5f77f7effed6ffb5f3ffefdecdfffb7f7f977fbfff7ffcffc97ed7edfffedbbff66f2ddffdedfbcffe9affefdeffb7b77ffef3fdf7bb7deefbef6fbf4bbfbe7fffdfdfffbfedfffbfdffbf4fffff7bfff75fbebfd97fffff7fdfdfbebf7befdb7fadfb7f67bfef7dbedf76fffb7ffff9ffbf7ffff6ffafffebffbffbaeff7bbfffff6effffbfbe7ff5b7fffffefdfcbb5f7ffadfefffff3f976d3dfb7ff7fffdfef7efffdf5ffd9fff3ffbfbfeb7df76beedbffadf7dbf79fefbdbbfbbf97fffffffdfdf7efeefbddfffaebfed7effffe7dafb37feff7ffffdb7fbedefdffffd9efbf7bf7fbdfb79e7ffeffebeddb7fffbfdffffeff7fdfffb7ff6defffdfbefbfffebfdf77fb7ffefff97ff6f9bef75deffecfadfbff7cffef3dfffdf5f3efff9fffffffffbfff7fedd67fffbffbeeffff7fffdfffb76f3fff7dadbffdefdeeff7fbdb77de7d3df7dfbfffffffffffffbf6ffeb76ffef7dfbeff7defdaffefbedb75fe7dfffaffbfbffdee9bffe7ffff7ddffb7ffef9f7bffffffbffafdfffffd7fbfffffde7ffffeeffdf7fbbdfb7b7fffdfb7befff6bf7feff35ffffb7b7fffffbddfff7dfeefeffefffcf37bfff6efbffeffff97, 0x7d367d297d1c7d117d0c7d047cfb7cef7ce87cde7cd27cc77cbe7cb17ca27c977c8b7c7d7c757c6f7c637c5b7c4e7c437c3d7c347c2d7c247c197c0b7c047bfa7bec7bdf7bd97bcd7bc37bba7bb07ba47b9e7b967b8e7b837b767b6c7b667b5e7b587b4b7b3f7b387b307b257b1a7b0f7b087b007afb7af37aea7ae07ad87ace7ac6)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask45 : PLift (composite primes 13 184320 4096 = page45.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts45 : PLift (valid page45) := ⟨by decide +kernel⟩
private theorem good45 : Good 184320 page45 := buildPage primes_prime primes_complete (by decide) (by exact good44.2.trans (by decide +kernel)) mask45.down counts45.down
private def page46 : Page := (0xfbefffbeffbff6dfeffffd6fdaffffdbfb7ebf7fadfefffeff5df7bafffdfbffbef66bfffbfff5ff7f77f7dfbf9e7bfcb7fdffdedfbfb77bfedfef7dbeffbefefd7edf7bfdbbfdffbfff2fbb7b7ef76ffedfffbcffcdfed7cffdfbfbbfb67ffedffdfffbcff6ffdffdffeff6defdbffff9ffffddfed7ffed9fcbbfdefb7df7fdfeffdbf7fffde5bf5fffb6ffeedf5fe7fb7bfff3edf7bfefb5f7ebbff75fbfff6fff9ffff7fbdb7fdfff7fff5fbef3ffffbfddfffffbf7f7ebbffbfbfcf3efffb6ffb7fffffdbeffeffe7ffebbcffedeffefdffb3ff7fffef7fba5fbff6fdbfd7fdbefb69ffd7fd7fbe7fffbf6f3efffbe7fffffff6ffb7bf7bfddeff6dfb7fefbbffe79ffd3fdfdbfeffeffefedfffffedefb3fff7ffdbffbfff7fdff9b6ff6ffff6fdfffa7f3dd7f9fdff7ff4bbdfffdbcfbfffff7df6fffff2fdfdfffd7eb7efbfdafbfedffdefff7ff4ff5be7d7efefff7bfd9ffbbdfef9ffffdde6feff35fefff7bf7dfedaffffffff779efdbdfbdff6f6effff6ffa7bfef7ebbef7fbbdfbfffff2efefdfebfdbfeffddf5bfffbdfeef7cf77fbdfb7bffd7ef7fff6ffdfeeffffbffedbbfbe7b7ffefdf5f3ef7ffbedf7ffeff5df7fbfdffffff7ff7effddf5feefbddefbeffb7ff6fffbfef6ff6fbfcbf6f6effdfb7dfffffffedfcfedde7ffed7ff6fff7dffbf79ffdeedffdfff7ddfffbdffffedfbf96ffecffffb6b, 0x7faa7fa27f997f8f7f867f7c7f6f7f647f5a7f507f437f387f2d7f257f1d7f147f077efe7ef27ee87edd7ed47ecc7ec67ebc7eb47ea97ea27e967e897e807e787e6d7e627e5c7e537e497e3f7e347e2b7e227e177e0b7e027df77dec7de47dd97dcd7dc47dbb7daf7da77d9e7d937d8a7d857d797d717d647d5c7d527d497d427d36)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask46 : PLift (composite primes 13 188416 4096 = page46.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts46 : PLift (valid page46) := ⟨by decide +kernel⟩
private theorem good46 : Good 188416 page46 := buildPage primes_prime primes_complete (by decide) (by exact good45.2.trans (by decide +kernel)) mask46.down counts46.down
private def page47 : Page := (0xedf5bfebf6fefb6fd2fdfff7eb7ff3edbffe5f7fbf7fecfb5fe5ffff67fafdffdfffb7f7fbfdf6ffeffb7df7f7efadffdbf7fffb7fdf5dbeffcfe793df6fbaeffeff6b7dfe79f7fbdbfeffdf7dff6ffdfefd7cf6fbf7ff6fefbfffa7dbfb7f9f7fbff75dbfffdffefeff7fff7fff9effffd2ddb7f7edfffbddeffe7f7cff7fefd77fbfbf7ffed6eff79eff3ff66fffffffadbbfdffbbeff7bfdf74f6fd7ffe7fb7fffffffbffefdf7ff5977f7efaf9b7f3fb76d7fdfdfeeff7ffff7cf67ffeb7fff69afdbdffdffffe7bbdfadbf5f76dffdfef7fdffb77befb7fdefdf7ff5dffbbfff7de4ffd97edffd7fbf7bfffe7fbefbffffff4f7ebffff5dfffbf96fbbffb7dedffef6f97fdf7ffcffe9fff2df7fdffbf7bfebaffbfff7f7c9fefedfffbfffffb7ffbef7fdecb7dffffffdf7fadf7fff6fbffafdbfb7fdffd2ed7ffbfb3dfefdedffffefffe97effffa7fffffebf7ffff77bfdfb7f6fdffd3fdfef77bffdefff7feffb7bfff7efafffdbffdfffbefedffefb7bffdffd3dfaef7efffbfedb7ff7f7ef7e9efdffff6fffd7fffdf7ffefffefffdfdd6ffafbffd6fbbcffdfeffb6feffbeff7fffb3f9eff3cdffdafff4ff7f7efaddfffffbe6b7cf3ffbdfffd67feffb7ff7ff5f7fdaffbfdfdb7edfef7dfff9fffbfffff2ff77bf7b3d9f7fedf7fbbef7fffefefda7dfff7fd6fffcf7dbefff7ff6ffdf6f9e7fbff67beff7d, 0x82368229821c8211820681fe81f481e981da81ce81c581ba81af81a681a08194818a817f8175816b815f815a814b813f8135812b811c8113810a80fc80f480ec80e280d680cb80c280b880af80a7809d8090808880818078806e8067805f8057804b8041803b803280288020801380097ffc7ff27fe77fe27fd37fcb7fc07fb67faa)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask47 : PLift (composite primes 13 192512 4096 = page47.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts47 : PLift (valid page47) := ⟨by decide +kernel⟩
private theorem good47 : Good 192512 page47 := buildPage primes_prime primes_complete (by decide) (by exact good46.2.trans (by decide +kernel)) mask47.down counts47.down
private def page48 : Page := (0x7efbdffdbeef3ff77fffdb7feeffdbefffff6fbf7bbebf7beffbfffdfb7d7ff7fff7dafbf7fffffff6fdfcf77fe7feddffdf6bfdff7fffdffffef7efefbeeff7bffffddeededfbfbe5bfef77dfffb7ffdfbfb7f9fdfe7feffb5ffefaffe7df7f7f9ffffffedbeebfdd77ffcfbdff5ffebefd6dfbfbf5ffd9eeffff6ffecf3dffeffffffffcb77fe7dbffbfbbdf3edffdaff75dfdf77fffbeefffbbebf7f7ff6ffef9bffffdf7ffcff7fbcfbffffdbcff7befbb5fffbfdfa5dfeff6f7effefad9fdf77f7edbeffddb7fffdffb7ef2fff7bf5bf6b7dfffbbdf7dfefdefffdfeffbfd77fffd27fecffef7efffdeffffb3ff7f93ff3ffaffbdffe9fffffdbeb7effff2edffdbfbf6dfff3ffe7ff7ffdbfef6dfbdfbfbf7dfed6df7fff4f7fffeffffffffffffbf6b7ff7dff7b35feffafdfdbb5fbfff7ffedbdfbfffcbfebffdf79bffbdf77fefd3fbbfbffff7d7df7fbfcf3ffefffdf6fffefbed7effcfffffdffff7fbaff7fbf7b7efffdbdfbfbffff6bfebfdfffdadf3ff7ff6ffffffcfb7b7efbddf7ffef3fbf7daff65faffbff77d7ffedbe5ff7dfffeff7fbffbbc9ffdfff7dda6bfdffefffda7dfeffcdffbfedfdbeefffbffffcfeffe5bfff77ffdff7deeff7defdfefaffedffdffef7ef7fdf7bbefefdfcf7fbfff74b7fffffbfdfefbdf6ebefdb5fefbbfdfed2dfb79febfff76ffdffffbcff6befffdff79f7f7ef6fff, 0x84a8849d8494848a8482847c8470846984618457844d84438439843084258418840e840683fb83f083e783df83d683c983bd83b283a9839d8395838983828377836e83638359834d834783418335832b83208316830d830582fe82f482ec82e282d982cd82c282b982af82a2829882918287827e8275826a826382568247823f8236)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask48 : PLift (composite primes 13 196608 4096 = page48.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts48 : PLift (valid page48) := ⟨by decide +kernel⟩
private theorem good48 : Good 196608 page48 := buildPage primes_prime primes_complete (by decide) (by exact good47.2.trans (by decide +kernel)) mask48.down counts48.down
private def page49 : Page := (0xbbdbfff7edbfdfdb77feebfffb7deff3eb7fffcff59ffbfefffdefdefffeffdfefb7fdedbf7bfddf6f7fde7ffffbefeffeedfdfadff7ff6f3cfbfdfdb77f7ffffdefdbfffedf7bbffa5fbdfbdfefdafff7ffdf77defb6cdbffafffed7fffdfb7feeffddfefecf7dffdbfdbf7fafdefbf6f37fffdbfdaddfffbedf6fbff7ddb7ffff6fb3edf7fffbfffeff6ef3dffeb7dd7ef6efef9f5f7cffebeff7fffdffdf7ff7ffefbeff7ffffdffdefdffbfed7fbfffffdefbfcffefbefe7ffff74be7dfdfad9feffff7ff7fdbfbfefbdd7ebffff5fb7ffff7ff6cfffffdbffbfedfffbdfbfb3ff779fffbfbbff36fff9eff7fbf5fbfdf7b3ed3ddfefffd77feffefbe6ffcd7effff3ffb6fffbffd3fdffdf7bbfb67dbdf7fdffbf7fffffcfe7fe7bbfdeff2ef77bffffffffffcdbddffff5bffffffefdbff7ffffffffbffffbfd97edeedffbeff35ff79bffbfffcfbfdfe9fcfffbbfb3ef6ffffd6fdfefffdffbacfef9efb7fbfffbefbdbeff3efffd7ffbffeebf7f67fbefffbf5f7ef7e9efff7dfdfffff6fffff5fedffdd7fbbeffdbbcffdffffbfd7fbbfff6ff7f2edbfffcf7ffff97fdffffefb5d7ff6fdbffe4b7dffffedfffffff7fbeed3ff77be7b77f7ffffdffdfdff5de7f3cfeddffbf7bf7f3ffbffffffc9ffdfcff7fadbb7ffedbff2fdffbb7f7fdbff7dfaffff9fff7fff5feff3fdff9fffedff7f7cff7dfffaffffffed, 0x8712870786fc86f186eb86e086d786cd86c286b986ad86a08698868e86848678866d86648659864b8644863f8636862f8623861a86118608860185f685eb85de85d585cb85c185b785ad85a6859d8599858e8583857a856e8563855a85518547853e8536852c85248519850f850484fd84f384e684de84d484c984bf84b784ae84a8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask49 : PLift (composite primes 13 200704 4096 = page49.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts49 : PLift (valid page49) := ⟨by decide +kernel⟩
private theorem good49 : Good 200704 page49 := buildPage primes_prime primes_complete (by decide) (by exact good48.2.trans (by decide +kernel)) mask49.down counts49.down
private def page50 : Page := (0xffbdf7e967ffdff7fedf76ffff2ff6fbfdf3f9f7fedfbfdffff4dfffedfb7fbdf7fdf7defdf5baefffb76feeffffffbf4f7fbffdbdfffffff6effcf6fbffbfffefffff7ffbfbfdfffb3ffefdbfff7dfef2dfafdfcffcb669fff7ffbffffdeff6ed7fdfeffff769ffffdfefb7fffff7df6fdedb3edfffbff6fbffff5fe7d7ff7ffeebfed7ebbddf5fe5ffef76f7fdbdfefbbff7fdfeff79ffff7ff7ffffe7fbff7fbef9fdf6dbbff3ef7ebbff77fbff7edf7bfedefdaff7effeffedefda5ffedef96dd3ffbcfbfd7ffedf6fdfeff7f7fdadfe7fbfbb7f6fdfcfe7ffdbbdfeffaed7fdffbffdff9afdbfbaff7cbfffbfff7ffdf7ff7797effdff7ff5ff6feff67fecfffbffbfffbddffb7eb6fffffbfbfdfbedffffffeffffffdbffd7ddefff6bf7f77f3efe7fa6f3fbfedfeffdff7fb5ffff3dfffdeff7ff7effdfffdffbfffffd7df3ddedf3fd6ffefffffb6ff6fffffdfbdfffff5bfff7efaffafffd9ee9fdfbdfb5fbdfeedfdf27df6f7ff7fdafd7fffdffffeef3ef7fdfff74f6f97fd7dffebfe9ffb6edbffe7ff7df6bfedffbefffddefdefff7ff7ffd9eeffdfafff7bf7f76fbfdf5feef7f967f7ffeffefff5ffffeffefdf6fb7ff79bdfbfbf7f7ddffb2fffdffef7fff6decfbfbbffff9eed7ff6f9fdbfdfe7fefd67ffdfff9ffb3ff3ffb7ff7fffbfef6dff6f77bffbacf7dbfef76bfffaefeffadf3f9fffeff7ffef, 0x898c89818976896c89628956894f8947893e89398930891e8918890e890888fb88f388e688da88d288cd88c088b688ab889f88918888887c88708866885d8853884a884288398835882b881d8814880d880987fb87f587ed87e187d387c887c087b487a7879e8797878c8780877887708765875b87508745873a87328725871a8712)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask50 : PLift (composite primes 13 204800 4096 = page50.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts50 : PLift (valid page50) := ⟨by decide +kernel⟩
private theorem good50 : Good 204800 page50 := buildPage primes_prime primes_complete (by decide) (by exact good49.2.trans (by decide +kernel)) mask50.down counts50.down
private def page51 : Page := (0xeff7fdfff75ff7badf3fdbef75fffffffefbfefffbefffedf7ffdfbfbe7fbefe7ffcff4ffedefdfffafbbede6ffdfafff7bbffff9ffdfdbfdf7cff7dffdbfff6ffdffeb7cffdbecfbcdfffecfbffe7fbfb77dbff7fffebfebf79eff7ffbef7fdfeb7ffbfffff75dfeffffe5bf5f77ff7dfedbddeebf79f7ffffbddf4f3efefbfdfffff5fbdb7ff7fdf79edf3ff7edefffdfefffefefdbff3dbfffb6fefb2ff75fbdfbffffdbfdfdde6bfcdfebbeff7dbffffb6fb6ddfdbbdffdbefdfefffff5f7cbe79afffdffdbbffe6bffff5befffefffdbffffbb5b3efffffff7fdbff7ff7efeedefdfef3fd7fdfed77fedff7ffffaefe79e5bb6fefbfffbdfbfff7ffedfdfffff7f7ff6ff7ffff9f7b34dfffafd6fbe7fffff7ffffbfbbdf3dbfef6efbfbfefbddfef7ff6fffeffff7fbafd7dfbcff7be7ffefafdefbfef7ffbef7fdffffc9ffffcd7f9efbf6dffffddb7ffffffbf6ffcfb7ffeff5fe7deff7f9ffbf7f6ebbdd2dfbff37beffbffe7ffdfbfffff6ffefff6bbffe7ffff6ffa6fffbfefffff5bfcf3effef7fff7bb7fffdfff7ed37df4bfef7effddaddedfb6feff7fff7fefbf6deffbeff7ffef37defdbffffff7ffc97fffffadbfeffdb6fbfedf5bedbfd9f6d7ddf7dfefbdfffdeffa7ffcbffff6fffff7fbff7df7fd7fff7bbfb34deff7ef6fdffffdf77baefbffeffbff76bfddf5fe7bf7fe6dbdfffdfcfb7ff7fbdfe, 0x8c0a8c008bf78bf08be78bdd8bd18bc98bbf8bb48ba98ba08b968b8e8b848b778b6c8b648b588b508b438b3b8b2d8b218b1a8b0c8b038af98af48ae98ae18ad18aca8ac58ab68ab18aa48a9c8a918a878a818a738a6d8a638a588a4a8a438a3c8a348a2a8a1f8a118a0889ff89f789ed89df89d289ca89c389b689ab89a28995898c)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask51 : PLift (composite primes 13 208896 4096 = page51.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts51 : PLift (valid page51) := ⟨by decide +kernel⟩
private theorem good51 : Good 208896 page51 := buildPage primes_prime primes_complete (by decide) (by exact good50.2.trans (by decide +kernel)) mask51.down counts51.down
private def page52 : Page := (0xf7ffbffa5ff6fffff7bfcfffbf5ff7dffffedbf9f7ffebffdaff7dfedff7fe6f3df6dff7ffedffbfffedbfff3fbf7bbff6ffaeb7eff7bfdff59aefbff6edffff7bfdbfdb76fbcfefffdfb5fe7ffddfdfbffbef7effff2fbfffb6f6effffff9ffb7fbff9eef3fdf7f75df7feefaffbef3fbf7b6fdbfbf6bffdefdffd7fff4fb4feffeffeddbdb77f6ef7fffdfaff77d6f96ffe7ff4bfeff7ffcffdfbff74ffffaddbfbf7fffbeeffff7ffe6fb7ff7faedffdeff7ef7f9edfbfdbdf7fbfedbfffddfdbf7d7fbaff7d9ffbbffef9edd6fbf6ff5df7b7efe59fdfbcdfff7efffffcfbddfef7ffa7df7fffbfedfdfeffffbf7bf7f7ef3ddfffffffefffffddfefff9effaffffda7f7f9fef6cfb59e6fff9ffd6ffb7fbffff977fbfd2f9fdf7fff79bfdf5feef36f7f97eff5fafbbff6f9fefffffcb7dfefd6dfbfbfeffcf77bbfdffffdffef7ffeffb7fffffdffef7ddeffe6bfeff7fbdffffbdb76ff6bfffffde5b7ddffb7efe7ffffbfdefffefefdffff4ffeffcff5bffffeb6f96fffffbdffff66d7fda7fe7b3dff6fffd3fdeffffbff9bfff7fb5b7ffefffffff9ffb7dffffbedaffffbfed76b2fdff9eff7fb7f9ffd7ffe4bffbfffbeff7fffbf7fe69ffd7ffbebff9fffbdf2ffaff75fefffff7ddbcbf4dff9edfffbfeb7fdfff7fde7bf7ffff7fbffffdbf6fb7ffeffdf77bf7fffbfebfdfafffcfffdfff7cfafbfffffd7f9, 0x8e8c8e848e7b8e738e688e5e8e558e4a8e3e8e318e288e1f8e178e0c8dff8df48de88ddc8dd28dc68dbc8db48da98d9f8d968d898d7e8d6f8d678d5d8d568d4e8d478d3d8d2e8d248d188d0a8cff8cf48ceb8ce58cdc8cd48cc88cc08cb88cae8ca48c968c8d8c868c7e8c718c678c5e8c548c498c3e8c328c2b8c238c1c8c148c0a)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask52 : PLift (composite primes 13 212992 4096 = page52.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts52 : PLift (valid page52) := ⟨by decide +kernel⟩
private theorem good52 : Good 212992 page52 := buildPage primes_prime primes_complete (by decide) (by exact good51.2.trans (by decide +kernel)) mask52.down counts52.down
private def page53 : Page := (0x5fffb77ffddf7ffdbbef6efadfb5dfefbefffbbffe5de5fffdfefefdedff7bfffe79fdf3dffff7effef6fffdff7f7db7fdfedbdff5bfdff7fbedffbfdffffe7bfff7dffeff6d7fbfffe5defbfff6e9bff6ffbcfbfdff97ff6f9fff77bfff7eff7be7fffbeeffddb7ffcbbf9efffffff9e7f36f7f9afff7ffcf7fff6b7dffddaff77fefbbff7dbf5ff4df7ffdfffbb7ffff77f7eff7baefbfff7f7ddfdbafff7df7dbdd6ffedfbeb7fdbff77fbeff6b77fbff77fbff75fef9befffbf7bbdffff7ef6ffbfffeff7f7ddbfbbdffffeff7fffffe7fb5f6efaffefdf7bbfb7e9fffeffeefffbefdbfff5bffb77defbfeff7fb4bfdff7dffd7fdeef7effffbefefbf6f7dbeef7ddfffefff79ffffdffffe7fbefeffeff6dffdfbffefdbefbfdeffffdfef7ef7ffb6bff9efbffffdfffbf5b77baffe5ffffffbef9ffdb7ffefffb76f7fdbfdfef7fff6baffe7fbdb7fffeffdf6fdb5bffffeffeff7fbef7ddefffffbf9e7bffb7effcffdbf7f7fdff9fcdfdffcbf5ff7deff7ffffbf7ffe9fdd6ffbff7effffbdfb5ff7ffed6ffbfffdfbdbf7bff9ffdedfaeffcf77feffffdedf7d9ffbfff7fba6bf5ffef6cd6fbefff7fefffdf3ddfcbffdf7b7ffbdff5bf6f7ff3fff59fef75dff97ffffdfebfffffbafdbddb4fbffeedeef75bb5ff7feff7ff3fdedffdf7fffdfaffbcffffefbbff779ffb7fd7f96fdedffdf76bffdbedbfbeef7d, 0x910590fc90ee90e390db90d190c890be90b690ae90a29098908f9084907b906f9063905990509046903c902f9024901a9012900a90038ff88fee8fe58fdc8fd08fc88fbf8fb78fb08fa88f9d8f948f8b8f828f788f6e8f668f5d8f538f488f408f368f2e8f248f198f108f058efa8eee8ee48ed88ecf8ec08eb68ead8ea58e998e8c)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask53 : PLift (composite primes 13 217088 4096 = page53.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts53 : PLift (valid page53) := ⟨by decide +kernel⟩
private theorem good53 : Good 217088 page53 := buildPage primes_prime primes_complete (by decide) (by exact good52.2.trans (by decide +kernel)) mask53.down counts53.down
private def page54 : Page := (0xbffafff7b66ffdff7bbdf76f6fb7fff79b7bfcff7d6ef6ffeeffef7ef3fdb5ffffbddef9fdd77beefffff7ffdfefbf7bf7b77fbffffdaeb77bffbbeff7fe5bb7fffffffefdfebfcdf7fbfdedfbef75f7fb3edfdfecfff9eebfcfbdfbdbffdffffdd2ffefffdf7fdffd65dbdfbff6effefffbb7ff6f7fdfffe5ff7bfffefffdf7fffffffdfffbffbddb5f7ffeeb7fffffeeffff76deef3f9fef7fbfedefff5fbdf77feff7fffdbbdbfdfef96ffe7dffbb7ffff3fdbfffebfedffffcfffbf6fbffefd7cd7dfeefffffeffdd77fffff4f7efadfafdbfffebf7dbff7dfbfffddeff7eff7fbef3f9eff7ff7ddfffffb76ffdfaffffffef7fffedbffeefbfbfff7ffafbf6ffefe79ffdeffbdfbfbf6f3fff5bffb3dffffbedf7ff6fffbefffedfffe7ff6dffffddb7fb7fbff77bfcffdbffff5dfffeefe7dffbb7b7ffafffddffbf7b7edfffffffdffdfefdefd77bfffbfff7d7efbfbffff6d7fbfffe79feffdd7efeefffbb5bb5feefedde7ff7ffdffefbffb7feebf7f7fbfefadde5bfff7eb3edffbfcffffff93fffdfa6f7fbffffeffd9b7f7fd6ebfef7fff5fbff67d7ffef9ffbbdbe69fdfbfffff7ede6bfdff7be7ffdfffbfedf5ff4f77bfffbeffdfbfb75b7fbfededbfffff9eef7edb5bfdfbfd66dfedbffefbf4fe7fedfb5dbcfffff7f7ff7fbfdb36f7fbaededfbeff5dffffffefdeeffc9fffedfbf9e7fbef77ffff3fff, 0x937c937293669358934d9340933a932f9323931c9311930492fb92f292e592de92d692d292c992bd92b392aa929f929792909286927c92719269925f925792509249923f9234922a9224921a9211920791fe91f991f091e791dc91cf91c891bd91b091a7919d91939188917d91729167915d915391449138912f91209119910d9105)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask54 : PLift (composite primes 13 221184 4096 = page54.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts54 : PLift (valid page54) := ⟨by decide +kernel⟩
private theorem good54 : Good 221184 page54 := buildPage primes_prime primes_complete (by decide) (by exact good53.2.trans (by decide +kernel)) mask54.down counts54.down
private def page55 : Page := (0xdfef7fbfdfb7df7bbdf6ffa7ff79fffbfdbffefffff67fefdbffb5bbffffffff7fdf7b3dbfffffd7fffffb6b77dfeffd9ffff7ffef7eff7fffbbebf7bfffbfdfff7ef76bbddffbe7fffdf6dfffb5ffffbdffefbdd2fbf5ffdbf7dfff35fbefbfbefb7ffe7dffbfcd7ffeedffbbcf7dff7bffdff9feb7fffffbcff7fe5ffef7ffefd7ffa6ff797fdbdf2fdedbf5ffffadf7dfedffef7ebfeffffbdffffeef7ffefff7f3fff79fdfffbf7bf7b76beefefbbeffdfeff7eff5feffb7feffeffb7bf4ffdf7fdffd3fdbfbfed7effcf67bfdb7df6efbffef9bebbfdffb3ffaddfeffed77bffdffdbffffb7effddf7fa7ff7de7dfcfffde5ff7ff7fefd7fffcf3fff6ffffbdfedffcfffd3ffedbfdfff9fffeeffddfeb7fdfef6ffbffb7f3d9f7f7ff77bfffbfff7f3ff67beff76fefbfddedfefbffd7ef7ff3ffffbfefff97fdf5dfcb7efe7ffcf6fff7fffffffbdfffbffffcd7fdfefb7baffbff77deef3fbfebf6bf7dfffeffbffb7fffb7ffafffdfffffebefff7bb7bffbf7ffdfffbe7f7fffebfdfbddfffbc9e7fefffffbdffffeefefdfffefffebf7bfff6dfbef7fde7ffdfffff5bfffeedeeffdff6ffcbefb2ff6fdffb77ff6f7dfedffdfbdde796ffbfbeeffdffedbfd7fdfeffffe7ffdfbdffeff6dfeb3ff3ffefffff6ff2ff7fffffb6bffbedf7ffbfb7fdffb7efafdb4ffdf67becd3dff6ffff77dfdfbffecffefe7dbfd, 0x95df95d595ca95c395bc95b295a995a2959a958e9587957b95709565955b9553954a953d953095279521951a950d950494fa94f194e494d894cd94c594ba94b194a8949f9497948d94829479946e9467945b9452944d944394369430942994219419940e9408940093f993f093e393d993cc93c493bb93b293aa93a193929386937c)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask55 : PLift (composite primes 13 225280 4096 = page55.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts55 : PLift (valid page55) := ⟨by decide +kernel⟩
private theorem good55 : Good 225280 page55 := buildPage primes_prime primes_complete (by decide) (by exact good54.2.trans (by decide +kernel)) mask55.down counts55.down
private def page56 : Page := (0xfff6beffffdbfffdfefdefff5fadbffffeffcfbfdfdffdb6edeffbfffdfffdeff7effffafbfddeff7fdedbf5ffffeff3dfefdfefffd76bbfdeddeffbefffdfcfbfbb7ffffeefbef3fbfeff5feffbff7fdedf7fdffdbfff7bedffffffb7ffefdf7ff5bfffedf3fdbeb7dfffffcffdfa4f7fbf7dfef35bfeffd976f7fde79f5bbeff7fefdffdacffe97e9bffffdf7ff7f7ffafdf5ffebbcfeffffd7ddf7bfdbfff3dff7ff7f3fde7f6dfbffbebff9fff2cf7ffeefbff7efbddedfbdfbffe7dfcfedbeff37f7fdbfdedbffb7fbf7f7ededfbfffdfffbedde7bfdffc97effff7dffdff5fe6f6ddffbe7b7db7fbbffbffffff7bffffffe7ffdff7ffedefff79f6f77defdffffffbfffdb76feffaddbcfbff7fbecfbdbefffd9efdffdbf9eeffebeffedff5ffff77ff7fbff77bfffbfdfeb6ff6dffefffbfff6dfbffbebffd7ffbfdffdfcffffffffffbdfa7bffbf7dfed7fbeeffffefdfff7dffcbff97efbff7ffb5bbcffebeff6fff7f77dffd7ff7fbbfffd9fffecff59aff3eff6d7dff7ffcfbfbfededfffffef3effefefdaddeffbfdeff7dffffffbf7dfffeededdbffbeffffaeffdff7f7edffbbdfbdff7f7dd66f7df7ffbfffffeffeedefffdffff6fbefdf7ffdfbfffff7dfb7fe7f75d7effffffffcfbfff797fdfdbffbf6bfef2ffafbbff7effeb7efffbe7ffff7effcfffff7b37b7edadd3dfeebfedf7f7efffdf7b3ffff, 0x9843983c983398299822981a9810980697fc97f297eb97e297dc97d197c697bb97aa979f9796978b97839777976b97629757974b97419738972e9721971a97149709970396f796ea96e096d996d096c796c096bb96af96a8969d9693968b967d9673966a9660965a964f9647963a9634962d9626961d96149608960095f695e795df)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask56 : PLift (composite primes 13 229376 4096 = page56.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts56 : PLift (valid page56) := ⟨by decide +kernel⟩
private theorem good56 : Good 229376 page56 := buildPage primes_prime primes_complete (by decide) (by exact good55.2.trans (by decide +kernel)) mask56.down counts56.down
private def page57 : Page := (0xfffb79eeffdfbffffff6ff7baddb5dffffef77ffcffddefb7efff9ffff5df7fbdffff3cfbdbbfff4df7fffdaffbff3dff7d6ff75fefff7feff7dfbffedf76f77fbffafdedbbeff7dbdfe7de5f7df7fdaff6fffffbffeff3ed7ffffffdf7efedfbfdfffbf976d6ff37fbcffddfff2ffe7ff6f7fb77fefffddfcb7fb77dbffbfbefffffffdbefefffdffcfef9ffdffdf7b7eff6fffdf7bfef3ed7fbffd77fffbffbe7f3fdfffffbbeffffbdf67feffbf9f7bbefefba7fffffebffd77db5f77fffd6dffddffbffff7b7cdfdbbff7fb6ffefdf7beffbffe7f6fda7deeffcf7ebfdfefdbefb7f6fdfdf7fff5f3fffeffffef9fcbfdbeffeefeddbeffcffffbcfefbfeffff76ffff3dbb7ff7d6fd7ffb7dfff75fffbfdf77feffb797fdbef2fdfff7ddeefbefe7bb5fbe9f7bfff7dfbfbf4ff7f7ddfdda6ffdf6ebfdffffe4bfdff7fbffefdefbfdff7dfdf3ffeeff7deedfefadffdbffd7efeeff5fbffb7feff3efffbf7ffeff7bfdfbfde5f7fdeff7fd7dfbebbdf7effefefbf6ffdfffbfffb7fefff7b7effffefda5fbddeffafdffbbeffcff7b6ddfdbb6ff5bf6faffb7ff7fbd9fef7df7fbfffbfdf6fffd7ffefb7fbe7ffff75fbfb7ebee9fff75deffbddeffefdefbf7ff4be79fffedfbfff7bffb6efefdeef3edee9edff5fffbb7d7fd6df27ff7b7eff7ffdfeffafbfebfffbff3ffafbf7dffdbfd7fbfcff7ffffaedbffffb7, 0x9aca9ac29ab69aad9aa49a989a8f9a859a7b9a709a629a5b9a549a479a3c9a339a279a229a199a0f9a0799fe99f599eb99e099d799cc99c299b599ab99a39997998e9985997b997299659957994d993f9936992e9924991a9911990998fe98f398ee98e398d898ca98bf98b698ae98a29898988c988298739866985d9855984b9843)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask57 : PLift (composite primes 13 233472 4096 = page57.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts57 : PLift (valid page57) := ⟨by decide +kernel⟩
private theorem good57 : Good 233472 page57 := buildPage primes_prime primes_complete (by decide) (by exact good56.2.trans (by decide +kernel)) mask57.down counts57.down
private def page58 : Page := (0xdbffeefffd76bbcfffdf5ffdf7ffefff7bfff7efffffdfbdbffbfcffef3ffbddfdfbfb76f7df35fe5ff5feedbffaffefffdf769bfdffffebf7b66dfdf75ffdfbffeff7fde5fbdfbdffffffdbf9bff7fdf6baffbfffdffdfffbffd7dbe5bffb6fdfefe7ffeffcbeedfdf6fdfffbedffbfdfefbeffbff7efeeffddbdff7fffd2fffffeff7fd77fadfadbbdfbeb7edfddffbecfbdf77faef77ffefffbf7dffdfdfbefbedfedfffffbf7ffffffd7edefbb6bb5ffff3cffddeff75b7fb3efbfdf7ffffffffedfffe7bf7bfedbdff79e5ff4bffffdfa7dfffb7de7fbff6fbbfbf6deebfffffbfffffff7b7ff6fbeeff7bfebeefefbfef3dfffdedfbfff7bbdf7fd7fd77beef3fffededfffffeffffef97ff77ff5ff6d7efaff77bbdf779efdfedfd9e7f7eff7ffdfb5ffdfbd9ffffddfffbcffd9eedadd77ffff75fefffffe7dbcfffb77bfcfbfdeff7df7f97ff7fffef7ebffdbffefdfeff6f77f3cfb7fe7ffdd6fffffb7fffbf5ffefedfa7dfdb7efffbbff7ffefff7fe7fbefaffbfbfdfffbbefffffdfbfdffffdfafff7f7c9ffbafffffeef7fd7fb7cff7ffdff7ff6f6ff6fbfcffdf76ffdd75dfffffff6dfff3dffffb5f6ffbedf5fffbfdff7ffedafdffff7f7ff6fff5be6ffdfe797efb7fbfbffb6fd6ef3fdfeb77f7ebefd67feeffe9e7bfef3f9bfbf7fffbfedf7ffdfbefef9afdff9e7f7f97ffaede7ffdfbdf7fffef75b, 0x9d479d3b9d359d2e9d249d179d0c9d029cf59ceb9ce49cdc9cd09cc59cbd9cb49cab9ca19c959c889c819c799c6f9c649c599c529c449c3a9c2e9c2a9c1f9c169c0c9c029bfb9bee9be09bd89bcf9bc09bb89bad9ba59b9c9b909b889b7e9b759b6f9b699b5f9b559b4b9b419b389b2f9b279b1c9b109b029af59aeb9ae19ad39aca)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask58 : PLift (composite primes 13 237568 4096 = page58.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts58 : PLift (valid page58) := ⟨by decide +kernel⟩
private theorem good58 : Good 237568 page58 := buildPage primes_prime primes_complete (by decide) (by exact good57.2.trans (by decide +kernel)) mask58.down counts58.down
private def page59 : Page := (0xff2edffbfffb6ffffedfaf9a7ffcff6fbdfffdbefffd77beefffffcffdfe7fffde7fe7b3ef6effdfbfdefbbfffff7cfffbbfffeffff3fdf5dfff7c9f7b2ff7fdbeff5bfffaffefff7ffdffebffdb5fe6ff7f6ff7ef77ffeb76ffffeffe7dfcfbefe7f3ffe7bf7f3fd7ef6fd67ffeff7bffffcf2fdbff7fbffffdfa7deffffb77feef75fe7fbff6ff6efffdfdff6fe7feffb7dfebffb7ebbffffbbdffddeefbff7dffefbebf7fbffedbffb7dff7b7edb7be7fffde6deddfffb7ffdffef7ffefdfeffcf67fbffeddaeb37f7ff3ef65fe5bffdeeb7ff7fffffbedfffbcdbfdbfff7bfffecfefffdf3ddfeb7efbfbb7bb7deffecfbfff4fbffeffffffdfeeb36f7f97ffb5bfdfbfffed7fdffbf7ffd9ffd6fffffbff7dbf6fecfffbb7f7edff97edfdffffbfff6faffbfbe7bfffeefefd35fbcbfefefb7ef7fdf7f37defffedefff7b3cfffbbcdedfbeffff7ff3fdef9fdffdbf7f7dff7bbcbf7ffefeff7fbfdfbdbffffffe5dffffeffeffcfbfbeff7ef7fffededff7ff7ff7beff7fff7bf6dffb7ddf5ffff7fffff7fffffe6fffd6ffeddefbfeff5befbbff7dffff7ff7ffffffdfbffbffffdeedf7fb7ff7dfffffd7fba7bfeffff7dffffa7ffcf77fedfbffaeffdf7ff3fdffdfdfbff6efbdfe7fedb7fdf7dbffbddfff7fdfefeeffdffdfb7bf79fcffdfb6b7fb77befff7fedfbddfffefdb7bfdff5defdffdeffe7bbef7fdef, 0x9fb29fa99f9c9f929f8c9f7f9f779f6f9f629f5a9f4f9f469f3c9f319f259f1c9f139f099eff9ef59eed9ee49ed89ecd9ec69eb99ea99ea29e989e8e9e819e789e6d9e639e5a9e519e469e3f9e339e289e1e9e109e089dfc9df49def9de69dde9dd59dcf9dc69dbc9db89db19da89da09d969d8e9d839d7a9d729d649d5c9d519d47)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask59 : PLift (composite primes 13 241664 4096 = page59.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts59 : PLift (valid page59) := ⟨by decide +kernel⟩
private theorem good59 : Good 241664 page59 := buildPage primes_prime primes_complete (by decide) (by exact good58.2.trans (by decide +kernel)) mask59.down counts59.down
private def page60 : Page := (0x7f976b3efafbf6f7fdf7bffd7dfbcffdff7f7fdb7ffcfbff6fbffdbdfbffbfdffb3ff379a7bfdfffd7ff6dbfffbebefdeddfdffeffcffefffdf59f6fbdbffffcf7ffb5fff9f7f6ffb7ff4ffebff9bff7ffecb7ff6ff7dfffbfff7cfffdfefffbf5ff7ff7f3efefbbffffbf6beedbffefffdffe9fdf77fbefff9fffaef77befb75ffefffdbddfeb7efef9bdf6fbefff6dffbffff7dfdfb6de7baff7ffffbfedfefaffa7fbffbfd6ffedf3fffdfbfff6facfb7feeffebffbffdfdfbff77f6fbffff7fefff5fffbffff7db6b7dbf7dfff7fbffff5bfef6cdffdfff3fdfedffdffff5fffff6f7df7fdf7ff7b76dfddffdbfbffdff9bff35fafb3fffedbff7dff7bbc9ff9fcd3fff7f7fdfffaefafbbefbede7d6fdfdbefbbffeffbdf7fbfef3dbf6bffff5ffcbfefffdfff7fdb7bf5ffeffedffffdfb7fe7b6dd6fdb7b7fd77faeff5ff4ffdfe7fefff7ffcfffb7fd3ef6fbf7bfff6f9edfbffbff7ff7fdbeffdbbdbbfdefb7ffefdb7ffcdf7feffafdbfffe97efefffdfaef3fbfffefdfdbf7ff5b7ffbddffffeff6f7efffd2ffeff7fbfefbdf3ffedf7cdeefeef7ddb4f3fbffdfedfdbbeffdf7ffffff7bbdf7fbf7ffff7fbecbffde7dfffe7df6f3cfefdffdf7ffdf7fd7fd7fff7badbbefffffff7fdbeffe9ffdfffffffffffffef7fdbd9b7fbeb7ff6eff7ffdffdffededfafdffbb7bffdedf7dfffbbf9f6dfdfe7bffffcd7, 0xa22ea21ea214a20ca203a1f6a1eba1e3a1d7a1cea1c3a1baa1b3a1a9a1a0a197a18ca181a175a16ca163a159a14fa146a13ea139a12da122a11ca113a108a0fba0f1a0e5a0d9a0cea0c2a0bba0b2a0a7a09aa090a085a07ba072a068a05fa053a04aa042a039a02da020a018a011a0069ffa9ff29fe99fe49fdb9fd29fc79fbd9fb2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask60 : PLift (composite primes 13 245760 4096 = page60.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts60 : PLift (valid page60) := ⟨by decide +kernel⟩
private theorem good60 : Good 245760 page60 := buildPage primes_prime primes_complete (by decide) (by exact good59.2.trans (by decide +kernel)) mask60.down counts60.down
private def page61 : Page := (0xbfdfffff7dbedbf9ffbf7ff6fedfedffef7ff76bfdfbfffdff4dfffbfff7bfeff7de79fefafbeffffffffeffafffdf3cff6b7ff37feffbfff6f7fdffbeff75b7efbfdbffefb77bfff7cfffde5ff7f7fbfef67fbdf7e9ffdbdf7f9efff6ffefbffb5da7fffdefb7dffffbeff79ffdfdf6fbfdf7ff7fffffffdeefbff77dfffb5fffff5dfffafd7fff7f3f9ffb6fd6fdb6fffbf7fefde7bbefbdf7fbfcf7ffe7bfdf66fbfd3ffffb7fbefdbff3fdedb7edfedbcfe5ffff37f7ed6efffbbfb7e9fffaff3dff7ffff7ffffdb5bfff7cf76fffdfdff4fffff6faffffffdfbcff6befdf5deffbff7ffbefbdbffb35feff7ffefbf7ffedefb7ed7dde7f7fff7bedffd9fdf7cdfef7ffbdfffff7b7ff3cf6fffdf37ffffbfdfffbef77b7fb3ef77dffbf6f7fdfefe5fb7bffff7deddfffffbffbf7fefdfffbeffefe7fffdffbf6fbdf7fdbcffffefbf5f7fbfdde7fbfb7fffeb7ffbd9f7fffdefbbefeffffffdfeffbffbf9f7bfeffffbdfffbbefffb67f6fd7ffbebffd7edfdff7fefff7fef9afdffdeffffdf7d3dfffdffbf6feefefdffffff77bfff7dffddeeff7f7ff3ffbfdf7f7effeb6edb5fbfbfd9eff7efbfffdb3dbeffeffadfbcf3fd6efbff77fe7f7effffbed6fdbfb7ffffbffdfddf7ffff77bbfde7dfdf7ebfebfedffbbebfdf7ffeef27fefbfcb7effff65ffdfbefefbfefffdafbf7f7ff6fd7ffbfffdfefdbfffddefb, 0xa493a489a481a478a470a465a45da454a449a440a436a42aa421a415a40ca408a3fea3f7a3e8a3dfa3d5a3caa3bda3b1a3a5a39ea393a38aa381a378a36ea362a358a34fa345a33da330a327a320a318a310a307a2fda2f3a2eea2e7a2dca2d2a2c9a2c1a2baa2b1a2a9a29aa290a283a27ba272a269a25ea252a247a23ea236a22e)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask61 : PLift (composite primes 13 249856 4096 = page61.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts61 : PLift (valid page61) := ⟨by decide +kernel⟩
private theorem good61 : Good 249856 page61 := buildPage primes_prime primes_complete (by decide) (by exact good60.2.trans (by decide +kernel)) mask61.down counts61.down
private def page62 : Page := (0xdfbffafff6ffeffeff7bedbfff7efafd7ffbdff69effaffffbb6bf79f7fbdfbddfdffdff7dfffbfffffbffeffacfb7ffdf7fbf7ffffa5ffff7fbfeb7fff7fe7ffffefffffffff7fbdbfff7efeddb6f75ffef7efb59bff7ffefbfcd3fbfffffdeff7cd6fdfffffbfebeff7fdfebf7bfebfefb7fe5fbdfefdefffdff5bf7be7facfffbaef7effff6fdbfdfef7ffe7bfffffbe6fbdd77fedd6ffeef7fffefffffffaff3ffe6ffff75df7bffd7edbff65ffdbbeff7fffdfffa7bfedffb3fdfddb6f7ebe7beff7ffe6bf5dffffedff9fdbfdf6fdbffa7ffdf76feffbefa79afff6defd6fffdffdfbdfffbfffeffbef7ff7fbfcfffff7ffff7fdeffffbbfffdf7ffbcfb7ffcffdbffbedfeddfdf7fdeedfffbfffdf77dffbfffe5ffdf75bf7bbfd7dff7bf6b77feeff5ffef7eb7ffeef7fbfdbf79eefecde7ffdf3ff7ffaff6fdbefbfffff3df7dfefffff7fd6fdeffb7f7ffff9fddbffffffc9ffb3efe7fefffffeff6cfffffcff5fefffdf77df7f7fb6edefd7fdffbfef6ffbef2dbe7f7ff7fbffd7ddfef3fff7d7fdafffebf7f7ffaddffda6ffdb7ef7fdf7badbb7feeffffbffeefbebfebffd7ffefbfeb6ff7ff7dbfdffffff9efdffbf7f77bffd7fffdfaeb77df6b3fffdff6ffedf7bfdfffff7fbfbfffbfdbf9ffff4f77bfdfafdefb7fdf6ffffeffb5fbfd7ffaffe7dfdbb7bffdfdf7ffefff6d7effffaf9efffddeefeff3d, 0xa6f8a6f0a6e6a6dca6cfa6c9a6c1a6b9a6b1a6aea6a1a697a68da684a67aa66fa663a65aa653a645a641a636a62aa621a615a608a600a5f4a5e7a5dfa5d9a5d3a5cca5c2a5b9a5b1a5a6a59aa590a582a579a573a56aa561a559a550a544a53ba52fa524a51ba50da504a4fba4f2a4eaa4dfa4d5a4cfa4c4a4baa4b1a4a7a49ea493)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask62 : PLift (composite primes 13 253952 4096 = page62.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts62 : PLift (valid page62) := ⟨by decide +kernel⟩
private theorem good62 : Good 253952 page62 := buildPage primes_prime primes_complete (by decide) (by exact good61.2.trans (by decide +kernel)) mask62.down counts62.down
private def page63 : Page := (0x7fbafdf79fcbbfdffbffd6fdf6f76b7fffffbdfeffbef7fd7ffbdff7fbffeefedd7fbefbfffee9eff37ffdbfe9fef3ff77fa7ff5ffedefdfdfffb3fbffdeffffbffffdb7ffeeffffeffbebffffeff7bf7fbffe7d7ff7fff4f7ebf79fdffdffcbbeff7d7ef2f9ffbf7fefffefefbfcbfeff7bfef7ffaff779fffefdbffecffddf69fdf77ff6bfff7efffd6f9f7bfeff6fbfffffedff6f67bbfff7daff3ef7eb7fdfdfbff3cfeffffdffbf7b7cb77f6ddf7ff7fbffe6feed3ffefbbdfefdfddf7ffeffcb6efeff7dfffff7d67f3efffbe5bf7feeffeffdfbebffbffdffd7dffebf5df7ffefe7be7fbfd7f9fefffffffffd7ed7cfef9ecbbdffe9edf7fffefffbfefffff7fedf77ffed7fdf79ffbbfdffd7dd3dfeeff7ffffefdadfefffebfef7ddfdff5ffddffdaffe7df4fbdf7ffeffedfbff779f6bffffdbf5fbef7f9effefffef7fde7decdfdfffb7fdffb3ffeffbff7fbffd7fff7fa4ffdf67d2efbfdefffeffffbdfbddffff7befbfffe5ff7f3edff9fffffbf7f7ddfffbef2ffe7f7ddf6fecdef9fdffcf7ffeff77bf7fbfd77fbffafbfff76ffffffffddaeb7ffffffff3fdadbbedfe9fffe59f6f3cffffedd6fbb7ff6ffff7efbdbecfbed7fb6eff7feffffd66dbfdffffdf7cbf79fdff5ffdb7ff77bbdfeffffbfff6ebbef6ffbdff4df79ffdff9febfdbffbeefa7bf7f7ede7bffd7ffbdbff97ed7ef6fdecb7ff7fff, 0xa97da970a964a95da955a94aa93fa934a92da927a920a916a90ba8ffa8f6a8eca8e4a8d8a8cea8c4a8b9a8b0a8a3a898a88fa885a879a870a869a85ea858a849a840a839a82fa826a81ba812a807a7fda7f4a7e9a7e1a7d7a7caa7c3a7b9a7b2a7a6a79aa791a78ba782a774a766a75ca750a747a73aa733a725a71ba70ea703a6f8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask63 : PLift (composite primes 13 258048 4096 = page63.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts63 : PLift (valid page63) := ⟨by decide +kernel⟩
private theorem good63 : Good 258048 page63 := buildPage primes_prime primes_complete (by decide) (by exact good62.2.trans (by decide +kernel)) mask63.down counts63.down
private def page64 : Page := (0xfff977fafdf7dbffbf97edffdbdbeefffff6d7fd6fbffffdbffbbffedfeebb6fffffff77bffb76f6ed3ff6fffffffdfffbefedfffb779ffbbcff5ffeffefeffefffffffff7ff6d6dfffdf6ff7bf7bffdbffadff7beff3ff77ffdff6fffb6effdffff7efffbaddafff7bffb7ef3dfe7bbffbdbefffed3fff7fbd97edbffffff5fbffeebfff6fdafff6bf7dbcfbdfedbf6ffff6effffb7ff7defdaff7d9bebfdb7ffffff7ff7fbd97ffffff5bfdfbf96efeefbfdfdffcfffdfdf2ffeff7fffff3dfefbffbb7f7edbffe7dfebbfbfff3ffaffe6bf6fffffcdadff5f7f97fdfeff7ffcbf7ffef3df77dfdfffff79fdf6ddfff37dffffff7fff7f3fd7fbfffefdbcf77bffffefafdefff7f7ff6ffb7ff5ffed7fdedffffbcfffbeed3ffffbeefbefefbfddffdedfbfffebbefff9fff7fffed7fd77bfdbffbffdfeffffb6ffdd76faffedfb7fffdeeffdfbffe5ffdbe7f7edffdfef36bffffffafffdb76dfebffff7dbfb3fffffafd7f9bfbb7fe7decfaddfeff79fff7dff79fdffdbefb7ffb5bb7ffffffdecdf7feff77bf6bfff3fdfebfff7e97cfbdfffff5fee9efdeffb7f3fff7feefffbafffdd76beffb7feeffff76f7dfffbafbff9ffdaff67fefb7cbe6ffffefdffffeb6ffbef67ff5bf6f7ffbffffffdfbebe7f3cd3d9beffdbfeb6fff5ffcfbfffff7dffdbfcfbfffeffff67fffffffe79efffffbffbf9ff9fefe5bfffbff, 0xabeaabe0abd4abcbabc0abb7abb0aba6ab9dab96ab8eab84ab7bab72ab66ab5dab53ab4aab3bab34ab26ab1fab15ab0dab04aafbaaf0aae4aadbaad0aac7aac1aab6aaaeaaa5aa9caa92aa89aa81aa78aa6eaa65aa5baa52aa47aa3daa2faa26aa1baa11aa08a9fca9f2a9e6a9dda9d4a9c7a9bda9b6a9a5a99aa993a98ea987a97d)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask64 : PLift (composite primes 13 262144 4096 = page64.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts64 : PLift (valid page64) := ⟨by decide +kernel⟩
private theorem good64 : Good 262144 page64 := buildPage primes_prime primes_complete (by decide) (by exact good63.2.trans (by decide +kernel)) mask64.down counts64.down
private def page65 : Page := (0xfffffbd9f7deff3f9ffb3ffffbbffafffff36b7f97fffdbfdf3fdfefefdfd9b7bbdfe7fbff7fbfefffffefffffdffeffcfeff7ed3ffffbf7feff7ede7ff7bf7be6bbfffffbffffbff93ff7ffe7ffffefbffff5dfcf37bff9bffafdf7fffd76fbefe5bafffff77ffedfdfffff5d6fffffb7ffefb6fe7beddf7dfcf3efffffcfffbffbbdf6effed67ff6f7effff7df3fff7bff9ffb2fdfdde7ffffe7fffd35ff4bffbf6ffcfffdfef7fffffbff6fdfdbffb6fffdfedbaffb5fffb7ff6fbffbffdf7d7effdff7ffeffffffffffbcffdbffd7dffdff6fbffeefbffb7befbf7b7fffdf75ffebb7d67bfdfedfadbbfdff9eef7fffcf7c9ffb7ef3fdf7b7fdfefbefefffcfff9febfdf7dba4ff7f77feffafffdf7fb66dffdeddbdf3ffff9bfff79f7fbcdfff6ff77fb7bf4ff7ffff7f9effffdfef7dfb7bf7fbeff6b7ffbdfe7fbf9ffdfedf7de6ffffffffff75ffef3fbf7f7ffefffdbbdf7efbef77fbdff5ffffbffafdbffffdffb7ddeffedffede7dfdf7ffffffdfffdefff79e7b3ef6ffadfeffeff7fdfeffff77ff5fffd7ffbedf5bfdfffbefbfdd7ffb7ffeffefbdfafde5fbdb76bfcd7fff6fbfb77feffb7beeffefffdefd67fbff7ffeeffffefbbffb7fffbfffffdb7fffbf7bfddefff6bf6ffff2efbddbff3ef7fbfeff7fefbf79feffcd6fbfff3fff7dffffdfafff7defb3dfb7dbffbfd7fb7ff6f9f4ffffefdecdffbef, 0xae4dae44ae3bae30ae24ae1bae18ae0eae04adfdadf5ade9addfadd5adceadc2adb9adadada5ad98ad8dad85ad7fad73ad6cad65ad5fad56ad4dad40ad33ad27ad1ead12ad08acfbacf1ace4acdeacd5accaacc2acb9acb0aca9ac9fac96ac90ac83ac7cac73ac6bac5fac52ac49ac3fac39ac33ac27ac1dac11ac0babffabf5abea)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask65 : PLift (composite primes 13 266240 4096 = page65.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts65 : PLift (valid page65) := ⟨by decide +kernel⟩
private theorem good65 : Good 266240 page65 := buildPage primes_prime primes_complete (by decide) (by exact good64.2.trans (by decide +kernel)) mask65.down counts65.down
private def page66 : Page := (0xbdda5ffff77deebfff7dfb7b7efffb7fff7df7bf7be7f3efff9beff6f76ffddf5ffdfbfdfff7fd7dbbefbfffef7fdbfdedfbdff7fffd7ffffb7ffffbbeff7faff74fffdfededbf7fbffeff3fd7ddeeff6f77feefef9b5f7fbefffdf3dfacbfffeffbdfe7feebb7fffffdfffdbeff6b7ffbffbfbf7ffef6fd6ff7ffbefb5fefffffffbffffddf7bfddb7bfdf7cbf7d7effdffdfbfff7dbffffffff7fb6ebbfdbffedff7be6ffdfbfdbff3efffb2fff5fb7f7cfefffff7ddafb7dbfef7fdfdffff3fbf79fddf7fffff7d6ffaef7fdfff37b6ffefdaffedbbffffdfdffffeffffdffdeff77fbdfbffeff3dfbffa7ff6ffeb7ffffdfcffef77f6ed3fbffbffb7efbdf3fff4bfdfffdfdff5fbeffffffb7ffafbf7b7fdffbffd7ffb7ffffffffff2fdffff7ff7f6dfffdadfbcffffffff7ba6bffd7fffeff7be5b7cbefdfdfa5faffffffed7ef779ffbfed6effffe7dfffb6ffff7fffdff7ff5ff6bbffe5de6ffdbeed6fdfdffcbb5dfefeffffbfffbcff7dbfff5dbcf7fdfeffffb7bffb77defdffd6ffb5fffffffffd7ddf7b7cbf7feedfdbf6ffffefffdfffffdffdbeff3dfbfdf7bb7f7ebbdd37fbcf77bffd3ff65ff7f7ff7ffbefffdffb7eff7fadd7fff6f7dbffbafff7fbffbcdff96cdf5ffdfbff77fefff7becfbdfffbbfdf5fefb7efeefbffefbafffef7ffbeffdff6fbffeffffffdbffb77dfff7edff9aff7fffef6cf3, 0xb0b2b0a5b09cb091b086b07db074b06db065b05ab050b043b038b02eb026b01eb015b00fb002affcaff3afe9afdeafd4afccafc3afb7afacafa8afa0af95af8caf81af78af70af68af62af5aaf50af46af39af2faf25af20af11af04aefcaef3aee9aee2aed5aed0aec7aeb7aeacaea5ae9aae90ae84ae7bae70ae68ae62ae59ae4d)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask66 : PLift (composite primes 13 270336 4096 = page66.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts66 : PLift (valid page66) := ⟨by decide +kernel⟩
private theorem good66 : Good 270336 page66 := buildPage primes_prime primes_complete (by decide) (by exact good65.2.trans (by decide +kernel)) mask66.down counts66.down
private def page67 : Page := (0xfeedaff7dbf7bf5dffffddfd9eeff4df6bbedefbf5fbe977ffdf7dfa6ff5bf7feff6fff5bfdfeffffd7ffbff77d6effef65bbdfbddfffaff7fffdff7bff9fddbdbf7ffff7efbdfffffff7ebff97ffffff6ff5fffdeddb7bffbffffebfffbfffcfffd7ffbff7f9fff77fefbefffdbb7bfe9fffbefffff7ff7ff7beddaffbcfbfffffeef77ff5ffd97fffed2fbfdb3df76dfdff5dffbb7fe6dfdfbffaffffd7ff7fffdfb7f7cffff6fffdfffbf5bffb7ffaffe7fbdd7ffeedbffe7bffdfffeddf7bfcfffbe7faffedfefbffdffbfef3dfb7ff5f6fdfedfdff6f37befb7efadffef76f76fedffffedf7ffffbfff3ffaffbfd7efbdfef9fdff4bfededdbffbff77dffffffafdf5ffdf6efbefe5fffb3fdff97ffbfdeffffdffb3ffefff5f7f9eebfffffffcbfdffefbffbfbfdf75fe7feffefdffffef7ed7cfffdb7f3fdeffbfd77fb7b3fffffbedfffaefffb7ef7cdaffaff7d9ffffffbdbefbb5ff7f7edffbfdff7f7fdbfdfddfef7efefbfffe7df7bfdffff7efeddbffb5ff7defdaffaef7cfffb7ffff9fcf7f9efbffdbffbebf7df7f2dfb7be7ffeffefbdf6ffeff3ef67dfffffdeff7efffbfed7dffefff9ffbaedffde7b7fffef3effdfe7ffcfffb6fff7ffdbf7ff6feffffff7f3cbf6dbddfdfecff7f7f9fefe5fbfb37fefffedf7bfdf7dfffffdd6fffeffcf7fbbfdeffe4fbdfeffecff7fffbf59effffdafff7fb6bffb, 0xb321b314b309b2f9b2eeb2e6b2dcb2d0b2c7b2c0b2bab2afb2a9b2a3b299b292b287b27db26fb263b25cb254b24db241b239b22fb226b21bb20fb204b1feb1f1b1e7b1deb1d3b1cbb1c2b1bcb1b2b1aab19fb195b189b180b177b16db165b15cb150b145b13ab130b126b11eb115b10bb103b0fcb0edb0e1b0d8b0d1b0c5b0bbb0b2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask67 : PLift (composite primes 13 274432 4096 = page67.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts67 : PLift (valid page67) := ⟨by decide +kernel⟩
private theorem good67 : Good 274432 page67 := buildPage primes_prime primes_complete (by decide) (by exact good66.2.trans (by decide +kernel)) mask67.down counts67.down
private def page68 : Page := (0x6bfff7fb6ddffff7f3ffffbeef7ffbfbb5bf7fefd3fdfef7ffffdfffafdfefffffeb3ff75fbdffef7efffffffbdffedffd6efbfde6f7f976fffded9fff3edfe9fffb7fbdfbfb7ff6efff9eeffebf7dfdffdfafffef6fbfdfb7bafffefffd7fdfffffff6ffff7ff6dffef77ffff3effdfe7ffc9effeff37ff7ffff7ff7efffdffbf7ffebfdf2fdfebffd67fbcfbddb5fb7dffbafff7ffef7fbffbbfd6fdfef759feb7dfe7bb7f3cffffeff3fbbfbfdff7daed7fffeb3ebfedadde7dfff7ffeefbeffdfefff7dfffffdff9f7bf7befd7ddbdffffffff7bfefbdff6fffbfef7fffdfffffff77ffff67feefffffffbff7fdeffbeb77d7ffedfffbffdffbfff77bbeffffffb2dd7f9b7ffdffffeefff9efffe97eb7ffbdffdbf7d6efeff7fbedfbfbe7faffbfffef77dfff3cf37df7bffdfeffffefbffb7cbefffed2dbb7f7d9f7befdadfacffff77b6fff7fb7ffdffedbfdbfdeef7fb77fafffddfffb7f76dfef67fffb76def9bede7ffdfbddfffbffbffe7bf7ff6feffbfdfdf7c9eff6ffbffbdffdbefdfcfffffebfdbffdedfeffbefb7fff9fffe5befbffdeff7fdffbfdfbfdf7d7fdff9aeffcdf6befff5bbefffffff7ff7dfe7fff9eff7edbfdf7fbdfeebfddfdfbffbef7fdbffffff7ff5dfff2fff7ffcfbdfe7d3cfbffbff77ff6ffdff7fb7f7ebe7ffedffbedff7ffffecfffdeefb7feebbffffffebffff6fffffffb7fbc, 0xb57eb574b56cb560b55bb551b54bb53cb530b527b51db515b50cb506b4ffb4f4b4efb4e4b4d6b4ceb4c1b4b4b4acb49eb493b48eb482b47cb475b470b46ab461b459b44eb447b43bb430b428b41cb414b404b3f7b3eeb3e4b3d9b3ccb3c4b3bcb3b1b3a8b39fb395b38eb380b379b370b365b35eb356b34ab342b337b330b328b321)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask68 : PLift (composite primes 13 278528 4096 = page68.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts68 : PLift (valid page68) := ⟨by decide +kernel⟩
private theorem good68 : Good 278528 page68 := buildPage primes_prime primes_complete (by decide) (by exact good67.2.trans (by decide +kernel)) mask68.down counts68.down
private def page69 : Page := (0xbffefff5dfff3efbfdefbf7b7fffffbfdfcff7ff79bffffff7f7ff7effedff9b7fb7fe7dffdedbb6f7efffbffff5df5ffc9f6bfef3dbb7fbffe7fedf77befbf4ff7dfffbffacf77fefbfdf6fff7ff4feffefffdfb7fb59efd7fffffafffdbfff7ffa5bb6fffde7b6ff77bfebbdff6feffefffcfb5ffffbdffffffb7fbfeffef3fbefffddeff7ff7dbfff37de7fffdbdfbff7dbffbfefb7dfef7ff67beff7fbf6ffd9e7dbffffbffff6bf7fefdb5dedbffbefdfefedde7f3cd7fd3ffff9b5f3dbf7ffefffffffffbfefafff7bbeffddfe9fdd37fe4fbfbeff7ffbfdf7ff6b7fbbdd77dafbff9f7dfcfa7ffdf75ffff6ed7f9bffffbffdeff7fbf7f74fffffefffffcffffff97cdbffaebbffe7faffb7ffcb7eb7ffbdd75dfdffffeed7dfbffbff77f7fd7fff7ffdfbddf7befdfddefffefffbbfdfffbef7fbe6fffff5ff5fbfffff7ef6fffeb7ff6e9edde7fbffbedffbfefeddffb7dfef96ffffdfcb76fefbfdfefdf6f7eff7ffefed9aff7ff6fffeffffa7ffdb7fdfcf7fff6fb6f7ffffd7ffffbf6fffffeffd9ffff7fefdafffddbff7f9f7deddfddfff7fff7fedfefbfff7ff77fefd3dbbebfdbf6feffffff5b34feffffffffbcb3ebfedffffdffdf7fffeffffe5fbeff5befbfdffdbefbfef7ff7dfbfdbfffefe79fcffdfeffffbfedfcfffff5ffffffdbdfbffbdbb7d76bfff35fedfb7def9fffe59feff6bf7f7edef9f, 0xb7efb7e6b7dfb7d7b7ceb7c1b7b9b7aab79eb795b78bb781b77bb76cb762b75ab753b74bb741b738b72db725b718b70bb6fdb6fab6f0b6e2b6d8b6cab6bfb6b7b6b0b6a7b69cb68db686b67eb674b66db665b65bb64fb643b639b631b627b61db615b60eb606b5fcb5f5b5e9b5ddb5d4b5ceb5c4b5bcb5b1b5aab5a4b596b589b57e)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask69 : PLift (composite primes 13 282624 4096 = page69.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts69 : PLift (valid page69) := ⟨by decide +kernel⟩
private theorem good69 : Good 282624 page69 := buildPage primes_prime primes_complete (by decide) (by exact good68.2.trans (by decide +kernel)) mask69.down counts69.down
private def page70 : Page := (0xfeff3ffbfb3ff6fffdfefdf5fbfd7efeefe7bbdf77bfff3ff3dffebf69ffb6ffff9eff3ff6fbfffbfbefffdf76fbcff7dfdbffb7edffd3dfbfb7f97ef7ff65ff7ffefeebfefefff7b7fffffeefff9bebf5dfff3dfffdfff7dbefd7edfffbffffbe7ffffe7ffeff7b6f9ffffdfbcbbfdffbfefffdbdbfefeedbffeffbcbbf9ffd7cdff9aebf4ffeffdfedfe7ffdffeffdff7ff4bf5df7ffff3fdfffffbf6dffd7ffbfff6df7ffdf3fffdbfffeffafd7d9fdfbcffffbef7fba7ffdf7ffbedbdbbdffebffb6edbdfbeffdf67ffddefff7b3cfffdfdffffadf77f7fffdfbffbfbf7f6fbbffff9ffbfcdf7baff6dfeff7ef77fbffb7dfeffffffdfff3dfbefbfbf7decdafffdf76bffdfff3dffdf3f97fdfff77defffdffefeefe5ffdf7efef97fdeffe7ffef7fb7ffffdecfffffffffff5fefbb5d6ff3edb7de7bfebfffaffe7dadfbfbfebbff75bfff7cffffbff6fdb7ffffffd2ddefdf6f7fdf7fbeffffeef3dbefdffd3fbfcff7bffd6efbfbfff7effedffdb7dafbbfd7ff7dfe79bfb7fffef7ef6fffef3efefffcf7ffffbf7ffffacdf7dbdffebfefecd7fff7bf7bfedfeffffe5fbdbfedfffffdffffebe7bfffffbb5f75f7fdefdf59ffbfffffd7effdbafbffff6b7ffeffb5ffffff9eed7fbffffdfeff3ed3fff7fbdfeffbdfe7ffdffeb7efbefff9f5f77d7fbeeff5ffcbfcff7ffdf6fff7bfffffffcfbfff5f3eb66fedf, 0xba5eba55ba4bba40ba34ba2bba21ba16ba0aba02b9f9b9f1b9e9b9e1b9d6b9cdb9c2b9b4b9acb9a3b99ab992b988b97eb973b968b95db954b94eb944b938b932b928b91db913b90ab8ffb8f8b8f2b8e2b8d7b8cdb8c5b8b9b8afb8a6b89cb891b886b87db875b869b862b859b850b844b83cb834b82cb821b818b80db803b7fcb7ef)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask70 : PLift (composite primes 13 286720 4096 = page70.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts70 : PLift (valid page70) := ⟨by decide +kernel⟩
private theorem good70 : Good 286720 page70 := buildPage primes_prime primes_complete (by decide) (by exact good69.2.trans (by decide +kernel)) mask70.down counts70.down
private def page71 : Page := (0xfd7ef7fd67fffb7ffeffffd7ffe6f75fffffcffdfbef7f9f7ffeffdfffbbfd7ffecfefffcf7db7f9bfd7fdfdf3fffff7effdbffffeffe9afff7fbeb7fff7dfdfffdb7ff6bfff7fdedfe6f7dfffffcffffeebb7beff7ffafffdbb7fe7dffff7fbfbfefe7bfff77fa7f7fdeefefd6fbfdbfddf79fcf7dfb7ffed7ff7efedfbffbf9fe9edff7fb7bbdffef2fd7fdfdf3db76feffeddfebbebffdbdfffbffff6f6f97ffffdfefbdbffb6ddbdbf7ff69fefaffff9bef7dbe7b6fff7feebfd9eedfefffbfdf7fbf7dfffe5fecfbed7ff3ffff9bff74ffebffdfdff4fbfff7bbdfaffffbffbffbfffeddecf7ff7ededfbffefbbfffeffff27decbf6b67ffff77dffbb6b6fffdfb7fbdffdfeedaeff5fffbf7bffdbfdbffbff77f7ffaffaffedf3fdfffeff7fffdfbfdf6dfffa7becb75ff6fbddf7ffdb7eff6b7effffeff3ef7ffefd6ddbfbf5fffdbed6dffebffdffbfffe7ff7fbedf6deff3dfffff7fe7fbefffffdff7f7efbffffdfeff6bfedfdfb7befffefffb7ff6f9beffffefb6efeffb7ffeffebedff79bdffeffff6fd77bbefbdf7ffaedb7ff7f7cffffbdf6dfefbbfb7fbbcfeddf7ffff7fbffff79b7ff79efbedfffdf7ffd9fffbefefbb4ffed67ffcfbffedff7fefdffdf7bfff3dfffbedfeddeff7fdffffff3fdfffffd7fd3edffbb6bfcff7fffdfdfffb7e9fff3ffedbfefbfdfeb6fdffbefbffb7ef7cfff9f5ff6ff7, 0xbcd3bcc9bcc0bcb8bcb1bca5bc9dbc94bc8cbc83bc7bbc71bc68bc5ebc53bc48bc3fbc32bc25bc1abc10bc07bbfabbeebbe3bbdabbcfbbc6bbbcbbb3bba9bb9dbb91bb88bb7ebb76bb6cbb65bb55bb4bbb41bb35bb2fbb24bb1ebb18bb0dbb05bafcbaf2bae7badcbacfbac9babdbab5baa8baa0ba96ba91ba85ba7dba73ba69ba5e)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask71 : PLift (composite primes 13 290816 4096 = page71.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts71 : PLift (valid page71) := ⟨by decide +kernel⟩
private theorem good71 : Good 290816 page71 := buildPage primes_prime primes_complete (by decide) (by exact good70.2.trans (by decide +kernel)) mask71.down counts71.down
private def page72 : Page := (0xf7bfff7fffedff9effbdbfed7fdffbe6bffffffeef27dfdbffbf6baff77dfcffeffeffdfafde5f77f6ebffffdbfff37bf7fbeffffefffe97fffffefdaff7ffffd6fdffba7bfdff7f2df77bfdfbdf7fbafffdfbff37bfef7df6ddafffefffd7efffbffff5ff7ffedffbffbff9f6faddf5fefffdff7d7ff3ffbcfbdb7fdbefffbf4b35f7fffffafffdffef6fffffffbbfb37f7ffffffdfbfffcdff9ffd6fffefff9ffffdfff9bdf7dbf6f7dfb5bb7fbff6ff3ff3f9edbfeb6ebefd3fffdfbefe6ffcfb7defffefff93ffeffbff3dfefbeff7dfbebfeffffecdf7fbcf7dfff9eeffdbfcbfdf77ffefe7df4f7ffefdfddefdfcb7eff7d7dfffff7bf7ffedeeff7fbfff5fffb7df7ffffff6f7ffffff5feffffd6e9ffdbdfbfffddf6dadf6ffe7fbff67dbffefffcffe9fefbdfe5fa7ff5dffb3ff77ffcf7ddefbffdedfb7ffddf7f6ffafbadfffffefffd7dbf5fffbeff3ed7fbeebbefefdfdfbdfedfb79ffbfffe5fe7b76fef97efffbffbf4ff7ffffbfdaeffdf7efaeffddfffffbf7feffffbb6ff7f6fdffff7dffb35fffbfdfefdafff7de7fbff6fffdfbdfffbefdf7bf5f7effffbff3fbe7f7dffeffffefbfcffed7effcf7dbbfff7fffd7fd7ffecffdfffdfff6fdafbffdfefbff2fffffbcf6fdfef6ffb7ff6fffffeffffffb7ff77b6fdbfff4fbfff797ddffff6fffdfefacd7fdffb7ffeedbffafffffffbeff7ffaf9f7fb, 0xbf39bf31bf26bf1cbf11bf06befcbef4beefbee4bed6becdbec3bebdbeb1beaabe9fbe93be8dbe87be7ebe74be67be59be4ebe43be3bbe31be27be1cbe11be08bdffbdf9bdf3bde8bddcbdd1bdc5bdb9bdafbda8bd9cbd91bd86bd7abd71bd68bd61bd58bd4fbd46bd3dbd34bd2cbd23bd1cbd13bd07bd02bcf9bcefbce4bcdcbcd3)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask72 : PLift (composite primes 13 294912 4096 = page72.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts72 : PLift (valid page72) := ⟨by decide +kernel⟩
private theorem good72 : Good 294912 page72 := buildPage primes_prime primes_complete (by decide) (by exact good71.2.trans (by decide +kernel)) mask72.down counts72.down
private def page73 : Page := (0xfffbbffffdeeffdd3fdeeb3effedeffedfbefbfb76dbefbffeffbdfffffff7dff7ffffe7beed2ffbff779ffb6ffb7ffdfff9eeffeffdfadfbfffffaef2fbfff7eb7fdffdafffff3fdf7f3efbffbfbbddffdffdfd9ffbb5defdbff6ffa7f7cffffbcfffdadfbdff7dfefbfffebfffeedfdfbfdeefb5ff6bfdfbfdedbf7fffbfdfffffffffffeb6fff7fb6fbffff9edd2d9beffd97efaffe7beefbddf7ffef7dffeff7b7fffedafbecff7f7fdefdf7ffef3ffffbfff77ffdffefffdeedf7fbffbf9fff3dfbfff7ff79f7f6dff5feffbfd7edfff77bfeffdbf6f7efa7fe7bfff77dbfdafffff77feefbef3fbbff7fdeff6fff7bbeb3eff79effedbfebfdffef2fff7db4ffef76bfffffbeefb7ffff6edeffeff75b6fffdd75fffbfef7fbfdff7ff7f3fffff3fffdff7ffedf7f7dfbfdffbfdbf6beddfddf6f7df6e9ffffdff7fffbf7dbfd37bffff5be79fdffffacbfefeed7fff7ffff7ff7ff2efefdfef77feffeefbffefbfff7fb7cfefbf4fffd67feff35fadfbff66fafdfffe7ffffffbbdfe7fbdfffdf6f7ff7f9b7ffddffbefdf7ffdff5ff7fbff6f9beff6fffb7ddb7ffef7eff6ffdf3fffffbdb77d7df6fbfefb7feeffddf7fbff7fffe97ffbfff7fbfffff3ed7dbb5fff9fff7ddbdfbeffeff7b6fffffe6f7fd6fbecdfffbffffdfffaffffbe7ff6f77dbff7ddedfffbffd7ffffbfffbdffe9ffd77bf5ffdbf7fecffff, 0xc1a0c199c18cc180c17bc170c166c15dc154c14bc140c135c12bc120c119c10dc105c101c0f3c0e5c0dcc0d0c0c9c0c3c0bbc0b1c0a7c09dc092c089c07fc073c069c05ec054c048c041c03bc033c025c01dc011c005c000bff5bfecbfe2bfd3bfccbfc3bfbbbfb0bfa7bf9fbf92bf8bbf84bf78bf6ebf63bf5cbf53bf4bbf42bf39)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask73 : PLift (composite primes 13 299008 4096 = page73.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts73 : PLift (valid page73) := ⟨by decide +kernel⟩
private theorem good73 : Good 299008 page73 := buildPage primes_prime primes_complete (by decide) (by exact good72.2.trans (by decide +kernel)) mask73.down counts73.down
private def page74 : Page := (0xfdefffffbeffe9f7dfffffdffff4f7ed7efefbbff77defffff6fbe7bffffff7edffbeefbeb7ffffd7dbbfffdffedbdfaffe7bfebf7bffdfddbff37d67dbffffbf5bfeffffeef7dfb5f3dbf7baedefbffffcffffbeffffa7ffed7fdfedfffefbbfb6ff6cfb7ffdf7ef76ffff77fedbff9ffb7ffefffff7efefffff7fff6ff69ffbbdf3dbffff5fffb6ffefbaffbebfe9ffdf5becbf7df6feefa7df6ff7f76ffff2dffcf7fffeffeffdfbff7efeffbfdfdffeb37dfffefdfddaeffddfebffffffbdffebf7f6fffffb7fbffffdedfe7bfef3effedfdfeffefbffbe6ffdf3dfe5bb6fefd3fdff9beff5fefdbdf6fdffff5f76f3fdffbfffbef77beeff7fffffdd7ffbef77ffdfbcff6dffdbfffdffffeff7fff7fffb3dfffffede5ff7bfdffffbedff9ffb77fffbbfdefffeffcb66bfdfffbb7bb7f7ffbfdbfbf5b7dbe7feffedfedbbfbeedbef7fdbdfb7ffedbff75ff5fffff79effedbffff4f7ef6ddf7dfffbff77b6ffffbbfbbdbfeffcfe7bffffff67fefdf7dfff37deeb7cf3ddffff4ffebffffffb7f7efefdfcdbfde7fffffebfdfe7ff6f7d9efbfedffbfdbf5bffffefffbf4ff6fef9ffffddffff7bffbfdfbffbff7fffff2ffffffdbbcdf793ffffbafffdbf7fbfda5fe7fbe9efd7edbfff4bffd67f7ff6fdffff6f76bfdff7fffbf69efffffefdadffff7f9bef7fdf6ff6bffffedeffbfff5ffffbfde79fffffd6ff7f, 0xc408c400c3f8c3efc3e7c3dec3d3c3cac3bec3b5c3a7c3a0c397c38bc381c37bc374c36ac35ec350c346c33dc335c32bc323c31bc313c30ac2fbc2f0c2e6c2dcc2d5c2cac2c5c2bec2b5c2acc2a1c297c28ac27ec274c26ac261c256c24dc242c236c22ec226c21ac213c208c202c1fdc1f0c1e4c1d7c1cdc1c1c1bbc1b0c1a9c1a0)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask74 : PLift (composite primes 13 303104 4096 = page74.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts74 : PLift (valid page74) := ⟨by decide +kernel⟩
private theorem good74 : Good 303104 page74 := buildPage primes_prime primes_complete (by decide) (by exact good73.2.trans (by decide +kernel)) mask74.down counts74.down
private def page75 : Page := (0xfedef9fef6ffbcbffffff7ff3fff7f7e9fefbffbffe4ffffff9eff37fadfb7dfedfcdffdefbf7ffffafdeffbdf3fffefbff7fdefbbdfeff2ff77ffef3cdfff7ffffbf6fffffefbddf5dfffbfdf6d6ffbfbefffdfe7d6fffffffff5bfefefdffdfdf3eb77fbffbdfaff3ff7fbfeff5bbfffe9f7f7dfbffaff76f77f7fdffde6fbfdf7dfdffdbfebbfbeef6fd77fefb76ffffbdf2dffebf7de7ffffb7dfffffdfebffd7d9f7ffffefbefffdfeef7d97effddef9fff7fb6fbeffffbb5fb7beff6fff7fffb7ffffffffb7fbdfffdfeb7ff2fbb7ffff7f9bef7fdffb7fff7daffedde7b7ddfffbefefffdfbcf6ef7ff7fffffffff7d7ff77ffdbfdffe9adf7dffefbfffff7ff3fbb7ffefef9eedf7bf7f3ebff9fff7ffbefffdf7fffdfffaef3fffff7dd77fffbfff76fefdffdeef7ef67ffdd3ddaebfed7ffffffddffffedefbfff65fb7fbfdefdfed7f9b7f7fbfebeefa7ffff3ffeedfcf7dff7bfd9f7dfdf37ffef77bffbeffb7fecfbfff697efbfbedbf7ffebffd7ffffbbdfffdeed6dbeeff5ff6ffcfe5ff6ffff6edfefbfbfdfb5d7ffbcfaf9efb77ff6bfdffdffdbffdffbbff7dff5fbfffe9bff6ffb6f35defbfff3fbffff6f77feffbfdfefbe9f6ffefb5fbcfbdf7ff2ffefdeffbdbfebffffdffef7efffd3fffdfb7f7dffff3fdffff7bbfbeff7cdfdffffffbf6b3efbfbb5f7cff6f6cffffecff7d7ff7fdbffffbfebf, 0xc674c668c662c659c64dc644c63bc630c627c620c615c60dc606c5fac5f1c5e8c5dcc5d3c5c6c5bbc5b5c5acc5a2c597c58dc589c57fc575c56bc562c55ac553c548c541c534c52dc527c51dc513c507c4ffc4f4c4e7c4dec4d2c4c8c4bcc4b4c4a8c49dc492c484c47dc474c468c45fc453c448c441c438c431c429c41ac40fc408)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask75 : PLift (composite primes 13 307200 4096 = page75.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts75 : PLift (valid page75) := ⟨by decide +kernel⟩
private theorem good75 : Good 307200 page75 := buildPage primes_prime primes_complete (by decide) (by exact good74.2.trans (by decide +kernel)) mask75.down counts75.down
private def page76 : Page := (0xfffffebf6bbefbfdfffffb7e96ff7ffecfffbeedfdfefffff7fffebfff7ddfeff7f7fbfffafbe5f7ff7fdbfffdffdfb6fff9efdffde6ff4dfefafdffdf5ffdb7fd6fdf7be5fffbfff6cfe7fe7ffeffebfddfdfeffbedeff3dff79fff7ffeff7edffffdffedfff6ffefffeffdfffb7cdaffbfffcfeebfffbfbfeffdde7d3ff2fffefbdf66ffdfffffff77fefdfffffdb7bfff7fd7ff77dbdbffff7fbeffdbfff7cb7eb7dfffdf7ffebfff6cfbfbbffffbeed7ff77bffffdfefffdf35fbffbfbefbfffed9fdbfcdfeffff7dbfff7fde7ffefefffff74ffebfefffbbff3edffdeffb7fedffddf7fbcde7dfeffefffdffd6dfeebfff7ffbffaffefbf7defbbfde7bb5ff7fff92cf3fbffffdbf7ffefbfffdfffffebefdfdbbdbffffffbdf7fff6f3ebf7dfffaffffff7dfeffcfbfdefff5f7ebffdf7bffb7ddffbefdfffffffcffff2fdb5beff3fffff7efbdfedbffdffffefbffe7f77ff7dffd7dfbfb7fbf7dbcffffaff37f7ff6ffefff7bf6befffffbffffffdd77bfedb5fedffed6f9ffdfdfedffff66feffff9febbef779fddffdfef7ffffdfcf67fffb7ddeebfed77ffdfbdbf7feeffdfe7b7ff7fb6fdbdfadfffbe79fdf7fffdfffd77f7ed3fdfcb3fbeefafff7ffdffedefffffbffffb76feed7ffe7bf6ff5de7b3ffffbeffffdfffffffdffff7cfeff6edbdff7bf7f7ffbef7fbeffffbfefafff7fedfbffffb7ff3f9b5f, 0xc8bfc8b6c8adc8a5c89ec894c88cc880c876c86cc861c857c84fc849c83fc838c82cc824c81dc813c80dc802c7f9c7f0c7e7c7dcc7d5c7ccc7c4c7b8c7afc7a8c79cc78fc789c780c778c771c768c75fc75ac74ec746c73ec733c72ac723c718c70dc704c6f9c6f0c6e4c6dbc6cfc6c7c6b7c6b2c6a9c69cc698c68ec685c67ec674)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask76 : PLift (composite primes 13 311296 4096 = page76.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts76 : PLift (valid page76) := ⟨by decide +kernel⟩
private theorem good76 : Good 311296 page76 := buildPage primes_prime primes_complete (by decide) (by exact good75.2.trans (by decide +kernel)) mask76.down counts76.down
private def page77 : Page := (0xdf7ffbdfffbfffaff7fdfeffff7fffff3fdeffb7ffebbfffdbf7ffff7ffbeffddbfb77fffffdf7dff7bf7fffb7ffefffeffcde7dffdbfffeff5d7ff7fffffffffcbffbffdefffef3efffd3dff7fe5b3ddffbefffdff4bffbfff7cf6fdeff75f7ff3efffdeffbcf67beddb7ffdfbffe7ffddbfdefffeff6dfffffffcbf7f7edfdf3ffffbf7dffbaefffbbcfbdde7feffeffbff7dbffffeded9bfffdffebfffffbe5fffff6f7df6fbf5bf6f6ffedfefffffbebff9fffe79fdff6fffb2ef7fdfdbbf9f7dfefbfbaeffeffffecff5fefffdbf7fefd7fff5fffb77dffdf7beef77bff9ffd65dbfbbf977d7cfffff5bfffff9fff7fff7ffedf7fbfdffdefff4f7ff3dff79beffef7effff3dbf7bb7f67ffcdfffedbfeb7ffbdd77dbdf7ffeffbffbffb7ff7d7edbff6dbf6bf7df7daef3fbffff6df7fbfff7fbdf7ff6ef6ddffffdbffffef7fd27bf7b7dffffffffdfaffb7bf7f7cf7ffffffef7e93effdff6ff4ff7feffbdff7f76bfffbefbdffef7fbffffdf7dfbfbffbeededfff9fdf7efeffedd7ffbfffebffd7ffafdfdbbff7f97eff7ffebfffeff2fdefdf7fffffebbdde5fe4ffcffededff5beffbfffedbfdbfbe4fffbefbfffe5dffffed7ef3effd9b5ffcfffbfffe7dbdb7ffe7dffdffdbfbf6bf7becfedff5f3cbffbfef75ffebfdfffdfdfe7de7fb7fffdbdfa7dbefffffffbff7ffbdbfff7ffbff759bff77fefd7fdbf, 0xcb1ecb17cb13cb0acb03cafbcaf5caebcae6caddcad0cac7cabccab1caa7ca9eca96ca8dca82ca7aca73ca69ca5fca55ca49ca3eca36ca2eca24ca14ca0cca06c9fcc9f2c9e6c9dac9d3c9c6c9bbc9b2c9a9c99dc997c98fc983c97ac973c969c95fc958c94ec945c938c92ec923c91bc90dc904c8fac8ecc8e4c8d9c8d2c8cbc8bf)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask77 : PLift (composite primes 13 315392 4096 = page77.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts77 : PLift (valid page77) := ⟨by decide +kernel⟩
private theorem good77 : Good 315392 page77 := buildPage primes_prime primes_complete (by decide) (by exact good76.2.trans (by decide +kernel)) mask77.down counts77.down
private def page78 : Page := (0xefdfdfa7dfefbef76ffdfe79ffbfef7ebeed6fdfdb77ffffbdfbfffeffff7fbffdb7defffe9ffb6fd7fffffffbfef3ddbfdffffdfff9bdfe5dbfbffff6b3ef3dfffff5ffedfff7dfbdffdbfffafffdbafbfedf6fffdfdffdf7cf7ef7ddffbe6fbfdf7f2dffffe6ff4befdffde7defbf7f7edfefeffffffeffefffffddfffbedfffeddbdfeebf59f7fefff7fbdf3dfef96fdbfffebb7f7edfcfbfbf7f3fb7fbeff2ffedbbfdf6dfcfffff5f7fdeff2fd6fbf7ffedfffaff7dffeb7fbf6f3cdbdbefffe97fbfeff7feebbff77ffed6fde7fffffffbfff7fedff69effbcf6fdfffb7f7edffdfdfbffb6bf7bbfdfffaffffffff3ffefffdf7ebf7d7fffffeeffdf6efbdd77befbfebfededffddfeb3fbfeffef37defffcffffbfdeffffff7bfffbfdbdfa7bfff7ffefffddf5fffbe7ffffffffefffb6ef6df3fffdb3fbeeffff37feffff9fffbef7ffedfbedeed7fded9bdf3ffef9fffefbfefffff6f7ffff9fff3ffe6ffdf75fbebfd9ffdfdfffff7bfdf77fbff7dfbdbfff7ff7cfffbadbfedffffffeffb5bb7bf7dbdfefdb7bffffefedfffbb7fffd7f97eff7bbffb5fffffcfffdfdbf6ffffbdffffedfffbffd7ff7d9e7f35ffefffde7df6fbdfffbbed7dde7bf7ff7bafff5fffffe9f6fffffffffbfddf6f2ef37ff7b7ffe7beddfdfbfb7f97fffdf6fffff7fdeffeeff5dfffb4bffffdfffbe7b76fffffddfffadfffd76fe, 0xcd80cd75cd6acd5fcd59cd4ecd46cd3ecd30cd2acd20cd18cd0ccd02ccf5ccefcce9ccdcccd2ccc7ccbcccafcca4cc9ccc8ecc85cc79cc75cc69cc5fcc58cc51cc48cc3ccc32cc29cc23cc1bcc14cc0acbffcbf8cbeacbe2cbdbcbcecbc8cbc0cbb6cbabcba2cb99cb91cb8acb81cb76cb69cb61cb5bcb4dcb41cb3acb30cb28cb1e)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask78 : PLift (composite primes 13 319488 4096 = page78.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts78 : PLift (valid page78) := ⟨by decide +kernel⟩
private theorem good78 : Good 319488 page78 := buildPage primes_prime primes_complete (by decide) (by exact good77.2.trans (by decide +kernel)) mask78.down counts78.down
private def page79 : Page := (0xb7edfffbededbfcfb5dfffbffbfffef77f7fbffdafbbcf7ff7ff7ddbffefbffbf7dafd7f9f7fb5f7ffaff77ffffb79eedfdfef9e7fbddffffff7dbbfbffdffb7fdfdbbfffeffeb3eff5fe4fbff7fdfeffdfb7fb5deefeedf7be7ff5be7fffff7dfebbefefb7ffe5fb7ffdd6ff2ffefdfcffcff7d3dfefbfff7fffffffdbfdfef7ffeedffdfffe5bffffef7ffa7ffdffeffeffff37fefbf69eeb7fff7fafb7fdffdfff6d9b5ffdfffdedffdbe6f7eb77b3fffddbffff97fbedfffbaebf5de7ffdd7fbfcbbef7fbfffefffebfff67f7ff6fdffbffdfff7ffefbfebb6be7fbcdeffe7fff97ffeedfdfe6ffefffdffffffffbb7f6efbff3fffebfffefdfddfffaef7ed77f3ffe79efff5f7fb6fff5ffdfbcfffdfdfeffb7b7fffeb3dfedbbfffdfe7ffffffbfffbffffd7ef77bf5fb6ff7fffd3ffeffffbefdfff7dfe7bffdefbbfffdfbffb5ffffffffddfef7dffffedff7befffefefdeff35fedfbfbe6d6cff7dffbbeffffadd67dbfffeb77fbeff59f5f3efffd3fdff9feffffefdfdd2fbffffeffff7ffb5bfdfffb66b7ff7fff6bffdeefedfb7fe7f75feffffdffdfdfffdf7bfefb7faff3cf7ffffdffffffbffefffefafffff74dfff3dfbffadfbcff7bedf77bbffffbf7daff6f9f6fbdf7fdffde7fffbbf9fffbdf3fbeffb7dfed3fd7ffb7ff5defdeefeddffb7fd7fb7efbffbefbefe7ffdd3fbb6ff7bfff3ffffdeefbff, 0xcfebcfdfcfd7cfcccfc4cfb7cfadcfa3cf9bcf91cf87cf7bcf71cf66cf5bcf50cf4bcf42cf3bcf31cf27cf1dcf0fcf05cef9ceefcee6cee1ced3cec9cec5cebaceb2cea5ce9bce94ce88ce85ce7ace73ce6ace65ce5dce53ce45ce39ce2dce23ce1ace13ce07cdfccdf6cdeccde8cddecdd2cdc8cdbdcdb3cda8cd9dcd93cd87cd80)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask79 : PLift (composite primes 13 323584 4096 = page79.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts79 : PLift (valid page79) := ⟨by decide +kernel⟩
private theorem good79 : Good 323584 page79 := buildPage primes_prime primes_complete (by decide) (by exact good78.2.trans (by decide +kernel)) mask79.down counts79.down
private def page80 : Page := (0xd9efbffffff7ffbffe7fffdf7bfdf7fbfcfb7fe7ffedf7ff4fbff7ffefff7fafb7ff67ffffa59ffbfcfffdffd6fdffbbf9fff7ff6ffaef7ef77fefff7ff7f7cd7effddbffedffff6fffefa7df5fbff6fdbdff5ffdffefffb3fff5ffdff5f7fbbfdedffef3ddffbeed2ffefff7ffffeefffbfeffeff6f7ffffbb5fffffedbffafffcbfdff7faffeffbeff7f6ffffffddbfb7efef97ffffdfebb49fffbeffddefff7bffbbfdbf9b7fff9fefecf75fefbff977fffdff9fdffcf66bffd3dfeefb7bffffeffffedf7cf7f9eefffdfeb7fdefdeff3fbf7bfedf7f6ffe5bb7fbfbe7f7fdf5bffbfdfeef7edf7dffff7fe7fbfdeffaff3ebf7bbcfb7fedffddeefaffedfbfbf5fffffdfeffb7bfdff7ffdfb7bfffbe9f7feffffbffbb5f7ff7dfb7decff7ff6defde7ffeb7ef7ff7ffe7fffff7feff7ed6ffb6f3dbff9ffffdff7bffb7efefdf7df7f3ff67b7ff3fbb7ffddf7dfef6fdf5b7fff7beddffffeff7bf7dfcff7fbfff7fefdfefefdffff7ff7d7ffff9afffef7fb3ffbfdedffc9febfdf77fbdff7fefdffde7deefbeffeffffadffffffd6effcf77be7fbeffebeff77dfdbffdffffff6fdeff77dfebafffdbf4f7edffffed3dffeffff77fffd77dfffb7f7fbedffdfacf76dfed7ffbfbfffffdfedbef6ffffbf7ff7f7fffdffeff7f7ebbfdffde7ffff7fffffbfff5bffb7ffecdbfffebf5fe7dbdfb5feff7fbf7ffff7ddbf, 0xd243d23cd234d22bd222d216d20dd203d1fad1f1d1e7d1dfd1d5d1cad1c2d1bcd1b3d1abd1a3d19ad18ed184d179d16fd161d15ad14fd144d139d12ed126d119d10fd108d100d0f8d0ecd0e0d0dbd0ced0c6d0bbd0b1d0a5d09dd096d091d086d07ad070d06ad05ed055d04dd041d039d031d023d01cd016d00ed009cfffcff2cfeb)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask80 : PLift (composite primes 13 327680 4096 = page80.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts80 : PLift (valid page80) := ⟨by decide +kernel⟩
private theorem good80 : Good 327680 page80 := buildPage primes_prime primes_complete (by decide) (by exact good79.2.trans (by decide +kernel)) mask80.down counts80.down
private def page81 : Page := (0x7efbfbfefffd7effedf7bffbfebf7fbffb5ffdf7efeff7efafdfdff5f7fbaefefdfefbffe7fbddfffb6ff5ff7befdf5ffdf7fdf7f6ffbdfafff7dfffafdffde7f7fbfebfff7ddbfbf6ff7f3ffb5fa7f7ef7fffef7fdfdfb7beff6ff7fbefb76df6fefffddefffcfffffcf37ffefbfdffd6ddefbf7fb4b77fffff5ffdfffbffdbef2d9efbffd7ffefff7ff7ffffe7f7dfafdbef7cdf7ffeff7be5f7ff6fffffffbb7fffb6edfcfbffeffb7ff7bffd7ddefff7ff69fdfffbbdf7ffefdaff6fdf7b7fffff6cf7f9f7ff597ebffff7fffffef7ffffffdfffff7ffefffdffbecffdff6fbfff7faffbfd7ebfef75ffdfbffeff7fdfd9ffbbcfeffbefefbf7ffcd7efeedf7fffffefe69fdf7dbf7bf7fefd2ffffdf4f7fbefbffdefffcfbfdfffbdfffbe5ff7defffffff9bffb5ff7feefffbeff7efffb3dffffaff3eb7fdefdf5fe5bfff77ffff3fbe7f7fbffdbff25ffdfffffeffefffbffbbfffebffdf5fb7ff5ff7bfcf6dffef75bfef3ffedffcffeffffefdfffbcfb7befdffd6ffffbfdffebefdf7fadbbff7fd3ff7fff7fbdfffdbef77ffff75bf7dfdf6fbb6ffcffefbdda7feffbf977bedfbffb7fbfbffffdf7ffe5fffff6bedfbfdfff7f97793ffef9bdbb5defbeeff5ffff7dfefdbfdff9efbffdf7ffefe7fbdfffdf6fefff7bbcbbddffdbfdffdefb74b67fefffdfbefbebffd3ffbdffdffeffebffdff9bff7ffe793cdb, 0xd4a6d49ed495d48cd480d478d46dd463d45bd452d446d43ed432d42ad422d413d40dd401d3fbd3f0d3e8d3ddd3d3d3cad3c0d3b7d3aed3abd3a4d39ad392d387d37cd373d368d35ed357d34ed346d33ed330d328d31fd31ad310d304d2fcd2f3d2ead2dfd2d7d2cdd2c0d2b5d2aed2a6d295d28cd283d27ad26fd261d258d251d243)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask81 : PLift (composite primes 13 331776 4096 = page81.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts81 : PLift (valid page81) := ⟨by decide +kernel⟩
private theorem good81 : Good 331776 page81 := buildPage primes_prime primes_complete (by decide) (by exact good80.2.trans (by decide +kernel)) mask81.down counts81.down
private def page82 : Page := (0xbf79edd7ddfdbb7f7efbffe5bbffbddefbfff6fff5bfffeffedf3fbf7ff7dfef6edffbacfffbf7beff3ffeffb5f7ff7cfafff5f7ff7fdfdf2fffffbfdf7b3fffdbfdf7dffeb7efffdb4bbdde7ffffffda6b7fd76fafdefbbfffdbe7f7dfbfba6ff7d7ff3efffdeffffbffbadd77defbffbfff3ffbfbf7bf7ffff7ff6dff7fffdfffefffdfbff75f7ffeffbfff4ffef77dffffdffcff59ffffffe79f6ff7fffdfdfbffbcf3ffffffff65fbfffef7fdfff65ffebfefefbbdfed9f6ff6d77b7ddff9fffbff7fffddf5fb6bf7ff7fbefffffebbfbfffffdfffbffb7fffdbcff5fbdfbcffffeef7fdbeffcdffffdffdfeff75fffbaddb7fe7ffcbf7ffcdfffeebf5fe7d6ffbfbfff75ffeffffffffdfbed6efbef679fff7ffeff6efffdb7f7ffffdbff6fdfff77977fbffbddbcf7f9febefd75ffffbffffdeffafbefff7ff7dedfa5fbffbfd67bbdf379bdbbff7ffffdffffdf7ebfffbfdffbeff7dffeffddbdffeffdffeb7ef75ffffb7be7ffddbfdfdf7cffffefff7dfef77fefffdf7ffffbfedeedbeffdfffffffff9fed3fdafffdb7ebfefefdf7fbcd6f9fdd37bfffbdf7efedfe7ff6ff7f66ffffbffeeb3f9feb7ff7fdffff6f7eb6ffefbfdf37fffd6dd7d9f7bf7ffff7fffdfbcfbfffedeffbfffeffdbfefffd7ffffffcfffbbfdb7fadf7fdff97efefbe7f76d7fd6ff6fdfcfbdff7fbcffd9beb77b7fffdfb7ffff7cffef, 0xd70fd701d6f5d6eed6e5d6d8d6ced6c6d6bdd6b4d6a8d698d68cd684d679d671d66bd664d65cd654d64cd645d63dd631d623d61bd613d60dd603d5fad5f1d5e5d5dbd5d1d5cad5bfd5b8d5aed5a0d599d58ed57fd579d572d56ad560d555d54ed547d541d535d528d51dd513d508d4fed4f1d4e9d4e3d4ded4d3d4c6d4bbd4add4a6)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask82 : PLift (composite primes 13 335872 4096 = page82.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts82 : PLift (valid page82) := ⟨by decide +kernel⟩
private theorem good82 : Good 335872 page82 := buildPage primes_prime primes_complete (by decide) (by exact good81.2.trans (by decide +kernel)) mask82.down counts82.down
private def page83 : Page := (0xff7ef7ed7fff5fbdffefefbfddbfbbfffff77b7effddb7fbefefdfdd7fff6bf7ffefbff77bfcbfdfeefafda7fbdbb7ff7f3dfb5defbffffef7ffffdfcf7ddef9bfdefbfef74b7ebecdfdffff7e9f7f7fdbfffebbfbeffecdffff7f3fff7ffdfefffdf7fff6f7ff6ffafbf6ffffffd6fdbebffbff9ffffffeebfebffb3dfbfde7ffede79fcdf5fadffdfffdfffffdefffdffefbff6ddbdbfeff7bfefb7baff7ffffdaff67fbff7dbff9effefbe6ffcff7fafff7fe7f7fff7feefffbfdfb5beef6df77dfefbebefbffdfffeffbefefbfef67fa7b7fd7efffdffff5bfeff7dbef3dff7fffbfebfddeddf7ffdbff9eeff7fa7fbfff7fafff7ffdbfff66bfdffffbfbfef7ff7ffbfdbdf3df7ef2fde79f7fb6ff7dedf6f9b6fff9fffffdb7ff7fffffef7ed37bb7bfff6ffaffb7bfdbf5ffefedff7ffefffff7b7ef7fff5f7ff6ffbfdffff7f77bfffbfffffffffddffbefdf7dadffcff6feffbfff7bfffffdfdf77fedf77f77dadffffbeffeb6fd7cfbfdf7bbdf7ff7ffe5bfffffff7b7efbffeebf4dffb7dfefdfdffffe6f7effdbbdfffd77ffefafff7f77b7fbffdbfdfcffeb6fffcffdde5fffd6ffafff7fbff7c9ffbbffffdf7f7ef7effcffdbe6ffddee9fdf7ffefbfffe6fafff7fedff7f77bffffdffeffedfef7dfbdfe7ffddff97effffbcf7ede7deffedbf6ffc9fff7efbffadfbefe7ffedfdffcbfdff7dffd6fbeeb7f, 0xd977d96dd965d95bd951d948d93bd930d926d918d90ed903d8fdd8f6d8edd8e6d8dad8ccd8c8d8bdd8b4d8aad89fd898d88cd882d87bd86fd864d85bd851d84ad841d838d829d81cd818d80bd801d7fad7f2d7ecd7e7d7dcd7d6d7cbd7bfd7b6d7aed7a4d79ad790d786d77cd771d769d75dd755d74dd745d73cd72ed724d71ad70f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask83 : PLift (composite primes 13 339968 4096 = page83.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts83 : PLift (valid page83) := ⟨by decide +kernel⟩
private theorem good83 : Good 339968 page83 := buildPage primes_prime primes_complete (by decide) (by exact good82.2.trans (by decide +kernel)) mask83.down counts83.down
private def page84 : Page := (0xafffef76bf7ffffffbfffbfff79ffd3dbbfffdff7ffffffdf7bfdfe6dffd7ffeef7edffb7ff7fbe7bf5fefdbfd6fbb6ffffffb7dfbdff6fffd7fbecffdfe5fbebefb6fd7fff7fffdfffbdfb7de6fbdf7ffafd3ddffb7fff7fbff65ffff3ffffb3fdfdffebfffffffcfefdefb7fd77bbfde7ff4f7efffdfeff5bb6bbdb76ffffa79ffff7f6ebfffffffdfffd67bbff6fdfffbff6ff7ffffffeb7ddff9fef6fdffbf597ffacdbf9fffbdf6fffcffffa5ff7b7fffffb7becbffbf6fefdbfffdffeffff7ffffde7bbef7ff6ef7fbfebfdffff7edbffa7bffbfff7dfffbfffbddeef7efb5fefff7d6ffbfff7bf7ff4feefffffddbef77b679fdfedfb7fbcf6ebfef7fbfff7ffef9bffbfdeff75dfffeefb7dbffbfde7d6dfb7ffcbbfbf7dffd7fde4fbeb6ffbdfb7ffff37bfeffdfffdefff7dfeffef7fbfdfb6bffbeeffdffef7fff6b3ffe5feef3fff7f7dfbfffebffffeffef7ffe7f3ffe7feffedfffbfffe7ffefefbfffbfd7fb7ffefbbff3f9ffdfef6ddf7bfef7ffbfdfffbef3dffefffffdffdff5f77f7efefdffbfffffdbfd37feebf79f69fdff5ff5bbddeffffdefdbfffffefbbfd3dbfef7ffffbffffd9fef7fdfeb7efbfbfebbfdf7daffafdfeffff7ffbdfedfaeb77feefbff7fdefb7dfffdfeff5bfffffbf7f6fdbdbafbfeff7baffb5bfff7fbeff7dff7fffbff97ef7ddafdffbfdbffbeffbffafff6fefdfff7ddb, 0xdbd4dbccdbc3dbbedbb4dbaadb9ddb96db8adb81db76db6cdb64db5edb52db48db39db31db27db23db18db0adb00daf6daeedae6dadedad5daccdac2dabadaacdaa0da98da8dda81da75da6ada63da59da53da46da40da37da31da2ada1fda17da10da07d9fed9f0d9e8d9ded9d7d9cdd9c4d9b8d9b0d9a8d99cd993d988d981d977)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask84 : PLift (composite primes 13 344064 4096 = page84.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts84 : PLift (valid page84) := ⟨by decide +kernel⟩
private theorem good84 : Good 344064 page84 := buildPage primes_prime primes_complete (by decide) (by exact good83.2.trans (by decide +kernel)) mask84.down counts84.down
private def page85 : Page := (0xdfffbfba6ffdff6ffffbfffefb5f67bfddefdbffb6feefbdfb7bf7fbdfff96edf7bffbb7fffd6fdefbefbfdfffbffdeffbef3ddf6f6fdf7fffffffe7fedfffdeff75f6fffdfefdffbbfd6fbbffbdfedf36dfeffefff9f4bfffefffff6ffbff77ffffeffeffb6fbf97fdeedfdfbfff79efdbfd77fffff7b779fffb7dedb76fffbfdf67fb7f7dffe9aede7ffcfbeff7ffdd6fdbfffcd7efbffbdfffffed7fffedb7fffff7feff7ffbfdfff77feffbdf77dfef3fbff9bcfef9fffbfd7f9eef6ffb5ffcbe7f6ff3fbefffddf7fefffd9efffcff7dfffbffefffff7ef7cfefffdfbebf7defdb7fefb7fdefbbff77fffbf7feefffd6dfffb7e9effefdffdfff7dffeb7ffe5ff4ffddf7d7ff3fffebb7de7ffdffffe7fb5f67defffdffeffff6ed7dffffffff7ffff6ffe7ff6bffbf7befffffeef7effffbdfbf9e6f7fbffb7edbdffeff5b7ff7fd7fde7f7fbeffadfb5fefb7fbf6ffefafdbfbfff6ff6ffffdfdff5dffffeffdbffffdbffffedefbfffbfbeffffff7ff7bf5d6fdfddf7ff7bfcbfedfdf7fdeff7eb7ef3cf7ffffff7dfffffff7ffdbff9f7faff6fdb7f7effebedfbfffff7dfffdfff3ffa7ff796efffdbfffcf75ffefffd65ffeffeb6ff7ef3d9bff7ff7ff7fff59ffffedeffbffbfbb6f7fb77b7efefdaff3ffeffeeffdfa7fff9fed7cfefffdbf6fe7ffdf7fdbffb6d7fffeffdfbdbf6deffeffedfbdffdbe7b7fd, 0xde33de29de20de14de08ddfeddf7ddebdde5ddddddd2ddc5ddbfddb7ddacdda3dd97dd8add80dd75dd6ddd68dd5fdd53dd47dd3cdd34dd2edd24dd19dd11dd07dcffdcf4dceadce0dcd8dcd3dccbdcc0dcb7dcacdca1dc98dc8fdc8adc83dc7adc6fdc63dc60dc56dc4cdc45dc3adc30dc23dc1cdc12dc06dbfddbf2dbe9dbdfdbd4)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask85 : PLift (composite primes 13 348160 4096 = page85.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts85 : PLift (valid page85) := ⟨by decide +kernel⟩
private theorem good85 : Good 348160 page85 := buildPage primes_prime primes_complete (by decide) (by exact good84.2.trans (by decide +kernel)) mask85.down counts85.down
private def page86 : Page := (0xeb6fbfdff7ffcfff9efffdff5dadbfff7e9eeffffffbfdde7f3ef7ffffbfdff7f7cfbffbefbfbffdfdfffbf7ff7b77deedefdefbfdf77bedfeffffb3fd7e9bdf7ffaffbefffb6fdffdfdbbcff7f7ffbdfefbffdfeffefbddf7ffdffff7effdbbdff79effeeffffeeff4fef9edf77fafb37f7ed7cf3ffbff7cfffffffeffbdff7fefd3ed7ffaebffd76f7ddefdecfffff7b6dff7bf4ffdbfefaffff9f7fbffffffff7ffeefff9ffd7eff7bf5bfff6ebbff77bb5f76ff7beefff9efff79f6f7cffffe5fbffefdedf7dffffbf97efaefffbfff3efefdffd67fffb7edefffffa79fdbfeffffefdfffffb3dff7f6fdeddbfffcff7f7fdffffff7fbfff7effdff6ffffe6f7ed7fff7bfebe6feffbfffdfffde6d7eff7fb5fbfdffb3ff7fdfcffcdf7bfdfffba6f76d7ff3efa7dadf7ff7ebeeff5fbebbff7edffdb7fedb3fb7edffffffbcff7f7ffbfffddffb3ff7ff7ff7fbfeffdbf7fbefffdffb7eff6f7dfb7dfff7fbff9fdf7dfbeff7fe6defdffff6bbffeedffda5faffb7ff7bbffe7bbdbfffefdffdfddf6ff7fffdefdfffafbfeffebaddfdfbffbfb6ef7ff37bbfbbdfffdfcf6fdecfbfb7fbeff7fdfdf77fee9bfffd9edf7effeffefffffdf7fbffffff7ffbeffd9fffbffbdbedfbffffffffbdfbfbbdf7fffefb7be4ffef76feff6ffbdf7e9f6b7fffdfafffefffd2ef6fdf6bf4defdfdf6fff6ff6f7ffefdef9e7f3ff6f, 0xe0a5e09ce091e087e07fe076e06de061e056e04de043e03be034e02be01ee011e00bdfffdff4dfe7dfe1dfdadfcfdfc2dfb7dfaddfa4df9bdf90df8bdf80df7adf74df68df5fdf55df4adf3cdf2fdf24df1adf12df0bdf04defadef1dee6dedaded0dec9dec0deb4dea9de9ede94de8bde87de7dde78de6cde62de57de48de3ede33)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask86 : PLift (composite primes 13 352256 4096 = page86.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts86 : PLift (valid page86) := ⟨by decide +kernel⟩
private theorem good86 : Good 352256 page86 := buildPage primes_prime primes_complete (by decide) (by exact good85.2.trans (by decide +kernel)) mask86.down counts86.down
private def page87 : Page := (0xf7bbef7fbfffe7db5ff7ffff6fdbfbbfffcd7fffcffdff7ffedefffff7ffb5bffb67ffff779ecffebefbbdfafdbff7fb7ffbcfffdbfff5f7fbbff75bfff77bffffff6fbbef7dbfebfddafdecf7dff6ffff3ffa7bffbfff7fdffff6ffdbfefeffe7fbfffefefdfff3dffdbb4f7eb7ff7fbfff76fefdfcf7ffbfff6df7fafff7ff6fffb6fffff7dbfdbf7dfffaffefbfdffdff7dbffe7fbfff6bfed7dff59ffbb6deff7fff7dfeffffffd7cdffdfefffb7fffcdffff7fbdf7ffffd3fff5fffdeffeddbfffff7fff7fefd7ddbff7fffebbff77da7f7fdfff7edfddbfbffffffbddbffaff7dfffbffff7ffef3db7eb7cfffff7fffdefdbff67fefbfcfffbafffddeffb7fffd3dfedfb7f75ffebbfff7bfdfb7dfffbdd3fda7fff9f7b7fff7ffeffddf7feefffffffff9eff6fdbfff7ff7ffefffd77facff7f77b7ef2ddedff6defbeffefdf7ffdfe7fedd7fbbfffcd7fbefdffdefffebe7f6ffbffbebfdffef3efffdedbb7ffebfdf27ffdfbff7eb7eff7dfff7fdff97ff75fb6fbf9e7dfefbdbbff7dff7ffdfaffffffdfeffeedb7feebb7f67f7fdfffffffefefbbffffffdffef7fd7ff7ffedf75ffedfffefbffbbffffdbffbf9f7bf7dfef3ffe5ff7fffdfed6ffffffeff7bffdfdf3ffedfffbffbadfbdfffffed77bbffa5feff3ff6fdbfd6dffff36df79fefbdfffbfdff7fbffffbb6f7df7ebfcdffff4bfdf7ffbffffdffb7, 0xe2efe2e5e2dce2d4e2cce2c0e2b5e2ace2a3e299e28de285e27ee276e26ae261e259e250e248e241e232e22ce223e21ce215e20ee205e1fae1f2e1ece1e1e1d8e1cfe1c5e1bbe1b0e1a7e1a1e19ae18fe180e178e16de164e15ce14fe146e13be130e12ae11ee118e112e109e103e0f8e0efe0eae0e0e0d5e0cae0bfe0b7e0abe0a5)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def mask87 : PLift (composite primes 13 356352 4096 = page87.1) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def counts87 : PLift (valid page87) := ⟨by decide +kernel⟩
private theorem good87 : Good 356352 page87 := buildPage primes_prime primes_complete (by decide) (by exact good86.2.trans (by decide +kernel)) mask87.down counts87.down
private def pages : Array Page := #[page0,page1,page2,page3,page4,page5,page6,page7,page8,page9,page10,page11,page12,page13,page14,page15,page16,page17,page18,page19,page20,page21,page22,page23,page24,page25,page26,page27,page28,page29,page30,page31,page32,page33,page34,page35,page36,page37,page38,page39,page40,page41,page42,page43,page44,page45,page46,page47,page48,page49,page50,page51,page52,page53,page54,page55,page56,page57,page58,page59,page60,page61,page62,page63,page64,page65,page66,page67,page68,page69,page70,page71,page72,page73,page74,page75,page76,page77,page78,page79,page80,page81,page82,page83,page84,page85,page86,page87]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem goodPages : TablesOK pages 88 := by
  intro j hj
  by_cases h : j < 44
  · by_cases h : j < 22
    · by_cases h : j < 11
      · by_cases h : j < 5
        · by_cases h : j < 2
          · by_cases h : j < 1
            · have e : j = 0 := by omega
              subst j
              exact good0
            · have e : j = 1 := by omega
              subst j
              exact good1
          · by_cases h : j < 3
            · have e : j = 2 := by omega
              subst j
              exact good2
            · by_cases h : j < 4
              · have e : j = 3 := by omega
                subst j
                exact good3
              · have e : j = 4 := by omega
                subst j
                exact good4
        · by_cases h : j < 8
          · by_cases h : j < 6
            · have e : j = 5 := by omega
              subst j
              exact good5
            · by_cases h : j < 7
              · have e : j = 6 := by omega
                subst j
                exact good6
              · have e : j = 7 := by omega
                subst j
                exact good7
          · by_cases h : j < 9
            · have e : j = 8 := by omega
              subst j
              exact good8
            · by_cases h : j < 10
              · have e : j = 9 := by omega
                subst j
                exact good9
              · have e : j = 10 := by omega
                subst j
                exact good10
      · by_cases h : j < 16
        · by_cases h : j < 13
          · by_cases h : j < 12
            · have e : j = 11 := by omega
              subst j
              exact good11
            · have e : j = 12 := by omega
              subst j
              exact good12
          · by_cases h : j < 14
            · have e : j = 13 := by omega
              subst j
              exact good13
            · by_cases h : j < 15
              · have e : j = 14 := by omega
                subst j
                exact good14
              · have e : j = 15 := by omega
                subst j
                exact good15
        · by_cases h : j < 19
          · by_cases h : j < 17
            · have e : j = 16 := by omega
              subst j
              exact good16
            · by_cases h : j < 18
              · have e : j = 17 := by omega
                subst j
                exact good17
              · have e : j = 18 := by omega
                subst j
                exact good18
          · by_cases h : j < 20
            · have e : j = 19 := by omega
              subst j
              exact good19
            · by_cases h : j < 21
              · have e : j = 20 := by omega
                subst j
                exact good20
              · have e : j = 21 := by omega
                subst j
                exact good21
    · by_cases h : j < 33
      · by_cases h : j < 27
        · by_cases h : j < 24
          · by_cases h : j < 23
            · have e : j = 22 := by omega
              subst j
              exact good22
            · have e : j = 23 := by omega
              subst j
              exact good23
          · by_cases h : j < 25
            · have e : j = 24 := by omega
              subst j
              exact good24
            · by_cases h : j < 26
              · have e : j = 25 := by omega
                subst j
                exact good25
              · have e : j = 26 := by omega
                subst j
                exact good26
        · by_cases h : j < 30
          · by_cases h : j < 28
            · have e : j = 27 := by omega
              subst j
              exact good27
            · by_cases h : j < 29
              · have e : j = 28 := by omega
                subst j
                exact good28
              · have e : j = 29 := by omega
                subst j
                exact good29
          · by_cases h : j < 31
            · have e : j = 30 := by omega
              subst j
              exact good30
            · by_cases h : j < 32
              · have e : j = 31 := by omega
                subst j
                exact good31
              · have e : j = 32 := by omega
                subst j
                exact good32
      · by_cases h : j < 38
        · by_cases h : j < 35
          · by_cases h : j < 34
            · have e : j = 33 := by omega
              subst j
              exact good33
            · have e : j = 34 := by omega
              subst j
              exact good34
          · by_cases h : j < 36
            · have e : j = 35 := by omega
              subst j
              exact good35
            · by_cases h : j < 37
              · have e : j = 36 := by omega
                subst j
                exact good36
              · have e : j = 37 := by omega
                subst j
                exact good37
        · by_cases h : j < 41
          · by_cases h : j < 39
            · have e : j = 38 := by omega
              subst j
              exact good38
            · by_cases h : j < 40
              · have e : j = 39 := by omega
                subst j
                exact good39
              · have e : j = 40 := by omega
                subst j
                exact good40
          · by_cases h : j < 42
            · have e : j = 41 := by omega
              subst j
              exact good41
            · by_cases h : j < 43
              · have e : j = 42 := by omega
                subst j
                exact good42
              · have e : j = 43 := by omega
                subst j
                exact good43
  · by_cases h : j < 66
    · by_cases h : j < 55
      · by_cases h : j < 49
        · by_cases h : j < 46
          · by_cases h : j < 45
            · have e : j = 44 := by omega
              subst j
              exact good44
            · have e : j = 45 := by omega
              subst j
              exact good45
          · by_cases h : j < 47
            · have e : j = 46 := by omega
              subst j
              exact good46
            · by_cases h : j < 48
              · have e : j = 47 := by omega
                subst j
                exact good47
              · have e : j = 48 := by omega
                subst j
                exact good48
        · by_cases h : j < 52
          · by_cases h : j < 50
            · have e : j = 49 := by omega
              subst j
              exact good49
            · by_cases h : j < 51
              · have e : j = 50 := by omega
                subst j
                exact good50
              · have e : j = 51 := by omega
                subst j
                exact good51
          · by_cases h : j < 53
            · have e : j = 52 := by omega
              subst j
              exact good52
            · by_cases h : j < 54
              · have e : j = 53 := by omega
                subst j
                exact good53
              · have e : j = 54 := by omega
                subst j
                exact good54
      · by_cases h : j < 60
        · by_cases h : j < 57
          · by_cases h : j < 56
            · have e : j = 55 := by omega
              subst j
              exact good55
            · have e : j = 56 := by omega
              subst j
              exact good56
          · by_cases h : j < 58
            · have e : j = 57 := by omega
              subst j
              exact good57
            · by_cases h : j < 59
              · have e : j = 58 := by omega
                subst j
                exact good58
              · have e : j = 59 := by omega
                subst j
                exact good59
        · by_cases h : j < 63
          · by_cases h : j < 61
            · have e : j = 60 := by omega
              subst j
              exact good60
            · by_cases h : j < 62
              · have e : j = 61 := by omega
                subst j
                exact good61
              · have e : j = 62 := by omega
                subst j
                exact good62
          · by_cases h : j < 64
            · have e : j = 63 := by omega
              subst j
              exact good63
            · by_cases h : j < 65
              · have e : j = 64 := by omega
                subst j
                exact good64
              · have e : j = 65 := by omega
                subst j
                exact good65
    · by_cases h : j < 77
      · by_cases h : j < 71
        · by_cases h : j < 68
          · by_cases h : j < 67
            · have e : j = 66 := by omega
              subst j
              exact good66
            · have e : j = 67 := by omega
              subst j
              exact good67
          · by_cases h : j < 69
            · have e : j = 68 := by omega
              subst j
              exact good68
            · by_cases h : j < 70
              · have e : j = 69 := by omega
                subst j
                exact good69
              · have e : j = 70 := by omega
                subst j
                exact good70
        · by_cases h : j < 74
          · by_cases h : j < 72
            · have e : j = 71 := by omega
              subst j
              exact good71
            · by_cases h : j < 73
              · have e : j = 72 := by omega
                subst j
                exact good72
              · have e : j = 73 := by omega
                subst j
                exact good73
          · by_cases h : j < 75
            · have e : j = 74 := by omega
              subst j
              exact good74
            · by_cases h : j < 76
              · have e : j = 75 := by omega
                subst j
                exact good75
              · have e : j = 76 := by omega
                subst j
                exact good76
      · by_cases h : j < 82
        · by_cases h : j < 79
          · by_cases h : j < 78
            · have e : j = 77 := by omega
              subst j
              exact good77
            · have e : j = 78 := by omega
              subst j
              exact good78
          · by_cases h : j < 80
            · have e : j = 79 := by omega
              subst j
              exact good79
            · by_cases h : j < 81
              · have e : j = 80 := by omega
                subst j
                exact good80
              · have e : j = 81 := by omega
                subst j
                exact good81
        · by_cases h : j < 85
          · by_cases h : j < 83
            · have e : j = 82 := by omega
              subst j
              exact good82
            · by_cases h : j < 84
              · have e : j = 83 := by omega
                subst j
                exact good83
              · have e : j = 84 := by omega
                subst j
                exact good84
          · by_cases h : j < 86
            · have e : j = 85 := by omega
              subst j
              exact good85
            · by_cases h : j < 87
              · have e : j = 86 := by omega
                subst j
                exact good86
              · have e : j = 87 := by omega
                subst j
                exact good87
private def rank2 : PLift (checkRank pages 88 2 3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked2 : PLift (walk pages 88 2 3 0 0x1002 2 = true) := ⟨by decide +kernel⟩
private theorem all2 : ∀ r < 2, GoodResidue 2 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank2.down) checked2.down r (Nat.zero_le _) hr
private def rank3 : PLift (checkRank pages 88 3 5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked3 : PLift (walk pages 88 3 5 0 0x1003002 3 = true) := ⟨by decide +kernel⟩
private theorem all3 : ∀ r < 3, GoodResidue 3 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank3.down) checked3.down r (Nat.zero_le _) hr
private def rank4 : PLift (checkRank pages 88 4 7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked4 : PLift (walk pages 88 4 7 0 0x8001003002 4 = true) := ⟨by decide +kernel⟩
private theorem all4 : ∀ r < 4, GoodResidue 4 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank4.down) checked4.down r (Nat.zero_le _) hr
private def rank5 : PLift (checkRank pages 88 5 11 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked5 : PLift (walk pages 88 5 11 0 0x2001008003006 5 = true) := ⟨by decide +kernel⟩
private theorem all5 : ∀ r < 5, GoodResidue 5 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank5.down) checked5.down r (Nat.zero_le _) hr
private def rank6 : PLift (checkRank pages 88 6 13 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked6 : PLift (walk pages 88 6 13 0 0x200500100c00300b 6 = true) := ⟨by decide +kernel⟩
private theorem all6 : ∀ r < 6, GoodResidue 6 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank6.down) checked6.down r (Nat.zero_le _) hr
private def rank7 : PLift (checkRank pages 88 7 17 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked7 : PLift (walk pages 88 7 17 0 0x200a00100d00400300b 7 = true) := ⟨by decide +kernel⟩
private theorem all7 : ∀ r < 7, GoodResidue 7 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank7.down) checked7.down r (Nat.zero_le _) hr
private def rank8 : PLift (checkRank pages 88 8 19 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked8 : PLift (walk pages 88 8 19 0 0x600200e001004008003007 8 = true) := ⟨by decide +kernel⟩
private theorem all8 : ∀ r < 8, GoodResidue 8 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank8.down) checked8.down r (Nat.zero_le _) hr
private def rank9 : PLift (checkRank pages 88 9 23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked9 : PLift (walk pages 88 9 23 0 0x1b00200a00500100d00400c003 9 = true) := ⟨by decide +kernel⟩
private theorem all9 : ∀ r < 9, GoodResidue 9 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank9.down) checked9.down r (Nat.zero_le _) hr
private def rank10 : PLift (checkRank pages 88 10 29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked10 : PLift (walk pages 88 10 29 0 0x700200601400500101900400d003 10 = true) := ⟨by decide +kernel⟩
private theorem all10 : ∀ r < 10, GoodResidue 10 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank10.down) checked10.down r (Nat.zero_le _) hr
private def rank11 : PLift (checkRank pages 88 11 31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked11 : PLift (walk pages 88 11 31 0 0x7011002006015001020004013008003 11 = true) := ⟨by decide +kernel⟩
private theorem all11 : ∀ r < 11, GoodResidue 11 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank11.down) checked11.down r (Nat.zero_le _) hr
private def rank12 : PLift (checkRank pages 88 12 37 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked12 : PLift (walk pages 88 12 37 0 0x300c00200601000a001009004019013008 12 = true) := ⟨by decide +kernel⟩
private theorem all12 : ∀ r < 12, GoodResidue 12 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank12.down) checked12.down r (Nat.zero_le _) hr
private def rank13 : PLift (checkRank pages 88 13 41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked13 : PLift (walk pages 88 13 41 0 0x300700c00200601000100500900e00400800d 13 = true) := ⟨by decide +kernel⟩
private theorem all13 : ∀ r < 13, GoodResidue 13 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank13.down) checked13.down r (Nat.zero_le _) hr
private def rank14 : PLift (checkRank pages 88 14 43 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked14 : PLift (walk pages 88 14 43 0 0x301200701700200b01600100500f01400400800d 14 = true) := ⟨by decide +kernel⟩
private theorem all14 : ∀ r < 14, GoodResidue 14 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank14.down) checked14.down r (Nat.zero_le _) hr
private def rank15 : PLift (checkRank pages 88 15 47 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked15 : PLift (walk pages 88 15 47 0 0x305e00700c00200600b01000100a01b00f00400e008 15 = true) := ⟨by decide +kernel⟩
private theorem all15 : ∀ r < 15, GoodResidue 15 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank15.down) checked15.down r (Nat.zero_le _) hr
private def rank16 : PLift (checkRank pages 88 16 53 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked16 : PLift (walk pages 88 16 53 0 0x300d00701800201101700602900100a00f01500402000e 16 = true) := ⟨by decide +kernel⟩
private theorem all16 : ∀ r < 16, GoodResidue 16 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank16.down) checked16.down r (Nat.zero_le _) hr
private def rank17 : PLift (checkRank pages 88 17 59 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked17 : PLift (walk pages 88 17 59 0 0x2d00301900700c00201100600b00100500a02200f00402e00e 17 = true) := ⟨by decide +kernel⟩
private theorem all17 : ∀ r < 17, GoodResidue 17 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank17.down) checked17.down r (Nat.zero_le _) hr
private def rank18 : PLift (checkRank pages 88 18 61 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked18 : PLift (walk pages 88 18 61 0 0x4300300d01302500700200600b01100100500a02900f00400900e 18 = true) := ⟨by decide +kernel⟩
private theorem all18 : ∀ r < 18, GoodResidue 18 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank18.down) checked18.down r (Nat.zero_le _) hr
private def rank19 : PLift (checkRank pages 88 19 67 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked19 : PLift (walk pages 88 19 67 0 0xe00800300d02600700200602401100102301d00500a022004009021 19 = true) := ⟨by decide +kernel⟩
private theorem all19 : ∀ r < 19, GoodResidue 19 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank19.down) checked19.down r (Nat.zero_le _) hr
private def rank20 : PLift (checkRank pages 88 20 71 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked20 : PLift (walk pages 88 20 71 0 0xe01400303c00d00703b00202500601e00100b00a005037022004009021 20 = true) := ⟨by decide +kernel⟩
private theorem all20 : ∀ r < 20, GoodResidue 20 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank20.down) checked20.down r (Nat.zero_le _) hr
private def rank21 : PLift (checkRank pages 88 21 73 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked21 : PLift (walk pages 88 21 73 0 0xe01b00304b00d01303400200c01202c00600102400501600a04d004015009 21 = true) := ⟨by decide +kernel⟩
private theorem all21 : ∀ r < 21, GoodResidue 21 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank21.down) checked21.down r (Nat.zero_le _) hr
private def rank22 : PLift (checkRank pages 88 22 79 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked22 : PLift (walk pages 88 22 79 0 0x3701b00e00300d02002e00201900c01200600b00100502401d01000a01c00400f 22 = true) := ⟨by decide +kernel⟩
private theorem all22 : ∀ r < 22, GoodResidue 22 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank22.down) checked22.down r (Nat.zero_le _) hr
private def rank23 : PLift (checkRank pages 88 23 83 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked23 : PLift (walk pages 88 23 83 0 0xf03700e00305403e00d01300201900c01200600100b00501d02b00a04001c004009 23 = true) := ⟨by decide +kernel⟩
private theorem all23 : ∀ r < 23, GoodResidue 23 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank23.down) checked23.down r (Nat.zero_le _) hr
private def rank24 : PLift (checkRank pages 88 24 89 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked24 : PLift (walk pages 88 24 89 0 0x901b02200300801a02e00d00202700c01f01200600100b01100501700a01602301c004 24 = true) := ⟨by decide +kernel⟩
private theorem all24 : ∀ r < 24, GoodResidue 24 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank24.down) checked24.down r (Nat.zero_le _) hr
private def rank25 : PLift (checkRank pages 88 25 97 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked25 : PLift (walk pages 88 25 97 0 0xf00901b00300e03e01a03600d00201902d00c02600600100b01104900502400a058016004 25 = true) := ⟨by decide +kernel⟩
private theorem all25 : ∀ r < 25, GoodResidue 25 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank25.down) checked25.down r (Nat.zero_le _) hr
private def rank26 : PLift (checkRank pages 88 26 101 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked26 : PLift (walk pages 88 26 101 0 0x904f02201500300801401a02f00700201901200c04300600103301102500501700a01000402a 26 = true) := ⟨by decide +kernel⟩
private theorem all26 : ∀ r < 26, GoodResidue 26 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank26.down) checked26.down r (Nat.zero_le _) hr
private def rank27 : PLift (checkRank pages 88 27 103 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked27 : PLift (walk pages 88 27 103 0 0x900f03802900301b00802101405500200701903c00c01200600100b01101700503300a010004016 27 = true) := ⟨by decide +kernel⟩
private theorem all27 : ∀ r < 27, GoodResidue 27 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank27.down) checked27.down r (Nat.zero_le _) hr
private def rank28 : PLift (checkRank pages 88 28 107 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked28 : PLift (walk pages 88 28 107 0 0x7100900f05700303f00e00802801401a00201302001901200601f00105300b00501704a00a010004016 28 = true) := ⟨by decide +kernel⟩
private theorem all28 : ∀ r < 28, GoodResidue 28 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank28.down) checked28.down r (Nat.zero_le _) hr
private def rank29 : PLift (checkRank pages 88 29 109 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked29 : PLift (walk pages 88 29 109 0 0x1603900901c01500304000803101403000700202701303d01900600101800b01102500505200a02c00402b 29 = true) := ⟨by decide +kernel⟩
private theorem all29 : ∀ r < 29, GoodResidue 29 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank29.down) checked29.down r (Nat.zero_le _) hr
private def rank30 : PLift (checkRank pages 88 30 113 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked30 : PLift (walk pages 88 30 113 0 0x2b09b00901c02a00303800800e01b01403000200705d01302f00c00600101201801100b00501705a00a033004 30 = true) := ⟨by decide +kernel⟩
private theorem all30 : ∀ r < 30, GoodResidue 30 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank30.down) checked30.down r (Nat.zero_le _) hr
private def rank31 : PLift (checkRank pages 88 31 127 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked31 : PLift (walk pages 88 31 127 0 0x407200903201c01500303100801404002900200d00701a01301902000105501201801f00b00502d01703b00a024 31 = true) := ⟨by decide +kernel⟩
private theorem all31 : ∀ r < 31, GoodResidue 31 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank31.down) checked31.down r (Nat.zero_le _) hr
private def rank32 : PLift (checkRank pages 88 32 131 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked32 : PLift (walk pages 88 32 131 0 0x401600900f02301c01500303100802205701400201a00701306703600c00107501203501800b00501108d00a010063 32 = true) := ⟨by decide +kernel⟩
private theorem all32 : ∀ r < 32, GoodResidue 32 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank32.down) checked32.down r (Nat.zero_le _) hr
private def rank33 : PLift (checkRank pages 88 33 137 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked33 : PLift (walk pages 88 33 137 0 0x403b01d00900f04101500303100801b01405702900200700d0130b202f00600102701203501f00b00502d01101701e00a 33 = true) := ⟨by decide +kernel⟩
private theorem all33 : ∀ r < 33, GoodResidue 33 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank33.down) checked33.down r (Nat.zero_le _) hr
private def rank34 : PLift (checkRank pages 88 34 139 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked34 : PLift (walk pages 88 34 139 0 0x4b00408401600f00904900301500800e07101401b00204700708001305602800600101901202e01f00b00501102d03401700a 34 = true) := ⟨by decide +kernel⟩
private theorem all34 : ∀ r < 34, GoodResidue 34 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank34.down) checked34.down r (Nat.zero_le _) hr
private def rank35 : PLift (checkRank pages 88 35 149 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked35 : PLift (walk pages 88 35 149 0 0x407c01001600900f03a00304a01500800e02a03901400200700d01301a02f03702000101901202702600b00505401103c01e00a 35 = true) := ⟨by decide +kernel⟩
private theorem all35 : ∀ r < 35, GoodResidue 35 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank35.down) checked35.down r (Nat.zero_le _) hr
private def rank36 : PLift (checkRank pages 88 36 151 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked36 : PLift (walk pages 88 36 151 0 0x640040100b001d00908d00300f03200800e08303103900200d00702901302101a04e02800101209104602e01800502d01105402500a 36 = true) := ⟨by decide +kernel⟩
private theorem all36 : ∀ r < 36, GoodResidue 36 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank36.down) checked36.down r (Nat.zero_le _) hr
private def rank37 : PLift (checkRank pages 88 37 157 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked37 : PLift (walk pages 88 37 157 0 0xa01700401001d03b00900302b00f01500803200e05100201402200704003801301a09b00102800601903e02e01800501f01102d01e026 37 = true) := ⟨by decide +kernel⟩
private theorem all37 : ∀ r < 37, GoodResidue 37 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank37.down) checked37.down r (Nat.zero_le _) hr
private def rank38 : PLift (checkRank pages 88 38 163 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked38 : PLift (walk pages 88 38 163 0 0xa00401003c04b01d01600302400f01c04201500800e02a00201404800702906003001304f00100601201902003e02703600501103d02d026 38 = true) := ⟨by decide +kernel⟩
private theorem all38 : ∀ r < 38, GoodResidue 38 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank38.down) checked38.down r (Nat.zero_le _) hr
private def rank39 : PLift (checkRank pages 88 39 167 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked39 : PLift (walk pages 88 39 167 0 0xa01700408703401d04400900302b00f02401c00801502300e00201400700d02904003801300c00104f05701201904e02700500b06601803d026 39 = true) := ⟨by decide +kernel⟩
private theorem all39 : ∀ r < 39, GoodResidue 39 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank39.down) checked39.down r (Nat.zero_le _) hr
private def rank40 : PLift (checkRank pages 88 40 173 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked40 : PLift (walk pages 88 40 173 0 0x3500a00401e01002c02500901600300f02401c0080b003a02a00209501b00703900d0a601a01303000102807902f01202000500b04e01101803d026 40 = true) := ⟨by decide +kernel⟩
private theorem all40 : ∀ r < 40, GoodResidue 40 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank40.down) checked40.down r (Nat.zero_le _) hr
private def rank41 : PLift (checkRank pages 88 41 179 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked41 : PLift (walk pages 88 41 179 0 0x2600a00401002d02503402c00901600303302405301500803a00e00201b00704901400d02201a01300100604703002001901202f00506709201104e01f 41 = true) := ⟨by decide +kernel⟩
private theorem all41 : ∀ r < 41, GoodResidue 41 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank41.down) checked41.down r (Nat.zero_le _) hr
private def rank42 : PLift (checkRank pages 88 42 181 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked42 : PLift (walk pages 88 42 181 0 0x4502600402d01001702507f03400901600303306402b01500803a00202301b00705204905900d02201a00100602109404701901205700b00507801f011018 42 = true) := ⟨by decide +kernel⟩
private theorem all42 : ∀ r < 42, GoodResidue 42 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank42.down) checked42.down r (Nat.zero_le _) hr
private def rank43 : PLift (checkRank pages 88 43 191 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked43 : PLift (walk pages 88 43 191 0 0x3e05e02e00401001706e02505d00902c00303407502407e03300800e00207402a01400705202200d01a00103800600c03002801203f03700b00505f01f018011 43 = true) := ⟨by decide +kernel⟩
private theorem all43 : ∀ r < 43, GoodResidue 43 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank43.down) checked43.down r (Nat.zero_le _) hr
private def rank44 : PLift (checkRank pages 88 44 193 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked44 : PLift (walk pages 88 44 193 0 0x2601f00a00401e01001703502d06e00900301602401d04306400801500e00202307d05200702200d03902900101300600c02107b01903701204700b005020018011 44 = true) := ⟨by decide +kernel⟩
private theorem all44 : ∀ r < 44, GoodResidue 44 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank44.down) checked44.down r (Nat.zero_le _) hr
private def rank45 : PLift (checkRank pages 88 45 197 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked45 : PLift (walk pages 88 45 197 0 0x930b700a00403d01701001e02504d00901d00301604c02c0b40080330150020230b308600701401b04100d03900103100606102100c01904803701200b005047057011 45 = true) := ⟨by decide +kernel⟩
private theorem all45 : ∀ r < 45, GoodResidue 45 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank45.down) checked45.down r (Nat.zero_le _) hr
private def rank46 : PLift (checkRank pages 88 46 199 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked46 : PLift (walk pages 88 46 199 0 0x1105f02e00403d01f0170100bf01e04500900300f01602c02403b00804300e00205302b07d00701402a0a000d04100102900607302100c05003001201900502002701803e 46 = true) := ⟨by decide +kernel⟩
private theorem all46 : ∀ r < 46, GoodResidue 46 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank46.down) checked46.down r (Nat.zero_le _) hr
private def rank47 : PLift (checkRank pages 88 47 211 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked47 : PLift (walk pages 88 47 211 0 0x7101100a01f00402603d01003502d04d00900301600f05401d02c02400801c00e00204305303a07500701400d02200104100603901a04900c04002803001200500b0b904f018 47 = true) := ⟨by decide +kernel⟩
private theorem all47 : ∀ r < 47, GoodResidue 47 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank47.down) checked47.down r (Nat.zero_le _) hr
private def rank48 : PLift (checkRank pages 88 48 223 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked48 : PLift (walk pages 88 48 223 0 0x2f01801100a00404e0170a50100c002d01e00900301600f03402c01d00803303b00e00202304303203a00700d02a04200105a00601301a02100c06a04001202800500b02007a0c2 48 = true) := ⟨by decide +kernel⟩
private theorem all48 : ∀ r < 48, GoodResidue 48 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank48.down) checked48.down r (Nat.zero_le _) hr
private def rank49 : PLift (checkRank pages 88 49 227 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked49 : PLift (walk pages 88 49 227 0 0x2f01101809400403e0a601704e01006703d00902500301600f02c07702400801d00e00203301c02304301b00701400d02200103100605a01302100c03805903001200502802000b037 49 = true) := ⟨by decide +kernel⟩
private theorem all49 : ∀ r < 49, GoodResidue 49 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank49.down) checked49.down r (Nat.zero_le _) hr
private def rank50 : PLift (checkRank pages 88 50 229 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked50 : PLift (walk pages 88 50 229 0 0x5802f04700400a01f03602e09d02601007000906700301602500f06603c01d00802c01500202b03301c06d00703a00d01b02200108f03100601304900c05103007c10501200504000b050 50 = true) := ⟨by decide +kernel⟩
private theorem all50 : ∀ r < 50, GoodResidue 50 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank50.down) checked50.down r (Nat.zero_le _) hr
private def rank51 : PLift (checkRank pages 88 51 233 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked51 : PLift (walk pages 88 51 233 0 0x2f06101101800401f17a07106002e01701003e00900302d01600f04508905501d00801500200e06e03b05c01c00700d01402a01b00105b05201a00601300c02104103006210600504001900b 51 = true) := ⟨by decide +kernel⟩
private theorem all51 : ∀ r < 51, GoodResidue 51 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank51.down) checked51.down r (Nat.zero_le _) hr
private def rank52 : PLift (checkRank pages 88 52 239 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked52 : PLift (walk pages 88 52 239 0 0x3702f01109f01800400a08302e0b001001700901e06800305602d00f04d01d0e603400800201500e05401c0be06500701400d09903a00101b04a00603900c01a03102106b03805100501200b028 52 = true) := ⟨by decide +kernel⟩
private theorem all52 : ∀ r < 52, GoodResidue 52 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank52.down) checked52.down r (Nat.zero_le _) hr
private def rank53 : PLift (checkRank pages 88 53 241 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked53 : PLift (walk pages 88 53 241 0 0x2008403702f01100400a03604f02e08304601004e00900302d0a605601600f03401d00811600202c00e10201c03303b00704b00d07600103a01b00603204205200c01a02104905a01900506202800b 53 = true) := ⟨by decide +kernel⟩
private theorem all53 : ∀ r < 53, GoodResidue 53 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank53.down) checked53.down r (Nat.zero_le _) hr
private def rank54 : PLift (checkRank pages 88 54 251 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked54 : PLift (walk pages 88 54 251 0 0x2004806a03706101100402f00a08302e01001701e02600900302d0cb07901600f03401d00800201504400e01c0a409b05400706500d08800101b05303a00608700c06c05203901a02103100501201900b 54 = true) := ⟨by decide +kernel⟩
private theorem all54 : ∀ r < 54, GoodResidue 54 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank54.down) checked54.down r (Nat.zero_le _) hr
private def rank55 : PLift (checkRank pages 88 55 257 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked55 : PLift (walk pages 88 55 257 0 0x2004802804001802701100400a03f04703606901001700900305702d08b08200f01606700800205e04400e08002403c01c00702b01402300d00101b09a02a04200600c0c70a203101a02104900508f01200b 55 = true) := ⟨by decide +kernel⟩
private theorem all55 : ∀ r < 55, GoodResidue 55 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank55.down) checked55.down r (Nat.zero_le _) hr
private def rank56 : PLift (checkRank pages 88 56 263 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked56 : PLift (walk pages 88 56 263 0 0x5101902807306a05901100402700a02f03f09601005800900308c09504e03500f01d02507900800202c07805e00e06601c03300705d01404300d00103204b02a06d00604a00c03101a0750290390050490a100b 56 = true) := ⟨by decide +kernel⟩
private theorem all56 : ∀ r < 56, GoodResidue 56 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank56.down) checked56.down r (Nat.zero_le _) hr
private def rank57 : PLift (checkRank pages 88 57 269 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked57 : PLift (walk pages 88 57 269 0 0x740b304001904812505900401800a01f05804701701002600900303e04605709e03500f02501d00209403404d02c00e02404401c0070ad0f001400d0010d301b05c07600600c01303a03101a05200502909001200b 57 = true) := ⟨by decide +kernel⟩
private theorem all57 : ∀ r < 57, GoodResidue 57 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank57.down) checked57.down r (Nat.zero_le _) hr
private def rank58 : PLift (checkRank pages 88 58 271 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked58 : PLift (walk pages 88 58 271 0 0xb03001902806b06202000402f00a01801f02704701707201000303601e0570fd04e00f0350080160020450a604d02c00e06f03c09c00703302b02300d00105d01b03202a00601300c09a01a03111e029005052012039 58 = true) := ⟨by decide +kernel⟩
private theorem all58 : ∀ r < 58, GoodResidue 58 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank58.down) checked58.down r (Nat.zero_le _) hr
private def rank59 : PLift (checkRank pages 88 59 277 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked59 : PLift (walk pages 88 59 277 0 0x6307e01902806b02008f00401102f00a02701801f03704701007200309f01e03605700f01606800801d00202d0560af01500e02401c04400709c04c03300101403b01b02a00603201302200c08801a02906c00503901200b 59 = true) := ⟨by decide +kernel⟩
private theorem all59 : ∀ r < 59, GoodResidue 59 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank59.down) checked59.down r (Nat.zero_le _) hr
private def rank60 : PLift (checkRank pages 88 60 281 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked60 : PLift (walk pages 88 60 281 0 0x190870280be09006202000401102f00a01807302711204701f01000301700901e0360c501600f02d00803d00203507905600e01503401c02c00705e07806f00101403b07706e00609b03201300c03a01a09a02906400505b00b 60 = true) := ⟨by decide +kernel⟩
private theorem all60 : ∀ r < 60, GoodResidue 60 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank60.down) checked60.down r (Nat.zero_le _) hr
private def rank61 : PLift (checkRank pages 88 61 283 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked61 : PLift (walk pages 88 61 283 0 0xb05201903002806305a00401104000a01807302701f03703f02e00306900901703e01e04603600f06800803d00209505f07a04500e01502c01c00714a05500106600d01b04c04306e00603202a01300c01a0dc0760b6031005021 61 = true) := ⟨by decide +kernel⟩
private theorem all61 : ∀ r < 61, GoodResidue 61 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank61.down) checked61.down r (Nat.zero_le _) hr
private def rank62 : PLift (checkRank pages 88 62 293 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked62 : PLift (walk pages 88 62 293 0 0xb03905201902806309005a00400a0200180270620be05901f06a0100030470090260170d803e01e00f02d0080250020450350d600e02c1ef03c0070240790e900101402300d02b04303300605409200c01301a04209a053076005012 62 = true) := ⟨by decide +kernel⟩
private theorem all62 : ∀ r < 62, GoodResidue 62 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank62.down) checked62.down r (Nat.zero_le _) hr
private def rank63 : PLift (checkRank pages 88 63 307 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked63 : PLift (walk pages 88 63 307 0 0xb02902101907e05203004900402005100a06b0740270860f601f03715900302600905801e03604f03e00f00801605700201d03d01500e02c07007900702404d08200106f01400d01b02308a0060650e802200c03a03202a0d3005053012 63 = true) := ⟨by decide +kernel⟩
private theorem all63 : ∀ r < 63, GoodResidue 63 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank63.down) checked63.down r (Nat.zero_le _) hr
private def rank64 : PLift (checkRank pages 88 64 311 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked64 : PLift (walk pages 88 64 311 0 0x4a00b02905b0190e605206302800401104000a01806b06202705903f01000307c0090260470a001e04f05800f0080960020160eb07101d00e0150450560070940340cc00100d0f201405501b00604c0c206e12d00c01301a0320a40050b8053 64 = true) := ⟨by decide +kernel⟩
private theorem all64 : ∀ r < 64, GoodResidue 64 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank64.down) checked64.down r (Nat.zero_le _) hr
private def rank65 : PLift (checkRank pages 88 65 313 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked65 : PLift (walk pages 88 65 313 0 0x210f000b0290310ad0410ef06300403000a02001806211504802f08f01000301705000902602e04703e01e04f00f0960080020bc01d03d04e03500e04501500702401c03c00107900d0440a601b00603304c04302a00c05403a02201a0320050a4 65 = true) := ⟨by decide +kernel⟩
private theorem all65 : ∀ r < 65, GoodResidue 65 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank65.down) checked65.down r (Nat.zero_le _) hr
private def rank66 : PLift (checkRank pages 88 66 317 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked66 : PLift (walk pages 88 66 317 0 0x5c0ae01200b01908804a0c905b00401100a03801809904006b11505902f00303f09800906a05004702603605801e00f00800207b0a901d03d0f403500e02c0070c402403c01c00101400d04407002303300607806605d02a00c08102201a077032005 66 = true) := ⟨by decide +kernel⟩
private theorem all66 : ∀ r < 66, GoodResidue 66 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank66.down) checked66.down r (Nat.zero_le _) hr
private def rank67 : PLift (checkRank pages 88 67 331 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked67 : PLift (walk pages 88 67 331 0 0x5c0290fb00b01902103106404111700401100a02801804907e05a0c807400303701f00903f01707308e02e02601e03e00f06900204f02d07b03501d03d00e00702402c01505600103404d00d02b04405500601b04c06609302a04300c01301a03a077005 67 = true) := ⟨by decide +kernel⟩
private theorem all67 : ∀ r < 67, GoodResidue 67 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank67.down) checked67.down r (Nat.zero_le _) hr
private def rank68 : PLift (checkRank pages 88 68 337 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked68 : PLift (walk pages 88 68 337 0 0x650b804200b0de01905303906400402804100a01803009004904005a05107e00301002f0090170590ed07d05001e02600f01611400213206902d02503503d00e06800704501508300103400d04d07002b01402300601b03b04c05d01300c02203a01a04b005 68 = true) := ⟨by decide +kernel⟩
private theorem all68 : ∀ r < 68, GoodResidue 68 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank68.down) checked68.down r (Nat.zero_le _) hr
private def rank69 : PLift (checkRank pages 88 69 347 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked69 : PLift (walk pages 88 69 347 0 0x505c08900b0de03901904a13706400402807600a0dd0200180300ad0e504001000300903701706203f0db05007d14700f02e0a100200804f11502502d01d07208400e00701507102c00101c0bb00d07004d0140550060790a701b01300c02a08104301a05409c 69 = true) := ⟨by decide +kernel⟩
private theorem all69 : ∀ r < 69, GoodResidue 69 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank69.down) checked69.down r (Nat.zero_le _) hr
private def rank70 : PLift (checkRank pages 88 70 349 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked70 : PLift (walk pages 88 70 349 0 0x3206504b00b0120890210190a503100406d02810f00a05201809a16806305a02701000304800903702f05903f06b05001e00f02600203e00804f07c0ed01d06002500e04600701504e02c00102401c05f00d03c02301400601b03303b01300c06f02a043022078005 70 = true) := ⟨by decide +kernel⟩
private theorem all70 : ∀ r < 70, GoodResidue 70 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank70.down) checked70.down r (Nat.zero_le _) hr
private def rank71 : PLift (checkRank pages 88 71 353 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked71 : PLift (walk pages 88 71 353 0 0x8101a0e907800b04201202108000403911004a02800a0110520180380490a409a0270030dc01700901f03705906203f0a200f01e02e00201600803e06a0a104f12901d00e01500704e11400102403405f01c00d1580f502300601401b05e09403b05500c022066043005 71 = true) := ⟨by decide +kernel⟩
private theorem all71 : ∀ r < 71, GoodResidue 71 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank71.down) checked71.down r (Nat.zero_le _) hr
private def rank72 : PLift (checkRank pages 88 72 359 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked72 : PLift (walk pages 88 72 359 0 0x3201a03a1aa07800b08902902101900403107713702800a06402001812307603002705a00300905102f0170481cf09902608f01e00f04700200805803e07307c04f01d02502d00706903d0a000109603401c02c07a00d08c01400602b0b102301b00c05506701302a043005 72 = true) := ⟨by decide +kernel⟩
private theorem all72 : ∀ r < 72, GoodResidue 72 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank72.down) checked72.down r (Nat.zero_le _) hr
private def rank73 : PLift (checkRank pages 88 73 367 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked73 : PLift (walk pages 88 73 367 0 0x501a04303a01209300b02102905c0190040530770de01100a0410640180520300760910270030090f001701f02f0dc04805902600f05001e00200805803e07c07302501d00e03500701506900104e15b0bc01c02400d05601408c00613102302b08203b01b00c06701309402a 73 = true) := ⟨by decide +kernel⟩
private theorem all73 : ∀ r < 73, GoodResidue 73 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank73.down) checked73.down r (Nat.zero_le _) hr
private def rank74 : PLift (checkRank pages 88 74 373 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked74 : PLift (walk pages 88 74 373 0 0x502201a07801205400b02109d02903100401905303909c00a0110410200300180520880b70c100301001f01702f0370750c902600f0500160bf00200803604708502501d04f00e02d04600705700103d07207b04e01c02c00d08c00601403c0e204403300c0f503b0700eb0ba013 74 = true) := ⟨by decide +kernel⟩
private theorem all74 : ∀ r < 74, GoodResidue 74 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank74.down) checked74.down r (Nat.zero_le _) hr
private def rank75 : PLift (checkRank pages 88 75 379 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked75 : PLift (walk pages 88 75 379 0 0x502203201a08a03a00b0120210d60290310040420530770df00a0f201107f01804105206403800300901007e01706c05102f0900f000f03f06200200803602e14904706a0250e500e0b400701504600108403d02401c07208d00d02c00608303c07107a04d01b06700c08203b07004c 75 = true) := ⟨by decide +kernel⟩
private theorem all75 : ∀ r < 75, GoodResidue 75 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank75.down) checked75.down r (Nat.zero_le _) hr
private def rank76 : PLift (checkRank pages 88 76 383 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked76 : PLift (walk pages 88 76 383 0 0x50b104c02205d01a00b0cd01204b0d602102900406505303900a0d502002803001804103806d00300902701001f01704003706306c0b602600f00200801e03602e12b06202511700e06103501d00701500104602405706003401c00d04501400606803c05607a08c01b00c0a805503b013 76 = true) := ⟨by decide +kernel⟩
private theorem all76 : ∀ r < 76, GoodResidue 76 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank76.down) checked76.down r (Nat.zero_le _) hr
private def rank77 : PLift (checkRank pages 88 77 389 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked77 : PLift (walk pages 88 77 389 0 0x50d805511d01a03208100b03a01209406f04b00401902901100a03904a02002804103001803800307600914201f04902f01706c0372680480e700f00200802e0160500b51040dc02507c00e03e01501d0070010b409802401c05707200d03400601408d04d05602306803301b00c0bc013067 77 = true) := ⟨by decide +kernel⟩
private theorem all77 : ∀ r < 77, GoodResidue 77 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank77.down) checked77.down r (Nat.zero_le _) hr
private def rank78 : PLift (checkRank pages 88 78 397 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked78 : PLift (walk pages 88 78 397 0 0x503b05506701a02a02200b03a09e0cd0120ff0040210190ba01100a05c0390f402002804101800303807600901002705a01702f05107e09106c0750260020c901e01603f0500360860fa02500e01506101d0070010d10240a109803d01c00d0060140ed0b303c02304506801b02b03300c044013 78 = true) := ⟨by decide +kernel⟩
private theorem all78 : ∀ r < 78, GoodResidue 78 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank78.down) checked78.down r (Nat.zero_le _) hr
private def rank79 : PLift (checkRank pages 88 79 401 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked79 : PLift (walk pages 88 79 401 0 0x9600504407003201a04c00b0b104311d04b03a0040660b002101909400a06503904a06e0d601803000305203800901004902702f01705a09b03710609100200805901e0160360a306b1220e600e0860b601d0150010350460e502403d05706000d01c0060840451c50a002305601b02b00c01310b0cf 79 = true) := ⟨by decide +kernel⟩
private theorem all79 : ∀ r < 79, GoodResidue 79 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank79.down) checked79.down r (Nat.zero_le _) hr
private def rank80 : PLift (checkRank pages 88 80 409 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked80 : PLift (walk pages 88 80 409 0 0x17000502208c03b06702a01a00b03209e01205400408107801902109404200a0770110530200650180030890760930090100490400270c101709205103707500200f0080160a317505903607d07400e02505801d01500112103506a0460240c700d07b01c0060140720450aa02303c01b06807a00c02b013 80 = true) := ⟨by decide +kernel⟩
private theorem all80 : ∀ r < 80, GoodResidue 80 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank80.down) checked80.down r (Nat.zero_le _) hr
private def rank81 : PLift (checkRank pages 88 81 419 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked81 : PLift (walk pages 88 81 419 0 0x130050220960550cf01a00b03217b0ed01204303a00408b07801902909409d00a01105303906504a0030180f404107600905b0520b801f02f0400170750fc03700200f0b702602e01606203605904700e10503e01d01500109906110404615502400d0a101401c00607203404506902310c05f01b00c02b068 81 = true) := ⟨by decide +kernel⟩
private theorem all81 : ∀ r < 81, GoodResidue 81 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank81.down) checked81.down r (Nat.zero_le _) hr
private def rank82 : PLift (checkRank pages 88 82 421 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked82 : PLift (walk pages 88 82 421 0 0x130050680a909f02201a07903200b02a08201210a0f60040210290190310a708100a03901105306e0300030280180100410090381eb06d0490170270400b804800200801e0a416101609a03f07408703605004700e01d00700106104f0350730fa04600d0240140060340e50600aa04502308e05608400c03c033 82 = true) := ⟨by decide +kernel⟩
private theorem all82 : ∀ r < 82, GoodResidue 82 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank82.down) checked82.down r (Nat.zero_le _) hr
private def rank83 : PLift (checkRank pages 88 83 431 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked83 : PLift (walk pages 88 83 431 0 0x1307100506802204401a13405e00b0120790670430bb00405407809501900a0ce0a704209401105305c0c30030280100800090c204103805b0cc01702702f04011b00200f0fd01e04806301602603f09104703605000e02500101503e08607303504f06a04600d03d01c00604e0340a10690450230f904d03c00c0a0 83 = true) := ⟨by decide +kernel⟩
private theorem all83 : ∀ r < 83, GoodResidue 83 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank83.down) checked83.down r (Nat.zero_le _) hr
private def rank84 : PLift (checkRank pages 88 84 433 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked84 : PLift (walk pages 88 84 433 0 0x560130050440aa02208d04c01a03b00b0120700320670f700405401903a04b00a02904206609d01105303900301804a0650800090b90380520f402f0490170a50af00209200804003708804801e01607e03f09a03607400e01d00101505903e09904603506a04f00d01c00601411808503405704e06002303c09708e00c 84 = true) := ⟨by decide +kernel⟩
private theorem all84 : ∀ r < 84, GoodResidue 84 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank84.down) checked84.down r (Nat.zero_le _) hr
private def rank85 : PLift (checkRank pages 88 85 439 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked85 : PLift (walk pages 88 85 439 0 0x8e0bd00503307104d02203b0960b301a00b0320120430210040bb04b08c01903102900a0a80660110200530390030280301f70090650a60100380520fe0d601702702f00200803705100f0d501e0260630160b703f07409a00e01d0010b601507d09903e09004f00d06a07c00601403d08f0fa0e60450340230600b400c013 85 = true) := ⟨by decide +kernel⟩
private theorem all85 : ∀ r < 85, GoodResidue 85 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank85.down) checked85.down r (Nat.zero_le _) hr
private def rank86 : PLift (checkRank pages 88 86 443 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked86 : PLift (walk pages 88 86 443 0 0x3c08e0bd00503306804402214a08d03b00b01a05501204c0430040a901903a0cf00a0c502901104209e0200b100305301803900907704101008a0381b80d604901f02f01700200800f03705a0510fd0160260480630a403f07e00e0070010470150250de0ca03e07300d05801c02400602c01408f1be0d20340690600a100c013 86 = true) := ⟨by decide +kernel⟩
private theorem all86 : ∀ r < 86, GoodResidue 86 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank86.down) checked86.down r (Nat.zero_le _) hr
private def rank87 : PLift (checkRank pages 88 87 449 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked87 : PLift (walk pages 88 87 449 0 0x7b01300508e0d104403305f02205603b00b01a21201204c0830040210a903a01902900a06605404b0111290a802000301804a02803000921a04101008a09301f0270170d600200f0080920510890d503701601e06c02603f08807e00e00700109a01d01502d06207d0a300d03510501c00602401407c03d0340dd07204e0ab00c01b 87 = true) := ⟨by decide +kernel⟩
private theorem all87 : ∀ r < 87, GoodResidue 87 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank87.down) checked87.down r (Nat.zero_le _) hr
private def rank88 : PLift (checkRank pages 88 88 457 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked88 : PLift (walk pages 88 88 457 0 0x1302b00503c07b07103305604d04402201a00b0120d008d03200404c0210b203a12a02900a01104b06605d04202000309401808b13d0280090410b00a701001f09304901702f00200f00818e08904003705104801601e02e03f0b700e05000700101d10602d01509003e0ad03505800d01c0060140b502406118a08603d03409800c023 88 = true) := ⟨by decide +kernel⟩
private theorem all88 : ∀ r < 88, GoodResidue 88 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank88.down) checked88.down r (Nat.zero_le _) hr
private def rank89 : PLift (checkRank pages 88 89 461 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked89 : PLift (walk pages 88 89 461 0 0x450230050130b403c10d03304d09702201a00b08d01207a09600403204305e0210a900a01908c0110310a804b0c50200030540180d903004a0090a70530410100770d803801704900200f0080c30af1650920480fe02601605a06c0d603f00700113a06b04701d06201502503e10f04f00d03501c00615801402c08f16c03d05707c00c04e 89 = true) := ⟨by decide +kernel⟩
private theorem all89 : ∀ r < 89, GoodResidue 89 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank89.down) checked89.down r (Nat.zero_le _) hr
private def rank90 : PLift (checkRank pages 88 90 463 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked90 : PLift (walk pages 88 90 463 0 0xbf0720050230600c808e03c05603307106802200b08d03b07a00405503215f02105e0430a900a03a15401103104b05d0031680180820280bb09400917101006508101f0ba0930170020f502700800f09c07615b01e09203702601605a03f0ae00e00104708813001501d02d07403e21808709000d0350580060140240c003d08603408f07c00c 90 = true) := ⟨by decide +kernel⟩
private theorem all90 : ∀ r < 90, GoodResidue 90 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank90.down) checked90.down r (Nat.zero_le _) hr
private def rank91 : PLift (checkRank pages 88 91 467 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked91 : PLift (walk pages 88 91 467 0 0x1b0450980050230fa03c08504d07b03305602200b04402a08d0ef00403204c0bd07002109601900a0b203a0110310da0030200a80420180390e311500901005305c01f0a708a01700202f0ba06d00804900f05201e0370b908901613b02604805a03f00100e0f315a08801501d0590620b707403e00d0460d500601c01402c11a03d0c90fb03400c 91 = true) := ⟨by decide +kernel⟩
private theorem all91 : ∀ r < 91, GoodResidue 91 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank91.down) checked91.down r (Nat.zero_le _) hr
private def rank92 : PLift (checkRank pages 88 92 479 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked92 : PLift (walk pages 88 92 479 0 0x1b03416c00502309803c08e0c803304d0dc01a0a100b02a0120aa00403b04c03207a05504301900a0831fe01105408c03100306f0200420280180090b11150100300a701f0411670170020770ba04000809d00f06d01e0370cd07601606c02604805a00700105107f09103609b01505004703e07412500d09a08700603501c0140240e809903d00c086 92 = true) := ⟨by decide +kernel⟩
private theorem all92 : ∀ r < 92, GoodResidue 92 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank92.down) checked92.down r (Nat.zero_le _) hr
private def rank93 : PLift (checkRank pages 88 93 487 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked93 : PLift (walk pages 88 93 487 0 0x3404e00501b01302306002b0720b508e03301a00b0aa0120710970220040840ef0320a00550210e500a02901108313503a00307902004209502815400903901003004a0bb11501f04101700203810a00802f11404000f06d01e0890800160260b910800e00700108803621a01d0ae01509102505906203e05000d0cb0060b702401c02c01403d0730c000c 93 = true) := ⟨by decide +kernel⟩
private theorem all93 : ∀ r < 93, GoodResidue 93 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank93.down) checked93.down r (Nat.zero_le _) hr
private def rank94 : PLift (checkRank pages 88 94 491 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked94 : PLift (walk pages 88 94 491 0 0x730b60050ca03401302b0230a207207c03c03300b04d02a0680220120040710d208d0320f904c06701900a07001110d08300303112b05405d02009501800901003913406503004a01f01705c0020270380080520ba02f00f01e04005b0eb02601607605100e00700105a0c201d07f0360d602501502d04703e05000d07400603501402401c09005806103d00c 94 = true) := ⟨by decide +kernel⟩
private theorem all94 : ∀ r < 94, GoodResidue 94 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank94.down) checked94.down r (Nat.zero_le _) hr
private def rank95 : PLift (checkRank pages 88 95 499 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked95 : PLift (walk pages 88 95 499 0 0xc07d07300501b01302302b05703c04e0850ab07c00b08e04401205f00407103b07b0b40d203204c08d00a01102903a0bd00308303110d04b05402009f0180090950100391bd0300780e301f0940020cf0810080ec02f05204900f01e0c301608002603700e00704800106301d05a03607f18f02d01502504706b00d06207e0060cc12607401402c09a06104603d 95 = true) := ⟨by decide +kernel⟩
private theorem all95 : ∀ r < 95, GoodResidue 95 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank95.down) checked95.down r (Nat.zero_le _) hr
private def rank96 : PLift (checkRank pages 88 96 503 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked96 : PLift (walk pages 88 96 503 0 0x15900c0e80050340d401308f02b06003c04e08507c00b14e01a03301200404403b12d0d207b0320190430f900a04c02105503a0031750310b30c704202000905402806f01008210c03004a01f05c0020270170a700808104900f02f07701e05b09301608003710a18600700106c09203f01d05a0360150ea09b02d05003e00d05900603508701c0140df04602403d061 96 = true) := ⟨by decide +kernel⟩
private theorem all96 : ∀ r < 96, GoodResidue 96 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank96.down) checked96.down r (Nat.zero_le _) hr
private def rank97 : PLift (checkRank pages 88 97 509 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked97 : PLift (walk pages 88 97 509 0 0x6100c07d0340050e802301b0130450ac05703c17800b11a08503301a01200405602206804d07b0710190320b400a01102105e07a00303a0db0310a906604b0200090280d001012b0a803008b0f700201f05c02700808103800f04902f09401e05b0400160260b003700700102e00e05101d03f13203601507f05002d04707500d0d600601c10803507e01402407403d046 97 = true) := ⟨by decide +kernel⟩
private theorem all97 : ∀ r < 97, GoodResidue 97 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank97.down) checked97.down r (Nat.zero_le _) hr
private def rank98 : PLift (checkRank pages 88 98 521 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked98 : PLift (walk pages 88 98 521 0 0x9a06a00c0c100503407d0e80f20130d402b0600a211b00b14e03307201200402a04404d05603b0be08401907100a03201102906700307a04c0310700b313701800902005401008207906f03004104a00201f05301702700806e07800f02f08a04901e01605202606d0d800700103700e0eb06301d0b90d70250150360880c302d12704700601c0ae0cc0350c2014024061046 98 = true) := ⟨by decide +kernel⟩
private theorem all98 : ∀ r < 98, GoodResidue 98 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank98.down) checked98.down r (Nat.zero_le _) hr
private def rank99 : PLift (checkRank pages 88 99 523 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked99 : PLift (walk pages 88 99 523 0 0x4604f00c0580050ad03401301b02302b03c0990690ca0a200b0330c00f101a0040a104405f03b0c905610501907100a16c01106704300305507a08312207003100901802801006604b0bc03906f03000204101f04a01702700808100f0b102f1350a701e05205b0160260370070010a600e0480b901d03f15206c02501519103608802d00d00603e01c0a40d602407e01408702c 99 = true) := ⟨by decide +kernel⟩
private theorem all99 : ∀ r < 99, GoodResidue 99 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank99.down) checked99.down r (Nat.zero_le _) hr
private def rank100 : PLift (checkRank pages 88 100 541 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked100 : PLift (walk pages 88 100 541 0 0x2c09104f00c00511201b0340a30130230e80450900b600b03c11b0330ac07c00404d03b04402a11a18d05607b03200a0190110290b402100310e03a05507a0180700e50090420200100281a00a907900206f11709e01708b05c0080380ed0e306e02f17308a09d01e0640260160800010b00c400e11506301d05101502506c0af07603600d02d00605901c03e0cc06b0140350ae046 100 = true) := ⟨by decide +kernel⟩
private theorem all100 : ∀ r < 100, GoodResidue 100 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank100.down) checked100.down r (Nat.zero_le _) hr
private def rank101 : PLift (checkRank pages 88 101 547 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked101 : PLift (walk pages 88 101 547 0 0x4609102c04f00503d01b0df06a01302311202b04504e00b0de03c16e06903300401202202a04403b05f11005612f03200a0ab01901104c03a0030a01a105508301808d03100901002804203905409f08200214103006f0da01704105300803804a17f12b02f06e12001e04901602600100717e06d09300e16801d0c40510151e803606c00d1520af00606204701c03e05001406b0350ae 101 = true) := ⟨by decide +kernel⟩
private theorem all101 : ∀ r < 101, GoodResidue 101 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank101.down) checked101.down r (Nat.zero_le _) hr
private def rank102 : PLift (checkRank pages 88 102 557 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked102 : PLift (walk pages 88 102 557 0 0x9103502c00c00501b0fe04f0741120130d50ad04502b05700b14503c0de06903300401201a08f27e04405607203b06800a0bf01901108e02903a00306715705512301803108300902002804206603909f0540020790bd06f03001709500801f00f0a810207802f0bc06e19e01e01604000100703717302e00e09303f01d0150c402503613e00d09206c00602d03e01c0590a501402406b0d6 102 = true) := ⟨by decide +kernel⟩
private theorem all102 : ∀ r < 102, GoodResidue 102 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank102.down) checked102.down r (Nat.zero_le _) hr
private def rank103 : PLift (checkRank pages 88 103 563 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked103 : PLift (walk pages 88 103 563 0 0x1510d602c00c08700503d01b0a407414601303411219002b00b0a313b03c07307c00401a11b0120ca02a04d05614403b06800a0320f10110a10c900304c1ee03a0dc0670310180a00090100390280200660e50540020790bd03008201700802706500f03810d12107802f06e01e0b104000101600708007700e02e19d0d806d01506305102504803600d00606c03e10a02d01c050059024014035 103 = true) := ⟨by decide +kernel⟩
private theorem all103 : ∀ r < 103, GoodResidue 103 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank103.down) checked103.down r (Nat.zero_le _) hr
private def rank104 : PLift (checkRank pages 88 104 569 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked104 : PLift (walk pages 88 104 569 0 0x7e0b90e006b00c03d0050460f405802307407d01303406a02b09900b04503c07301a00403301214f02a08505f0ac03b00a10607203206801102900304304c05e0fb0dc03a07103101800901002003908305d0540700020d10a901708c00801f02700f0410380530ee07809e08b08102f0160010640070cf00e12b09d07708a02e09301d01503f02504807600600d11f0ba0d701c03e062024075014 104 = true) := ⟨by decide +kernel⟩
private theorem all104 : ∀ r < 104, GoodResidue 104 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank104.down) checked104.down r (Nat.zero_le _) hr
private def rank105 : PLift (checkRank pages 88 105 571 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked105 : PLift (walk pages 88 105 571 0 0x350470f50a500c00502c06b01b05809a0230740130b80e906a02b00b09003c01a04e0040120220330d406902a04410705600a04d03b13a0320110030430bf05e04c0a103a13907114d00908d01009608304202805403900203007001718c00804a01f00f0410530da06f0650a818008b02f01600101e00706418a00e07709d02e08a08001d05a03f0150360c405100600d02d09206c01c0e10140240c3 105 = true) := ⟨by decide +kernel⟩
private theorem all105 : ∀ r < 105, GoodResidue 105 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank105.down) checked105.down r (Nat.zero_le _) hr
private def rank106 : PLift (checkRank pages 88 106 577 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked106 : PLift (walk pages 88 106 577 0 0x240a51be03502c13300501b0cc03d06102301303407d0a40f408702b00b06a01a05700423d01202207c13b03302a08f1d004400a03b07b0720110030190210290ab04308403a04c0e600903101808d0100420280e50540020d103903001708c10e00802700f03809f05307822206506f02f09408b00101600708100e0520b106419f0a70bb02e01d04801503f0360b000600d0ec09202d08901c03e014062 106 = true) := ⟨by decide +kernel⟩
private theorem all106 : ∀ r < 106, GoodResidue 106 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank106.down) checked106.down r (Nat.zero_le _) hr
private def rank107 : PLift (checkRank pages 88 107 587 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked107 : PLift (walk pages 88 107 587 0 0x2403507505015d00c02c00517201b0ae0610130460340a407419007d02b00b03c15101a0040220730120f324908602a0ca00a03b04d0560b61260720030210680ab0290bf04304c03a07a05e00901801002004205d0830be00203920f0b401710408c00808200f05c04109f0380e402f06508b27100108101e00700e0520cf07706414006e08a0c502e01d01505a19307600603600d02d08909c0ba047014134 107 = true) := ⟨by decide +kernel⟩
private theorem all107 : ∀ r < 107, GoodResidue 107 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank107.down) checked107.down r (Nat.zero_le _) hr
private def rank108 : PLift (checkRank pages 88 108 593 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked108 : PLift (walk pages 88 108 593 0 0x3e02403506c05000c14802c00509101b03d04602301307404f0340a407d00b09001a03c0040fe04e02201207309908602a03b0ac00a04405601911c02100307b0320850290680430c903a0550090711fa0100670aa02004210f00203905d07901700811900f04110405c02720e04a03813707806502f00101608b00700e05216018a0b206408a0d902e25a12101d0150510060360630ce00d06d10109201c01409c 108 = true) := ⟨by decide +kernel⟩
private theorem all108 : ∀ r < 108, GoodResidue 108 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank108.down) checked108.down r (Nat.zero_le _) hr
private def rank109 : PLift (checkRank pages 88 109 599 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked109 : PLift (walk pages 88 109 599 0 0x2405903e00c0750350d706c00507e17301b04609b01302303404f11417202b00b0870570040f40600220450120c10a309907c02a03b00a05f01905604402100301108e07b02916f18403a04304c0090970710100180200280670d200210f03905409607000800f0660a902708c14205303804a02f06f0010650da00701e04000e12205203712c02e0640b20d90a701502503f0060510ed0b106300d08934609201c014 109 = true) := ⟨by decide +kernel⟩
private theorem all109 : ∀ r < 109, GoodResidue 109 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank109.down) checked109.down r (Nat.zero_le _) hr
private def rank110 : PLift (checkRank pages 88 110 601 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked110 : PLift (walk pages 88 110 601 0 0x8902401403e00c12a06c06200502c1c901b04601305816802304f1141de06b02b00b26d00404503c02207306a0120330b70a308600a02a07c01905604d15b0210030110ac08503a0290dd05e04314f00916f01007101802003102804200212503905d19809600803000f08306616d0c70410d103805307800102f08200704002601e00e0520490370bc02e0770640a701508a01d00608005110200d12b0630a60d802d01c 110 = true) := ⟨by decide +kernel⟩
private theorem all110 : ∀ r < 110, GoodResidue 110 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank110.down) checked110.down r (Nat.zero_le _) hr
private def rank111 : PLift (checkRank pages 88 111 607 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked111 : PLift (walk pages 88 111 607 0 0x8901c01405000c1010750f609c0050d712002c04601b0130231b40eb03406107400b0a400409001a04505702201217c04e06a0cb00a0c10b708f05601904403b0030320b60851500292550ac03a05500904c0710430180100b508407a12500203904205400821a01707000f07901f0270d10410c705303804a00106f02f00701e06500e0260a804903705209402e0bc10d0641220150060f805a04800d09306d07602d0d80a6 111 = true) := ⟨by decide +kernel⟩
private theorem all111 : ∀ r < 111, GoodResidue 111 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank111.down) checked111.down r (Nat.zero_le _) hr
private def rank112 : PLift (checkRank pages 88 112 613 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked112 : PLift (walk pages 88 112 613 0 0xa610101405903503e00c07f0750051e006212001b02c0cd01304606b03407400b06102b0f500401a07d03c05701203306a0600f407300a08607c08f01903b19c0f300303204d0a20ca0b60290f211c03a17a00906801003104c0b508d0a100202806707a0ab04b0080dc0b400f0830a00270790660c703804a1ae00101606f02f00707800e0da0d004005b03710309e06e02e0150640e40250060c500d09d03609302d076080063 112 = true) := ⟨by decide +kernel⟩
private theorem all112 : ∀ r < 112, GoodResidue 112 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank112.down) checked112.down r (Nat.zero_le _) hr
private def rank113 : PLift (checkRank pages 88 113 617 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked113 : PLift (walk pages 88 113 617 0 0x6317503e01401c0a604703500c00512007f02c0620130ec02303409b0d604f0af00b1330610040cc02b01a04501203c0220330730d500a06002a0c107c0190440df00301105f09903207228e08511202910700901805503101004c0840a102800209705403918406704b00804201700f01f0b418302706603804100104a01615802f00702600e07806504020e04903710319702e0810150770060250d903f00d03605118006d02d089 113 = true) := ⟨by decide +kernel⟩
private theorem all113 : ∀ r < 113, GoodResidue 113 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank113.down) checked113.down r (Nat.zero_le _) hr
private def rank114 : PLift (checkRank pages 88 114 619 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked114 : PLift (walk pages 88 114 619 0 0x800760a70140242010c404700c00503502c0e207f06201301b0c303402314904f05800b0af0870040d601a02b0f503c01202203306a09013200a0cb02a14701904403b0030110320720a219102905f1dd11200901803a0de02001004c0a107100207a0280ab09703905400804204b00f01f0be0fb0790380270dc05300104a1fa04101600701e08b00e02606507804903711906e01502e09e0bc00608a01d02500d03f0360b104802d1d7 114 = true) := ⟨by decide +kernel⟩
private theorem all114 : ∀ r < 114, GoodResidue 114 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank114.down) checked114.down r (Nat.zero_le _) hr
private def rank115 : PLift (checkRank pages 88 115 631 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked115 : PLift (walk pages 88 115 631 0 0x2d0bb01412101c03e0e30ce0a70050470b002c12007f0750e201302315f1000c304f03400b0910040a502b06101a21601203302205709a06a09008600a0cb0600190560a30030110690720e911d05f08502900904301812605502008e0100de0020310e80280bf07a04208d0080670e700f04b0171440790271af0aa03800112406f0661430410071e501e0260db0950370400491190bc01509e02e01d00600d06403f05a11804803606d156 115 = true) := ⟨by decide +kernel⟩
private theorem all115 : ∀ r < 115, GoodResidue 115 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank115.down) checked115.down r (Nat.zero_le _) hr
private def rank116 : PLift (checkRank pages 88 116 641 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked116 : PLift (walk pages 88 116 641 0 0x8009d02d01409320201c06317500500c0500a702c09c07f1600d801b0130a611604604f15400400b15f02b07418901a0121b403304e04505707309a00a07d06002a01911400317102104d01103208f08519202900913c04301803a02004c0310100021450840c90281070a104203900804b01f00f05d0c802708313a07908c00109605304101600706f01e12e0780370260521630db04906e04001510e01d00607700d0ef09406403f036048103 116 = true) := ⟨by decide +kernel⟩
private theorem all116 : ∀ r < 116, GoodResidue 116 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank116.down) checked116.down r (Nat.zero_le _) hr
private def rank117 : PLift (checkRank pages 88 117 643 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked117 : PLift (walk pages 88 117 643 0 0x1030800bb02d01401c10d03e0240ce00500c0350f707f02c1550880b001302301b06204f05800409b02b07e08715401a03c0120a502205703304504e06a00a08607309001900304403b02101106905607208f07c00905f0180ca0550c002006801000229a08402814613b1120bf0420d300801700f07007a03005d11102712f0a000116407903806600e00702f09f01e0821430260370950a905221001505b01d00607702e00d12205103603f274048 117 = true) := ⟨by decide +kernel⟩
private theorem all117 : ∀ r < 117, GoodResidue 117 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank117.down) checked117.down r (Nat.zero_le _) hr
private def rank118 : PLift (checkRank pages 88 118 647 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked118 : PLift (walk pages 88 118 647 0 0x1ad03f0480140ee07612c01c08905000503e00c0350c407f02c0ba0f707501301b08806200b03400409b07e0b902b15f01a09101206102225004e04503309a00a0ae15302a00301912801102104404d0b709906907c0090df05f08f01803a04301004c00203107108e07b05e02819c0e80080390bf10700f09707008305d0e70273440010c80380b404a00701600e08205c0bd02616d09f09503704001506e05b0490bc00615800d1040360510e40940da 118 = true) := ⟨by decide +kernel⟩
private theorem all118 : ∀ r < 118, GoodResidue 118 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank118.down) checked118.down r (Nat.zero_le _) hr
private def rank119 : PLift (checkRank pages 88 119 653 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked119 : PLift (walk pages 88 119 653 0 0x8a0da03f04801401c02408009d07600505000c03e1b706c06302c2190751020132f000b0a604609200403402b07e0f60b901213f08724502205706a04e03300a0f513e02a01900303b0600110ff03204405606907c0090ad1520290180df0ca03a0100550021e80980680e90280d408e1260080bf03905400f06709707008d07a12502700104105318500704a02f00e0820a005c0260e60c70bd04014405206503701506e0060e501d00d02509e036077051 119 = true) := ⟨by decide +kernel⟩
private theorem all119 : ∀ r < 119, GoodResidue 119 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank119.down) checked119.down r (Nat.zero_le _) hr
private def rank120 : PLift (checkRank pages 88 120 659 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked120 : PLift (walk pages 88 120 659 0 0x3f05101406d04808001c02d0c502400500c0760a708905006303e04702c14101301b07500b02308800403406b05809b02b0cd01201a0870220910a503c04503300a02a07d0eb00308601901102110a09004d0690320ea0f400908511301805f07203101000204304c0681ff08402808e05e0a20080fd03901f00f0300b506717b02707005d0010fc0c80380070aa09600e01606f02f08c0820260a01050520370490a906e02e00601d00d0fa0ef16d0250bc036 120 = true) := ⟨by decide +kernel⟩
private theorem all120 : ∀ r < 120, GoodResidue 120 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank120.down) checked120.down r (Nat.zero_le _) hr
private def rank121 : PLift (checkRank pages 88 121 661 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked121 : PLift (walk pages 88 121 661 0 0x14305103601406402d05a01c09e0c500500c0350a705006306c03e0760470130ed01b0e300b10204f07500403d06206b05802b18b07e01201a02203c04e0870d703300a19502a17f0030191b50eb01103b02106005603209919e0090ea02901813d03a0a300202004304c07b0e915c0b60281121710080171c803900f0970300671511650830c800105d0d311b14500703801e00e06615a06f05c0260c70e60400a005204903715901500600d01d08b0fa0250bc03f 121 = true) := ⟨by decide +kernel⟩
private theorem all121 : ∀ r < 121, GoodResidue 121 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank121.down) checked121.down r (Nat.zero_le _) hr
private def rank122 : PLift (checkRank pages 88 122 673 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked122 : PLift (walk pages 88 122 673 0 0xfa0360480b201406402d01c05a08000500c0bb19812203505006306c17704701305902c02301b00b03400404f0620ce04603d02b1200ec0c30120220a504e07403300a06a02a0eb13f0030190c207301110a09003b11e0320090e00b70290720180ff08503a00205502004303113214707b08407101700817105e08e01f00f0540420fd15b0e80830010a105d07013b0070be01600e02f0b41fd08206f0aa05c02610603704004901509500600d06e0d105b0251f009f 122 = true) := ⟨by decide +kernel⟩
private theorem all122 : ∀ r < 122, GoodResidue 122 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank122.down) checked122.down r (Nat.zero_le _) hr
private def rank123 : PLift (checkRank pages 88 123 677 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked123 : PLift (walk pages 88 123 677 0 0x13903f05104801402d20607708006d00505a00c10416203e0ee0b10350a718d06c07601301b0d91210340040a610206204f03d04607502b05801201a0221351010af00a03c06104505700302a0eb0111a002103b04d0730d60320090690290ea0e007c0b70180200020cb01004305f0550310e90b607b0080280170390300a201f00f13109718707a0830010bf2150a100703801604100e04a02f0f114502608208c05c0d20a01db03704014f0060b300d09f06e02510512e 123 = true) := ⟨by decide +kernel⟩
private theorem all123 : ∀ r < 123, GoodResidue 123 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank123.down) checked123.down r (Nat.zero_le _) hr
private def rank124 : PLift (checkRank pages 88 124 683 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked124 : PLift (walk pages 88 124 683 0 0x9f0d11390c601409404802d01c00506d00c0240d01b90c503e03517804706325401301b06c1220230ba1a20040e30340f806206b04605811602b01a0121760e202200a0a504e06110103c00302a0c20190110e102104d0ae03b04400905607c0290f50181530e00b700215d01003a0d503105f0680e91480080170fe08e0390841a801f00f0540e80fd0bf0010700ab08300701613001e00e02f0960e707906f0820260aa10605c0a004004900601d00d0bd0fb0c70811b0025 124 = true) := ⟨by decide +kernel⟩
private theorem all124 : ∀ r < 124, GoodResidue 124 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank124.down) checked124.down r (Nat.zero_le _) hr
private def rank125 : PLift (checkRank pages 88 125 691 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked125 : PLift (walk pages 88 125 691 0 0x2505b0d108b0f00360940140b214e0050bc0800ef02405a15703e0470350500c507601302c08905902312200428103d0340460920b006207e06b05801202b01a0330f700a04e06109103c00304502a07d01901113509b0210eb09000903206902904409a1001740180ad00203a10902007203106807b0550280080b60171de0a207100f01f04204b0300671b300107a0e802701600708302f00e04a0f20e71b211b07909602606f05c1700370d20650060150490780bd10508106e 125 = true) := ⟨by decide +kernel⟩
private theorem all125 : ∀ r < 125, GoodResidue 125 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank125.down) checked125.down r (Nat.zero_le _) hr
private def rank126 : PLift (checkRank pages 88 126 701 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked126 : PLift (walk pages 88 126 701 0 0x6e09f0a90c703f03604805102d0141da00506d15802405a08a09e0ef12303e01305002c10301b07f2f305900400b0cf04f03d0f803406207510206b02b01209c0d812111600a09103c0af04500306a07401108712a01915f0b813f0900090e106903b0441e102901809a0020100e013e0ad03a03104307b0280990cb00801713d0a200f19304b01f0710300d407a0010de0e80b500701603808d00e02f04a0410d30be0dd07913b02606f08c10608203700601d0400150e60bd078025 126 = true) := ⟨by decide +kernel⟩
private theorem all126 : ∀ r < 126, GoodResidue 126 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank126.down) checked126.down r (Nat.zero_le _) hr
private def rank127 : PLift (checkRank pages 88 127 709 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked127 : PLift (walk pages 88 127 709 0 0x2509f1901e705b0c703606403f01401c00500c24b06d02409e0a805a0c60ef03501307602c0bb0b101b06c0da00402300b03d09203411707504f0ba02b01205801a0220881360ed00a0450af0030610740b901107d1400191ac0211e20320900090e103b04407c0290860180021c002010916904c03105f0680720430081330170b61d401f00f0390a21c90300540011320981270070e80160a10ab03800e10702f0530791260970260dd0b406f21503700608201d00d02e1700bd0e6078 127 = true) := ⟨by decide +kernel⟩
private theorem all127 : ∀ r < 127, GoodResidue 127 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank127.down) checked127.down r (Nat.zero_le _) hr
private def rank128 : PLift (checkRank pages 88 128 719 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked128 : PLift (walk pages 88 128 719 0 0x250dc0a921406e08b03608101401c02d0bc00500c07706d02409e05a0800c603e0350130470500da07602c01b00408902300b0a716203d04f0340ee02b01207e01a06b02209c0ce00a1ad03c0030330610f70d827501105701909b0211350e104d0090600441750730290560180020100200eb0ad08f03104c09902800815305525001711312800f21810808e03004b00105409807a0270070161df0ab00e04a01e06605d02f0790530970be1c70260f20370a000601500d04005207805c096 128 = true) := ⟨by decide +kernel⟩
private theorem all128 : ∀ r < 128, GoodResidue 128 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank128.down) checked128.down r (Nat.zero_le _) hr
private def rank129 : PLift (checkRank pages 88 129 727 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked129 : PLift (walk pages 88 129 727 0 0xb309614f0250f10a909f06e03603f01400502d28400c1d00f002406d09e16f08a03501303e04702c0da01b06c0ef00402308900b05909303403d1ce0ba02b01201a06b07e08802200a0c403c03300306117704e22709102a01109b02106a12b03b0320090442a20600b810002900209a0100eb02015408f0311d605f0d60080720280550170ea1b500f08e1bf01f05e04b00103002708411d0540070d40b50de00e01e05d17204102f1870530831de0b40be02600601501d00d05c04007806f052 129 = true) := ⟨by decide +kernel⟩
private theorem all129 : ∀ r < 129, GoodResidue 129 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank129.down) checked129.down r (Nat.zero_le _) hr
private def rank130 : PLift (checkRank pages 88 130 733 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked130 : PLift (walk pages 88 130 733 0 0xd207802511026f0b30360dc08b21501c00503f00c1c610f0240b20951040a821406d03501304702c0631430bb01b15800400b0a716308905903d06203404602b01207506b1820a600a0220580920032d103304e1610af02a09b01107d0190570f714a1d800904d07306016b09007c0020180200101e203115404c08f0b70081d60e00280681b501705501f00f08e1aa04b0ac00105e0390420270840070e91120de08d00e01e03804102f0970531070790e802613c0150061de01d03700d06502e052 130 = true) := ⟨by decide +kernel⟩
private theorem all130 : ∀ r < 130, GoodResidue 130 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank130.down) checked130.down r (Nat.zero_le _) hr
private def rank131 : PLift (checkRank pages 88 131 739 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked131 : PLift (walk pages 88 131 739 0 0x2e09607819c0251100a90d20360b302d00501400c06e05108119b0db0240b21850bc08a0fa01303504702c01b0d00041db00b0230f909d0da06c04f03403d01207510d01a02b00a06b0220580d907e00306103304512117702a0a50110d808702105703b0cd0091fa04403204d1760730020100180560c20201490311750d604300816a0281950ff0170680c101f00f27e15300107105e0ac02706705400701609808401e00e16803804a02f0700f30410530261510e80150dd00608c00d05c037040052 131 = true) := ⟨by decide +kernel⟩
private theorem all131 : ∀ r < 131, GoodResidue 131 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank131.down) checked131.down r (Nat.zero_le _) hr
private def rank132 : PLift (checkRank pages 88 132 743 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked132 : PLift (walk pages 88 132 743 0 0x2e0fc0a008205211b0250a90dc08b03600501c00c2420510770950e60240a80db1650d103508a10f01301b02c05007600400b10e0b10230a70bb08903407f04606201213809301a00a1cf0221e506b10200303c03304e04502a0b901118210101902112105700906003204409110b1e30020ec0100290180560200b70c203a03100823c04c0ad07202807b0170550f500f1b51140010ea07103905e07a0270070160671b41f701e00e0ca07004a02f03822e0261070530970c90150061a803700d049040111 132 = true) := ⟨by decide +kernel⟩
private theorem all132 : ∀ r < 132, GoodResidue 132 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank132.down) checked132.down r (Nat.zero_le _) hr
private def rank133 : PLift (checkRank pages 88 133 751 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked133 : PLift (walk pages 88 133 751 0 0x2e05c0780400be0961f502508213b08b00501c01403f00c0640510950810f102414f0e60350a804705a02c01306d05008000416f0230e50a70da16408903401203d02b04607520800a0d90220cf0a60ee00308806b03307e04502a1b80920110ce0af06a02111600905710103b14b03204d0020ae1760100a40201cd05608603a00805f0310b70721750ff02801708505500f01f08f00103910904211e0710d500706701615e08e10813300e04a0700ab02f1680410260a10830660150061121df00d0d3037049 133 = true) := ⟨by decide +kernel⟩
private theorem all133 : ∀ r < 133, GoodResidue 133 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank133.down) checked133.down r (Nat.zero_le _) hr
private def rank134 : PLift (checkRank pages 88 134 757 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked134 : PLift (walk pages 88 134 757 0 0x2e05c08c0400780520251110c81c811b17100501400c0a903f02d06419c02413a0f10811700c708a04702c0130760630bc0500040c602313914e0d00890a703401209d03d02b11801a04f00a1380220d90030880b003309204503c13704e01102a0d81620a50210af00906a09b03b03204414b0020291970ae0180ec0690560f603a00804c0310900cc0720680eb0171cc00f01f0550850010c103908f10904b0ac00706702701611305400e0c008e04a10802f0410380ab0260a10530150c90060bf00d01d11c037 134 = true) := ⟨by decide +kernel⟩
private theorem all134 : ∀ r < 134, GoodResidue 134 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank134.down) checked134.down r (Nat.zero_le _) hr
private def rank135 : PLift (checkRank pages 88 135 761 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked135 : PLift (walk pages 88 135 761 0 0x6f10702e03704009602506505208c0b301400500c0e703604802d08b03f09507705109f0241050b211a23701305a03e07606d00b00426f02308016f1190340d014e01209d03d07502b07f01a11800a16e0220030880b00331170f803c02a01107e1f114c0ce1a30210a500948503b09103204d0020730100e21b701818c0200f606909a05600803104c0e116b0d612a0ad01700f0a301f0550010390300e004204b0ac0070710161b510900e26801e11e02f05d0380410b515e02606611d08301500607900d08d01d049 135 = true) := ⟨by decide +kernel⟩
private theorem all135 : ∀ r < 135, GoodResidue 135 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank135.down) checked135.down r (Nat.zero_le _) hr
private def rank136 : PLift (checkRank pages 88 136 769 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked136 : PLift (walk pages 88 136 769 0 0x4905c0aa02e06f0250651070f205201411c00500c01c04803624f02d05b03f0950810510bd0240e615b17b10511a01303e00b08a0040db05002319b1850bc0b103401204603d05902b01a09d0930bb07f00a0220030882b20a60f803306b01103c0191370ba16d0c40210090870af0a515703200204d0291820100181a20a40201d908614009000804c0310430c207c14a02800f2ae0d60cc19600109903907b0420301340070d50270ac01606700e01e02f09803804108e1280d404a0700260b501500607901d00d0bf132 136 = true) := ⟨by decide +kernel⟩
private theorem all136 : ∀ r < 136, GoodResidue 136 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank136.down) checked136.down r (Nat.zero_le _) hr
private def rank137 : PLift (checkRank pages 88 137 773 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked137 : PLift (walk pages 88 137 773 0 0x17302e04004903706f0c90250650961270140050dd00c01c19d08c02d03603f06e09f0640510770241f508b0c703501b01304700b00402c09405002311a08a0db1240e516f01206c01a03d08906209d07500a0b000331b1030e40330f804506b02a03c01101907e18302100916d0870af0d82b103200205703b04d0c30101820180d70200862e90082110310ec09a0430690281a116b00f01701f00108513f08f05503004207b00716a0a22f301615f00e05401e0fe07a02f03804107004a0df0d40260660060ca05308300d097 137 = true) := ⟨by decide +kernel⟩
private theorem all137 : ∀ r < 137, GoodResidue 137 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank137.down) checked137.down r (Nat.zero_le _) hr
private def rank138 : PLift (checkRank pages 88 138 787 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked138 : PLift (walk pages 88 138 787 0 0x1d02e05c04006f0493080250a01520aa0140520050b401c00c05b0dd15c02d06e0360640510240fb0810771710dc0bd0130350c700b00403e0941e902310f0500db08a1f401206c02b01a1dd09d03d06204f00a0bb0030c50b00da03304516e05803c01102a04e01907e0af0090e31581a321e0a50320020ed03b02907301019801815724a0200081a20cd0ec05603103a07c02810012000f0170cc0010d60a31cd16004b03003904200716a0c10e001602700e14908403805402f05d0411690fe37302600601514806600d0530b5 138 = true) := ⟨by decide +kernel⟩
private theorem all138 : ∀ r < 138, GoodResidue 138 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank138.down) checked138.down r (Nat.zero_le _) hr
private def rank139 : PLift (checkRank pages 88 139 797 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked139 : PLift (walk pages 88 139 797 0 0x2e10803704005c0491681120de0250aa06501400505200c01c05b0fc03f04802d03622e0241460640f10510b30bd07711001b01303500b00420b03e09e0500800231250760bc17008a01201a04602b0590930f900a0220031900891590cf03306b0b001105801906109210d04e0090210c41a31220af00203218e0570290730101b90ae07d0e202000818d0a408605603105f03a09002812b00f0170010ad0851b70eb0a30f503905500707104b1550270161d80ac00e0d50a20ea13e03805d02f07a0700c00060150ca0ab0a100d053 139 = true) := ⟨by decide +kernel⟩
private theorem all139 : ∀ r < 139, GoodResidue 139 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank139.down) checked139.down r (Nat.zero_le _) hr
private def rank140 : PLift (checkRank pages 88 140 809 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked140 : PLift (walk pages 88 140 809 0 0xca0a103702e06607904005c20e0250c90de0140aa00510700c2020b405b02d03f0481b30240d22230640a905113b0e707701b01305a29f00403503e09e0f006305012f0230760bc29308a01a0120590a702b1390d000a00304f07510e0bb22b0da02a06b01103c0c501909204e0610090ba0210d922a03200204405710203b02901004d1d00870c30b90080cd1360ae1a203103a04305f02800f07c01700101f14b1200a308510003003900704b07b2980270163230ac00e0840ff01e0a20cb02f0380540411290061490150ab23c08300d 140 = true) := ⟨by decide +kernel⟩
private theorem all140 : ∀ r < 140, GoodResidue 140 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank140.down) checked140.down r (Nat.zero_le _) hr
private def rank141 : PLift (checkRank pages 88 141 811 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked141 : PLift (walk pages 88 141 811 0 0x1aa01d11303702e07904006611d0b50de02501408200501c0a005200c02d05b03f0480781721670dd0240a906411108105111b01305a15100402c1100c703509e0631050230801451c80760940460120db26502b03d0ef00302204f0750b107f0bb2a801124d02a04503c0a601915904e0210090611d10ba0020881dc03b0440a509101007d06004d0e31980081c40d80cd0a403118d13603a07200f05f02800128301f0cc0c20ad14b0550eb00705e03918104b0270161b715500e01e0cb0840a205403802f0410c007a00620401517f08300d 141 = true) := ⟨by decide +kernel⟩
private theorem all141 : ∀ r < 141, GoodResidue 141 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank141.down) checked141.down r (Nat.zero_le _) hr
private def rank142 : PLift (checkRank pages 88 142 821 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked142 : PLift (walk pages 88 142 821 0 0x14900d0a124717405c03702e0400aa0791e20250140050de19e00c01c0c905206503603f06e1310241bf11c08114709f0510130c801b12600b00402c0350dc29f1a702306309e05015b08a09401201a06c0bc02b1bd09d03d00300a15a04f11907f0b107501103304501906b09c13803c0a602100918f0740020f80880c403204403b0290100a509b07d04d0b90080f710c0872620432d403103a09002800f01700110b0b801f0d72b10cc0a306800703004202708f04b0160b719600e0cb0ac13f0c103818005402f04a11f1290060150ab0260ca 142 = true) := ⟨by decide +kernel⟩
private theorem all142 : ∀ r < 142, GoodResidue 142 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank142.down) checked142.down r (Nat.zero_le _) hr
private def rank143 : PLift (checkRank pages 88 143 823 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked143 : PLift (walk pages 88 143 823 0 0xca01d00d15413e0a102e06603704006f0d40790142750050aa08200c01c0e802d05211d03f07806e0a902414713108101309f17219d01b00403502c0470b32891510231460dc0800fb06305009412501206c04602b0db03400a00306209d02204f0890bb0750110451440191a509c02a03c0ee0090610211230020740920ba1dc0290440100d91630180a504d1170200081370f70310d810c03a04300f0ec0a404c00101716c0b801f18208627806800705509903902704b0e111500e0850b710a0d60cb1ac05402f13404103800607a04a015248210 143 = true) := ⟨by decide +kernel⟩
private theorem all143 : ∀ r < 143, GoodResidue 143 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank143.down) checked143.down r (Nat.zero_le _) hr
private def rank144 : PLift (checkRank pages 88 144 827 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked144 : PLift (walk pages 88 144 827 0 0x8400d01d0d51090a119f03702e0400490791940b50140050d40c900c0aa0a013203602d03f1480de1930b40242a10c80130a90810dd09f00b00402c05a04703e0a802313b1b30c709e0800500f006301a01208a03d06c04600a0030a70db0fa06202204f09d01105804506b01928702a22103c0090f90210c50880021030b012d02904403201006a09b03b01806004d0200080af0730870313910b904305600f0cd0a400101710c01f0900721770862070300070c205512a03904b02700e0160b701e17608510a0670a20ea02f0060380ac04a0151140b6 144 = true) := ⟨by decide +kernel⟩
private theorem all144 : ∀ r < 144, GoodResidue 144 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank144.down) checked144.down r (Nat.zero_le _) hr
private def rank145 : PLift (checkRank pages 88 145 829 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked145 : PLift (walk pages 88 145 829 0 0xd0b60f408401d16a0660ca03705302e0400791330490140052f41d700c1080a00c915303605202d03f07817e1b50240131c01070be09f02c00400b03506404703e0771060d20230c70800a813b09e05001a01206303d02b0340032ab0c61860db07f09d02204f12f01119001906b1a602a00912e0a617a07e0610210020921ff0ba0321f302901013801803b0601c609b04d00808707331d0b913703112c21404300f0170010cd0c304c01f0720900861160070c20300550390cc02700e04b01607101e0ad0b70851e50c106705402f00610a0260700150ac 145 = true) := ⟨by decide +kernel⟩
private theorem all145 : ∀ r < 145, GoodResidue 145 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank145.down) checked145.down r (Nat.zero_le _) hr
private def rank146 : PLift (checkRank pages 88 146 839 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked146 : PLift (walk pages 88 146 839 0 0x7a00d0ac01d0841800660d505302e04003710904906f0140050250f300c0d401c0bf05203606502d07803f0aa11206e02417301310709f01b0c800402c06403e05a0f113c02307719225110609e0a80bd13009401214602b00a04600317c0d110507f02215012f04f0110ef11a01905803c02a0090c503302112312e07e00204e0e410321505704403201002901803b0d906002000809b04d18e20907305603104303a02800f00109a1e701f07c0861a30b80070300d712b0390550270c205e00e0160cc07101e0b708f1ad13508504102f0670060a202604a015 146 = true) := ⟨by decide +kernel⟩
private theorem all146 : ∀ r < 146, GoodResidue 146 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank146.down) checked146.down r (Nat.zero_le _) hr
private def rank147 : PLift (checkRank pages 88 147 853 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked147 : PLift (walk pages 88 147 853 0 0x4a00d01d0b608e13f0d50841950660c002e0400370490fe00507906f00c17401c1280d40650360c902d03f2a305b06e04802401308225317300b0040fc15203502c07703e06d1470810231bf0d21e10c709e1ca10601a01202b04600306c0760b21e00220e509d0a70c60bc0930110190ef05800906b0330d01040bb07e0021191b109c04e0ee0740100320440cf0180291841a502000804d10d1180ed0f80560280430310c301700103a05f0f704c01f1980901010070302130ae0420390d702730400e0c207b04b01e0b70711c425604102f0060d6038026115015 147 = true) := ⟨by decide +kernel⟩
private theorem all147 : ∀ r < 147, GoodResidue 147 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank147.down) checked147.down r (Nat.zero_le _) hr
private def rank148 : PLift (checkRank pages 88 148 857 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked148 : PLift (walk pages 88 148 857 0 0x2601500d1960700ac1a10cb18014a04002e0660370970c000501405c06f07900c1330d40830650960520a002d0bf05b0480780130aa14800b1270b400401b0c80dd03502c03e0fc09f02308113c1921260bd0c715c01201a03404600300a11007602213b0f00bc0d10e509d0fa0db34f01104f03c00902a0b117b07524409c0020210a60f904e0da08806101001803b02904416416f0200080c41a504d1180d91380310430280690a400103a12109a05f20901f04c0070d819806803007204203914c02700e01609904b0e108f01e0710ad08500624b02f03812a05d10a 148 = true) := ⟨by decide +kernel⟩
private theorem all148 : ∀ r < 148, GoodResidue 148 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank148.down) checked148.down r (Nat.zero_le _) hr
private def rank149 : PLift (checkRank pages 88 149 859 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked149 : PLift (walk pages 88 149 859 0 0x12a01500d07a04a01d0ff07008419615504002e0660370f400501404919500c0b501c0ca1752551cd0d402d0520650360bf04805b0c901307800b01b00406420f08209f03502c03e0e705a04702308b0d208117d0b314701201a00a09400306c03d2020a80221300802cf2680bc0c61a809d0110330580450090ef0b11df12410f0020e402109c0da04e01008806a01803b0290440740320cf00802014e07d04d0d934d0601d20430280011c600f0ce0e207c0f704c01f0070d81370550860300ae0cd0a302700e01607b04b0e101e2290d71b902f0710060540410380261e5 149 = true) := ⟨by decide +kernel⟩
private theorem all149 : ∀ r < 149, GoodResidue 149 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank149.down) checked149.down r (Nat.zero_le _) hr
private def rank150 : PLift (checkRank pages 88 150 863 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked150 : PLift (walk pages 88 150 863 0 0x11f05d09800d04a01d1350ea08e0840700a102e0c00370401550050790140e900c08d0b506f01c0fe15425503f02d0361cd13e0480780130240b408c00401b14819f19403502c09503e05a15d04702306d08b25301214708123000a0500030bd05904603d07602208a0d10b21300802230f001101903304502a09d0090a706b12f07f00202110f0bb0ef01009205704e01804402903212e12318f0080ee0ba14e09b04d07d0870a506903100100f02801715809a0c301f0b900709005f10c12105504203002700e0390cd0a301605e2bf01e04b0d714102f0710060410cc038026 150 = true) := ⟨by decide +kernel⟩
private theorem all150 : ∀ r < 150, GoodResidue 150 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank150.down) checked150.down r (Nat.zero_le _) hr
private def rank151 : PLift (checkRank pages 88 151 877 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked151 : PLift (walk pages 88 151 877 0 0x260cc18101500d12a01d0d610a08e0ea06607005303702e0b600511401411e00c0490e908d01c0ab0fe0a003f02d05206503615405b01302407808200400b01b0fd1940be11c09f05102c11209504702305a08b01220f0a901a14706300a00309e0341060bd04602206c08a0b21510803450d101101903302a03c0bc0580092e70890a700214507f1240ef0bb0100da0180c503203b17002919b07e0082002210ba0ee0c409104d0e305600103a01700f0281431ff01f0ce0b900716304c07c0f70300270420ec00e1dc0cd0160990b801e04b0a305e1c512b071054006041141038 151 = true) := ⟨by decide +kernel⟩
private theorem all151 : ∀ r < 151, GoodResidue 151 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank151.down) checked151.down r (Nat.zero_le _) hr
private def rank152 : PLift (checkRank pages 88 152 881 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked152 : PLift (walk pages 88 152 881 0 0x2a810b0260150c100d0d60a201d08e08417602e0660ac14a0400050ff0c001405c00c09701c45d08d1340e908306502d03f0bf0a003605b0130480d400408c01b0e81690aa09f0fd05103e02c0351270470d302301206d0a901a0b317d0bd00a00303406302b03d0460e60221ec08a06c1460a80fb06201104f0330930e500903c06b0210a70020c607f1451190d00100da01803204402903b0c50880a600814407e0201180cf0ee0d909104d00104300f02801722c0311430b900710d22004c0900f705f0680271a403007200e0390b821f0c214c01e04b0f607b08500605402f0711a3 152 = true) := ⟨by decide +kernel⟩
private theorem all152 : ∀ r < 152, GoodResidue 152 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank152.down) checked152.down r (Nat.zero_le _) hr
private def rank153 : PLift (checkRank pages 88 153 883 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked153 : PLift (walk pages 88 153 883 0 0x26302607103801500d0eb04a16c01d05d08e0a202e07004006600502503709701407900c0490f408d0df0831c306502d10903f1340360240a00130b504800400b01b13e08206e10803e0dd02c03509f05a1120470120d313206d26a08101a09e00303402b0500f103d09404602205908a06c1671cb0c70b201106202a0330db00903c13004502100207507f0a717b0101450610bb01809202903b17006a0080a60f907e2450200cf10e0912710e300100f04d0730170310af14307d0070ce2441170d80b904c09005505f00e02701607c3131160ae0b813701e0c204b0e107b00604105402f 153 = true) := ⟨by decide +kernel⟩
private theorem all153 : ∀ r < 153, GoodResidue 153 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank153.down) checked153.down r (Nat.zero_le _) hr
private def rank154 : PLift (checkRank pages 88 154 887 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked154 : PLift (walk pages 88 154 887 0 0x2607b0cc18d00d14c1200b701d0f504a0c107a15602e05304000503702511f0140ff0d500c01c05c0491550a11f00520ab02d03611e1340241130131090040a000b08c2ec08206e06403e0c905102c03509f07705a09501202308b0e708101a00300a1320dc02b09e0342811cc02219308a13c0e606c0a81510110190b206202a00911010509300207f06b0a715b1500b101014504e01810f02910403b00812f07406a0f914f0a60202500601bd0d900100f0170430280690c40a520b07d00701f1a609010d1380d804c0b900e0420390160271e814210c0cd2c101e12c04b0e100605e02f054 154 = true) := ⟨by decide +kernel⟩
private theorem all154 : ∀ r < 154, GoodResidue 154 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank154.down) checked154.down r (Nat.zero_le _) hr
private def rank155 : PLift (checkRank pages 88 155 907 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked155 : PLift (walk pages 88 155 907 0 0x2f0a31c604100d0151a41150cc01d0d618104a0eb06602e0c100507007a14002501410a0cb0b600c04908d05c1da08305202d13f0ca03611e0240b500407805b00b08201b0a006e2830511ac11211d02c03e03505a0d302301209f0dd01a08100300a06d06319403d02b03409e05917d0940221ed23108a06c0800110190c715103302a00935e02100205812519206b0e501009c0c60180b102904e19c2e800809207408806a0200a60b01850ba06009b00103100f0910430281180af07301f1590070a50f807d24f09009a05f05500e03901602703018307c27001e0cd08f12110c006099054026 155 = true) := ⟨by decide +kernel⟩
private theorem all155 : ∀ r < 155, GoodResidue 155 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank155.down) checked155.down r (Nat.zero_le _) hr
private def rank156 : PLift (checkRank pages 88 156 911 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked156 : PLift (walk pages 88 156 911 0 0x2602f06703800d01518207b01d10b1a40cc08e04a0980e005d06600502e0c107a0250140cb00c0d501c0df0490ff08302d09705214a03f13f0361130130040b517f00b15f04801b0821540a005102c06403e0351330b401205a0d304719508100300a13d06314803d02b0340941070590760223fa09e08a14718808006c01120e03304f0d100909d00204502118714613b06b07f1d501001802910503209c03b09200804405729602006a07e0a609b15a0600010ee00f18503a02805604307d0690070a50c412e0b921609a05f1f404c05500e0420270160e214d01e16307c18317808f0f700605e04b 156 = true) := ⟨by decide +kernel⟩
private theorem all156 : ∀ r < 156, GoodResidue 156 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank156.down) checked156.down r (Nat.zero_le _) hr
private def rank157 : PLift (checkRank pages 88 157 919 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked157 : PLift (walk pages 88 157 919 0 0x8f0cd12102600d1160850a30150b701d21423708e16204a05d0e002e0051fd08402503700c07a1812a810a01c0b60490ff05c02d03f0650520ab0361e501300423500b0fe04801b08208c05b05106402c03503e0aa0c926c0230120dd09504707700300a14806d05006318902b0b30340760590d202208a0f11d709e0190110621aa0c70e602a0090020bc05802115104517108913b07f06b0100180c602904e03203b00802007430b05708807e06a1241190010c500f03101702809103a0870730070690e312301f22209a0c405f0af0ed04c04224f00e0300161c706825a01e0ae0b80ec00609905e054 157 = true) := ⟨by decide +kernel⟩
private theorem all157 : ∀ r < 157, GoodResidue 157 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank157.down) checked157.down r (Nat.zero_le _) hr
private def rank158 : PLift (checkRank pages 88 158 929 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked158 : PLift (walk pages 88 158 929 0 0x4b0ec05403804100d02601507b10112c0ad01d1af0eb09814116c04a0051c504002503708400c0d50141ba01c18104908d11f0cb1cf02d0520ab0830a102400423516a00b01b0b50480fe12931006405b05102c06e0350232a601210811d0e80470dd0030810951c205015e02b03d1ee1110341070d20590b30220fc01901106c09e06203c11004f11b0020330582030210fb0891d607f1710c606b01001813002903209200804405702009c2dd35206a08807e0010e404d00f06002809b03a09107300704308719c06901f1182450c40e304c05f0300af00e02704207213806801e1840a409900605e0b80cd 158 = true) := ⟨by decide +kernel⟩
private theorem all158 : ∀ r < 158, GoodResidue 158 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank158.down) checked158.down r (Nat.zero_le _) hr
private def rank159 : PLift (checkRank pages 88 159 937 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked159 : PLift (walk pages 88 159 937 0 0x37e09904b0410381e800d02602f1b01160a301d0980e105d0ad0b71d102500502e03706608400c0a201416107a01c2360972a904908d05213502d06f03f02416000411400b01b0d41b904809608c05b27902c03e08205107803501215f1080e80b404701a0030fd08105a05012802b03d0f203415e0c81070e70d202201107618901909409e04f03c00900202a11b0c709302105804507f21a1461d601006b0180a703204e0b10290080570200440ef14507e30023b00100f10e2240170310e403a0912e800709b14405606907d01f0a52500af0e30b904c03000e14e01616e07222213806801e0a40061ff0c305e 159 = true) := ⟨by decide +kernel⟩
private theorem all159 : ∀ r < 159, GoodResidue 159 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank159.down) checked159.down r (Nat.zero_le _) hr
private def rank160 : PLift (checkRank pages 88 160 941 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked160 : PLift (walk pages 88 160 941 0 0xb804b05e09908f04101500d23808506729f10b01d27c0c205d10104a14c00508e02519903704000c0140a20c10970e001c50c0ac0d50b605c04905202d06f0240a100400b17510907901b04809608c05b02c06e05103e1c30bf0350230120780d30e801a00300a08b1a113306305002b03403d0fd3fd0e72b202201104608a11c2270590dc01904f00902a00217203c0331060f10210580b204511b01009306b01806103b04e1710081050200920da04408807e0bb1ca00134706a0172e90c504d03110403a00704308714401f07d1390a506910d16411804c10300e0ce01603904205522e01e23906807c0062db0ae 160 = true) := ⟨by decide +kernel⟩
private theorem all160 : ∀ r < 160, GoodResidue 160 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank160.down) checked160.down r (Nat.zero_le _) hr
private def rank161 : PLift (checkRank pages 88 161 947 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked161 : PLift (walk pages 88 161 947 0 0x16e10c04b05e0d700d01502607115808513701d2430a30c20ad05d0b70e112100508e02505316c02e00c0661dc10a0a201c0c10ea12005c14b0ac02d1761a303f0040240130a100b0960df01b0ab0b50e904805b02c06403e06e0820a02850120fe0230b400a00301a04708b05a06313e02b03d05003409f0770d20220110e72a604601913205925404f00906c00202a1110330b21cc02113c19404507f0c71100100bc04e03b0610290082980320e50c60200440b10740da00100f0a60170ef19202804d16503a0070560430d901f07d0ba09b0ee0690a51640302c500e0270d803927318504205501e14e0680a4006163 161 = true) := ⟨by decide +kernel⟩
private theorem all161 : ∀ r < 161, GoodResidue 161 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank161.down) checked161.down r (Nat.zero_le _) hr
private def rank162 : PLift (checkRank pages 88 162 953 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked162 : PLift (walk pages 88 162 953 0 0xa42230c304b02f0e200d0150411ff0b805408501d06707b0c220a10104a0ad00505d0d60400370250eb00c07a0660c101c10a23705c0b60e012009704908d02d00402416b01324100b0a101b0c00ca0960b505b14a04802c21306408202310801209515f00a0de00304701a26205a08b21d05002b06308103402224a0110a94230b304609401913213d0092d504f00212703c0330bd0b20f10450211670930581310100180db04e03b0081880290e50d014602016604407e08800100f0bb09c0170600310281041870070cf01f19d0430b007d0910f90a515a05f1861c901600e19103905504217a0d80862ad0b900614e068 162 = true) := ⟨by decide +kernel⟩
private theorem all162 : ∀ r < 162, GoodResidue 162 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank162.down) checked162.down r (Nat.zero_le _) hr
private def rank163 : PLift (checkRank pages 88 163 967 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked163 : PLift (walk pages 88 163 967 0 0x6815905e1021630c300d13801503802605404117901d0990671dd0a313714200504a0ad08e0d603701400c0b709808414c01c21516c2ce0ac05c1150f504902409700403601300b1760790a111401b10905b0b509608c0480511c402c03e02306401210800a0fe00309501a0f30c904713e02b03d06306d10703402209f0940110e70a90b31ef01913d08a00906217300203303c32707615d0bd0a80c70b202104517221001004e00806b07f09d0290320b120f1460200e504400120300f07e18701704d07406a03a0310280070e401f0430c528c0732460d909b06905f1eb00e0270301440390ce0420550860c407c0060a410d 163 = true) := ⟨by decide +kernel⟩
private theorem all163 : ∀ r < 163, GoodResidue 163 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank163.down) checked163.down r (Nat.zero_le _) hr
private def rank164 : PLift (checkRank pages 88 164 971 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked164 : PLift (walk pages 88 164 971 0 0x9a11805e0f80e202f00d19002603801504112d08507b01d0a312209906716d15800504a05d16203702e02501400c05309807a01c14c0a21d118e0490eb05c0240cb00402d0520b600b0ea06508313501b14b0c005b0d40b511404802c05103e18102306e01200a00301a15f2400aa05a09504702b14905006307703d02203409f0be0110940dd0190f20460590091ac08a00206c08003323e09e0bd0760a802112704501801005815200804e07f02915c03b0320bc0b10200c60880011cb00f0572bc01704d1b403a0740a602803100715001f0430910c512f10e07d07306909b00e01604c0af0300555681640c422f04200601e068 164 = true) := ⟨by decide +kernel⟩
private theorem all164 : ∀ r < 164, GoodResidue 164 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank164.down) checked164.down r (Nat.zero_le _) hr
private def rank165 : PLift (checkRank pages 88 165 977 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked165 : PLift (walk pages 88 165 977 0 0x16f0d810d06805e00d02f0ae04b0152ff0e20410c307108f1d301d0a306715800505d0f70e102e16203702533900c01407a1780b70a201c0660eb0e014104905c0cb00412b03605202d00b29f06507928701b1560df0c019805b17602c24106e03503e0120230820780030e92350bf19705a0de1130b404702b08b06d08107701102209f1490fd2120a90f201900905910704f00202a06206c29b0330210931060dc0c70b204501801017e00808906104e02903209d0750bc11b02009200104400f14608805701715b1510fa0280bb00703101f0a609125e13a05604312f23017005f00e01602703009b0390ce14413904208609000607c 165 = true) := ⟨by decide +kernel⟩
private theorem all165 : ∀ r < 165, GoodResidue 165 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank165.down) checked165.down r (Nat.zero_le _) hr
private def rank166 : PLift (checkRank pages 88 166 983 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked166 : PLift (walk pages 88 166 983 0 0x16415907c07210206800d09a02f0260150540c304114e01d07108f16e1580050670a305d04a0ad1de02e13702501400c04008e07a10001c0a20661160f61410490cb0042c31360360240c100b01310a06509701b1ba0ea0df16016b0480c008c06e02c0350230120f409600306401a0e90fe05a0aa08b12918002b05010806d03d03401102213e0e818b0be0090590f204609400202a03c06206c03324a09e02113218a0fc0a80d104508900805815206104e0290e609d0fb0bc0750201050010440b100f08805713001704d17d07e1880280070bb0da0a601f0431e108713a12f05615004c00e07302703923b1b30e30a512405501e006086 166 = true) := ⟨by decide +kernel⟩
private theorem all166 : ∀ r < 166, GoodResidue 166 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank166.down) checked166.down r (Nat.zero_le _) hr
private def rank167 : PLift (checkRank pages 88 167 991 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked167 : PLift (walk pages 88 167 991 0 0x5512e28c1a818605e07c00d0260d802f0150a40ae14305404101d1c814e07b0050f706705d0990d702e12200c01417904012c08401c14d1000660980a205c1210ac17800413603606f02402d00b0790d508d0b601b0971e70651dc1400480df22b03502c02338a01200a0030960a001a1810de18c25815f05a04712923502b06d0d30220110631da0e809f0be0091690590c82620021ac0b309411d03c06202103309e13d0bd24a0a801001809300805804e1060291c106b03209d1670fb0010200a704409200f19f08801705704d06a0600280070bb0fa09101f0740430c51b40a60870e405601600e18703909b02719d0730a501e090006042 167 = true) := ⟨by decide +kernel⟩
private theorem all167 : ∀ r < 167, GoodResidue 167 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank167.down) checked167.down r (Nat.zero_le _) hr
private def rank168 : PLift (checkRank pages 88 168 997 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked168 : PLift (walk pages 88 168 997 0 0xd90a508620205505e06802600d09a02f0150380a419c08f04129708501d13800535207b09907102e0d704a0c200c0250840400cc08e01c07007a33910006605c0a20980490040c102d13602401300b03f0831f301b0970a10651fe0f505b1771350230df0350c001208200300a08c09601a0640f40e90c91a31340470de02b16a2580220d30110b407706309f0e800905901913315e00202a04606c2340d203c02103317409e0dc0bd0100180a82330450080d104e0291ab06b0321d80751470010db16702013104409200f0b105706004d02803a00703121015b12501f0a60cf0ef04310405600e11a01615013a07d03902703009001e0af0ce006 168 = true) := ⟨by decide +kernel⟩
private theorem all168 : ∀ r < 168, GoodResidue 168 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank168.down) checked168.down r (Nat.zero_le _) hr
private def rank169 : PLift (checkRank pages 88 169 1009 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked169 : PLift (walk pages 88 169 1009 0 0xaf04224710e08610304b06805e01500d0f807222408f0ae0d80c30410a405401d00514e07b0671bd04a02e0b800c0370250c208405304001c1a62b914207a07006615705c00402d0a20ac0eb02401303f00b06f12b01b1410651c605b0970480ea0ab14b02316003501202c00308200a0f409601a0b50640aa0d404705a13402b17603402208101108b07706309f0f31080091a213300205904608a02a06c14903c0210b303307609e0102b40e70180dc1272cb00804e0a802906b03209306107f0011470201312a70440c600f01704d11b08807406000702809c14601f0bb0da0a60431250c50870b000e01604c17c0690270300ba13a0e40c40060d9 169 = true) := ⟨by decide +kernel⟩
private theorem all169 : ∀ r < 169, GoodResidue 169 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank169.down) checked169.down r (Nat.zero_le _) hr
private def rank170 : PLift (checkRank pages 88 170 1013 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked170 : PLift (walk pages 88 170 1013 0 0xa515a0420900550af1030ce04b06800d02609a02f0b90e30720a40cd08f24604101d0050540850b804a09913800c0140711220ad0c205304001c1170841e90e11621bc07a00405c02d0b70c10520130cb00b08d14108307901b06f22105b1560b622c0a10480ab02303503e00300a07806e13514035001a0a00f405a1d00aa0471b902b0c908b1340112640770fd0f30950190090a916a00213305904602a06c03c0801c303302101009409e0c70f20181b70dc13d1a100804e02907f06b09303b1060010200c609d0e60db00f0440880171470a703a04d0070920600740e50da13001f0bb0a60c504318800e0cf05604c07d0730390270f90301bf0063a9 170 = true) := ⟨by decide +kernel⟩
private theorem all170 : ∀ r < 170, GoodResidue 170 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank170.down) checked170.down r (Nat.zero_le _) hr
private def rank171 : PLift (checkRank pages 88 171 1019 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked171 : PLift (walk pages 88 171 1019 0 0xba2030a50421bf10318708605504b00d0680260380d802f1440b90a412301d0410850051180cd04a05d16f0f714302500c02e0b808e0c20ad0401a601c08420c1d316e0e100405c09802d07008d00b0eb0cb01332208314c10001b1411363ee06f05b0f50480b60ea0350ca02300300a14006e18207813501a09605a22b35c0bf0470aa02b03411402201108105007701912915400909f0b40020460590be06c14902a03307608a13301009e0620f20b30180a81741d900805802904506b08907f17f03200102009d0e60c61b600f0570db0440bc08804d17e00706a03115109206020501f0c509c0da00e04317d15b0160a604c0cf05f0390270730300060d9 171 = true) := ⟨by decide +kernel⟩
private theorem all171 : ∀ r < 171, GoodResidue 171 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank171.down) checked171.down r (Nat.zero_le _) hr
private def rank172 : PLift (checkRank pages 88 172 1021 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked172 : PLift (walk pages 88 172 1021 0 0x1e09b0c40d904225f1870860a50550ce01500d03806802602f10e2f60b901d0a400515914e0540ae0cd04a05d0250ed00c03701425d0a30c214301c17a1170ad0840531a60660040f616e02d07008d00b0130240ac05211603f01b08327e07919a05b06f0650e004812002c0510120030a100a0820df5b301a06e14005a1c52711550470bf0aa0a003402201111421406d0191541810090950b400209f0d304616a02a0dd03320802104f0100761c309424c0620180fc0a80080450290dc06b36504e03b0750011270610930f10b20a700f1680c61470bc04404d00707e2900f003106007409c01f0c51721d700e0da0870161b504c15006902707d03011a0060e4 172 = true) := ⟨by decide +kernel⟩
private theorem all172 : ∀ r < 172, GoodResidue 172 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank172.down) checked172.down r (Nat.zero_le _) hr
private def rank173 : PLift (checkRank pages 88 173 1031 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked173 : PLift (walk pages 88 173 1031 0 0x1e19e0c439e0d914504212f08605501500d0af05e02602f0720ee17001d20e0c300513904117b0a42f60cd05402507102e00c10d0140e21220d70b80a301c17a08e0840ad05300404907a0e109802d1f500b1420130c103f08d01b0ac18f0830eb1a505b07909713602c0a106f08c02300300a0ca1150821dc01a0782f20f409605a0472200220bf0aa14a08b01102b1db1d02f10de00901909505900211e0461290a902a0c803308002107601004f1331b81750620180b309e0080a804524002906b04e03b0010321320f115d0611270d100f0a70170bc14705711102800713107e03103a0880600f001f0b10a600e0560c50160bb08707d03906902715005f006091 173 = true) := ⟨by decide +kernel⟩
private theorem all173 : ∀ r < 173, GoodResidue 173 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank173.down) checked173.down r (Nat.zero_le _) hr
private def rank174 : PLift (checkRank pages 88 174 1033 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked174 : PLift (walk pages 88 174 1033 0 0x9126001e0b00a510f0550424000c404b01500d14f0680260ee02f0720ce01d0c310e0051b30410b908512e05414e0ae00c02501407102e10d1640990d712d04001c0a30b80530840040490660ad09802d00b0240360130a20b703f01b0832220520cb05b0650790480d513602c15603500301200a03e08c01a3751150820f40ea06405a1af09604708b02203405001102b1140fe0811090091981d00020590950de0460be0a903302a08a0211f108001006c07606225801813e1b80580080450d20291c308906b00104e0200dc13d2571740f10b200f0d101705704423f00711102804d07e03a06003115109201f0d00a600e19f0fa0160430da04c17203902708700605f 174 = true) := ⟨by decide +kernel⟩
private theorem all174 : ∀ r < 174, GoodResidue 174 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank174.down) checked174.down r (Nat.zero_le _) hr
private def rank175 : PLift (checkRank pages 88 175 1039 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked175 : PLift (walk pages 88 175 1039 0 0x9115001e1250e40a526005504210f0c400d19304b06807c0380ee0260720ce1d501d0a40050b904113910e05408514e00c04a02501403709902e0c21641c914304008401c17a0a315800405c04907a06603602400b3012011b10d613701b03f1900b705205b08d06504809702c16206f00302300a01218f18303e01a1bb0ab0640ea05a1c60780960470b512a02201102b03d08b14a0810090191980020771c50de0591ae09f0460be02a0a903304f0100e810815f1da0760b30620180940080451530a831f0c702900107f02006b1960751f00dc09300f2a90b20d10a705700706a11104d08803a0fb0310f001f12606000e11b0bb1460a601604319f069039087027006278 175 = true) := ⟨by decide +kernel⟩
private theorem all175 : ∀ r < 175, GoodResidue 175 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank175.down) checked175.down r (Nat.zero_le _) hr
private def rank176 : PLift (checkRank pages 88 176 1049 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked176 : PLift (walk pages 88 176 1049 0 0x390ef05f01e15009111a0550a52600cf00d01504b06807c03823d02609a09001d1191240050a40540b90410d81a816504a00c06728201402508f0711860ae0a30b80f704001c0841a700457a25204905c03602400b0cc0c10e110c14213701b0b716e0830522220480f505b06502c19a09700300a10b01203e0d50a10b601a0ca08c06405a0df0780960471d12a102b06e02201111f05000926608101900211406305916009506d04609f13403304f0210100a90c80f208037f07601806205806c00804508932b0291f100103207f0c70e702006b07506115200f0170570bc0070280c607e1470fb03a04d06a01f1952cb09229100e0b10d013c0160560c504306902704c006073 176 = true) := ⟨by decide +kernel⟩
private theorem all176 : ∀ r < 176, GoodResidue 176 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank176.down) checked176.down r (Nat.zero_le _) hr
private def rank177 : PLift (checkRank pages 88 177 1051 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked177 : PLift (walk pages 88 177 1051 0 0x1c103903001e1d709105f0b02550cf09b00d0150420e404b0380260d912412f09001d0050af09a0e30410540ce10e15a2480f800c01425f08503702514e17b1590ae0a301c0400f74220d700416412d04902402d01307000b1170ad0a22800b710c03f01b16308312c05204814c07908d06502c00303500a01216218f03e13601a0a131705105a0780640470df02b0960bf0340d40110a003d0500090810020e90630770590aa0950be06d04618d09f03302102a0101db2090800a90180e81c415f06200806c04502917503200104e0200a80c707f0e70f11960dc06100f0d117f0071b702809d0880a707e03a04d01f0e60740b100e0600920d011b01641a05604309c087027006105 177 = true) := ⟨by decide +kernel⟩
private theorem all177 : ∀ r < 177, GoodResidue 177 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank177.down) checked177.down r (Nat.zero_le _) hr
private def rank178 : PLift (checkRank pages 88 178 1061 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked178 : PLift (walk pages 88 178 1061 0 0x390300690730b001e09105f11a0cf0ba00d0150550420f904b03802610f02f07212400501d09021a0af05409a0a40410f810e00c07b18702503707102e05d2480ae28201c1430b80530400041021be0f704902412201300b02d0361420ad0b701b18503f1011bd05208339c13712c04812111602c0030ac00a1840a10b60d50c003e01a12b1360510ea04705a07811502b0961d10110221ff10a00903d0a00020190810aa0591140e90950460be02106d0331a301003c02a0800c80180e81810fd06205800804506c09e18c0b300103b02008911d1750a80f107f45900f15e05706b0d100704409d0bc02803a03104d0f001f0e626307406a00e0921260560162115a50430870bb006027 178 = true) := ⟨by decide +kernel⟩
private theorem all178 : ∀ r < 178, GoodResidue 178 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank178.down) checked178.down r (Nat.zero_le _) hr
private def rank179 : PLift (checkRank pages 88 179 1063 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked179 : PLift (walk pages 88 179 1063 0 0x3907d04c0690300732bf01e05f1672330b011a00d01504207c08604b0260ee03802f10400509013a05e0ce0b912f14f04100c4180f801408503702502e2c912301c05d08f1d50ae1430530400042f71640490841be07a01303600b02d11709825e01b3490b703f1420f60521bd0d60790650eb0350480030120ac0a10b60e00c001a1840f519a0820511a504712b13608c02b06e0df0110220f400903d0811d100201937616105006d0630461140c90210de09501002a18d0b412909f01808008a11306200811e0940bd04506c00102910803202003b08907f14811d00f0e701707506105700706b09d0b202831f03108824c01f07e0fb1110740e600e01609213104324b0870bb027006151 179 = true) := ⟨by decide +kernel⟩
private theorem all179 : ∀ r < 179, GoodResidue 179 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank179.down) checked179.down r (Nat.zero_le _) hr
private def rank180 : PLift (checkRank pages 88 180 1069 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked180 : PLift (walk pages 88 180 1069 0 0x2110390a60c50300e50da01e05f06910509105500d08609b0421450a50260ee0c402f23e07200501d0d909005e0af16620f11900c04101407b04a0370e302510307101c05d08f0cd0b81700400040c21431910ec0660490f701300b02d0d705c12d11708e14d09801b0521902f60e110c22f04806503502c00300a0121161d329801a0b603e10b0f50510821de07806404714b02b06e2000340110091400bf03d0020810190f412a0d405006d0460630aa09502102a18d0100b403c1c50be19804f0182090080580e808a0c806c0450010940bd02902004e03b3a500f07f3140170a807506105700706b1f104410715e02803103a01f21225807e0e61110a70fb00e06a0601c204302709c131006 180 = true) := ⟨by decide +kernel⟩
private theorem all180 : ∀ r < 180, GoodResidue 180 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank180.down) checked180.down r (Nat.zero_le _) hr
private def rank181 : PLift (checkRank pages 88 181 1087 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked181 : PLift (walk pages 88 181 1087 0 0x603904c13103016807d01e0730a605f05500d1fa01504209b13019f0261e32ee0e403811a02f00507213a05e1040af15b0ce05400c0140850410370c30250710e31922c901c05d08f0ae1871e10040530400660990840490e210200b02402d05c08e2301380b711701b03f0a20c11b20eb1c80480f602c00306f00a22f1d308d09712c01a0c003e1f50510f51bc1001ea04713605a02b08c02200925c0ca0a00b50020f403d0810502441350460770e906306d02a0aa0330210100be16003c18d0800180d300805811e0620760940010c80dd0321080b302003b00f0bd15f18101707f1280610571120070440930fc02804d0d10b203a09d01f07e0880a716911100e0740160560430f00271cd09c 181 = true) := ⟨by decide +kernel⟩
private theorem all181 : ∀ r < 181, GoodResidue 181 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank181.down) checked181.down r (Nat.zero_le _) hr
private def rank182 : PLift (checkRank pages 88 182 1091 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked182 : PLift (walk pages 88 182 1091 0 0x2703904c03015d07d01e0a613111013b07305500d0690150ef1052e309b0260b00381fa04b02f0050a501d05e0ee0900b910405408500c0411241f929b02503702e0671390f801c08f1b405d1870040990b805304008406611800b0c201302402d10205c23c08e0ad1c901b05233e03f16409806504802306f00303500a02c08d3021160b601a09703e0a10511791b10ea46c0470e00d503402b0110090220ab1a50b50020191c60a00501ff10a07704605909511402a06d08b01009f0210b403c0be1550180080d30e804f11e04516b00106c0a90c809e1c402002900f1b907f04e0d211d0170571a20610930070c71f10440fc02815e03109d03a01f11c12707e25800e06001635b0db06a0fb043006 182 = true) := ⟨by decide +kernel⟩
private theorem all182 : ∀ r < 182, GoodResidue 182 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank182.down) checked182.down r (Nat.zero_le _) hr
private def rank183 : PLift (checkRank pages 88 183 1093 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked183 : PLift (walk pages 88 183 1093 0 0x271d90300bb03909c01e07d11b0870e50731ab00d05f0550150420ba0cf15c0b002609b03811a00507c01d1cc10f13a05e06805418810401400c0411a90850af0251cb07b01c0a40670d807105d08f0040cd0840531230401a800b0130240a302d0700d727718605c1be01b1c903f0b70520a216406504802300314203500a06f0121c81010cb0ac01a0a103e0b60970c00ea08204710006e0340ab0220110092800b520b00203d0190bf0500f410a14b0770460d405915602a06d0100330210be0b403c09f17700804f0e80800580450620011601130a90c802009e02900f03b1760dd07f0fd04e13301706100709308904414809d0c702803101f03a0fc07e0d10e600e0740160a70560923800c600606a 183 = true) := ⟨by decide +kernel⟩
private theorem all183 : ∀ r < 183, GoodResidue 183 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank183.down) checked183.down r (Nat.zero_le _) hr
private def rank184 : PLift (checkRank pages 88 184 1097 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked184 : PLift (walk pages 88 184 1097 0 0x9c0b10c602703904c01e1b72580d019507d00d05f08701526f0550420b00262d80fa0380cf09b00511a16701d08610f1cc07205405e10401400c0ce0f90af09a02508502e04a14407b01c34005d0670040b810305309926c08419200b03601302402d0661ec0700f70d701b0b71860980ad2a503f12d14216f04800302303500a0120f605b1b214d23b0ac01a0b603e1a60822460470640e02bb06e02b0d501102200910000212b0a001903d0960bf0500f40770ff06302a0460590c918301002108b11f09511413f00801822c17704f10904500106206c0200a91fe02913e00f09e16b03b1b910801704e0fd18c00713304408906b1810c70280b201f03a1750f104d07e1070d100e11c0160740887b0006043 184 = true) := ⟨by decide +kernel⟩
private theorem all184 : ∀ r < 184, GoodResidue 184 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank184.down) checked184.down r (Nat.zero_le _) hr
private def rank185 : PLift (checkRank pages 88 185 1103 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked185 : PLift (walk pages 88 185 1103 0 0x430c60270300bb14703901e07d18a1060d000d1f005f0730150910550690261cd0b003818910502f0050cf13007c01d12507205e14516705401400c0af0ee1c002515b03707b04a08501c0a419e0710041a90670530b80402260cd00b09908401302d02407a0a310d06601b0c205c0b70cc0981b305243103f0ad14200302301200a02c2820c10d605b01a0cb0ac05136203e12108207806404711602b0e002203400905a14c0020ab19a1200190a00962970630bf0810f404602a0d40330ff0100aa0c912a11f09f03c0b400801831804f3240450010580a906c0290200320b311e00f03b0bd16b3230170dd04e0070750570441c406b0c709311d0312e602801f14818b1750e604d0fc00e0160560600a7006111 185 = true) := ⟨by decide +kernel⟩
private theorem all185 : ∀ r < 185, GoodResidue 185 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank185.down) checked185.down r (Nat.zero_le _) hr
private def rank186 : PLift (checkRank pages 88 186 1109 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked186 : PLift (walk pages 88 186 1109 0 0x430270a738e0bb0b103001e0390e504c07d00d0db05505f0d00690150870420c502615d0ba02f0da0050ef0e429d17e01d07205e10f0900a50142b400c04109a0b90250f910403707b02e11901c0850040a41240c30530671711e204000b0130f808402402d03607a01b10d0c205c08e0661702250b718605203f0ad00309801204802300a06506f1370c101a05b1f60cb03e0822bc0510ac1160470e019b02206e00923b0c00110021000ab01905003d34911516d0770461a50bf2d20330d401002108b0ff0aa25c24500801809f12a09504f13f0800012f41ba1f302908a02003219800f1291a303b01713e0e700704e1080440dd42c06105706b1972a009303101f02803a1120e60f10fc00e0160d1074056060006 186 = true) := ⟨by decide +kernel⟩
private theorem all186 : ∀ r < 186, GoodResidue 186 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank186.down) checked186.down r (Nat.zero_le _) hr
private def rank187 : PLift (checkRank pages 88 187 1117 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked187 : PLift (walk pages 88 187 1117 0 0x6a0880922ab0b102715e1c303901e0e504c0db00d1311ac0150550690870c50a604220602609b02f0380050ef10501d0da17321d0cf05e07201400c10f04109a13a02533631303723f0e302e01c12407b00408505d10e0530670ae0400c300b0990cd14402407a03602d08401b10d15a05c0c205208e0ec1e119d0f70ad0033a101208300a11702312206f0c106505b01a16f0b622403e0970ac0eb08204728d02207803400901100213605a01914c05008103d15712b0ab1150630df04610a03302a13501005908b1de0080950e901811f11408009f06200107606c0450581e802900f0200c818d1d10b301703b00709404e1130750440d20570a806b0fd0890c703111d01f02809d0b203a0e600e0160f104d07e056006 187 = true) := ⟨by decide +kernel⟩
private theorem all187 : ∀ r < 187, GoodResidue 187 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank187.down) checked187.down r (Nat.zero_le _) hr
private def rank188 : PLift (checkRank pages 88 188 1123 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked188 : PLift (walk pages 88 188 1123 0 0x561b806a0c61ad02703011c0920390bb01e45000d0730150db0f00550d005f06911b0420b002615d02f00503801d0ef07c0da1ab1ef0fa05406809000c01411a04109a0b90370251040ee02e0f90e301c00439705d08508f1500530c309901300b2790e204902403602d12e21b07a01b08407010d05205c08e06603f0b70030ec00a01202304802c08310c1be22505b08d06501a1641420eb0510ac03e1d40220970cb2820340110090020c006e1c80191b110008103d05042412b1150460631570df02a0330100590d408b00825d0c903c0181f411f08007600106204513f02906c1c608a00f02014a09415517703b11300704e30007f0610dd04407506b15405708903101f02818c03a16a09d09311d00e04d36a074132006 188 = true) := ⟨by decide +kernel⟩
private theorem all188 : ∀ r < 188, GoodResidue 188 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank188.down) checked188.down r (Nat.zero_le _) hr
private def rank189 : PLift (checkRank pages 88 189 1129 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked189 : PLift (walk pages 88 189 1129 0 0x5606a0d10880e60a70270c601e09c0390921272b700d0db1060150f00730d005506904208717423502600509109b01d0380e40da10507c1d90cf05e01400c0410900af0252fc1940b903702e0ee19f07b01c00432a0f90530710670a411912401300b0ae2ee02404903607a0d801b0cd4bb18707008405208e0660c209810d0030b700a0120ec0230350481a812219c0830cc05b01a1be0511e02020b603e0d63270cb02208200901110b0020a108c06401915814103d2b016e0500ab0960460ca56602a10a0100210bf08b19a00805916d01803c0800aa17814b0010450de06c1090290320d30be00f0fe08a1a40940e800701704e11e07f06120a09e04406b16016b05701f0311491d01f212803a09d11d01600e0bc07e043006 189 = true) := ⟨by decide +kernel⟩
private theorem all189 : ∀ r < 189, GoodResidue 189 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank189.down) checked189.down r (Nat.zero_le _) hr
private def rank190 : PLift (checkRank pages 88 190 1151 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked190 : PLift (walk pages 88 190 1151 0 0x62db06a1320560b10a708814801e02711c11109c00d27104c0bb07d0150550d00422360690e50260c500502f09101d11b2350ba04b1051680720cf05400c05e1510410251b60af09009a02e04a0370d907b00419f0ee0ce05d05308507100b0400131391930990240b803604902d01b1d71440cd14f05c15a0840a305203f0030663411bf00a0ec0d70f70230481430791ca06f01a08d0512a605b09710c2480b603e0d60470220095b20020cb1f612105a20d0190642eb1b105003d16e1000ca0960460df12002a01007710a1bc06d0080d40e901803c1a504f0aa00108004506207603202906c0be00f15608a0d31d209400701704e30d14a1080dd0610441ba09e15501f05716b0b20310f23000c709303a00e01604d11d1db060 190 = true) := ⟨by decide +kernel⟩
private theorem all190 : ∀ r < 190, GoodResidue 190 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank190.down) checked190.down r (Nat.zero_le _) hr
private def rank191 : PLift (checkRank pages 88 191 1153 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked191 : PLift (walk pages 88 191 1153 0 0x11d00604306a1fd0bc0560880b103001e0a702703900d2a01f111107d01505f0730420690bb0c50261a100502f17401d03809b1b70912700da04b07213000c0cf0140540410860250c40af02e03710f3bd1fa00401c0d91c10ce07105d0530f900b01308f0401190240490360b80d82a807a01b1c00ed17c0cd05c0520841710030ad03f09800a0b701204802302c0ec14e0cc06f31101a08305105b0650ac03e36550512c0e00340221a700900202b1f614d08220205a0190ab1360500960b503d0df1b10f50460770210101a60a006d11500806308b0180aa0b403c0010d40e90450de1f418303202900f06c02008a0be0580e804e0070170b30a90f30610dd0440754aa06b16002801f0310570890b20e71a309300e2dc23801604d060 191 = true) := ⟨by decide +kernel⟩
private theorem all191 : ∀ r < 191, GoodResidue 191 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank191.down) checked191.down r (Nat.zero_le _) hr
private def rank192 : PLift (checkRank pages 88 192 1163 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked192 : PLift (walk pages 88 192 1163 0 0x11d00607404311206a0bc0560d103001e0270920c60390a700d1f101507d07304229406915e0bb05513c0870050260910a601d32114711009b10520707200c0540140ba0fa0410860a50250e402e14610f03709000415122901c07b0710530f905d00b0400a40850c302408f0360491500b802d01b0d807a0cd06605c05208422700308e12303f00a09802301202c07912d0e117b0cc01a0f705b08d06f0511e10651f703e0970b60e01010090020220eb0cb19c34c01906e08c1580501630640b510b03d0df1000d514c02101007702a08115700805912001808b03c0b40010950e90f40d40450801f407606200f03209f06c08a0580a91bb0070170d30fe0f30940441a406107509e06b02801f03108920a3850d200e03a07e0a80160c71c5 192 = true) := ⟨by decide +kernel⟩
private theorem all192 : ∀ r < 192, GoodResidue 192 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank192.down) checked192.down r (Nat.zero_le _) hr
private def rank193 : PLift (checkRank pages 88 193 1171 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked193 : PLift (walk pages 88 193 1171 0 0x600062b904314906a16b1541120bc03002701e0e60d103909200d1a20150db05f1802ac0420690bb1480870260051da0e501d0c50381260a607c16904b00c09b0140720410540cf0af08602502e0c40a509003700410409a01c04a0d907107b0b905300b0130400a40ee0ae24b02404908f02d12401b0b807015b0520cd05c16600327903f0c217101200a08e2900230350b702c01a0cc17b19d06505b14308305112203e20314e1170970b60090020220e003414206e0190c008c0820501160640961f61210b50df02110003301002a0771df06d0080810bf0590630180010b403c0de0e910a0d404517807602908000f16d1e90620580a90be08a00701710904e0f30940d304414a07502818203106b01f0572e900e0a822d03a0160e70dc215 193 = true) := ⟨by decide +kernel⟩
private theorem all193 : ∀ r < 193, GoodResidue 193 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank193.down) checked193.down r (Nat.zero_le _) hr
private def rank194 : PLift (checkRank pages 88 194 1181 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked194 : PLift (walk pages 88 194 1181 0 0x1490060d228a04307406a0c711202705603001e0bc1070a70d107d00d04c01507314805f18004211c15e0550bb00502610602f0910fb01d0b00f013c07c04b07200c01406804109b0540cf0af0860250fa02e0370040a501c0d911a09a04a15c07105300b0130670403c90240a40c319f34402d09901b1190d81932f007a0700521e20030660840a303f00a01208e0480231b41920d701a0b734207906f06505b08305119d0c103e08d12224909700900202b0110340cb1be0eb19c01905a0820501eb11603d10b1901b202123c03315801002a1630ca0080bf06d01805912000110a06303c0de0ff12a1c80e90290d400f1400200f408005808a0621c701700703b04e0e80fe0441771290280c803106116c06b01f00e1550890572ae01603a0e713e 194 = true) := ⟨by decide +kernel⟩
private theorem all194 : ∀ r < 194, GoodResidue 194 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank194.down) checked194.down r (Nat.zero_le _) hr
private def rank195 : PLift (checkRank pages 88 195 1187 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked195 : PLift (walk pages 88 195 1187 0 0xdc0d200604317607e0f20600271e716b01e0880bc1c50a70b110703900d01512705f07d0f116a07304211106900508736002f18b01d0a603807c0fb0f013c09100c0720143771520681100541050251a002e38312500401c0af0c40d907b04a11a00b0710131040530400240ae0e30f912402d0360ee0a411901b04907a1030701cc05c0030cd03f0840a300a0c201203502304817c08e02c01a4ef0b706f12d05105b21b0a206517003e09708d00900201102202b14e07824921a0a116f01906e16408c0500c02250ab03d2c911602107701004602a0081df16301808b08104f0010630aa3e92ec03c2bc0b43c40d404503200f0200760be06c08005809f0170070940a904e14b0dd1340440d30750310282af0f307f00e0610571130160930a803a04d 195 = true) := ⟨by decide +kernel⟩
private theorem all195 : ∀ r < 195, GoodResidue 195 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank195.down) checked195.down r (Nat.zero_le _) hr
private def rank196 : PLift (checkRank pages 88 196 1193 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked196 : PLift (walk pages 88 196 1193 0 0x4d58c0061dc1550431600740c701e06a16b03011d09d0560a708803900d1320150d10e629507d05f0422a107300509c05502f0bb01d0a60261cf0380e51a100c04b01414705e0411690681ac05402511b02e1c30ba10500403707b1462930c404a16800b05d01304027b15c0b902432d1240ce02d0a40ae0e303601b1671500493c907000305205c06603f08400a0120f80230ed03504817c02c01a14f10207906f1b40b73d40510a203e0ac0c10ec00900209702215902b0d61860b614312c05a0190c00a10f628f03d0e008c09610b10018502101002a0081902020a001805906d0011d408b0631840aa09503c25315704507600f0c902916d0e906c0de0580be00711f04e03b18e1b00940b30d30441561d20c802803100e05706b0890611af01609303a 196 = true) := ⟨by decide +kernel⟩
private theorem all196 : ∀ r < 196, GoodResidue 196 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank196.down) checked196.down r (Nat.zero_le _) hr
private def rank197 : PLift (checkRank pages 88 197 1201 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked197 : PLift (walk pages 88 197 1201 0 0x3a04d0060fd1af0431281c60dc0c701e03007e2a213e05611d11200d04c0a70150fc1320db1d00d104215f0730050f117509c02f01d1110260a62b80b003812600c01407c05e0c507204106816909b2940540251300a500401c0af07b0371a004a13b05d00b01309a0400673b20533ef02402d0b91ef0e308f0361b601b07a24c16709904900305212e06608401210300a1230230ed0a303501a02c16607914f06f10d1cb0b70510cc0650ac03e2270f701100208d02202b03409711707810c06e18601905a0500640ab03d0a10eb0f61a717a04602102a0100080b53290771b201800108106d04f0ea2480aa08b03c10a0ff1570b402000f14c0292c809f0e906c01700704e06220c03b0a90941831140fe0b30d30280310f300e24606b0570bd09e0611e8016 197 = true) := ⟨by decide +kernel⟩
private theorem all197 : ∀ r < 197, GoodResidue 197 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank197.down) checked197.down r (Nat.zero_le _) hr
private def rank198 : PLift (checkRank pages 88 198 1213 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked198 : PLift (walk pages 88 198 1213 0 0x11e03a00613f0931553c30430d20c702701e0f20e716b06a0561d10600a700d01511d1c504c1540d104215f0730c60050bb06909c08701d0551112f409103804b0fb00c0140e507c19605e0720411741b806809b02508602e0041fc0370d91520e40cf04a09005d00b01306717310f05324d02410424102d30903607a08f19401b04921d0ee00309905c05212e01203f00a0840b80231710cd02c0ad1ee01a0480791441661f906f05b06505120403e1220f701100208d0220340c10d602b0971a80780190b605015905a06408203d0e00a10eb13723d16402a00803315811610020e01800119b0aa43404f0bf0ea34d03c09508b2b10d400f02907604518444c2010be05800704e0f40e90620a917803b1e90fe0d304415602803101f00e0c806b08905707f0bd016 198 = true) := ⟨by decide +kernel⟩
private theorem all198 : ∀ r < 198, GoodResidue 198 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank198.down) checked198.down r (Nat.zero_le _) hr
private def rank199 : PLift (checkRank pages 88 199 1217 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked199 : PLift (walk pages 88 199 1217 0 0x4d0a80060931f413f0fd14a0430270302681af16b01e13306a0560bc0600a700d0150fc04c1541c50b11490420c60050f10e602602f07d08701d0550a613d09100c0fb1110d00142201fd13104127d05e07c21405402515e02e0041100860370fa1470cf04a0e405d00b07104032e0670b910f05302418902d0f90360d814619f07a01b1940700030ee17213a06601208400a14537602302c0e20ad03515b01a0791e204813906f09805105b1180652b403e0090021020340220ac0ec0c102b1700193f906e45b0501860b605a06408203d1ca08c0e02550460a101000828f17a0770b50011160180590aa06304f13603c0a00f50ea02003208b00f11514c02910a2010580621bd00718f04e09f0be16d08a03b1620d30b310902803107501f00e1290bd06b07f217016 199 = true) := ⟨by decide +kernel⟩
private theorem all199 : ∀ r < 199, GoodResidue 199 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank199.down) checked199.down r (Nat.zero_le _) hr
private def rank200 : PLift (checkRank pages 88 200 1223 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked200 : PLift (walk pages 88 200 1223 0 0x160a82980061340891770d20b21130430740271e809d03001e11d07e05608800d42403904c0150920fc1070420b10051811fe0260730db02f08701d1a205f00c03810604b0911480b00140d00c50410f005e23707c0680ba02e00401c10509003704a0fa0af1471fc12501300b0400d90710674f424213b02408502d17e0362640f901b0ce04900307a05c19f06603f00a0991190231030a32c129e02c0d707901a0cd21106f0c20ed04805b0650511ee0b718703e0021440a202203408d15a02b0470190781700970c105a2e30500b608214303d0f60cb08c0a10210100081b31641ec17a00106d10b04f0592b206310003c1900ca08b02016304529a00f03202937e11506c05806200711f0a909f04e0be2c80e921803b08a2a516217803100e01f1290fe0c806b05707f 200 = true) := ⟨by decide +kernel⟩
private theorem all200 : ∀ r < 200, GoodResidue 200 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank200.down) checked200.down r (Nat.zero_le _) hr
private def rank201 : PLift (checkRank pages 88 201 1229 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked201 : PLift (walk pages 88 201 1229 0 0x4d01607f0063700bd03a0890931e91770431130740271f428001e11d14a06a13300d0560150390e70921600d10b104200518112702f02609c01d06905505f0db00c13234a03801404b0fb1530413f31c41260720c522007c02e0860040250a501c09004a0af0371c31b80cf00b01316804005d07b21308502402d1d91041b708f1c201b0f90ce0031fb12405c03f07001200a06605202309908402c0ad0a30f80350cd1fa01a08e0480c205b1ee1d73a505109803e0020091c00221440ac12207801908d0e10c104706e09726d05a0501e10640b603d1a80ab0f608c12100802102a0771ca16f00109606d10b17a2ee04f0591a703c0f50ca20e0a00200bf00f0290ea03209525407606c05800704e0a90620f40e90c903b0d31de09f16208a03100e0280441291140b30570fe 201 = true) := ⟨by decide +kernel⟩
private theorem all201 : ∀ r < 201, GoodResidue 201 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank201.down) checked201.down r (Nat.zero_le _) hr
private def rank202 : PLift (checkRank pages 88 202 1231 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked202 : PLift (walk pages 88 202 1231 0 0x1a52c801604d0060c809e13403a1c709308916c04302703007401e0c706a14a0f200d0560150390bc1330881600d11760050731a302f02601d0b106911c07d05500c0bb05f03804b0140910d00b011104128a0fb0721b923809b0ba02e00401c02524f15e04a0370901100cf00b01317f0401ac0c41c305d24e02408509a02d32301b0361510f90ae00339b22a0c305c03f00a0700d806602305211902c10310e0840f803501a0cd20612304805b0c206f0650b703e0980020090111020220ac0341a902b16501908d23f04706e19d46905a0501010b613803d1170a10ab00823e02120f02a0e00460010eb01809606d05904f10003c24914d0f50aa0d40450a000f0ca0292b207620e0bf16e06c0070b404e06208012a0f40c903b08a0a920d04403123c00e01f0282ec2760b3057 202 = true) := ⟨by decide +kernel⟩
private theorem all202 : ∀ r < 202, GoodResidue 202 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank202.down) checked202.down r (Nat.zero_le _) hr
private def rank203 : PLift (checkRank pages 88 203 1237 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked203 : PLift (walk pages 88 203 1237 0 0x5701631c00604d1290c808918e09e0bd03a4340e816c02717701e3880b218206005600d04c0dc07e09d0392c70d10920051af1dc04201d2ba2740c60b119707d06905500c05f0db01409104b15f1db0411061800721a227e0c50fb00402e01c05e0860f00a503709004a13c2b801300b0af0402080fa07109a0c418a0240d902d1e501b3840361730031460ce0ae1241cd00a01203f05c1ab07a13a0230520a302c08e0350f80ad01a0cd21217d04807939a0e203e0d706500200915b0110220f70a202b08d03421c01917c22804705a0d60b61d605011709703d0821010080ab0330100772cc0d502a0010c006d01819c05909616f04f10003c3670a01200aa0d400f0290450320bf19b0761d401706c00710a05806208003b0f41f60a908a09f12a03116200e0e90be27607511406b 203 = true) := ⟨by decide +kernel⟩
private theorem all203 : ∀ r < 203, GoodResidue 203 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank203.down) checked203.down r (Nat.zero_le _) hr
private def rank204 : PLift (checkRank pages 88 204 1249 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked204 : PLift (walk pages 88 204 1249 0 0x23010901600604d0b307f24703a0890a809e23b0c80270302d41d201e0742a406005601500d04c13f0a70c70390bc1550050880e704209202601d02f07322206912700c07d05509c04b01405f0870d00910bb0411751060721111800b000401c0a505409b07c0e505e0370cf04a00b27201304012524f0710af0c409a14702406702d01b0ef13004903600308f26525910f0ae00a01203f07005c11906602305202c12f0a324d08e01a19f0f80ad04848405b12303e06f07911800200905109821d02202b0f710d0340190ac17c12204707805a0e10641650b632003d0820a10080100ab0210330cb1f802a00126d0c004601805904f29009641e23e08103c10b0aa2bf0f500f0320200d40760bf29b01700706c38b04e0580621eb08009f03b10a08a11f12a01f00e0310e902837e07506b 204 = true) := ⟨by decide +kernel⟩
private theorem all204 : ∀ r < 204, GoodResidue 204 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank204.down) checked204.down r (Nat.zero_le _) hr
private def rank205 : PLift (checkRank pages 88 205 1259 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked205 : PLift (walk pages 88 205 1259 0 0x9406b11400604d05706114009e41c03a08911e0c80430300bd02701e07409319905600d0151080b207e04c0d118d1c60050dc0c71a40e704202601d0bc1120730690b100c14907d04b0140a603815f0e609c1e70872500410721b90250b00040fb01c05407c20905e11b03715e04a00b0132a11311690400711051100af1a10fa02401b0530ef05d33000303608f22b1731041fc21f00a0ae03f13b0700b805c0660231c205215c12f03501a04808e0ad2fe17d12306f03e11800227b0790090b70220a212e02b08d01921d10d0cc0ac0471b505a0c106e14f12d03d0970d60500080a10100210f610c03302a0012043bd04601806d0590e004f06312c03c10b19c0a00aa0f500f1000200292bf0451200070bf01724911509504e0580ff08014103b2ca0a904401f00e1c80d30280751841df 205 = true) := ⟨by decide +kernel⟩
private theorem all205 : ∀ r < 205, GoodResidue 205 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank205.down) checked205.down r (Nat.zero_le _) hr
private def rank206 : PLift (checkRank pages 88 206 1277 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked206 : PLift (walk pages 88 206 1277 0 0xd306b0160060b304d06116d07f03a0a81bc2010890c803018e0bd0dd01e26a09316c00d1130561340152d41080f20d109d0050c70dc1601d10bc1dd02616b01d23a05511200c14907d04b0f101408712709c0c60db25c2ae0e60410250041060fb07201c2d213d0f00540370c525b04a0cf00b0860401691531311100710af0fa0671c302d02401b11a00303608f0850491521ac13001200a03f1f01040ae1240f917e02305c0522ab0a303501a3d912f1b62640ad2fe13a21203e00205b09800906505111802b0a216603408d0191fa1020ac1220473520f714406e03d0640ec0500820080a10210100331f902a0010ab12101804605906d11606304f0960e00b503c08116f00f10b0202550293ee0aa04500701716306c0620580df04e09516e03b15809f0f401f0ff0c900e02803108a0be162 206 = true) := ⟨by decide +kernel⟩
private theorem all206 : ∀ r < 206, GoodResidue 206 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank206.down) checked206.down r (Nat.zero_le _) hr
private def rank207 : PLift (checkRank pages 88 207 1279 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked207 : PLift (walk pages 88 207 1279 0 0x6b1840d300604d05706121909407f03a09e0f31400c82530300890430e801e2f800d13406a0930b201506004c25207e0050a70880395392000d11bb0dc0bc02607301d1f400c0550b110701404b0f10a60380870c609c1c50e615f04100402509119707201c14813d0540b00f004a01300b0a50c51261db0860400901690711050fa1960af02d01b02400303609a12517f04908f0e430000a03f24e0701040f913b0231b706609902c05215c08404803501a24216729f12f10e1ef03e00206f0c200902205111802b1500a215b03401908d0ac3fc1fa04710d26306e03d0c10971870ec07805000801012d16502a1700012623be01804613840705907706d0630d50eb03c09608122708b00f02010b0aa02919c0070760170bf06c65204e1a70620950d403b1361f709f30601f00e1b202808a18f0be 207 = true) := ⟨by decide +kernel⟩
private theorem all207 : ∀ r < 207, GoodResidue 207 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank207.down) checked207.down r (Nat.zero_le _) hr
private def rank208 : PLift (checkRank pages 88 208 1283 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked208 : PLift (walk pages 88 208 1283 0 0xf40751141a600606105704d0940d307f03a09e1091780430fe07403002701e18e00d5210b206a1bc01513415605607e0050f20390fd0c711d18d04214a02602f0bc0d101d0690b100c05501407d09c04b0a622e03808718c11c0d014900402502e11106801c16a0b005417504a07c22d00b0370862dd1801b90e511b0400ba0901102380fa02d0670241ad00307b0ce05d1fd0360491ce01208500a03f30007024e1460ae06602307a02c13b09917e05c01a0350cd08e0e326506f16710e0020f80091fb0221ab05b06502b1230830b701903404716610d1501021e320606e03d05a0c10f70640080100210d60a102a0cb00112d1f901804610c4f40591bf0c006d0b507703c04f0e008123300f08b0320201000070aa13719c04501705806c15806204e09503b0b409f19008a08000e01f0310c910a044 208 = true) := ⟨by decide +kernel⟩
private theorem all208 : ∀ r < 208, GoodResidue 208 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank208.down) checked208.down r (Nat.zero_le _) hr
private def rank209 : PLift (checkRank pages 88 209 1289 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked209 : PLift (walk pages 88 209 1289 0 0x441bd07510a00606b05704d0d309403a0de07f09e16216d0890a811e04301e00d03006a0bd1561130dd0b201504c29907e0051e90390a71d20f20fd04202602f0730bc01d0d10690b100c05504b01407d2c80a619803820b0871ff13e11c0040db04101c02e0913b80680540f005e04a00b03701308614811b0c50cf0ba1c40401a21103dc07102d0240af13c0030532720ce0360a408500a15d0120e403f1250b910f0701300f902314602c07a0ee0a301a0d80351240840483b52b81671510020110f80ad10313a0220a22c302b0d71230340830191cc1ef0e216624c10d10203d4e905a06e0080100500780211ee02a0b600101823421110c04612d10105906d17009603c0f607704f0630b50d500f26202008b00702914e01710004514205806c0b406211504e03b09509f23224908a00e0c90ff028031 209 = true) := ⟨by decide +kernel⟩
private theorem all209 : ∀ r < 209, GoodResidue 209 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank209.down) checked209.down r (Nat.zero_le _) hr
private def rank210 : PLift (checkRank pages 88 210 1291 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked210 : PLift (walk pages 88 210 1291 0 0x3742030a90ff0060570160615170e904d09403a23109e18f07f0c812a0fe01e00d0271091400740f306a1c701504c0e807e00503938a09d1de0fd1b00c707302f02613f01d3df1c615506922f00c04b05505f01422309c0a60fc03811c0c600402501c04102e0d00b00680910541271ae05e00b04a0370130860c513d2ea3331a20da0400cf02d02407101b0af1050030ef07b0490360a409a00a0121470ce03f0b922010f12508f16802302c07005219501a05c0cd0350990a30480e31b708400200901106f2130f80ad02214502b07905105b11801904708312308d0b72c306e21210d03d0ac1021e300817107802105002a1c000101808c1654f50e104610c1010f620506d03c0590630c008104f0a002000f0ca03233900725612c0170451000580aa13706c0bf06207604e03b0d41ec09f00e08a01f02810a 210 = true) := ⟨by decide +kernel⟩
private theorem all210 : ∀ r < 210, GoodResidue 210 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank210.down) checked210.down r (Nat.zero_le _) hr
private def rank211 : PLift (checkRank pages 88 211 1297 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked211 : PLift (walk pages 88 211 1297 0 0x37408a2fb12b04400601606b11407506104d0de0b307f03a1eb09e08901e23100d0a80270430fe07416d0f30560150600b200509309d03907e12908818e0421de02f02613f01d0691340bc1c600c0d105501409207d2f816009c0380c616b1f400404101c02502e1c51980680db09122e05436400b04a0130370a50f02160c50ba13d0402a20240710da0af01b05300316907b0490ef09a03611a08500a17413c17f10f03f0b922c07015d15202c02316801a07a05203508405c13b0481890cd0020b801100908e15106f1ab0f81cd0222070510ed0790cc01903417d2410e208312e06e40b10d15003d0100f700819302102a05a00129e0330180820461170e110c1ee25703c0f60ab14305923422804f06307708100f0ca15900708b2560e00450170f50582330aa1a80bf11504e03b0621b31be09f00e2550df01f 211 = true) := ⟨by decide +kernel⟩
private theorem all211 : ∀ r < 211, GoodResidue 211 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank211.down) checked211.down r (Nat.zero_le _) hr
private def rank212 : PLift (checkRank pages 88 212 1301 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked212 : PLift (walk pages 88 212 1301 0 0x2814d0df1630160f400610a12b2e306109407503a04d1b211f09e0b301e08900d0300272020431400f316d2ee01504c0e80600050dd0d203919a2be08809d1081ea02f04201d0260732010bc00c2181120550140dc07d09c3eb03822f0c60fc08700404116b01c13e0f10bb1110680d00e604a0b001300b09b1490fb0370a51f316a1060f008602d02407114801b06700305324404905d07b0360fa00a0c40121a213c17f03f1c30ce1470660700ae02c02301a1da05207a0a31950840351b713b00215100901103e2a015c08e12412f02206f02b05119405b01924d0341450830470b724108d1d803d06e0101020080212ce17102a0012060cb01803304632308c17c14f10c06d12203c1e21cb0ab1013a704f09607700f17b00702908b0321bf3150e00171ca12c0aa20406c05803b10007604e09f0bf00e01f19c031 212 = true) := ⟨by decide +kernel⟩
private theorem all212 : ∀ r < 212, GoodResidue 212 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank212.down) checked212.down r (Nat.zero_le _) hr
private def rank213 : PLift (checkRank pages 88 213 1303 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked213 : PLift (walk pages 88 213 1303 0 0x3108a1be02812001600605706b16e0a91901f709e07503a04d15701e23d11f0b300d0300de16d1eb12a0430561400150600050e804c0d20b203919a09d1560882a61ea04202601d0fd0f213400c30506901404b1b009221809c15503808707d20c0c600404102502e01c16b0680bb0f11810910e600b05407c0132d320b0c50370a51dc1a31060862eb04002401b11006700325005320a05d07b03622d00a0120c41690851ad0b903f17f11a0ae0700d902c01a05c02305207a0480350840f90ee0c300213b00903e1730cd14606f12402227124202b0790511030190a203408304713a10d0b70e20cc03d20724100802137812e0ac05000121e1710180330460cb0c10e10b60822c206d32f12d03c1010f633b1b406300f0590070290c00d503208108b23f12c01710b0b51a80f510003b16f13709f07604e00e08001f0bf 213 = true) := ⟨by decide +kernel⟩
private theorem all213 : ∀ r < 213, GoodResidue 213 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank213.down) checked213.down r (Nat.zero_le _) hr
private def rank214 : PLift (checkRank pages 88 214 1307 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked214 : PLift (walk pages 88 214 1307 0 0x1f03108002810a00601612b1d51e00570a906b1b228406103a0c823207f0d301e0b300d02712a11f1d41091c804301520200506a06004c07e09303909d1d30b222520d0dd08802601d10802f0f200c13f01407305509205f07d0381bb09c1990870c60040410fc02e02513e01c0720bb0b00683eb00b05415401319807c2170861e80c50370710fb02404027402d0cf0ba00301b0e50530af07b05d04900a09a0121fe0c40a40fa13103f1690b90ef0700e402c02301a0521e60d904807a0350a30c33320020110b800915117e1730ad0650d802239e02b05b1240510790190340830470c226512f11803d17d0cc10d00801002115b06e06400102a21205a0180820462ab17110c1930b60cb14408c03c2292c21fa0ab06300f02000702917b0960320a014e04508101708b12106c15903b10019d0aa0580f504e1b30c900e0bf 214 = true) := ⟨by decide +kernel⟩
private theorem all214 : ∀ r < 214, GoodResidue 214 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank214.down) checked214.down r (Nat.zero_le _) hr
private def rank215 : PLift (checkRank pages 88 215 1319 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked215 : PLift (walk pages 88 215 1319 0 0x1f0310c90280800060160b44210442c012012b1d50572610e903a04d06107f0be01e00d0300270b333815712a1d41620150a80054131df0e806003909d0bd0d21bc2541290882be01d0260422d50f200c01405513405f04b0e713f0d107d03809c0041770871070251281c621813301c0720bb0683a200b04a0d00130b01d11f44670370db1a315f0400a50240712df02d00301b0af2220da09004907b00a3341480120c41052a313c08512644003f22d0ce02c17402301a0ae08f05c04807a27e03518a1040022430090a313003e0b822c11906f02202b0ad05b0d80510790341460190a204713a12f2360b711803d10d0e20080100cc02115b00112305047b0970180330820c10ec04611717c0b62ab0cb0d603c06d2400ab00f02000704f0290eb0321380451b401717b20508114e06c12103b18615927a06205804e0ea00e16f 215 = true) := ⟨by decide +kernel⟩
private theorem all215 : ∀ r < 215, GoodResidue 215 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank215.down) checked215.down r (Nat.zero_le _) hr
private def rank216 : PLift (checkRank pages 88 216 1321 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked216 : PLift (walk pages 88 216 1321 0 0x1f09f12c09502800617a01604429d08a06b2041581e103a0570a921b06104d12b00d01e03007f02708914c14132004301522605600506a0a80e81b103906004c07e18f0bd3b10dd2be01d31f0260420fd00c0f205501406919a04b25307309c0d10041772010b10dc02e04110702501c1a40f10fc0a605400b0e60130bb07c0b00c509b03708614911c1d11060240f013200301b0ba0673952b00cf04905d00a17507b01208503615e4ca0a40700ef10502c03f0232440ae06608f01a05205c07a0480351a10022c510401100922c39308403e0cd06f10e02202b05108e26619505b01910315c0340a22d01670832dc03d21f0080ed0e201002108d0010d70971e405a0181230333180820460ec2581170b610c03c0ab08c0cb1c015a00f0070293170f60590320450c001712d11614e1701920b503b24b08b2cd0aa32206200e2e504e 216 = true) := ⟨by decide +kernel⟩
private theorem all216 : ∀ r < 216, GoodResidue 216 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank216.down) checked216.down r (Nat.zero_le _) hr
private def rank217 : PLift (checkRank pages 88 217 1327 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked217 : PLift (walk pages 88 217 1327 0 0x1f04e09f09500616408004414d0160b40c906b08a27903a1581420a904d0570750ff00d13601e02703016e14c0b30893e30152bf11f00524905606a0e804c06003909d09307e0bd0dd01d08827714b11e0b200c0420141f623c0a704b05f0730380c60040d11c70bc0b120102e04102501c0fc0a60f100b1f505405e07201307c04a16b0372001490b008611c04015f1f401b0032ec07106733505d0900490cf00a0c409a22201203621611b10515e0a40ef02307003f1ad0b90e413c01a05217405c07a0350020c31520840091e60a30ee1c303e3930b813b0e302202b0ad05108e0190470980341d90a21031e50f812438603d00817d0b706e1940210010ac02a05a0501d801809710203304608233c2411aa03c0b610c17111706d19300f1d70070200630960590a00450171380eb1650b51b411610b0e003b21106c1591e21f900e143 217 = true) := ⟨by decide +kernel⟩
private theorem all217 : ∀ r < 217, GoodResidue 217 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank217.down) checked217.down r (Nat.zero_le _) hr
private def rank218 : PLift (checkRank pages 88 218 1361 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked218 : PLift (walk pages 88 218 1361 0 0x6204e01f00609f03108004401617a16f1151b30c935203a1910a908a1422910610f404d00d0be03001e0ff02717914c1c904301506a0051575b21840560a803904c0600743200bd12a01d07e02602f16d0dd0c700c0550142020691400a70fd0e704b03800413407d18e0870d114a1bb01c0250b115500b05432a0a601304a0720910370c50d01af0bb0b008610604001b1dd0033960fb0f015f0670711a304916a00a01207b1c509a11b0da0af03612603f2df15e0230ef02c1ad01a22d0e40b905c04805209900207a0840111470090a306f0ee03e1ac1a118a0b816802b02201905130204705b0340d80c21242081a00f80a20830081ab01006e0e213a00139205a02a0501500180780331451020460a10f70820ec24d03c0b60e106d0cb00f0200071440290770960170320590c012204517b0b50eb2400e017003b08b14e35f11600e143 218 = true) := ⟨by decide +kernel⟩
private theorem all218 : ∀ r < 218, GoodResidue 218 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank218.down) checked218.down r (Nat.zero_le _) hr
private def rank219 : PLift (checkRank pages 88 219 1367 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked219 : PLift (walk pages 88 219 1367 0 0x35f04e01f0760060310440161a81860b40ea17a16f0df11503a0a906b51c0d406116315800d05701e09e03002712b1790e904301500506a0d335d08914128406003919b0f304c09d0bd01d02602f11307e0b223100c0880c701439905511e06920249c03804b0041343e209c07d09211202501c02e43804100b13f1d20132a61990e604a0910371280bb0c51c60db18d08602401b0030b013e1f41810a50e50670530f004900a07b0c41750cf03610513d14820b03f2f811b0230fa01a0a406618b05c1e70480b907a0020990350110841fe0092381252211cf03e06f1a106502b0e31ac0220190ad05b1460470340831511032372140a200803d0101950f80ac00112f05002a17d2c405a01804603315b1181020ec0a118808216603c13924106d02000f00705902917c07704f0170321011220450f60810eb1a91380b503b0e00ca06c08b11600e 219 = true) := ⟨by decide +kernel⟩
private theorem all219 : ∀ r < 219, GoodResidue 219 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank219.down) checked219.down r (Nat.zero_le _) hr
private def rank220 : PLift (checkRank pages 88 220 1373 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked220 : PLift (walk pages 88 220 1373 0 0x6232314301f0060951ee0310580161a80ea18620523f0b40df03a08a2cd0d40a906b19100d04d01e0940570f403002707f0b30430050150de0890a806a1c903914119b05604c01d0f307402f0930bd0262b30e816d00c0dd0420140c71eb1400a70552e304b00411e1340730920fd17707d10701c0870d100b0dc04105406801311d2fa04a0a613305e03707c1f509b0bb08618d0030401d11061541ba2000530a506705d07101200a0490c40ba0360da1480851b90af02311b02c13d01a0a41970ef06605c0483ae00207a0b90110d90350093c527f11a15217f0f903e06f02b0650e331b0220191300510b80470980340791192963dd00806e0f80100ed1a002100124e02a0500cc08d0ac0180463e80331231181021cd08215b03c19f0b60f706d02012e00f0070291fb08c0960170d603223515a0450a01a90f612d08103b0e01870b506c08b00e 220 = true) := ⟨by decide +kernel⟩
private theorem all220 : ∀ r < 220, GoodResidue 220 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank220.down) checked220.down r (Nat.zero_le _) hr
private def rank221 : PLift (checkRank pages 88 221 1381 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked221 : PLift (walk pages 88 221 1381 0 0x8b20601f10b0060d50760951001cb0310160f508028616f1640b418603a06b08a27a0a906100d11504d01e05709e0300270431910050150b31b20de0890c803906a0d30602cc14120f01d0560f30bd0261351e026c0e800c0420dd06901416d0a70881400041c804b0381610f211e0921a51f602e02501c0b100b0d10870413ee13f3e201305e11d0720370fc2470bb12823b09b0030860b001b0400db0c513e05306711c05d04900a0120f00900361a31100ba1ae03f1480230af15302c01a31d11b13d0a40660520480023890b91311c40110090ae1db0842a327f03e02b0a31520650f901908e10e1250471ac0510341460cd0831da20911900801003d0f837b06e00106402102a12f08d05001804609713a03331a1181d91500a112303c0ec06d2360b600f06300702908c0ab04f0770170c00d61ef0320454880a051f15a03b1870b50e01c006c00e 221 = true) := ⟨by decide +kernel⟩
private theorem all221 : ∀ r < 221, GoodResidue 221 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank221.down) checked221.down r (Nat.zero_le _) hr
private def rank222 : PLift (checkRank pages 88 222 1399 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked222 : PLift (walk pages 88 222 1399 0 0x12d00e01f0280060950760bf04e03112117b01609f1590801860f50b40df3b403a1370a90611d600d04d07501e0570be02704307f00521018516312b0b30391a70c80891091790a806a2c005601d04c0f30260fe0e800c1900b20421350dd0140880690d20041d414b0381c804b0920730bc16118302e01c02500b16c0dc04117708723c0130541553370fc04a03705e13309b09111d00307c02d02401b0860c50d031e1110531c60a500a0490120ba07107b1d109a0e509011002303f0cf02c0da54b01a15319706605200204807a1310fa01100918b35803508403e1471e70ae02b5300221b82eb01905b0510ee0471730790b80341ac0ad10308301000827e15103d13b0010e202102a08d10d1240500181720330460cc0782a111815017d06d33203c29500f2b800702010c06312e0290cb0170ab2a003209627008111717c0f60a00eb1e303b26406c0e0 222 = true) := ⟨by decide +kernel⟩
private theorem all222 : ∀ r < 222, GoodResidue 222 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank222.down) checked222.down r (Nat.zero_le _) hr
private def rank223 : PLift (checkRank pages 88 223 1409 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked223 : PLift (walk pages 88 223 1409 0 0xe06201f12d05800602807613810003111604401609f1920ea08012115903a2f306b0610c910a00d1b313701e1420270d40300430150051911580f40b32100de03906a10914108906032e1d504c07401d0bd02607e0e800c4221840420140dd0b20880d20c70040a703805f17804b0550920f20bc0fd02501c18300b16c2cb0411340c601308745205414a13f03705e0720bb09b0911a40030b00e602407c01b28e0401760531d214906700a0490fb07103615f09a11c0900e507b2691050230da1100c401a13d06615305200205c0ef0700b90090112510351b90841740ae14703e0ce02202b20a0190a322105104705b08e0790f917303410e0c20830081c31e60ad19500103d24f02115c02a12f0f808d0180782370460330b70cc1020821501942dd1cd13a00f06d00702006310c1710290b60170590450770320811172a025917c24d1390a003b21e1220e0 223 = true) := ⟨by decide +kernel⟩
private theorem all223 : ∀ r < 223, GoodResidue 223 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank223.down) checked223.down r (Nat.zero_le _) hr
private def rank224 : PLift (checkRank pages 88 224 1423 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked224 : PLift (walk pages 88 224 1423 0 0xeb19e00e0620b501f0060760580952580313301c001609f13821d17b0f503a1590df06b0b416f00d14201e0be04d0271ca0300d41370050430e907f2332a91202100390de0a806a1a71850601c929d01d0bd05617900c0420260e80f31ec0b20140dd25516d1080040c708814005f1f707304b0fd14b01c0250e70f200b2250410dc0b101313f0680d10a605428328f03711209118e0720bb00318207c0b001b35b1330db0400a505311100a1e92b113e11c0490ba0360f009a09007b1320e502c02311001a2690cf13d05214800204815305c19700925d0350b907a08f1691b903e08402202b0ce1471e701913c05106505b04707908e0983892500340080ad0833100c20d800118a13b03d19502a02106e05a08d0460500181890330c110d0cc0d72143020821e500f03c00706d2420201230290f704f0c00170450320ab07708110119314f1d806c31903b17c0a0 224 = true) := ⟨by decide +kernel⟩
private theorem all224 : ∀ r < 224, GoodResidue 224 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank224.down) checked224.down r (Nat.zero_le _) hr
private def rank225 : PLift (checkRank pages 88 225 1427 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked225 : PLift (walk pages 88 225 1427 0 0xa020708b00e0620eb1220061870580b50760440161002292cf13821d03a14e17b06b09f0ea1ee06100d0b405701e0270c904d03009400501509e04307f13717a0f40e90390b306a1090602a90a808904c2041f800c11402602f04209d0e807e0142b40b215711f0a70040690883b31bd1c809205f0d202e01c4d009c00b2841562b301304119a0b11070681831340a613f05e03704a11d0fc00318e0e607c02401b3071280b00db0c50400a500a01205311c1e903604928209009a0ba21831e0af02c02301a0da1320850c40520022e106611b04815300905c0b903509908f07a15e03e0d902210f32902b1740c313c0190510a304705b06f1250b80ee0790340080830ad16803d0011f20cd02a1e61463c602106405006e01807817e2430330b71b71fd0821020ac00f03c13a00715018906d0200290ec0e10590170960770450c00320ab0811441882ac1e403b14f06c 225 = true) := ⟨by decide +kernel⟩
private theorem all225 : ∀ r < 225, GoodResidue 225 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank225.down) checked225.down r (Nat.zero_le _) hr
private def rank226 : PLift (checkRank pages 88 226 1429 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked226 : PLift (walk pages 88 226 1429 0 0x22a1c101f15a00e0eb04e0280060b50f60580160310800761704ed13806b1871c003a11609f0df0f50ea00d08a36001e0270570c90940050300150ff13714d19111521c0de09e12b06a0391a70600890b30a809300c1412a93c102604211401409d17907e1f80dd0381080040c70690883761bd0fd04b07301c14b02e02500b0e707d1780132310b126c0dc10713f0870a62020370fc04a0540030911120e602d01b0f11991550400db0b010608600a0120530a50d00490360900fb07109a25e0e502c01a0f01e90af0da03f0a405200206608524611b0091100110ef0fa0b909908f38b2c803e1310220d910402b0841ad01905114705b3650f915204706f09808e00816815d0e30830010ad02a0cd0c21ac13b1c302123801806e05a3950b703315c0e22eb09712f0ac08200f2de00703c13a0204590630290ec0f701704f08c1180320b61aa17d0cb0811f00c00ab03b139 226 = true) := ⟨by decide +kernel⟩
private theorem all226 : ∀ r < 226, GoodResidue 226 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank226.down) checked226.down r (Nat.zero_le _) hr
private def rank227 : PLift (checkRank pages 88 227 1433 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked227 : PLift (walk pages 88 227 1433 0 0x13903b14401f00e20706202800609504e0580160312941a90ca0bf0800d536d0aa03a06b1d709f1920ea08a00d06101e04d0b409405703000507f01504327b13714d1bf4a118606a0390f40e917a06012008901d00c04c0d302f0a802604225613601411419b0dd24a0f30040e81a608828505f1080c70d201c2f105502502e13500b04115642f0130b10dc10711e0a618306839a03716105e14a00309105418e09b02401b1991f611d1060b004000a0670120862fb0a505303604907127611114909a07b01a02c25e2820da1050af03f0020660521320c40090111c504803509918c4060e415319702203e07a02b31d0190840a305127406504710f18b05b2af0ee01000803420a07900112503d10302a2970c20cd02111901805005a04623806e0ed3640b70332c608d0e20820ac00f0070cc03c02013a1721f102905911804f01704509619403212e15b2d110108110c1aa0c0 227 = true) := ⟨by decide +kernel⟩
private theorem all227 : ∀ r < 227, GoodResidue 227 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank227.down) checked227.down r (Nat.zero_le _) hr
private def rank228 : PLift (checkRank pages 88 228 1439 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked228 : PLift (walk pages 88 228 1439 0 0xcb03b0c000e01f26506206c00602805801617c0440311651b519e0aa0801a91c00bf03a1701381ef06b00d0f512101e02704d08a09405712c0050be0150ff10a0d40a925706a09e0391861910e90601b308905600c01d07404c09302607e4ec3161360142101d52271570040380f309d17905f0b22e601c04b0a70732790250fd05500b04109c11307d0130f219a0e71291f703735d0c608705e0030bb07204a05414a01b09b0241121990400e60b000a01211d1600c508605d0360530710492531491bb09a01a02319840702c27611c0da00213d0663360a405200901108f0350480990700e407a2c915302202b1a203e0191260511313c80652b010f18b04705b06f0100082450e31e700103d0ee50c0d817f02a0a202113006401810e0f804625018a06e0b703308d1e607812420900f15c00713a0cc03c1180201ce06314501704f07722b04503208c19f0960813ac0ab0d6139 228 = true) := ⟨by decide +kernel⟩
private theorem all228 : ∀ r < 228, GoodResidue 228 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank228.down) checked228.down r (Nat.zero_le _) hr
private def rank229 : PLift (checkRank pages 88 229 1447 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked229 : PLift (walk pages 88 229 1447 0 0x2080d603b13900e0c001f1aa00602818806c01604e08b0440312890e00950801001d80d50bf03a1cc24d00d06118701e1e304d0272880b40570df00533c0ff0d407f0a90be14203906a3544ee14d09e0f408917a06000c04c01d02605602f0a807e0c804201413621014122700403809d0dd11446205f0bc21b01c05504b0a702516d14b04100b31513501320f1561130dc09c0370680b108705e0a600304a1df16c05402413401b14a2a709b04007c00a0f10b001211d2e41a40670861060360fb0710531331bb14901a02309a02c23b0e50020af11c06615f0a408500905c04803507008f18c1100ef1530e407a02232a03e0190d918005106515e2980a30ce04710f18b05b0080340e30010ee23903d1a10791e70ad02102a0a205001830406413010e05a0461ac0b723809703308d0780ed00703c0822200c10cc0202f702914506304f0171c206d0ec03209607708c4101230810ab 229 = true) := ⟨by decide +kernel⟩
private theorem all229 : ∀ r < 229, GoodResidue 229 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank229.down) checked229.down r (Nat.zero_le _) hr
private def rank230 : PLift (checkRank pages 88 230 1451 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked230 : PLift (walk pages 88 230 1451 0 0x811232950c000e01f0a01b610c0061440580163d106c2360e00310952590801651221d803a0d517c0ca24d06100d10b01e06b02727004d0571920430050df03007f0a912c0ff0be47103911518606a1420600f414d00c09304c01d0e90b316302f1ed0740140bd0a81ca06900409d16e1e108803811f05f3f215705501c04b0921d50a71a602500b13514001314b18425506803717805e1132a80f20bb00319a09104a02d0a602401b1eb26014a09b00a1340120db27806715511d26b0ba03609005d0490712a61bb13314927702c01a1110da0020af0e52180a41980090660110b905203504808f1321d13b107a02b1530220190e403e1ae0d90650840c30510f90a33fa08e01004700806f0010980e321617403d02116802a0ad1250180830500a21c40460f80b708d05a09706e0330ed28b00734000f0ac0d715c0820200292090632ae04f01705912f04503219409608c0774d70ec0ab 230 = true) := ⟨by decide +kernel⟩
private theorem all230 : ∀ r < 230, GoodResidue 230 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank230.down) checked230.down r (Nat.zero_le _) hr
private def rank231 : PLift (checkRank pages 88 231 1453 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked231 : PLift (walk pages 88 231 1453 0 0x17d0d60ab16600e03b0a001f1c200618814406201605806c0440310e00764342650aa0d515a0801000bf03a0ca00d14309f01e2120270f526404d00508a03001519d12115907f17b0a90d40391370be06006a11509e23400c26301d0260560742572cf02f17a04201407e0d306900411410903814109d08805f1e119051405501c0b204b02507d00b0bc0410a71bd01314016d09c0370f20e714b11e05e0030b115604a07216102401b0d104013f13423d00a1df01214a09b11d0db0672020860361281d31a405d09004905323002c09a02301a00203f7ed1110da0e515401100908506605c03508f04807013d13222302b07a0221101530ae0190e403e0a30651a20b808405105b03401000838b0011d009807918b03d0210e302a0ad1030180830500f813b0a215d05a04608d06e10e09752603300700f28b2bb03c0780291022384750200a106301704510d25b06d19403209608c0ec077123 231 = true) := ⟨by decide +kernel⟩
private theorem all231 : ∀ r < 231, GoodResidue 231 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank231.down) checked231.down r (Nat.zero_le _) hr
private def rank232 : PLift (checkRank pages 88 232 1459 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked232 : PLift (walk pages 88 232 1459 0 0x45b1232140770ab10100e1e50c001f00602805801604e0440b506c1880310e008b0761170aa1e40800bf10003a17c00d09f1b501e0270f512d06b04d0050b403001514e08a07f17b0a90ff1370390be21d0c924c18609e06000c01d11502607405602f14d0421e20140a81d60d31580040bd0381411b306910905f09d0880b201c04b05535300b0251620730fd0410d20130681401841080371ec0f208705e00318f0540b104a0dc15601b0240d10400bb2fd00a16c2b401255d0f106730803637653705d0db0b01600490c50530d002302c2bf00216b60018203f11c0e50090da11106608503504805c1270700521051323ca02213d14807a2520190d911b0e403e0ae1ae0650a305101005b03400800113c1471310792c909802102a03d0ad0e301805006413b2681b81030460cd2bc05a03306e00707800f09703c0ac0e20291952a310224402004f1c30172c704505912f08c0320960ec0e1172 232 = true) := ⟨by decide +kernel⟩
private theorem all232 : ∀ r < 232, GoodResidue 232 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank232.down) checked232.down r (Nat.zero_le _) hr
private def rank233 : PLift (checkRank pages 88 233 1471 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked233 : PLift (walk pages 88 233 1471 0 0x17e0ec1230e100e03b07715b01f3880c000606201604e0cb04412e06c0b50310e01cd1aa0762a12ea1710aa03a26500d09f01e0bf44d0ca02705704d00517c03004301508a2120a91ef07f0d40be0c90391d713709e17b1fa00c06a02601d04c0b307404202f0140e909312007e0d30043540380c81091b305f06909d0f31142c208804b01c07300b02e02511f0410a701307d0c70681b21c910803718f26105e0030b105416104a27901b02402d07c0400a61340c600a0bb16c0121071c806703614a05d0862540e611d0710490ba0531b007b01a00216b1c703f13e11109a00901111c06638108503505c0af0482a60520701f51a302213d02b01922f07a03e0e40d90ef27618c0ae12601003405100104706f1b913110420b07902118002a03d0180d80ad18b0642160500c21030cd1a104624506e00726809700f13025003c0290d70e20ac1190630820200a101720904508c0f705925b22003210d 233 = true) := ⟨by decide +kernel⟩
private theorem all233 : ∀ r < 233, GoodResidue 233 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank233.down) checked233.down r (Nat.zero_le _) hr
private def rank234 : PLift (checkRank pages 88 234 1481 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked234 : PLift (walk pages 88 234 1481 0 0x26707717e10d0ec00e0ab01f15b19411800610120804e0161c204405806c08b1d903110c24e0eb0e014f0760d50aa00d01e0800bf09f0f523606102704d00504317c09401503012107519240f0a90d403933115913709e00c1e30f406001d05606a04c14d0420141a82ab08907e30c0a80040bd1630380c81b326f24b05f0f314112b0b204b01c0553f400b0e811f19b0411350130a74ee0bc0c71083220372ce0030f211305e09123e01b05417802411e0400a613400a0c60bb18301206738f09b0360862fd05d1a52a80900490db1df11d05302c00229b0a503f28f13e1b009a0092b30114f80661491a40350852cb11c0480b90520220cf31f01928202b07a11003e0ef0990e40652520840100340080011ae0470c30a323a1691c502107902a1e81470e303d0182223730641960500830c205a0460330071a116810300f0781db03c1193fa0ac02915102004f0630820c10170cc45005927f06d13a032 234 = true) := ⟨by decide +kernel⟩
private theorem all234 : ∀ r < 234, GoodResidue 234 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank234.down) checked234.down r (Nat.zero_le _) hr
private def rank235 : PLift (checkRank pages 88 235 1483 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked235 : PLift (walk pages 88 235 1483 0 0x321e607717e1a009653300e0ab0ec01f00602804e0620b50160c004408b06c03113917d1441d92eb0950eb0e00d50aa00d01e1aa21f0bf0610270572360050b404322a01517c10b1d80df0751211870d42c50a91cc0390be00c0f427c25801d0261420b304c0930420140de02f12021d00407e11540e0381630bd23409d05f12b14110901c17a14c0250b200b02e0a704101311407d2b60bc0c715703713506824a00305e12a18417901b04a0540b10240e702d1ec00a0403e61b101213f1780bb0361f70f118305d0e60860532840db04902c0710d00021d303f2540ba0fb1820092d818d09a01105c3140e503514908f38107015404807a0190cf0220c40a403e13d3b210529a0990ef23b1970080650100010340470a30510c30ce10402102a13c16907918b0ee03d0181a21dc1b915d05008306403304606e0071f310300f16817f07803c14602910e0e20200d704f15c0630170a10cc1cf04505906d08c 235 = true) := ⟨by decide +kernel⟩
private theorem all235 : ∀ r < 235, GoodResidue 235 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank235.down) checked235.down r (Nat.zero_le _) hr
private def rank236 : PLift (checkRank pages 88 236 1487 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked236 : PLift (walk pages 88 236 1487 0 0x1c310203216707703b09600e1450280e101f00634006204e0160b51230c005806c0440311390950761c23ba11714430300d0e001e53208015a02709f06104d00505712d0150302f60942ea14310b0ea0a90751160d40391700ff07f00c01d09e0600260b304c06a12c09302f0140e90740041911580d30a807e03809d0fe0bd1632b705f14101c2f402507300b14c04102e2c30130fd07d15729e1e119b0370c709c05e0032e710826201b14007204a0e729109102400a1130400bb0120c613427926103606710709b14a05d1d40530861eb04918e0e601a00207103f1df2311330c50ba0092600111280f00850350af05c1115f507004815411c01905202202b2180c43a603e13d09911020c06516a0ef0081480010ae15304705b0a30510ce0b802a02113c10f0181043b109803d2811961a20e30640d805a0ad04603300708d2450cd10310e07828c03c0200290e21e71461950170ac04f0820a104508c05906d 236 = true) := ⟨by decide +kernel⟩
private theorem all236 : ∀ r < 236, GoodResidue 236 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank236.down) checked236.down r (Nat.zero_le _) hr
private def rank237 : PLift (checkRank pages 88 237 1489 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked237 : PLift (walk pages 88 237 1489 0 0x3206d0cc1f210209607700e03b0281670e101f00615b04e0d601611804412e0c00cb08b0580313f92df07616609529625a00d0aa0d501e1d90271b614f12200506101505704308a0301383322591430941161d80d40a903910b00c12101d0602c509e02605604c12c06a01402f1420930040741b40de1200d30380a816f07e0fe09d1cb2d005f0f302501c04b12b00b02e0730882920132630a707d3611f90370bc09c00325605e12a01b0681d504a0720e705402d02408700a0400121ec0bb2030c629d2b527903606710705d33a2e60860b00e607102316c00202c03f0d007b1600c50090112542f14d310603518205c1490850da0480af05207020101902b1af02213215f0b903e3bf26b1050650841e900801000103439a18c0d906f0470ce05102a22f02113c21701803d1f418b10f20b16906414738c3b108305a03300706e0f80cd0b76e91f329802007810e02916801709731d1950e21a104f0820ac059045 237 = true) := ⟨by decide +kernel⟩
private theorem all237 : ∀ r < 237, GoodResidue 237 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank237.down) checked237.down r (Nat.zero_le _) hr
private def rank238 : PLift (checkRank pages 88 238 1493 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked238 : PLift (walk pages 88 238 1493 0 0x4506d0320f71ac00e1cf13a07703b10202800601f1a02bc04e01615b0b50810ab1fd0440580cb12e03110110c07618848200d0eb0e030301e14406102704d00508009f01508a06b17c0302895321380750942a110b14319e0a90df00c07f15901d0260c90600f404c08928801406a1c009300427c1421e31150740de03810a1cb0bd07e09d2700c81ee01c02520500b04108802e0130731090dd1b33c30d20a707d1570370031ed26305e0c716201b0680720541e109102400a0dc01204007c1f814b1a62910fc0f103605d06712916129d13f17807105302304900201a0a503f07b1330090c51eb1b00110f003513e09a05c3d92480af05208f04818d1a420d01902202b0a403e0b90c41de57612713d0650ef0081480011f508e03420c06f0e404740907915e02102a0182230c31d110403d0980ee25e0e30641e808305a0330073060501300cd2b10f80c20200a202924517412503c0171a10e218a3d504f0630590d7 238 = true) := ⟨by decide +kernel⟩
private theorem all238 : ∀ r < 238, GoodResidue 238 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank238.down) checked238.down r (Nat.zero_le _) hr
private def rank239 : PLift (checkRank pages 88 239 1499 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked239 : PLift (walk pages 88 239 1499 0 0x4503206d08c0a112f00e0b60c110203b00612417338b09601f0ec0e101604e0ab05804408b0a006c1230312f836509507625b10100d19f17d0eb01e1440270050aa01509f1170430f50bf0301cd10b06b07521309417c1650ea0df00c0390d407f01d1b502606004c0f404212c08906a0140040932941861643d10d311507403823515807e12009d0b201c2580fe04b00b27b02e0411360133490730d20a70e810915707d03700324b16e09c0f205e01b04a05431720400a0240720400120e70d107c0a611e23e16d09b1a626e0360c605d06719a0b02320490710530020e62b50860a507b0091a51550110fb0ba0352020660c51281601b005208504807011c08f0220fa0190a403e0b90c406525328f0ef12713d0080011050840340d911b1480ae0471c60ce0210511ba15e02a01803d35012610409806413c0832172be0d800703304610f06e11a0500780cd29902002930637365c0970170ed0e23361f335b063082439 239 = true) := ⟨by decide +kernel⟩
private theorem all239 : ∀ r < 239, GoodResidue 239 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank239.down) checked239.down r (Nat.zero_le _) hr
private def rank240 : PLift (checkRank pages 88 240 1511 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked240 : PLift (walk pages 88 240 1511 0 0x28003205904515106d00e0cc0b60a11db00603b29813a0280ec01f2150162441c304e2c80ab0620440a006c1500310b50c010103a00d12313920809501e0270e00050150801171aa0430aa03005709f0ca12213826607517c09410030e00c1e40390df01d0a906002609e12c0420140c902f1700041370741cc0932061640de14237b0380a809d07e11501c02505504b08800b06917a13604101327b1630923490731410370a70031f92e807d0b10c709c05e01b17904a00a0870240403170d107201218f0dc0a607c16d22703641909b05d1a60c60b00491340712f200201a08602c19a18e0db00907b1c801126109a0ba03539006605c0c51770af3da13e19907008504802b2190190cf07a1541f60b90650ef1ea1bb0080011981270342240840ae04708e0511480f90210793d80180b803d0c329a0ee13c1261ae0642a610405a08d00703311a06e0460f80cd0501300290201b90c219601710313b03c09734f1460630d718a 240 = true) := ⟨by decide +kernel⟩
private theorem all240 : ∀ r < 240, GoodResidue 240 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank240.down) checked240.down r (Nat.zero_le _) hr
private def rank241 : PLift (checkRank pages 88 241 1523 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked241 : PLift (walk pages 88 241 1523 0 0x1ad03208c05911900e0f71a10771e72c90c10060b602803b10209601f22101616732904e08105811804406c0f603115b12e0b50c00a000d13907601e0eb0950270050610151661170431b650105708a03028a12d0b410037007532703909400c10b01d0df19e04c0262ba07f0b301404208902f1d80042953df0740931cc10a0ff0e903818619d0de1c007e0a801c05f02504b00b36204106902e01309213627b19c0e81e207303700309c29307d11429f0c705e0b101b12a08700a02404009102d2cf0120720d12e70a603611326e11e21b0bb1a605d0b00fc25604905300201a37816102c0860d000907b2260111551d40ba11d0350f01a50660c52021601330af05204802b08f0220850190cf21915414920d11c0b90fa0010080ef0342cc05b3081810510471050e40212181100a302a01816a1e903d0ee4c606428215e09812610403300f0070d818006e1470500461690200291a20b728101703c0ed12509713b08206355b216 241 = true) := ⟨by decide +kernel⟩
private theorem all241 : ∀ r < 241, GoodResidue 241 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank241.down) checked241.down r (Nat.zero_le _) hr
private def rank242 : PLift (checkRank pages 88 242 1531 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked242 : PLift (walk pages 88 242 1531 0 0xe208c05918a03214606d00e04f0771e70060c10b60283110ec01f03b0960161db10217e0620810ab04404e24403106c12e0a028b27f1e600d13901e02712309524f0051ce01537e04d06114f24304308a0f503040515a0bf12d0b407503900c1d901d0940df14306002604c07f1c114e0140891fb0040be2710f40ff07421e1371213261422410380e91ef1861640a801c09d00b1582290bd02e01341c0731cb09216f1090fe0e821100320519c1bf07d09c05e15730c28701b00a26f04a02d1ca0fd09101220407227a0a61400361561d511326e07c09b0c605d0fc23e04900202309017802c07119a03f0090a501107b0e61120ba0351a521a09a0fb05c06617713304805208f16002b0191060cf03e16b07a3a821909911c0010100340fa1762540ae05b05120115f06f0470e40840210ce01803d14811b1ba0641750b80980ee12613118000f0070330ad1dd04611a10f1f40200500291e814723a01717403c15d281130063299312 242 = true) := ⟨by decide +kernel⟩
private theorem all242 : ∀ r < 242, GoodResidue 242 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank242.down) checked242.down r (Nat.zero_le _) hr
private def rank243 : PLift (checkRank pages 88 243 1543 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked243 : PLift (walk pages 88 243 1543 0 0x5913b0820320ac0451dc00e2220cc04f0061460b60c10f702801f1e703b12428001613a06209608b0ab11805804403106c1500760cb23850303a00d0270eb01e3410050950151941010aa06104d04310c05706b0f503019f2af27e09f0bf13800c01d0ea1d90942a20260600df07f1430a910b19e00405602f50d1e40b30be0741211371702950e91420382d205f01c17b11500b07e19d04102e0c809d0130f30fe29407309221d1cb0032110371090e836e07d0a709c05402401b00a0f206822804002d01211f0910fd0e70720dc1ed03609b1840a607c0b00bb3f522705301a00208606702c02303f16d0710090db0110d00a507b1551122b60ba03509a05c3160fb04806616c08f05207001902b1990da0cf03e0e51d314924800100841803405b0fa23c36a0ae32117606f04705108402102a01803d0a33454300b809812623b06425f0c300f0070ad03315e2bf06e13c04608d29a02002914707834401703c23a1b90b70c206313015d 243 = true) := ⟨by decide +kernel⟩
private theorem all243 : ∀ r < 243, GoodResidue 243 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank243.down) checked243.down r (Nat.zero_le _) hr
private def rank244 : PLift (checkRank pages 88 244 1549 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked244 : PLift (walk pages 88 244 1549 0 0x70617413005917f03208200e04504f06d0060770cc11901f0280b61c41b817303b06201612f17e15c13a08b08103110d04404e0cb1c307614500d0b50f602703a01e00509501522c2bc0e008006104d0aa2f824304310c03009f1b620824f03900c37107501d12213817c04c0260a911606004210b01400416502f06a25a0b30be1fb09e0ff0741590e91d80930381cc01c05f00b04b07e0a81e304109d05502e0130bd1580732881362f50030e80370dd1634b317a1bf07d01b02405e00a0bc06808702d0403180120722dc09129f1401620360dc0e74f107c0a60b009b15601a0020bb0490670231d503f0900fc1070090111ec0a51bd1831610350d007b2c20ba05c0c515513308504802208f01913e07023d0da03e0a40cf07a18d0011df01003405b0990ae2250651c73ce0512e41050473da01802a0211ea0d907918c1100b809811b1d20ee06400f00703305a17505004606e1801040832cb02016902943c03c01706325e3a60970f80c2 244 = true) := ⟨by decide +kernel⟩
private theorem all244 : ∀ r < 244, GoodResidue 244 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank244.down) checked244.down r (Nat.zero_le _) hr
private def rank245 : PLift (checkRank pages 88 245 1553 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked245 : PLift (walk pages 88 245 1553 0 0xf82d71690590ac37503208215d00e06d0e200604f01f07702824511903b3120ec4920960160c115c1734210810580310443ef0d604e1670760cb00d3360270b501e0051720eb0c02730151ce0610aa08a0e010104d0570430ca03007555a19f23700c0ea24f12201d1fc2080940262bb04c0d40a911600401402f06a0c924214309e1b51590b34c20e903820712113719200b02504b05f1420410a814d01309d02e19d0c80b20bd2d10730032b90e80371d70921911140dd14105e01b00a04a05404009c19c0b102d01211f1350720910fd1d60360dc21017910814b07c05d01a19b0023240530c604902302c1d518f1340091c920f1610db07103518323207b0af0a526d1e00ba05c04805202229101916c0fb10607003e1770a423d20200100826c03412705b0b90990ae11c13206504705101806f02a1ea02103d0ce07915f28318c1101f52a80b809800f00703305a2d805010408d0460831ba18013c0200780290a20e303c0170b70972170c2 245 = true) := ⟨by decide +kernel⟩
private theorem all245 : ∀ r < 245, GoodResidue 245 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank245.down) checked245.down r (Nat.zero_le _) hr
private def rank246 : PLift (checkRank pages 88 246 1559 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked246 : PLift (walk pages 88 246 1559 0 0x3a60ed0630590ac03210317415d16900e0450060820d701f0770a10e21463060b603b0960160ec0c112f3b105808103115c1b80440e106c04e0a000d1452682e12ed00501e03a2d50f609501512e06134208a08005704306b04d0301440ca0753af11729700c68301d0bf0ea02617109412d17c07f06000401408905602f14306a09e1163c82d30b30e903812112c0741e401c00b2c604b02519207e1a901304105502e06919d16f0b209d0bd0030730e81580370920fe19122905e11402400a04a14c0870404030c702d0120bc0b10720fd1570e70912e803619018430c0dc14001a0020530d10f104909b02306719b02c00909001118f2e70e61ec0352620db10707b0a50af09a0d01f70520850480f00190fb08f02b1d407003e16013e01000118200809903407a32e38405b0b90c41f63a80650180510210fa20d10521903d15f1810792011981481de0c30980070ee0641a335d11b29b04606e1c605020c0e302020001707815e1ae0b718b125097 246 = true) := ⟨by decide +kernel⟩
private theorem all246 : ∀ r < 246, GoodResidue 246 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank246.down) checked246.down r (Nat.zero_le _) hr
private def rank247 : PLift (checkRank pages 88 247 1567 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked247 : PLift (walk pages 88 247 1567 0 0xb70ac0630972b31ae03205904f04500e23a0062460cc0d701f07722e0a103b32b0620162750c11a10f72810ab12f10205803108108b0440cb04e00d06c0d61450760050b530511801e0c00154460612090aa4520801e61fd10103004d1da09f14f07500c1ce2ec0392d401d0bf0f50263d509407f15a06000404c05604217c02f06a0c941f09e0741160be03812134c1c100b01c12c04b0252070de1a905f01308830202e0410c809d1152410033d316f0b21e30730920371580dd05e0a702400a1631090400f205406802d2d10120b109c0721570bc1b30361d60910fd1842870d11a70020dc05d07c05304902302c03f0b000911e1780710110e613418f21b18303543433007b20f05c0d00a50520850480191e00ba02b16c20308f2aa0e50100011770080da03407a1600ae0991df05b0b908404705101802a13202120d08e06f1a403d0a31050791de2770ce00f0070b805a0c30641263a728f05016a06e0f902010415e0290170781972001dd34510f 247 = true) := ⟨by decide +kernel⟩
private theorem all247 : ∀ r < 247, GoodResidue 247 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank247.down) checked247.down r (Nat.zero_le _) hr
private def rank248 : PLift (checkRank pages 88 248 1571 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked248 : PLift (walk pages 88 248 1571 0 0xcd1dd2470631970ac05915200e04f13000608c08210315d01f0280cc07717f1dc0161963811ad0960620ec0ab38d0581680311190f706c08b23900d04e17e0d607600537402709512301e11801506112e28028c10108005734e48503004306b0ca09f00c14410c07527319f03901d27f0bf09421412d1710040a907f16604c0420d406a02f19e0741871160b303827e1212c700b0be12c01c02504b07e1590d304101305513702e19d09d1860030b20f31642de1c007324103716f0921580fe00a04a02407d18527c14c04001206811424009c0f20bc0b137b12a0721900360910fd05d0d10021ed01a07c04905302302c0c603f5170090bb0710110e61e117818f0900351c91120d021b05c0a53c40f013f05202201902b03e0ba11d08f0fb0700e500121a0080da2611c807a0341bc0a40ae05b0990470840511df01802102a20208e17603d1811a42840d926009800f00707905a1983150b81de0641f50830460500202a802901713c0e30a21e90780d8253 248 = true) := ⟨by decide +kernel⟩
private theorem all248 : ∀ r < 248, GoodResidue 248 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank248.down) checked248.down r (Nat.zero_le _) hr
private def rank249 : PLift (checkRank pages 88 249 1579 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked249 : PLift (walk pages 88 249 1579 0 0x970a215e0590ac1971250b70320630060f806d08c04526a01f0281741a217f0770a10160cc2523131ad0ab0960621f30581681ff03154406c04410200d04e15c1a10cb0050760272d503a01e0b50152681232211890572c91180f603004359c23817d04d0d500c1da07526701d0260ea1170940bf0f506001400419f20807f05604229702f0d40890740df2a30381433fa0b300b01c0be0e90251651c107e36505f0130a805504102e10a0690c80031860731ef27d1202120370e80921c016f01b15800a04a0d207d04014c0c702d01206809c11411f0b12942e91630e712a0361e216e1b30dc00201a0a61790231ed03f05306702c0091be0110710bb20411e12903515609018f0fc2620db0d011205c05207b08501902206620f02b4d808f0af0701770011550080fb1a51110340cf07a2e60da0a405b0510990470840650b901802111c08e03d1320e406f29d0d91a400f0070790ad0ce05a15f0ee08316a1260460500201de08d02901706e1a31800d81c6078 249 = true) := ⟨by decide +kernel⟩
private theorem all249 : ∀ r < 249, GoodResidue 249 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank249.down) checked249.down r (Nat.zero_le _) hr
private def rank250 : PLift (checkRank pages 88 250 1583 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked250 : PLift (walk pages 88 250 1583 0 0x1e92cc2830a20780ac1040320590c200606308212504504f1c501f26a18b0280e203b0d70160771030cc3c00ab1960620b60c164605803104e06c04417308100d0e120a0050270d610d01e0cb03a0150c00950b50eb35b22d15005703038004308a10104d08041500c07509f01d22c0b40390940ea14f1fd0140040a92bc12d07f0f504215a06a02f04c08924f09e19307403800b01c2eb21f2f70250be1650ff0a805f04b01304102e1b50d30690c80033340731421201152710370b20e819d0bd09201b04a00a3c70a70dd05e04024d01202d14109c14c2a10b119c11f0bc0362f516e12a0910021571f901a0230490a60fd03f08602c0091ed0113250bb0b02930711be0350901e13621560fc0a51f81341d507b0480520190c502b02209a0f00ba0703300011551280101b108f0342610cf14907a05b0a40ef05104709906502102a0180e412717603d08e06f1f60fa1101d30070330792cd0d90980ee05a04620d0500b80c337715301702917503c1af1801a30d8 250 = true) := ⟨by decide +kernel⟩
private theorem all250 : ∀ r < 250, GoodResidue 250 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank250.down) checked250.down r (Nat.zero_le _) hr
private def rank251 : PLift (checkRank pages 88 251 1597 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked251 : PLift (walk pages 88 251 1597 0 0x1af2cc10f1470780cd0320970ed0591ba00632d0630b704f23b04501f11a06d0280160d71d11e810e07715d2170a11030ab0ec05803116804e06c04400d12f0f71dc2b217e00502707601e03a1451020cb0150950b50610aa1b812e0570301c32b108a06b04304d00c09f2a507528c02601d15b1940390940140ea0041ce16614f4f70560f507f0420df02f06a0c914315a47809e00b0b30e91d91f002514e1655c205f18711601304b15905502e06900309d34007310a12022a0370b22961860bd0f309226501b00a19d0a705e1e315801202d0c719106848f09c1ee1140720b12b90e703612a09100227c05d04902301a07c03f0d115705300901102c2631130b02ac19b11e0710f10351be16d44105c1f807b1b20db3180190520850c502203e19a0700ba0010080100af12803416108f1770da0cf1331b114905b07a2b608405104702102a01803d06f1bc08e23d1df12716b22500700f0330792600a31811c705a13d3220460830644a40290200e301708d15303c06e 251 = true) := ⟨by decide +kernel⟩
private theorem all251 : ∀ r < 251, GoodResidue 251 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank251.down) checked251.down r (Nat.zero_le _) hr
private def rank252 : PLift (checkRank pages 88 252 1601 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked252 : PLift (walk pages 88 252 1601 0 0x1f506e0f91310cd0d80780321800a20ed00615e0ac38306304504f11a0e201f08c0280161740f829b4fa0d715d2bf0770580960cc2d70310620811681ff00d04e06c15108b0050e101e2a617e10d07603a0151c409506113a0eb0b51b805724512303012e0f604300c04d3800750d509f10c01d1010ca0600140b40a900430529824405611736702f1ab04206a07f04c13807410010b00b01c3410931aa0250b30e905f1650a814e01317005519e04102e0030c82eb09d0732bb1a91920370e821e0920bd01b0242710a700a0f304a04019d01202d27d06833f1c00722ba10911f1910e70b12ad0f20021633570911cb07c01a05d08616e1794040090c62b919009b2281400b01132ac0e603512916209026f19b13405c0fc0480190db4100520222e703e02b0ba00100807011d0f012808f0342563c42261551b10cf0a405105b1491eb02104701811c03d02a06f0990e416b12727915400708e0fa0331051321480790a305a05004608306429d0290b802001708d11b03c126 252 = true) := ⟨by decide +kernel⟩
private theorem all252 : ∀ r < 252, GoodResidue 252 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank252.down) checked252.down r (Nat.zero_le _) hr
private def rank253 : PLift (checkRank pages 88 253 1607 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked253 : PLift (walk pages 88 253 1607 0 0x8d15f2240d80f91f503207818c00e0a213c00610f0971c604504f2000ac01f15e02803b01606d1520f81dd1300cc3d919607710e0ec0a105803115d0621c504400d08b0e106c0051681ad0f722203a0d60150761021e70a00eb0612be0c00b503008004d06b04323924500c0e03741cf07501d15b02614403901406000409456a0b40bf05612211718804202f06a29804c25b0d407409e00b01c0380c915a02509312105f3fb0130f40e917012c05507e00304b0690c82130ff1370370731922070920bd16401b0e814d02400a05e1cc04a07d0122d202d06808709c2f60721583e01090b10e72291d700203609116301a0230a60fd08603f2050090110532880d109b30110811e21c14b0710b00bb0351622630fc21009008501919b04807b03e02205202b09a0af0010081d50101f80700ba16103408f19a1e01332030fb07a05b34805104708402101803d02a1f741b06f0ef21a1270e419900734716b2020331b00ce05a0792490501f60460980290200640170ad34603c16a 253 = true) := ⟨by decide +kernel⟩
private theorem all253 : ∀ r < 253, GoodResidue 253 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank253.down) checked253.down r (Nat.zero_le _) hr
private def rank254 : PLift (checkRank pages 88 254 1609 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked254 : PLift (walk pages 88 254 1609 0 0x6e0ad2d912608d1af20103216a0d800e07800613c09704504f1472900630ac01f02803b01629c19715216906d0d72b40770cc1300a113b05803110e0960c106200d04e04420b16800506c15d1ad15103a12f0153070a00760d610d10205713a0610c003004d2752ca04300c22d0e008a0f612e02601d07509403909f0040ca0a90600ea0b40562151b712202f06a07f11704c0df12d07400b10b0d401c0381e502510024f0930b301316544605511623700304112c02e04b1cd06907310a0371420c827e1b509201b1643fa00a14d05e0e81ef04a0121a905402d0680d22ba0c707210924d1413af0360bc00209111f0e704901a3c71cb0a605d25800902c0dc01106709b1570715001080b045c0e61b303511e0bb0901ca1130f101904808526f21002203e02b0c506600110701021b1d51f80700e503408f4410fb12826e05b15507a2db1e005138601802a03d09921a11c0ae11106f0e40b91df00713220203329e1540ce0a307905a3232fe18d0c30460201d30170b80980ee03c 254 = true) := ⟨by decide +kernel⟩
private theorem all254 : ∀ r < 254, GoodResidue 254 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank254.down) checked254.down r (Nat.zero_le _) hr
private def rank255 : PLift (checkRank pages 88 255 1613 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked255 : PLift (walk pages 88 255 1613 0 0x6e0ee2b515f13118108d19803217500e16a0780062fd05904f0453c206309701f0281800ac06d01603b0e208c1ae2f016922f0771032fc0a10310c105814606200d08104e0440ab01e00508b03a1961ff1512ef01510212f0cb1d040b0570950a010d0800300eb04d04306b00c08a1db15015c1ac0260f601d12e3430043120940a90ea0601940b405602f07f15b1b706a04232a0df00b04c0f509e07401c02517c1000380a813815a09301338b0551211b600304111602e24304b18717010a09d0730371420c801b0ff09200a0242721fb05e11512040701204a02d06835919115817a0dd07219d0362960020910b11b411f1d716e01a02304905d0091a805303f02c01117909b07131a1081401570b01620350bb23409012901907b1130481a705c03e02244f05202b09a00118f01037b2041f80af0700340ba1ec14a16c11205b08f0fb08419a07a0470cf01802102a03d10609923223e0ae0ef06f00711103308e1822612ce1321760790a30500d90ce08301706422502003c0ad1c7 255 = true) := ⟨by decide +kernel⟩
private theorem all255 : ∀ r < 255, GoodResidue 255 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank255.down) checked255.down r (Nat.zero_le _) hr
private def rank256 : PLift (checkRank pages 88 256 1619 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked256 : PLift (walk pages 88 256 1619 0 0x21906e0e315f1480b808d12616a00e13144c1980060a20d820104f0450c206301f11a0970ac02806d03b01625f12508c1804251521740cc0310d70772fc1a205800d0c104404e10e0050ec01e08b03a25e2cb06c26a12f0d60150761b935d0a018a13a0301d00c010d06108000c0e01db08a12319506b1ac0262ee0140040ca07522148809f09406010c0a905607f02f06a19404c04216608900b38c1710f502501c54418803809e0a810005f0e90130b30551c20031b616504107e2ec02e04b07309d30410a0373c901b25a00a0242bb05e0b22660bd29701214d02d04012b04a0dd07d1a906809c07217a1410020c70fe0911fa0b10e729601a20605d00903f05316e0112350670dc10807109b2a10fd1401352640b00350901620190a50f11290480e602236305c41102b0c500100801015610724b0af11d3ad20403414a08f12816c0a418305b1770840470180c40cf02a06503d37a10620f2260ae00723200f03316b08e0ef1111df0fa17605a0791bc05001708304602002903c1f6231 256 = true) := ⟨by decide +kernel⟩
private theorem all256 : ∀ r < 256, GoodResidue 256 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank256.down) checked256.down r (Nat.zero_le _) hr
private def rank257 : PLift (checkRank pages 88 257 1621 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked257 : PLift (walk pages 88 257 1621 0 0x15f20e11b2250ad28506e0b80ee08d00e1c70f90a200605907813c2e504f04501f0630280ac1f501603b0e215e0b714710f08c1a31741970311300770a10cc47100d0580c10441ae00501e10e09603a0270ab06c12f1681960152cb0760f70cb1ff32c0a00570300c009506100c04d0aa0eb6a208a0e006b2b202612e0390040141013750f609f0753cb05609407f02f0ea04c0df0b404206a08900b1da27416602501c1000c90740381f122013805f0130e905500307e04115a02e08804b1aa14e1700f457641407318703709d01b00a0920a70e80bd1b50b227201211508702d06804a0dd27e12b0d216f07209c0020fe13617a0c744509101a05d02300924d04911403f01102c0671cb21d3bb0d107109b1351570c60fd0900350bb0b00e601904816202207b14b03e0521ed00106600801009a0700fc1340af26f1be0ba03416108f11d14a07a11205b1280471c901802103d02a0fb09913e1e010620f0ae0073180b906f03312718208e11123205a33c0790460500170c30ce02003c105098 257 = true) := ⟨by decide +kernel⟩
private theorem all257 : ∀ r < 257, GoodResidue 257 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank257.down) checked257.down r (Nat.zero_le _) hr
private def rank258 : PLift (checkRank pages 88 258 1627 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked258 : PLift (walk pages 88 258 1627 0 0x2551052c211b0ad3851b00e306e16a08d00e0321ea0060f907836c05904f0cd0452f110401f24801606d0ac03b1d20e20b708c0ed18010f0312534581dd39007700d0d704e04426b00506201e1190ab03a1d10271e80ec0150f708b1c512f0a02520cb0760d61510300c008026a00c04d0b510d0430aa1e70260eb12306b00403901428e0f60753e520a05618910102f21504c2fa07f0420a915b00b06a12220917d01c1660d40380741ab0f52b119f09e05f01300305507e1c202e04115a12129808804b3732731930730f403701b05e00a1370a714234e0e811501205417b25a15902d04a06816414d0f30720361860022ba2121361cc0fe01a0230e705d0b100933319103f0490110863d40670f216e09b1080711400fd1350c619c2580350a51bf0190e602216207b05c0f103e0011290080d001013f07009a13418f0c50ba0af03408f2270e51d50a404714a18316105b0f00180210510cf02a1772560fb06f00700f1f70b922603326e0e408e0ef05a1825bf07923e04601705002003c13d029 258 = true) := ⟨by decide +kernel⟩
private theorem all258 : ∀ r < 258, GoodResidue 258 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank258.down) checked258.down r (Nat.zero_le _) hr
private def rank259 : PLift (checkRank pages 88 259 1637 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked259 : PLift (walk pages 88 259 1637 0 0x3c0fa2551322da0ad20e1b00b806e00e15f03200608d0a21c705907818c04f0cd0c202806301f01620d03b11a06d15e1af0b716914710f08c0310ed0a10f805800d07704e04408100506201e0961f41ae02720003a0b601521708b22f10e0f717343e0761960a00cb0300570800c010200c0433140aa0950263380e003900406b01408a12e29a0ca0750d509f15005602f1011ac06007f04210c04c00b0df21506a01c0ea17102539a0380c90d424428d0740130be00305f05510b19f02e0a804106904b08816512c14e0d301b2bc2ec03702400a09d09218705e0120a70bd0540b207d04006802d1d804a28b1a92c71640020360c72420d209c01a02305d1090b117a00924d1582de01102c03f0491911b40f20673c80710d103519c1350fd0c60a53bb0190b01d60222dd04811305200102b00801012909a1070d019b1ca0702880c50340a40af2ac0ba41d1be16104711d05b01802143612802a1830650cf09906f00700f0fb18e0ae0331bd3a008e0791d40a33d105a16b083046017020050105029 259 = true) := ⟨by decide +kernel⟩
private theorem all259 : ∀ r < 259, GoodResidue 259 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank259.down) checked259.down r (Nat.zero_le _) hr
private def rank260 : PLift (checkRank pages 88 260 1657 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked260 : PLift (walk pages 88 260 1657 0 0xd903c0ce0c31762490ad06e0b818d00e50b0320060e311b0a205916a08212618104528509702801603b18c13129d0ac1bb46606d0b71d210f08c0311250ed1a300d0581690c115200504417413001e2472000272d806c0150b614608b10e3211241e80ec1960f723b0302520cb05712f00c04d0611f30e00aa0261450b50040eb17e0140f622e1c42821721db0750d546305632b02f07f09404c04200b0b40890df0ea06a10c01c02503812d4620c90d407401309e18800310005f02e22004b0a810b0690410de0881930e901b12c1703290c800a03714e1871370120ff09214205410a07d0e821302d43a04a12b1d814d16f00203625a0c709109c05d1ef01a0230bc0091362122360530b101102c04908662b29637d14c37109b0710350c60d11350e60a51080190bb0b04123d404803e0010520100080f107b16d09a1f90d012919b0701340341070e508f0af4b60471562a011201811d07a02102a0da0651280cf06f09900700f0c413303308e0e40ae1d424a0a31111f705a0ef046020083050017029 260 = true) := ⟨by decide +kernel⟩
private theorem all260 : ∀ r < 260, GoodResidue 260 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank260.down) checked260.down r (Nat.zero_le _) hr
private def rank261 : PLift (checkRank pages 88 261 1663 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked261 : PLift (walk pages 88 261 1663 0 0x291270640ce06e21a0c32551c81eb03200e3613c400611018d05926d15414808216a04504f18101f01606313c4f11de0f90ac17506d2541531af18c10f0313dc00d0ed2a908100504e20c0441dd0f801e0270621522900150ab2a81ae0b627708b22315d1460ec0300a00d61730570c01dc00c04d0610951181b902601d03900408a0b52ef01412316717e0eb0f618907509f0ca02f0bf24507f1fe04200b15b0940df0b463c0ea01c2fa06a0890381c30740132c912d05500314f29909302e04b07e27404166f0a80de14308801b1c21700f429800a0240d307309d4470120ff32907d05415904006802d0a716404a0871920021c103627f0d207224e26601a05d0230090911fb0a60531e30b101102c03f08604917a16324d16e0710d10350c60fd0901fa09b5420221400190bb4060e60b000100808502b01014b16d2d10660700f12052ad2e90d01840340c508f0ba0af0471be15601824b03d02107a02a0652c41610cf09900700f21b22708e0fb0330ae0a324a0b925649b52604607938711c05a020017 261 = true) := ⟨by decide +kernel⟩
private theorem all261 : ∀ r < 261, GoodResidue 261 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank261.down) checked261.down r (Nat.zero_le _) hr
private def rank262 : PLift (checkRank pages 88 262 1667 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked262 : PLift (walk pages 88 262 1667 0 0x170ef03c0ce06e1a51990981820fa0c308d00e0060b80a23301101d32920594680ee0450820d801f0280161980973860f91ea0c21bb0ac06d0e246710f03111a2910a100d0580051a304e1250cc04406213b01e0270f83530155cb1ba06c29c8231192840e108b1a20300a00575d716804d10200c0f706112f35e01d15106b0390040b501415c08a10d1a10eb16709f2761c415007502f0560d50bf18907f00b04c0422d60df0b401c02510c03831f0893440131c307409e2090031940c902e1fd07e05f04104b15a3d81160880e906901b0f410b02400a1930370c80730d324f0121371b605e05407d15904002d0a716406800210a27f34e2130f312b03607201a13600929714d0fe05d1142df01102c07c03f0670e70860490dc16e2ae12a0350c61d70f209b09013505c0fd0220191130bb0e600100803e02b06601016d4451d62951b30700c52890d009a1a70341ed10708f13f0af0180ba0e533202103d02a06541107a12800f00723f06f0990cf2040c403308e0a32f40ae20f1bd0b90461b107905a020029 262 = true) := ⟨by decide +kernel⟩
private theorem all262 : ∀ r < 262, GoodResidue 262 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank262.down) checked262.down r (Nat.zero_le _) hr
private def rank263 : PLift (checkRank pages 88 263 1669 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked263 : PLift (walk pages 88 263 1669 0 0x2002906418e29f0fa06e09818223e1a500e0c308d00613d0a24a83300b827a11b0590451d304f0d815f01f0160cd1f606d0971810f90c21041de36c08c1531751d20a100d05811a00508115e04e16912501e09613b0270150c10ab03a1ba0b635306c17410e2470300a01460ec15d0570760d604d04300c1c50c006101d1730040394192460b528f01411808a0e01450eb23a09f29b0d507502f13905607f06000b0425542ca1502e206a01c0250890381a012201325d0ea17d0030741380550c90be02e05f4bb04104b0931b71fd0de15a0b302401b14300a3cb0e909d07301212c0c818705424309205e02d1fc2bc0402675d300206827308744810a19e03601a19202312b00909c24205d0bc07c0110911580a602c0b11410e734104911f0352121850f20712960d12d205c0190220fd0bb1130012ea0080520a502b04801011e16d1bf0701d61290d01840c508f09a3bb0341a70a405b0181070e513f02116119b08403d12802a00f25700709906f0cf0c42631f803313310608e1550b90ae0e404605a227079017 263 = true) := ⟨by decide +kernel⟩
private theorem all263 : ∀ r < 263, GoodResidue 263 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank263.down) checked263.down r (Nat.zero_le _) hr
private def rank264 : PLift (checkRank pages 88 264 1693 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked264 : PLift (walk pages 88 264 1693 0 0x1720f0500640294da1b124a06e0ef1820c300e00647608d60f13d0b80ad0e31101df18d07804511b05901f01602803b09706d0cd2194751a426d08c0a10ac10f0310b733c07700d00515e2fe16928508104401e2010270cc0151300f80c11030ab1970b606c1520300a010e17411918b0ec07605715d00c04d10219606101d17f0044000261730390140e010d1d01511183b508a0eb07523a26a02f0bf10104c00b0600f61db09422206a0380250a901c1170131500ea0df1ac1220030d40be21507402e0c912d07e0930413f23680a814f0de18801b0b314300a1210371f12b10730120540f40d30c80bd07d32a05e02d1151aa0400020dd08706812015914217b01a38002321f00909c07205d0c71360110fe07c1ef0b102c03f06704911f0860f21091c03a40351850c614c07101902224109024d0011570081cb07b02b0100a508504810817911e19c0f11900340c50d013409a08f1f92d10181a70a40210af03d1780e502a07a0da22800f00706512806f2880c42940332dc0fb0a326315508e1060460d905a02027b 264 = true) := ⟨by decide +kernel⟩
private theorem all264 : ∀ r < 264, GoodResidue 264 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank264.down) checked264.down r (Nat.zero_le _) hr
private def rank265 : PLift (checkRank pages 88 265 1697 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked265 : PLift (walk pages 88 265 1697 0 0x200d903c02906422720f1270ce47709800e3561490065db28708d1541100ad0e30b830c13d0450592e716a01601f2aa02818d06d0ee1b02020cd1f61a408c03113c0e20ac0a110f00519805807735416904401e0270620cc03a01509626c48d06c3c30c110308b0ab0b60300a007611915d05714608004d00c04325f06123b01d0f700402620b0390b50143c20e015119608a10d11809f3db05602f07548b1ff04200b0ca06012e2e33451c40250381b801c0df01315008918911729a00315b09e0742691a002e13807e05f04122d12d2090691da0a802401b08800a0e914f15a2501211fd0120733430c805407d04a12c02d05e2200400022430b20dd0681151fc19e01a12000903602321309c0c73fc1920bc01105d05309103f02c1a90670a604908619d11f2360352df0f221214c07101902209b05c00118500807b0522f701003e0660480db17908510837e1620700340c50d019005b16d01808f09a0211b31f913f04739603d02a06505110700f00720406f1830f00c41d503308e14a24b1b20fb0a30460b905a0ae017 265 = true) := ⟨by decide +kernel⟩
private theorem all265 : ∀ r < 265, GoodResidue 265 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank265.down) checked265.down r (Nat.zero_le _) hr
private def rank266 : PLift (checkRank pages 88 266 1699 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked266 : PLift (walk pages 88 266 1699 0 0x1711103c0200830792570642631bd16b06e00e0ef1270060321491b10a208d1101eb0b80450590ad25601611b03b02806316a1811d30970cd06d1b00f91480ee0310a108c0b710400529e33013c05807716904408101e1de03a0150ed06c2d91301f50cc2a908b0c10e10a00300b610e0764270570d600c16804d23b0ec04301d0040950261a203929c36b0140e006b0b533a08a18a09f11817302f35205607523a04c00b1f30941a112e0600250380a906a0b42e30130df1b810c09e0030891892450742d614421502e05507e05f04b12d0930410a82ee0690b300a10b03708811637532b1430120e90730c80540bd02d07d22c05e0920400023fd0a71cd1aa0dd0b218701a0092c81200231f01fc0d209c0110f30530bc13605d12b02c03f0a62420dc0490860671140352c723611f0e71ef0222eb01907100105c0bb00805201011302b0b01852a20a50480850e626511e0340f11790700c501809a1290d036402108f0fc24007a1a702a0af04708413f0071781072dd1611e106f0cf0c41280334f509908e42b05a3190460a3 266 = true) := ⟨by decide +kernel⟩
private theorem all266 : ∀ r < 266, GoodResidue 266 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank266.down) checked266.down r (Nat.zero_le _) hr
private def rank267 : PLift (checkRank pages 88 267 1709 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked267 : PLift (walk pages 88 267 1709 0 0x170200460a303c0290790e406410635717700e06e0060c303208d12718e1a50fa0b81b10a21f704501615401f08203b0280e307821a20e0cd0ee18d06d14813135528603100d0b71530052b60ac0d707704417511a05804e01e02706201509606c0c10f85730ed56515208b10e0b60300ab2910570e111900c07604d20012401d0430040610260952780390c00140e006b10208a09f0b515c02f1180751b91d007f0566dc00b0ca2830940601f302503821612e10106a01c0131c419508900311709e16607e02e0d40ea0550c904b1a005f0410be1001380691da0b300a4a302417108822d0120e918809d1ce0736a514302d0c807d0f40920400023371d90a72742ed06810a08700901a24303609c1590e80532370110bc13607c1c104905d02c0a634203f29714d0dc0670b10e714103537325a11f01919d09b0010fd00805201007b20609002b03e0a529604806608514c1850342d20e611e1e20700181340c505b0210d012905107a08f11202a0650da04700710708411d2d11ed06f1614390c40cf03309913308e05a0b90fb363 267 = true) := ⟨by decide +kernel⟩
private theorem all267 : ∀ r < 267, GoodResidue 267 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank267.down) checked267.down r (Nat.zero_le _) hr
private def rank268 : PLift (checkRank pages 88 268 1721 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked268 : PLift (walk pages 88 268 1721 0 0x171be04602003c0290ae42b0640e411c2ac1ec00e0061770c33320320ce13214908d0980b826f04505901601f03b04f0e30280820631eb20e17606d0c21481df0cd13103109708c00d0a10053173611530ac04405807710404e01e15e0271bb01506c0ed1691801303481a30a062808b0300ab0b60e10d605700c0761194bf08001d00402606109506b0390cb0c00142f108a10d1f409f0b515c02f07511825f05626b1d004c00b20b3462460600ca0250942b32bf01c0df01329b06a08910c00309e22239c12216605502e1890ea23904104b2ef3513832be0be06900a0242fb03714f22115a01209d1160881430d323807305402d1f107d05e2c90020f45f01370a70680b21c201a00910a0231591cd0e816414209c0110c70bc05307c29804913602c12b03f3e43be14d0b10a63fc0670860351861fb0190220d100125a0fd0bb01012a1c002b07b31c0a503e0900480660850341a81080e62ba15709a11e0180700210d00c505b0f108f12905121d0af02a0071ca0470a408418413f25811d0e51f906f18f13303374a0990c408e16c 268 = true) := ⟨by decide +kernel⟩
private theorem all268 : ∀ r < 268, GoodResidue 268 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank268.down) checked268.down r (Nat.zero_le _) hr
private def rank269 : PLift (checkRank pages 88 269 1723 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked269 : PLift (walk pages 88 269 1723 0 0xb93640172dd0200460500290a328811108314a00600e06e2330e40ef18e0320980c30fa12708d04521b3f801601f15404f02803b07818211b30c0631eb15f06d0c21310310971b02db00d1260052491c70a104410f0ac0d708132401e06203a01520d1750c106c0cc1300963f62b50a008b0302910b62790ab00c0572300e10d604308000404d03902620006b0952e518b17f01412f08a10d0b502f0aa15c0d50561e817304c00b1ff04207f1670600250f60eb09401c1c40130bf09e06a0891010030df13911717207407e05502e04b3f30410ea0c909353c05f00a01b2b20240691001f20b310b08801215a1941211fd1880730d30e902d1430c804000204a12c0bd1370680b201a14e0091590232200361cd09c1641420110e80531f012007c02c19e04903f2c81e40a628c22b0b10dc1d80671090350190e709b0010710080d117a0100bb0521e313502b03e38c0a51c01d714c0660483731130340851570e61fa0180211401790c505b0ba1bf05107a37200700f0a403d1b30da0af0841071ca15637e03311d21006f05a1330990fb1be 269 = true) := ⟨by decide +kernel⟩
private theorem all269 : ∀ r < 269, GoodResidue 269 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank269.down) checked269.down r (Nat.zero_le _) hr
private def rank270 : PLift (checkRank pages 88 270 1733 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked270 : PLift (walk pages 88 270 1733 0 0xb908e0171be0202a103c2dd0290460a331a08300613e2330e411c06e0321ec1322a01770980ef05908d26301604501f03b0780280631820821a523e3ad06d11b0e315f0ee0310cd13117600d08c0050b716a1a40440580a114828601e01503a11a18115e0ed17518c06c0c13ea0962011690301250b60a027923c00c10e0ab19704304d2f200406102614639e06b09512401420012f21835309f08a02f0aa27819605613a07500b1021f404c1730421450601b901c1d00bf3f401312e0f608910c0030b409e0df22e0740d415b02e25e05504b1b80411db05f16600a09348b0c901b02414f0692511000880b31940121160d32091da1b702d0541887c60920024d514304012c1c201a0680a70091e503610a1b611519309c08717b0110e805328031e0c707c02c1e404903f19e0a60671090b115816f2e05ef0860190350013420080711410520c601007b0bb19d02b05c03e0480a514c1910db06621e0341130851400e63ca01807002109a2eb0fc05b0511e212900713400f08f21d2de04708414b0af1120331610e515624009906f0cf24c05a 270 = true) := ⟨by decide +kernel⟩
private theorem all270 : ∀ r < 270, GoodResidue 270 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank270.down) checked270.down r (Nat.zero_le _) hr
private def rank271 : PLift (checkRank pages 88 271 1741 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked271 : PLift (walk pages 88 271 1741 0 0x6f01705a34c02005007903c24c02921004610600600e0831110e431a1603c811c03213e0592701e00c30b80ef24b01601f04504f03b1b10280630821822324c213d06d11b2b71df03113100d09720e0051d308c4b504416a18d0a101e18101502703a06223d1ea0e241006c0c119808b0301252ce1d20f82010b633c00c0a00ab04305708010300401d0262c11972a90140c006b2f209512f1d116808a0f702f6011c53dc10d05600b0750d52c004c07f04206001c0ca06a0250382d801312e1b900309e1c46000b40a910c13907402e0551172bf0411db04b07e05f00a0c909303701b3510f517d0692390880a80121002510d317111607305412102d2210022fb0e904017c14328d01a06802300910a0360a70b208717031f09c0110720d21201640530c70e802c14203f1c11aa14d0a60fe0b10670dc1e410908615800103509b0083f01630d10e70520101411a904805c02b1e303e0a522a10814c0b00340850661131621cb0e60180211401a811e0c50ba0d005105b00700f03d14b2290471b30650da1071561120330e513f27d1ca240178099 271 = true) := ⟨by decide +kernel⟩
private theorem all271 : ∀ r < 271, GoodResidue 271 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank271.down) checked271.down r (Nat.zero_le _) hr
private def rank272 : PLift (checkRank pages 88 272 1747 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked272 : PLift (walk pages 88 272 1747 0 0x11d0c452a0170b90fb05013307902903c08e04600600e0ae0d920411116013e0e423303206e0590ce11c1bd0c308d27001f01604524b18e02803b1490d80821c80e323248406d23e37c00d1763c71990970050ee05804428720e4e80a104e01501e0271040811a406236213c0e206c29e3930300ed1300cc0c108b00c2191bb2612010430a016900402604d0390610e11190141dd19706b29d0cb09520c2cd08a02f16809f1ae10d0aa05600b07507f11804204c01c0601dc09406a02503801312e1ff00309e36c0891450b41c402e0550741390df04b0d419504100a0ea0c905f0be02401b1b812d16606908809d0b30a80120730d313810014f11625102d17100232c0402d616518805e21501a0090230bd06803614e0870ff09c19f52f01111517015905307c02c1870e809103f12b05d28027419e0670a60fe0b113601900103522b1140082070d10520101cc0e712a0480c607b02b2730bb03e0a50b01ef15750606613503416e11e21e02101809a0d00702122660ba05100700f08f14b03d2290471070a42590652111120840331781ca47a06f099 272 = true) := ⟨by decide +kernel⟩
private theorem all272 : ∀ r < 272, GoodResidue 272 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank272.down) checked272.down r (Nat.zero_le _) hr
private def rank273 : PLift (checkRank pages 88 273 1753 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked273 : PLift (walk pages 88 273 1753 0 0x6f01718402035905a0b90501be0290f003c2b900604600e0a30ae36511121c0830e417703221011c06e0980591a60fa19a01f1ec01604f0282f50631491541d40ad0820d813d1c800d17606d0310970f900545e0b70580440ee08c2262f403a01e0150270d70a10810e215306c27a36f13c1a411a0300960cc0ed0c100c13008b3930430570a000404d01d0800610391520142a906b11913b1972b508a0cb12402f30a0b520c1ba2181ae00b18b14605604207f04c01c06015c02503826c1730130bf12300312e0f60890b416702e10c05533a0740d41451170df04b00a1e705f24609306901b2830374e412209d0887a10b301214407310b22d1f202d0d310004a0021e60400e905e0921b70bd1430230090f403653c21506822c17c10a0dd0111152e21d907c02c0531fc1871204af03f1aa1b60c70672201c10bc2b00a60fe00102208609b0081140d115801007105216314107b0e702b09004803e0bb2e00660a50b01911571350341e32ec09a0181d70d00705ad0510e60f100700f27202a03d08f0fc0da0a40470af03306508411211d2051b321d161 273 = true) := ⟨by decide +kernel⟩
private theorem all273 : ∀ r < 273, GoodResidue 273 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank273.down) checked273.down r (Nat.zero_le _) hr
private def rank274 : PLift (checkRank pages 88 274 1759 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked274 : PLift (walk pages 88 274 1759 0 0x1d60170202d20e51280c421105005aa4608e0290fb00600e2c50461550642f611111c03262d41306e1831601770e40c30592701271a601607802806308d0450820d80ad16b11038900d1820e303117606d0050580b72dc0f90ee08c1eb04412601501e0a102704e3df08110410f0d713c06c3631c70e20301a40cc1bb0960c100c08b05704342a00414701d07604d0261030141520e118013b06b23011932323c41d0c009508a02f0b52f218b00b1ae14605604207f04c29001c1c50380250e006a0130bf00309412e3910893600f602e09e18a1ad2170a90550d404b0df00a05f28f1170242bf0690be01b25203720a24609d0f501216610b18932d0a80d302d14400205404a0402be19405e3f30922450bd00903602325108706816514301114e10a2381c207205307c02c15918717004932b03f2d50911cd3e512b0676311aa0190010860220dc10900811413616f0101581e40522c81410901b502b12a0c60e70f20663740a522a0b01911350340180210851d71e30511fa07014000702a00f0f103d2120470ba3be0a40af1906d80331340651561e2112205 274 = true) := ⟨by decide +kernel⟩
private theorem all274 : ∀ r < 274, GoodResidue 274 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank274.down) checked274.down r (Nat.zero_le _) hr
private def rank275 : PLift (checkRank pages 88 275 1777 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked275 : PLift (walk pages 88 275 1777 0 0x1120171d616d02011d31c0c40e546e05002903c0b921100600e0ae23419b0640831ed38a03211116c1d51f806e0980ce0ef0590c301607801f04f0280fa4130452700630ad10516b11000d11b08203115f0050e30581761820c20b70ee1bc07701e04403a01504e0620d71df08120210f3250e217506c0300961f60cc13c26e23d00c0571981bb00407614701d04d03918c0260800140d606106b0e120d2a91193b90cb02f1970c028529d0b500b1dd22404209f1ae0d501c04c06002530a17f15c0e03610031182780890f60940bf02e12e60f31618a05520b09e0a90d400a07e04b04105f22e0240690df0ea01b0c912d2bf09301208832109d40d18905417d1661ac0020de04004a13836b05e4591e60bd0090c801a0230681b708709c2090110b21430722a50dd17c0530ff0e802c29904907c0c709103f25005d1b61201870190f30010860b109b45710900822b0d101028c0710523d82bc18602b0c604809005c24f1410bb0663360a519d5210db0180210d01131351e319115720605100711e00f08f04703d1a80f119c2df0ba1bf0650fc033134084241099 275 = true) := ⟨by decide +kernel⟩
private theorem all275 : ∀ r < 275, GoodResidue 275 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank275.down) checked275.down r (Nat.zero_le _) hr
private def rank276 : PLift (checkRank pages 88 276 1783 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked276 : PLift (walk pages 88 276 1783 0 0x2960170840201d615618413f05011d31c07902908e05a00e0060461060ae3400d913303208314a39711126535906e0ce24c11c1b205901601f21033303b08d0280a20450fa0630d830100d23f08211003115400532611b0cd05806d1260ee0b707701e04401502708c0620810a11040ac0d710f1df11a1d32cf03006c0964450cc00c13c1250570040ed2310760f804d01d29e0140800d629210e1af4a806b18011920d3620cb02f0c00950b50ec08a00b1ba1240aa04201c2850d504c02515c07f1d101300313a11836d3ab1b90f609412302e0b40eb12e33b1dc2530a905500a0412cc10104b0241720df3b706903701b0f522e0120c90ea0883150b309d1891ac0d302d00210b04a15a04033905e2d70de1160090360bd01a1b70c823909c1210111ab1431fd17c1650a71c20d202c35e04914e29907c03f1930910bc24412b1b612001900109b0220b11aa00828c0a617b1cd01007b0d10e715802b0c616f03e2980bb09024f11f0661630f209a1860b00a50181410210db13511307023607a0072671851d702a1b412903d4301623a50f10652350a40330af5d5099 276 = true) := ⟨by decide +kernel⟩
private theorem all276 : ∀ r < 276, GoodResidue 276 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank276.down) checked276.down r (Nat.zero_le _) hr
private def rank277 : PLift (checkRank pages 88 277 1787 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked277 : PLift (walk pages 88 277 1787 0 0x1709902013411227205033506f23519054702907905a1280060c40b90f00460a30ae1780d90322710830982340ce1e126506e16c0160c304f01f07805916002803b0b81050450ad27013200d1490821d416b00503118206d0972c411b0e30580ee01e04e01507702703a0f91040a10ac2261eb3bb29310f08115316a03024a00c0cc15e0570b604300462b3311bb0760a001d01406115208016910e1de1d211906b0e109502f1a33300b513b1745ea00b0ec2240560420f707501c04c07f0380250600d50030130e006a1730ca17f13a44309402e0b422f12e08912323b2230a900a04105507429005f02415b17e17203701b36c25f0120f50be0930ea0b31b83e812d16602d0020542b307304a10b04005e35f0de25e00911601a22d0bd0921210e928e01109c1da18850a1432ca0720d202c15904907c03f0dd05d1150910bc0c72991930010f32440220672500080b10a617b0710100d12a413605207b02b0e705c19203e0c60bb12a2e111f24f5b00661860850a509a01821317a0db1c01130d000700f05119102a0c538005b04703d5af11e0654ba1850a42060331cb 277 = true) := ⟨by decide +kernel⟩
private theorem all277 : ∀ r < 277, GoodResidue 277 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank277.down) checked277.down r (Nat.zero_le _) hr
private def rank278 : PLift (checkRank pages 88 278 1789 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked278 : PLift (walk pages 88 278 1789 0 0x1708438c0201bf4231120cf06f0da15605019016d02900600e04624d11d0b92050641611a70a30320ae4ec0d90831110fb15506e2950161d516c01f04f02805908d1b203b1600b80451c900d10506308219a44700503109715406d1d42dd1820c205801e04e01503a08c1a50270440a10621481bc1311762321df03026315300c18105706c0e20c10042c312504329e19835701d0610143f80ab0800a01d210e20115226216902f23d09521913b1240c000b0ec05604219717407509f01c04c02518b03806000311806a17f3550e01a215c0ca33b09402e1b90b40891e822f05510100a0411ff0a907404b07e10c0241ad01b1170121721390c932e09333a19508826b0ea02d2a70021fe09d14f04a0404b21ac07305e1f217d0091160230360f40921210bd0110e90c812c2211da05309c2be07202c1ab03f04913721505d19f0dd1150910670010190c703534409b0081d91e51640710101871c105217b02b32b20816f04803e0e709026805c0c60f229824306609a0340a50182e12131630fd0d02071570070700511134ee2d422a02a03d05b1d721e11e0650f11850330a4 278 = true) := ⟨by decide +kernel⟩
private theorem all278 : ∀ r < 278, GoodResidue 278 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank278.down) checked278.down r (Nat.zero_le _) hr
private def rank279 : PLift (checkRank pages 88 279 1801 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked279 : PLift (walk pages 88 279 1801 0 0x840330170a42c71620200cf1791560500791122720c40061b304600e05a1d624d0f01840640320ae1610a30981be0832050ce2a10fb01606e01f0e404f2d207802803b0c311c2b90452c500d1a62041ec0630d808200511003109722706d18e1d405801501e07704e24b0e302703a0b704413d0620f910429f0d713108115300c0300cc18d06c05724a0040ed0e20c13f904301d03901402604d0a00ab13027a1de6ae2b608023d18002f06b0cb0e109500b20112405604207534908a04c12f01c06017403807f0030131d118b06a24817f0941180e002e1231f40b40eb59b29c08925400a17307409e07e04b10c15003701b0df01252606917e2c01391a10be0930b302d0ea08800218909d10005412d14f04a04010b32101a0d30091160233460360870f40bd01135f0921210b212c1e618825e02c0720d204907c03f0dd05d1592ca13706719f0011930f31200910c70860080b109b01014d0a62fa27505202b17b10907b16f04805c21403e3375a40bb0e70f211f12a0660180210b01631411860a50700070d000f16e07a05113502a08f04703d0c512922a0f11e306511e0af 279 = true) := ⟨by decide +kernel⟩
private theorem all279 : ∀ r < 279, GoodResidue 279 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank279.down) checked279.down r (Nat.zero_le _) hr
private def rank280 : PLift (checkRank pages 88 280 1811 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked280 : PLift (walk pages 88 280 1811 0 0x652421400170330a40201791070cf0da06f0503802121120063f005a0c403c08e1282960641e211d0323410980a308359414a0fb0d920501621101f04f0783030282a105903b18f1e104500d1830ef0a21a617713e0050821bd13209714915406d01516b26401e0e304e1b102721b0c22b804418230e0a10620ac15f08113d14800c03015319906c2260041df12505711a07601d3190390140ed06113c0ab0f83571470d613008010e2f302f1de06b18c23100b2190560c00420b515d25507502501c32406009f00312f01326d1dd15106a29123c1680ca2180942c102e1c51230891a200a05504112e09e10119604b01b05f0241670120692d91ad2171170c90be20b09328302d1a10020ea0f52771b81e718910005404005e3091161fe0091ac15a0362e40681380110bd1210870f41712ef2212a605302c12c37704903f10a30805d17c0dd1150190010222090910bc1b60080860e81208ac18701025d09b0a60d107102b04807b19e15803e0dc11417b2080903440bb0c601803402108518614c1410701d82bc0071ef10800f05117a07a05b02a0471130ba0e60c521e11e0f1084 280 = true) := ⟨by decide +kernel⟩
private theorem all280 : ∀ r < 280, GoodResidue 280 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank280.down) checked280.down r (Nat.zero_le _) hr
private def rank281 : PLift (checkRank pages 88 281 1823 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked281 : PLift (walk pages 88 281 1823 0 0xf108447c06501718514b0201620a406f0cf15613407900e17900608e1120b904603c2660640f027e2a20ae0322d31d61ca0a32ba1060ce2f701604f42324d0781112050c302803b08d1b244800d04511c2341e10310ad00513e0821491050d80cd2040151101b101e26404e07702708c03a1d41e00440ee1a510413d06215f0ac00c0810cc15306c0f900425716a0572260e23d404d01d0430260ed0140a018106110315e0d620213c10e08002f0cb15218c00b05606b0c004211927a0e11f50750b501c02503809f00314601317407f10d2611512f22ce06a02e0ca1dd0940bf1230eb00a05504115c0891c504b0d401b03702405f0a92840120691501d022f0931390c90ea02d0b315b0023221a10881b805433a04004a07307d05e10b02300901a0364a61890de2460c86350112821e61f20871940f422105302c1b709c04907c03f0720d205d17c00102256615960d0c70860080bc35e0911420102693e714d1e50521d902b0d104824403e1fc05c1aa1141580660f21362805710180c603402111f27409a3693060a50070fd00f31210823715702a03d04708f13505b0c535c0e61e3 281 = true) := ⟨by decide +kernel⟩
private theorem all281 : ∀ r < 281, GoodResidue 281 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank281.down) checked281.down r (Nat.zero_le _) hr
private def rank282 : PLift (checkRank pages 88 282 1831 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked282 : PLift (walk pages 88 282 1831 0 0x16e0ba0c50650170990200331e31d706f5490cf2421cb00e05002900619c05a0462c703c0b911d0f01280640321902ae0ae13f25a0a31ca01f0160ce19b06e04f0d91ed0282951110e403b08d18f00d11c2890630ef1270050a21d50821c90cd0fa1540d824c01513201e20448619a0270580b703a27c4791d40440ee23f0a10ac06200c0810300f91bc0cc0040e206c35805729312522601d0390262870140431810b61030610a026f15e0801c702f0950f814705600b1981af18c30c0e104207511901c0380250601a30031020133304051ba0d507f0ca14606a26102e22418b2911230bf00a0410551f40741a215c01b09e05f02407e17312e3550123ea0691d018a1670c909302d0df0020b30880be15b0540733161000401c419505e04a02300910b22203606823a1380111163f50bd0923b61fe0871a01e61b702c0530ff12c09c03f0a72cb10a05d00117c1370350223f40c70080910bc1c20862090100f31b632c05202b0fe09b07107b03e17b05c3761580dc0662441c14f00c60900184ca0214000851415bf18640c00700f0fd1cc05102a07a1fb0472bc03d1134e21570f108f350 282 = true) := ⟨by decide +kernel⟩
private theorem all282 : ∀ r < 282, GoodResidue 282 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank282.down) checked282.down r (Nat.zero_le _) hr
private def rank283 : PLift (checkRank pages 88 283 1847 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked283 : PLift (walk pages 88 283 1847 0 0x13511e06508f0f103301708429709906f1d73360a422a1070fc0060291a805a07904603c1901342060b90f00c406409803225a12814a1ca1610160a30ce2d31f906e04f1a70280d908d03b0b800d0ef0c30e412706321c1830050310a21491601c921030310501513206d07701e27c0e31b124c02705803a21b0440ee28813d25812600c15f0624470300f90040d706c1310e210f37d24b0c101401d08b0b63640432ab0ed18126f06113c0a01750ab08002f0cb16906b00b10e0e120205612429e07528601c08a02511909f0031021800aa01315d0d517407f0ca02e20116819706a21822418b05500a25504108907404b0eb01b0241010372c132f0120d412e1963611500691670c918a02d0020df2170b34431a105407317e87b0402c004a0f500901a3dd03606814f1db1890110c80921cf0de0e90b23156ed13802c1a017d2f009c14305325203f05d00110a01914e4410350221650dd0080c71590100b10861201e51c205202b1700fe35204807b03e10905c14d16417b0dc0663382442b10180850211580900e71b53e60f20070a516f12a07005107a14c02a0470d003d2741a90db2b03b3 283 = true) := ⟨by decide +kernel⟩
private theorem all283 : ∀ r < 283, GoodResidue 283 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank283.down) checked283.down r (Nat.zero_le _) hr
private def rank284 : PLift (checkRank pages 88 284 1861 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked284 : PLift (walk pages 88 284 1861 0 0xc511e08f1570ba19d0330170200841c00f11400990a406f0cf00600e07902917903c0460da15605a1fa08e11d0f00c40b903206409821d2662f80160a306e1840fb10616104f0280d904511103b00d0b81e106318f2950312650050ad21c2591492890a22343bd30f01521004e30301e0d820402713203a0c208c04406212618e2641e000c0960a11c80303ee0040cc10415313106c16a10f01d0e20140260392933c80ed04318d2570a00610ab1d31c702f1520950f800b1690cb06b2020561af33101c0c004204c0252e72860030ec0600131d223d0aa07f1460ca02e0f70d520105506a12f0e000a04118b2e61dd0740891180eb01b02403717f0124a815c0d42480f607e0c920c06909318a0020be22312230a2540730541dc0400ea08804a00902303605e01a14412d14f0680111661ac0c81890921160b20e908702c17d2b309c2d80533150d213803f00107c12c10a01902225e1650081da0c71150910bc01026a08613717c1c233902b0520481fd03e07b0d114d05c18748b2990662a50340dc0180210901580e70850b03450071fc0f20a51920704ca02a0d007a1cc18614c03d237113065 284 = true) := ⟨by decide +kernel⟩
private theorem all284 : ∀ r < 284, GoodResidue 284 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank284.down) checked284.down r (Nat.zero_le _) hr
private def rank285 : PLift (checkRank pages 88 285 1867 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked285 : PLift (walk pages 88 285 1867 0 0x651350db0c50840ba26801703302019d1c03120f11910a43d90063cc00e21e07902903c0460da1621a82670c41563110b908e0640320ae08316d01606e8191280a32290ce11104f0281d60d907800d04503b4a10ef11c0b80630051b20970ad3b12c62281274490a21050fa01501e04e2710d815402708c03a0580b719a0c22c504406211b00c1260ac0812940300042e90f90cc10407606c30201d0145201f70390c10260431b012526325718121a09514706129f08002f20e00b15213006b1693190561ea0c001c0750380250030ec2620131241d206009f15d0aa07f0f702e0d509406a20105510d00a04124926d0740bf12301b26103702404b36e0120a92301a21010c907e2b51b922306900224812e1ad1960df0540be29c04011707330a04a00902303615b0d344301a3540c80680112c019572309218921612102c3601cf1160870e90530721380f403f00107c10a17101902214e0350082760c74020910dd0100b11da17c0bc19f08602b0fe1b609b0d103e0a620912b05c14d25d1093a90660181870210b00bb0900c608500f0074400fd0511b514102a07a04707012a10818603d192250163 285 = true) := ⟨by decide +kernel⟩
private theorem all285 : ∀ r < 285, GoodResidue 285 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank285.down) checked285.down r (Nat.zero_le _) hr
private def rank286 : PLift (checkRank pages 88 286 1871 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked286 : PLift (walk pages 88 286 1871 0 0x651862800db1138430170330840200af17a1350f12430a40fc06f00600e0cf07902910704603c05a0da1121341a80c408e0640b933611d0ae01f0160f016d2ec13f0980a306e28a18404f0281a70d900d04523503b11c08d0052050312d30ad0ef0820970fa3d78b90a212729504e01501e0770d82a102724008c03a2ad0b70ee2040620c20e313d00c08116b37e22700421b0a10cc06c14801d4b90140760d702610f0390b608b0e20c104313c11a16a0ab22606108002f3ee21a00b0cb1a410306b3890d61f605613007501c0030420250131243572562f40600aa09f07f1c60f702e0d517406a36f00a1ba0e00550414dc1ae07401b0b42910240eb0371c501214523015c07e6470f61010930022000df02d10c2482780542902f20404370731dc04a0ea0090360231c42a801a0d366d0c807d01106819510b09226b02c1210bd1db2a72e407217d0b205303f1c30010ff04905d2b301902200812c10a0c724654e1ab0102a61203530b11da08602b2cb0e80f30521371e503e0fe05c17014d12b69e0340180662142200c60903900b00071cd2d608522c3070fd02a0d009a13607a04703d05b14c192108 286 = true) := ⟨by decide +kernel⟩
private theorem all286 : ∀ r < 286, GoodResidue 286 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank286.down) checked286.down r (Nat.zero_le _) hr
private def rank287 : PLift (checkRank pages 88 287 1873 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked287 : PLift (walk pages 88 287 1873 0 0x21f1632680650c528c1a90170ba0200af0842c929817a1c00fc19d00600e0cf06f05009904602910705a16235c06421e0da0c40830b911d1d703201619c1344d516d0a313f06e1900ce20604f02810600d04503b05924e1330054951ca3040310630e40ad0820ef09706d1e10fa0a23be01525904e14902711004405808c03a15411b0622650c20810ee00c16b0ac18e0f90040a11263b00cc21b01d0d704d01417602608b4540570390b60c10430611b01bc0e20950ab02f0800a00cb0f800b10315e06b17515220e0d633f04c00303801308a04213b0ec0e11190600940aa09f2c302e25618015d07f0f700a06a30c3ed05512f0e00bf01b04b0240370eb12326105f0121450a929107e10120c0f60020d42ce02d2b50540df1dc16724804007321711704a0ea00903613909d02301a20b22f0c807d01112d0d316606810b02c3485012c01ac28f12105308711603f0e90010490a70ff07c05d0190080351650c706710a24601012c2150bc0dd2524421152e302b07137815913703e0480fe05c07b1fd1b60f30180661e50c61931aa09022000700f2be0b028132c0e708502a17b09a04703d0a50fd10805b141 287 = true) := ⟨by decide +kernel⟩
private theorem all287 : ∀ r < 287, GoodResidue 287 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank287.down) checked287.down r (Nat.zero_le _) hr
private def rank288 : PLift (checkRank pages 88 288 1877 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked288 : PLift (walk pages 88 288 1877 0 0x1080f212a1e43130654be0c501702011e0af21f0840ba2981c04d700619d0500990fc0460290a406f28b05a03c1620641a818521e0da0b90830ae01617903201f0fb1562062c80a304f1280280780ce00d14a04503b0592a20051110d90c308d0311780ad0632290820ef0fa06d1b201560a01e18f24104e14904402716005827d33513208c24d19a0620b700c0300812340041b113d0f90a120410404d06c0144ad3b010f0261a50d70570393c90431990ed1760610c109508018d02f39700b0a021a10326f10e18106b07504c00301c05602501308a0c004230d0e113b1f618c2db06009402e29226e0ca0f700a14606a2311510551a342c01b0b40241ae0e04dd13a01236f18b05f09e0a924922407e0020c902d17306905415033d2ce0df0730401960881ad31700905e04a03602301a2541d00a807d22f01109214f0c802c1b812d10b3931951ff0530bd3f703f39f04900109c05d3c40a70220190080350c707c06733b10a0100911e60dd1ab6104100bc12002b6ad0710520e829a08603e04805c0d120914d0181642cb0660f31e531412b00711f25100f0bb0b00854340510e713602a09a1f007003d0fd05b 288 = true) := ⟨by decide +kernel⟩
private theorem all288 : ∀ r < 288, GoodResidue 288 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank288.down) checked288.down r (Nat.zero_le _) hr
private def rank289 : PLift (checkRank pages 88 289 1879 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked289 : PLift (walk pages 88 289 1879 0 0x7a1632b11920f20c50651e403302001711e1a91860ba0af2bd0db00605000e0990cf0290fc04614b10705a03c1fb5721a806481c43f0c40da03201608e0ae01f1791cb21e3051bf1343e604f0f002810609800d2420453431e20051841d60d90630e40310823b208d1ca1782351550ef01501e13306d16c39904e02718f14903a04421c0d827d1d500c11b0620b71770300040ee16b1540960f90a13a406c01d12601404d0cc02607634d0390571312f61d40610430c10e20800ed2ac1bc02f00b0a020323f18d0cb06b18120e4df00304c0250130380b51520421750c00ec1bb16909406013b07f02e09f12418000a14610d15d22506a05523104b01b0410241ba0eb0bf01245e1dd13a05f09318b09e0021d102d1450c90691c520c0542f30d404010c0730b30880df00904a11702303601a09d0a829026c07d0111c40921000f502c14f20b0680de12d0bd0531db11607203f00112104914305d0190080a726b0ff0f41a007c06796f01012c10a1f218816532136c02b0710520861204c00b104803e07b14215905c1c202101803433a16410945a0071d92451e500f6c611f39d21411402a05115803d0470a509a05b 289 = true) := ⟨by decide +kernel⟩
private theorem all289 : ∀ r < 289, GoodResidue 289 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank289.down) checked289.down r (Nat.zero_le _) hr
private def rank290 : PLift (checkRank pages 88 290 1889 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked290 : PLift (walk pages 88 290 1889 0 0x2fb05b07a0d02080f203306510816301702008f0ba0db18611e17a36a0060840500e62131400290460a403c0cf16205a0f116e2b01e30640161a877008e0320ae01f2120831790e52971342060ce04f02800d1610a303b0591060051fa0630c33b318408208d03128a1111782f841821d01513309706d0ef0a21f910502713e3cb53d0442ba03a0d835a00c08c0300e30b70620042041ec4490ee19a06c0961260cc01d0141043fd15f02628803905704308b4ed0612f60b62c51760800ab09500b1df0f81b03ef0a05a212514706b01c0030cb01303824b0561d31307c80420600b50e11de0aa02e2020ec13b09f33f00a21926210206a0d510d24a12f01b04b0370240890bf1740122c30e016805f1ae0a900202d09e07e0c910127910c0691a23ad0400540d40730881500090df11703601a05e16713948325409d0a801107d1004a90c802c0680d32782f25f80530bd03f0b20e900104913805d01916603500809c1430a71c34a807c0910100671e65f73dd0dd12c1da10a02b1150520e808607103e0b109b0480a615917c2150180c603406614d0070d10901e500f1fd1641b61f11140bb02a4e607008509a03d047158 290 = true) := ⟨by decide +kernel⟩
private theorem all290 : ∀ r < 290, GoodResidue 290 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank290.down) checked290.down r (Nat.zero_le _) hr
private def rank291 : PLift (checkRank pages 88 291 1901 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked291 : PLift (walk pages 88 291 1901 0 0x4705b17b15807a1cd25d03314c0170db02008f1081922a52b11860ba00600e0840af0500e60290a415706f03c05a0cf16e1290f14f11b40c401619108e03201f3440b90ae11227f0830e51cb0fb0982731bf00d14a0450ce0050f005916d0633cc1280c31a711c40c03138121d0821781840151551330fa0ef0cd06d04e0270971601050440581ed03a1d500c3a50300b70e30040811774173be1542f70ee06c09601d0140cc04d07618e1a502618203924c37f0d710f0c15960610b61c80ab08000b0ed02f2330951310a01f73650cb04c00301318d0250d603805610e0c01192870420b50600aa3331305fb02e1f600a0f709f1de0ca2b706a15d07424a04b01b05502427a0121740e015119729e0bf0930eb00205f1f507e02d14510134a21806935605412e64904041307300923001a0be0361500df1b905e5b901109d13907d18a0c817e10002c05310b2cd15b12d0d303f19507200149c0490de05d02201933c0080a725f07c0f414301009115a1710d206714e1c302b10a0dd0bc1940520860711371f203e04805c1650188990a62090210f306607b00709014d00f5a91e51093081d93c30bb07002a11f0510b003d141 291 = true) := ⟨by decide +kernel⟩
private theorem all291 : ∀ r < 291, GoodResidue 291 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank291.down) checked291.down r (Nat.zero_le _) hr
private def rank292 : PLift (checkRank pages 88 292 1907 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked292 : PLift (walk pages 88 292 1907 0 0x3d04707a0a505b1410331580650170200c52200db08f12a1081923e800611300e1630290e606f0af03c09947f21305a1572440fc0c421f2bd06412901603201f08e0b91a811218516231208304f0e528b0981bf00d0a302800503b0591280f01e20631061fa1611901b31ee08d0310ad01e0150e413317821d0fa09704e07702720525a4d604403a1051ed12700c1d50c203008c0040ac31c1772100e33802710ee01d01406c25904d12602615f0433661d40391e01a52d10d718208b06102f44800b10f2881531310ed0f80a006b19904c56f0031eb0130251a43650380560d60420c00600e12b80b507f1750ec02e16900a4ac1ea12413b06a07423e10201b04b0d51800240550890370121182920b42620e012f00205f15116802d1ae09e1011230c915c1dd06905410c35604a0090b30360880231c50be1500df2c20110a809d36209207d1440c802c06834905315b10b0d32e61c403f0011950720bd88e03502201900855d33c16609c36d01007c0ff0f40c725324702b06741d12c0d20520b107122208603e16532205c1ab0181fe09b02117c03407b0c60070d10662cb00f1701090dc0bb1b61e502a1931aa0511361f109a 292 = true) := ⟨by decide +kernel⟩
private theorem all292 : ∀ r < 292, GoodResidue 292 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank292.down) checked292.down r (Nat.zero_le _) hr
private def rank293 : PLift (checkRank pages 88 293 1913 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked293 : PLift (walk pages 88 293 1913 0 0x35f04703d1f109a11f0a505b03301706507a0200fd08f1cd1c11080db00600e2200ba1350291a906f05004603c0a425c07905a17a1400c40fc0cf0642c914b01629801f6b922b32c1120b908311d26704f0e525b00d02804506e0051560ce05903b35c0c32ed12806308d3111905b30311110150ad0822e027e0e415513e09704e02707706d20503a0440ef3bf06200c0c23041f90041a608c0b72650810d81320e301434e0cc1bd01d0a12c60260766ea0390577be18e1260c11d40d71820b602f00b06120f0801c826415306b0cb0950f813c00312501c01318d07502505638b0380d604206008a0e10b51c70aa02e15213000a23216909415d09f0ca30106a07401b1f603704b02432605501204137d05f0e029209300207e02d0f60eb3ee16809e1ae13a1453ae06933e07318b05400901a0881d10231173ed0b31b901105e0921502c22ff1ad07d0f51f41220c802c06817e3a003f2540012780720870b20bd04902200814f05d1950f40911f301007c3ac1431890c70ff06702b17d12c0d20522770710b114e03e1b719404838601816509b1ab02103412019f0f30070660c625e00f2e40d11c212b0bb02a4740dc0700850511b6 293 = true) := ⟨by decide +kernel⟩
private theorem all293 : ∀ r < 293, GoodResidue 293 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank293.down) checked293.down r (Nat.zero_le _) hr
private def rank294 : PLift (checkRank pages 88 294 1931 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked294 : PLift (walk pages 88 294 1931 0 0x8503d2d705b04716413609a11f03319e01702008f2b20d01084c02140060ba00e36b0db06f0290841d83c216303c05005a0790a435114024419d0640f10fc0cf01608e01f12910747216e2a43c11340b904f0e508300d09806e02800515603b0590f00c32e114a0ce0631bf28b08d21e3110310151111d611c0820ad1610e409734304e02707703a0440fa0582c700c0620c210529600418f0d808c0b70ac0810145981320e311b06c01d0960f902604d0cc53c12603904319a0572a10c11d41a518200b0610d747b13158a20f0e21bc0950cb00306b01c0130a00750251030382a005618d1d30424ad0b50600e124b2ac02e07f00a1522931301bb09f09406a12401b16918c04b1de0550370240120d50412cf24a0b400207e0a93a202d0931ba0eb2b72db09e1680691010731dd1d11a20d400927902328503623d1b91730110df22449109205e07d0f52e709d02c1390c81f40681a130b03f0010d320b07210b0b20870080190220de05d0e936e1950101e70912a80ff0c707c02b15a0d205217d20a2831cf07108603e0bc1b70480e805c0183b813702109b1ab07b23a00709018824600f10906619f12b2760d102a1141c20510dc070 294 = true) := ⟨by decide +kernel⟩
private theorem all294 : ∀ r < 294, GoodResidue 294 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank294.down) checked294.down r (Nat.zero_le _) hr
private def rank295 : PLift (checkRank pages 88 295 1933 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked295 : PLift (walk pages 88 295 1933 0 0x3d22d1fd2e404705b1e509a0a50201870170330fd0c508f0651583211cd00600e48d11316f0ba0af08402905016383a03c1350992a505a11e0a407914006403201619d10701f2ee1291fb0da0b91e31120e529804f00d16208304500503b18505907813f1790ce0f00630c31cb1bf03110601e25b14a16d0150821330b81ee0ad02737509704e06d04403a05800c0c20cd0621490d808c0040302d32a218f0b71320141f93100ac16001d1ed09606c04d0261540a104338c0570390c11042a11b12d206135a00b08b08047b1f815f2580e22030030f806b01c0cb0130252b91250ed0381037a330e18d0c015e18106008a10e34c13002e00a1bb13b06a1c70940ca21a01b04b1461021de0740240120553011a31ea0412dc0020890a917420d02d25623e12f21909309e0c91010690731ae1683e100901a0230540400880110df17f10c0a809215012e07d0ea05e02c09d1ad14429d1221dc0680c800103f1a136217e0492cd0080870190350220b20de05d2b50e90100f407c12109c13802b0ff0521f31a02775853c503e2160710b104820a05c01837a03414e0210900e809b00707b1370c600f15914223a0d10663602091ce02a0701140bb 295 = true) := ⟨by decide +kernel⟩
private theorem all295 : ∀ r < 295, GoodResidue 295 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank295.down) checked295.down r (Nat.zero_le _) hr
private def rank296 : PLift (checkRank pages 88 296 1949 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked296 : PLift (walk pages 88 296 1949 0 0xb011403d17004705b12b0e745b0a50200170331360fd08f0c506515818717b00610840321425d1c10290501b516f0840db03c0461a90a42a509905a39003206408e15701601f2441293450cf1122680b914b0e50ae04f00d06e0451340051a803b0592370783383060ce0630c317920608d03101e0d901516d1e20b822a04e0822f90ad13302706d04419b13e00c2051780c20cd27e1550040621be03008c10516c0b72bb0141600e308101d11b04d0964af0a10260f906c0cc0432eb03906114816b3f202f00b1f808b2a10ab0801a530f18200313c34d01c0951991760130250f80cb03805652f1250c01b02a018d07f41608a0600aa00a02e0e11192ac20e06a1523e304b09f16901b0740ec02446d0120550bf0411a305f0020d511810d0a939602d07e13a15124a09e0c90933c806914500956e01a02351303608818b0110be1f505e2aa10c42d07d0a81b909202c2000f513909d1440c812206800123005366303f1e86d90350080d30de0190220b21c401005d0910f407c19552b09c02b1661211890520673610c71a003e2d90710b128f08620a0340180dd0211b70a60e800709012007b1370c600f0660fe32f19f17c0d102a109051085 296 = true) := ⟨by decide +kernel⟩
private theorem all296 : ∀ r < 296, GoodResidue 296 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank296.down) checked296.down r (Nat.zero_le _) hr
private def rank297 : PLift (checkRank pages 88 297 1951 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked297 : PLift (walk pages 88 297 1951 0 0x33b07008527603d04705b0bb1b614d02001703309a0f207a1580c51e51cd36c0060d027525d17b1080290af16f05006f49a0460e603c14c0990f11fc0a42990320790fc06401608e3dc2742a510754e0cf1121c00e50ae00d0831fb00503b1340980591a80780a31d71e30630fb0c317924303112808d0150b811128b16d14a0d93690e404e06d0820272a31a700c03a30505819b0fa1780041550621ca26603008c0d81490141101b24a308101d0ac16013204d02618306c1d513d04303905724106115408b00b02f1bd1481040b61f808015f10f00363401c51606b0951820130250f80422703cb0380560c014710312536658a07f08a00a0600aa02e3344940e113b15e23f06a17501b04b0940240741460ec0121022260410021af18c05f0a915d0890d502d3960e00f623e09e09306916817400912301a0eb04a02321903618b0110403890880d405e0df07d23113902c0ea1500f509236309d0681440011672182ce42004903f17e0080871160220191720b23490100a705d12d14f0e90f409c02b0ff2900c706729c1cf18903e1f30d207127742b0483550183df02105c26b0900f300719414207b00f1370fe0661f21ce25e1e602a05124619f 297 = true) := ⟨by decide +kernel⟩
private theorem all297 : ∀ r < 297, GoodResidue 297 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank297.down) checked297.down r (Nat.zero_le _) hr
private def rank298 : PLift (checkRank pages 88 298 1973 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked298 : PLift (walk pages 88 298 1973 0 0xd10703b803d1090472fd0b00dc14d12b02001703308f07a14113615811f0062fc00e06522d2751e50d039102917b0840af16f0ba4c10db03c05a1fc21403219232d07911e01601f0fc0640cf1e417a1075412fb3dc1c00b900d00506e02803b04f1fb14b05909830631313411d06322b08d13f0313381060150ce2061bf1110b81280ad08204e06d02709704429700c0770a205803a1ca0c20040625190cd08c12721103011028a0140b70e301d16031e0810ac02604d33606c2d31830430390570cc20406117700b1c902f1042ba1b11bd14839910f0033670ab01c0131ec09506b04c0750250ed0f80380420cb5b130f0d625806014710300a02e3b10aa07f1301190e123330206a09417504b01b07402413b1c70120551bb0bf0024c722604105f12f08907e10d02d0e013a1800690932012c315100927a01a04a1450360231010540112250402f41d105e10c0d40a817f07d02c0df2490f509d1670920c80010721221440ea36300805303518a08737c0220bd0190de07c0100a723c05d1ff2780f40e902b09c0c722314306707103e21712144430a0861a00bc0480180b110a2a80a600709014e23b07b00f50414228f0fe05112002a0c631618819f 298 = true) := ⟨by decide +kernel⟩
private theorem all298 : ∀ r < 298, GoodResidue 298 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank298.down) checked298.down r (Nat.zero_le _) hr
private def rank299 : PLift (checkRank pages 88 299 1979 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked299 : PLift (walk pages 88 299 1979 0 0x15912003d5440470bb0851e61090b005b01702008f0330e713616414107a00634706500e11f4752f00c50500291e506f0af32e25d03c1b50460db0ba1c10e60a403208e01607914001f11e0641cc88025c1a91f00cf19d10700d00508306e04f20703b0451b42130980e50590a30f00780633c20c303101501e4a51060ce17924f36a0ad0b806d04e2373120d902700c0440ef03a1a70a211c0040fa1550620c224210508c0300cd3cd0b71b201401d21116c0d80ac0810260962960430390760570ee0f91541040cc24100b02f20408b1bd0d716b10f14800321c15f01c3100131e004c11a1d402506b1990380421530cb0602341bc08a0d610302e00a1b02270b507f3022943280aa1301a406a3fd01b04b0242330ca26301204115200221a2ac0d510207e18c0b405f02d15d1180e00691ea1d20091971c617401a0730c902323e2621450110540be12304005e29208837d0b307d10c02c1390df17f0c80921960010680f51671c51440081dc1220350222240bd0870190b205d10b0100a70de5ad30b1720f402b09c14f16636f2e60e906703e0ff3942231f30480860bc02115a0180b100710a09005c13717100f33c26b09b0e82d902a0660513232162b4 299 = true) := ⟨by decide +kernel⟩
private theorem all299 : ∀ r < 299, GoodResidue 299 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank299.down) checked299.down r (Nat.zero_le _) hr
private def rank300 : PLift (checkRank pages 88 300 1987 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def checked300 : PLift (walk pages 88 300 1987 0 0xfe0701f203d08528f0d10bb04715905b0b00170a539f0202461fd07a09a1700061411c206500e3de4682b302911f05019e0d011303c6880db05a0460af3080a40f113503201607901f2204f50c40fc15706417a3b60cf19d1a900502804f0833141fb16e03b0da0450a305909813428c0784a608d06303101518501e1cb0ce1791062fa22b0ad16d1fa04e0b804402700c0e403a0580971550ef0040770620fa08c1e21ee42640010503017801d0142f90ac04d2362e00810260961491602960390a107605713d1540c10f900b02f3420cc3361bd2040b61260030d708001c0131f80ab04c0950252f71e00751c80420381532400600c01253cb02e1b000a2d216a3be2880e115e07f0aa1301df06a01b1eb09f02419813b0120bf0550022873e40d50ca1021af24b1f602d14607e3970a90e015d00912f1d211804a18001a2f50730230360be0111512012191230401450d405e0a810c02c12e07d1170df17f2cf09200123119617309d00804928562407202205301918a0bd2e701012d05d0a710b07c0de1d013823017202b0913ba0671c407116603e1430520482170861db1a002101803400711535546a0a605c1fe00f23b17114e09b0c602a120066216051 300 = true) := ⟨by decide +kernel⟩
private theorem all300 : ∀ r < 300, GoodResidue 300 r := fun r hr => walk_sound (by decide) goodPages (checkRank_sound goodPages rank300.down) checked300.down r (Nat.zero_le _) hr
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem range : ∀ n, 2 ≤ n → n ≤ 300 → ∀ r < n, GoodResidue n r := by
  intro n lo hi
  by_cases h : n < 151
  · by_cases h : n < 76
    · by_cases h : n < 39
      · by_cases h : n < 20
        · by_cases h : n < 11
          · by_cases h : n < 6
            · by_cases h : n < 4
              · by_cases h : n < 3
                · have e : n = 2 := by omega
                  subst n
                  exact all2
                · have e : n = 3 := by omega
                  subst n
                  exact all3
              · by_cases h : n < 5
                · have e : n = 4 := by omega
                  subst n
                  exact all4
                · have e : n = 5 := by omega
                  subst n
                  exact all5
            · by_cases h : n < 8
              · by_cases h : n < 7
                · have e : n = 6 := by omega
                  subst n
                  exact all6
                · have e : n = 7 := by omega
                  subst n
                  exact all7
              · by_cases h : n < 9
                · have e : n = 8 := by omega
                  subst n
                  exact all8
                · by_cases h : n < 10
                  · have e : n = 9 := by omega
                    subst n
                    exact all9
                  · have e : n = 10 := by omega
                    subst n
                    exact all10
          · by_cases h : n < 15
            · by_cases h : n < 13
              · by_cases h : n < 12
                · have e : n = 11 := by omega
                  subst n
                  exact all11
                · have e : n = 12 := by omega
                  subst n
                  exact all12
              · by_cases h : n < 14
                · have e : n = 13 := by omega
                  subst n
                  exact all13
                · have e : n = 14 := by omega
                  subst n
                  exact all14
            · by_cases h : n < 17
              · by_cases h : n < 16
                · have e : n = 15 := by omega
                  subst n
                  exact all15
                · have e : n = 16 := by omega
                  subst n
                  exact all16
              · by_cases h : n < 18
                · have e : n = 17 := by omega
                  subst n
                  exact all17
                · by_cases h : n < 19
                  · have e : n = 18 := by omega
                    subst n
                    exact all18
                  · have e : n = 19 := by omega
                    subst n
                    exact all19
        · by_cases h : n < 29
          · by_cases h : n < 24
            · by_cases h : n < 22
              · by_cases h : n < 21
                · have e : n = 20 := by omega
                  subst n
                  exact all20
                · have e : n = 21 := by omega
                  subst n
                  exact all21
              · by_cases h : n < 23
                · have e : n = 22 := by omega
                  subst n
                  exact all22
                · have e : n = 23 := by omega
                  subst n
                  exact all23
            · by_cases h : n < 26
              · by_cases h : n < 25
                · have e : n = 24 := by omega
                  subst n
                  exact all24
                · have e : n = 25 := by omega
                  subst n
                  exact all25
              · by_cases h : n < 27
                · have e : n = 26 := by omega
                  subst n
                  exact all26
                · by_cases h : n < 28
                  · have e : n = 27 := by omega
                    subst n
                    exact all27
                  · have e : n = 28 := by omega
                    subst n
                    exact all28
          · by_cases h : n < 34
            · by_cases h : n < 31
              · by_cases h : n < 30
                · have e : n = 29 := by omega
                  subst n
                  exact all29
                · have e : n = 30 := by omega
                  subst n
                  exact all30
              · by_cases h : n < 32
                · have e : n = 31 := by omega
                  subst n
                  exact all31
                · by_cases h : n < 33
                  · have e : n = 32 := by omega
                    subst n
                    exact all32
                  · have e : n = 33 := by omega
                    subst n
                    exact all33
            · by_cases h : n < 36
              · by_cases h : n < 35
                · have e : n = 34 := by omega
                  subst n
                  exact all34
                · have e : n = 35 := by omega
                  subst n
                  exact all35
              · by_cases h : n < 37
                · have e : n = 36 := by omega
                  subst n
                  exact all36
                · by_cases h : n < 38
                  · have e : n = 37 := by omega
                    subst n
                    exact all37
                  · have e : n = 38 := by omega
                    subst n
                    exact all38
      · by_cases h : n < 57
        · by_cases h : n < 48
          · by_cases h : n < 43
            · by_cases h : n < 41
              · by_cases h : n < 40
                · have e : n = 39 := by omega
                  subst n
                  exact all39
                · have e : n = 40 := by omega
                  subst n
                  exact all40
              · by_cases h : n < 42
                · have e : n = 41 := by omega
                  subst n
                  exact all41
                · have e : n = 42 := by omega
                  subst n
                  exact all42
            · by_cases h : n < 45
              · by_cases h : n < 44
                · have e : n = 43 := by omega
                  subst n
                  exact all43
                · have e : n = 44 := by omega
                  subst n
                  exact all44
              · by_cases h : n < 46
                · have e : n = 45 := by omega
                  subst n
                  exact all45
                · by_cases h : n < 47
                  · have e : n = 46 := by omega
                    subst n
                    exact all46
                  · have e : n = 47 := by omega
                    subst n
                    exact all47
          · by_cases h : n < 52
            · by_cases h : n < 50
              · by_cases h : n < 49
                · have e : n = 48 := by omega
                  subst n
                  exact all48
                · have e : n = 49 := by omega
                  subst n
                  exact all49
              · by_cases h : n < 51
                · have e : n = 50 := by omega
                  subst n
                  exact all50
                · have e : n = 51 := by omega
                  subst n
                  exact all51
            · by_cases h : n < 54
              · by_cases h : n < 53
                · have e : n = 52 := by omega
                  subst n
                  exact all52
                · have e : n = 53 := by omega
                  subst n
                  exact all53
              · by_cases h : n < 55
                · have e : n = 54 := by omega
                  subst n
                  exact all54
                · by_cases h : n < 56
                  · have e : n = 55 := by omega
                    subst n
                    exact all55
                  · have e : n = 56 := by omega
                    subst n
                    exact all56
        · by_cases h : n < 66
          · by_cases h : n < 61
            · by_cases h : n < 59
              · by_cases h : n < 58
                · have e : n = 57 := by omega
                  subst n
                  exact all57
                · have e : n = 58 := by omega
                  subst n
                  exact all58
              · by_cases h : n < 60
                · have e : n = 59 := by omega
                  subst n
                  exact all59
                · have e : n = 60 := by omega
                  subst n
                  exact all60
            · by_cases h : n < 63
              · by_cases h : n < 62
                · have e : n = 61 := by omega
                  subst n
                  exact all61
                · have e : n = 62 := by omega
                  subst n
                  exact all62
              · by_cases h : n < 64
                · have e : n = 63 := by omega
                  subst n
                  exact all63
                · by_cases h : n < 65
                  · have e : n = 64 := by omega
                    subst n
                    exact all64
                  · have e : n = 65 := by omega
                    subst n
                    exact all65
          · by_cases h : n < 71
            · by_cases h : n < 68
              · by_cases h : n < 67
                · have e : n = 66 := by omega
                  subst n
                  exact all66
                · have e : n = 67 := by omega
                  subst n
                  exact all67
              · by_cases h : n < 69
                · have e : n = 68 := by omega
                  subst n
                  exact all68
                · by_cases h : n < 70
                  · have e : n = 69 := by omega
                    subst n
                    exact all69
                  · have e : n = 70 := by omega
                    subst n
                    exact all70
            · by_cases h : n < 73
              · by_cases h : n < 72
                · have e : n = 71 := by omega
                  subst n
                  exact all71
                · have e : n = 72 := by omega
                  subst n
                  exact all72
              · by_cases h : n < 74
                · have e : n = 73 := by omega
                  subst n
                  exact all73
                · by_cases h : n < 75
                  · have e : n = 74 := by omega
                    subst n
                    exact all74
                  · have e : n = 75 := by omega
                    subst n
                    exact all75
    · by_cases h : n < 113
      · by_cases h : n < 94
        · by_cases h : n < 85
          · by_cases h : n < 80
            · by_cases h : n < 78
              · by_cases h : n < 77
                · have e : n = 76 := by omega
                  subst n
                  exact all76
                · have e : n = 77 := by omega
                  subst n
                  exact all77
              · by_cases h : n < 79
                · have e : n = 78 := by omega
                  subst n
                  exact all78
                · have e : n = 79 := by omega
                  subst n
                  exact all79
            · by_cases h : n < 82
              · by_cases h : n < 81
                · have e : n = 80 := by omega
                  subst n
                  exact all80
                · have e : n = 81 := by omega
                  subst n
                  exact all81
              · by_cases h : n < 83
                · have e : n = 82 := by omega
                  subst n
                  exact all82
                · by_cases h : n < 84
                  · have e : n = 83 := by omega
                    subst n
                    exact all83
                  · have e : n = 84 := by omega
                    subst n
                    exact all84
          · by_cases h : n < 89
            · by_cases h : n < 87
              · by_cases h : n < 86
                · have e : n = 85 := by omega
                  subst n
                  exact all85
                · have e : n = 86 := by omega
                  subst n
                  exact all86
              · by_cases h : n < 88
                · have e : n = 87 := by omega
                  subst n
                  exact all87
                · have e : n = 88 := by omega
                  subst n
                  exact all88
            · by_cases h : n < 91
              · by_cases h : n < 90
                · have e : n = 89 := by omega
                  subst n
                  exact all89
                · have e : n = 90 := by omega
                  subst n
                  exact all90
              · by_cases h : n < 92
                · have e : n = 91 := by omega
                  subst n
                  exact all91
                · by_cases h : n < 93
                  · have e : n = 92 := by omega
                    subst n
                    exact all92
                  · have e : n = 93 := by omega
                    subst n
                    exact all93
        · by_cases h : n < 103
          · by_cases h : n < 98
            · by_cases h : n < 96
              · by_cases h : n < 95
                · have e : n = 94 := by omega
                  subst n
                  exact all94
                · have e : n = 95 := by omega
                  subst n
                  exact all95
              · by_cases h : n < 97
                · have e : n = 96 := by omega
                  subst n
                  exact all96
                · have e : n = 97 := by omega
                  subst n
                  exact all97
            · by_cases h : n < 100
              · by_cases h : n < 99
                · have e : n = 98 := by omega
                  subst n
                  exact all98
                · have e : n = 99 := by omega
                  subst n
                  exact all99
              · by_cases h : n < 101
                · have e : n = 100 := by omega
                  subst n
                  exact all100
                · by_cases h : n < 102
                  · have e : n = 101 := by omega
                    subst n
                    exact all101
                  · have e : n = 102 := by omega
                    subst n
                    exact all102
          · by_cases h : n < 108
            · by_cases h : n < 105
              · by_cases h : n < 104
                · have e : n = 103 := by omega
                  subst n
                  exact all103
                · have e : n = 104 := by omega
                  subst n
                  exact all104
              · by_cases h : n < 106
                · have e : n = 105 := by omega
                  subst n
                  exact all105
                · by_cases h : n < 107
                  · have e : n = 106 := by omega
                    subst n
                    exact all106
                  · have e : n = 107 := by omega
                    subst n
                    exact all107
            · by_cases h : n < 110
              · by_cases h : n < 109
                · have e : n = 108 := by omega
                  subst n
                  exact all108
                · have e : n = 109 := by omega
                  subst n
                  exact all109
              · by_cases h : n < 111
                · have e : n = 110 := by omega
                  subst n
                  exact all110
                · by_cases h : n < 112
                  · have e : n = 111 := by omega
                    subst n
                    exact all111
                  · have e : n = 112 := by omega
                    subst n
                    exact all112
      · by_cases h : n < 132
        · by_cases h : n < 122
          · by_cases h : n < 117
            · by_cases h : n < 115
              · by_cases h : n < 114
                · have e : n = 113 := by omega
                  subst n
                  exact all113
                · have e : n = 114 := by omega
                  subst n
                  exact all114
              · by_cases h : n < 116
                · have e : n = 115 := by omega
                  subst n
                  exact all115
                · have e : n = 116 := by omega
                  subst n
                  exact all116
            · by_cases h : n < 119
              · by_cases h : n < 118
                · have e : n = 117 := by omega
                  subst n
                  exact all117
                · have e : n = 118 := by omega
                  subst n
                  exact all118
              · by_cases h : n < 120
                · have e : n = 119 := by omega
                  subst n
                  exact all119
                · by_cases h : n < 121
                  · have e : n = 120 := by omega
                    subst n
                    exact all120
                  · have e : n = 121 := by omega
                    subst n
                    exact all121
          · by_cases h : n < 127
            · by_cases h : n < 124
              · by_cases h : n < 123
                · have e : n = 122 := by omega
                  subst n
                  exact all122
                · have e : n = 123 := by omega
                  subst n
                  exact all123
              · by_cases h : n < 125
                · have e : n = 124 := by omega
                  subst n
                  exact all124
                · by_cases h : n < 126
                  · have e : n = 125 := by omega
                    subst n
                    exact all125
                  · have e : n = 126 := by omega
                    subst n
                    exact all126
            · by_cases h : n < 129
              · by_cases h : n < 128
                · have e : n = 127 := by omega
                  subst n
                  exact all127
                · have e : n = 128 := by omega
                  subst n
                  exact all128
              · by_cases h : n < 130
                · have e : n = 129 := by omega
                  subst n
                  exact all129
                · by_cases h : n < 131
                  · have e : n = 130 := by omega
                    subst n
                    exact all130
                  · have e : n = 131 := by omega
                    subst n
                    exact all131
        · by_cases h : n < 141
          · by_cases h : n < 136
            · by_cases h : n < 134
              · by_cases h : n < 133
                · have e : n = 132 := by omega
                  subst n
                  exact all132
                · have e : n = 133 := by omega
                  subst n
                  exact all133
              · by_cases h : n < 135
                · have e : n = 134 := by omega
                  subst n
                  exact all134
                · have e : n = 135 := by omega
                  subst n
                  exact all135
            · by_cases h : n < 138
              · by_cases h : n < 137
                · have e : n = 136 := by omega
                  subst n
                  exact all136
                · have e : n = 137 := by omega
                  subst n
                  exact all137
              · by_cases h : n < 139
                · have e : n = 138 := by omega
                  subst n
                  exact all138
                · by_cases h : n < 140
                  · have e : n = 139 := by omega
                    subst n
                    exact all139
                  · have e : n = 140 := by omega
                    subst n
                    exact all140
          · by_cases h : n < 146
            · by_cases h : n < 143
              · by_cases h : n < 142
                · have e : n = 141 := by omega
                  subst n
                  exact all141
                · have e : n = 142 := by omega
                  subst n
                  exact all142
              · by_cases h : n < 144
                · have e : n = 143 := by omega
                  subst n
                  exact all143
                · by_cases h : n < 145
                  · have e : n = 144 := by omega
                    subst n
                    exact all144
                  · have e : n = 145 := by omega
                    subst n
                    exact all145
            · by_cases h : n < 148
              · by_cases h : n < 147
                · have e : n = 146 := by omega
                  subst n
                  exact all146
                · have e : n = 147 := by omega
                  subst n
                  exact all147
              · by_cases h : n < 149
                · have e : n = 148 := by omega
                  subst n
                  exact all148
                · by_cases h : n < 150
                  · have e : n = 149 := by omega
                    subst n
                    exact all149
                  · have e : n = 150 := by omega
                    subst n
                    exact all150
  · by_cases h : n < 226
    · by_cases h : n < 188
      · by_cases h : n < 169
        · by_cases h : n < 160
          · by_cases h : n < 155
            · by_cases h : n < 153
              · by_cases h : n < 152
                · have e : n = 151 := by omega
                  subst n
                  exact all151
                · have e : n = 152 := by omega
                  subst n
                  exact all152
              · by_cases h : n < 154
                · have e : n = 153 := by omega
                  subst n
                  exact all153
                · have e : n = 154 := by omega
                  subst n
                  exact all154
            · by_cases h : n < 157
              · by_cases h : n < 156
                · have e : n = 155 := by omega
                  subst n
                  exact all155
                · have e : n = 156 := by omega
                  subst n
                  exact all156
              · by_cases h : n < 158
                · have e : n = 157 := by omega
                  subst n
                  exact all157
                · by_cases h : n < 159
                  · have e : n = 158 := by omega
                    subst n
                    exact all158
                  · have e : n = 159 := by omega
                    subst n
                    exact all159
          · by_cases h : n < 164
            · by_cases h : n < 162
              · by_cases h : n < 161
                · have e : n = 160 := by omega
                  subst n
                  exact all160
                · have e : n = 161 := by omega
                  subst n
                  exact all161
              · by_cases h : n < 163
                · have e : n = 162 := by omega
                  subst n
                  exact all162
                · have e : n = 163 := by omega
                  subst n
                  exact all163
            · by_cases h : n < 166
              · by_cases h : n < 165
                · have e : n = 164 := by omega
                  subst n
                  exact all164
                · have e : n = 165 := by omega
                  subst n
                  exact all165
              · by_cases h : n < 167
                · have e : n = 166 := by omega
                  subst n
                  exact all166
                · by_cases h : n < 168
                  · have e : n = 167 := by omega
                    subst n
                    exact all167
                  · have e : n = 168 := by omega
                    subst n
                    exact all168
        · by_cases h : n < 178
          · by_cases h : n < 173
            · by_cases h : n < 171
              · by_cases h : n < 170
                · have e : n = 169 := by omega
                  subst n
                  exact all169
                · have e : n = 170 := by omega
                  subst n
                  exact all170
              · by_cases h : n < 172
                · have e : n = 171 := by omega
                  subst n
                  exact all171
                · have e : n = 172 := by omega
                  subst n
                  exact all172
            · by_cases h : n < 175
              · by_cases h : n < 174
                · have e : n = 173 := by omega
                  subst n
                  exact all173
                · have e : n = 174 := by omega
                  subst n
                  exact all174
              · by_cases h : n < 176
                · have e : n = 175 := by omega
                  subst n
                  exact all175
                · by_cases h : n < 177
                  · have e : n = 176 := by omega
                    subst n
                    exact all176
                  · have e : n = 177 := by omega
                    subst n
                    exact all177
          · by_cases h : n < 183
            · by_cases h : n < 180
              · by_cases h : n < 179
                · have e : n = 178 := by omega
                  subst n
                  exact all178
                · have e : n = 179 := by omega
                  subst n
                  exact all179
              · by_cases h : n < 181
                · have e : n = 180 := by omega
                  subst n
                  exact all180
                · by_cases h : n < 182
                  · have e : n = 181 := by omega
                    subst n
                    exact all181
                  · have e : n = 182 := by omega
                    subst n
                    exact all182
            · by_cases h : n < 185
              · by_cases h : n < 184
                · have e : n = 183 := by omega
                  subst n
                  exact all183
                · have e : n = 184 := by omega
                  subst n
                  exact all184
              · by_cases h : n < 186
                · have e : n = 185 := by omega
                  subst n
                  exact all185
                · by_cases h : n < 187
                  · have e : n = 186 := by omega
                    subst n
                    exact all186
                  · have e : n = 187 := by omega
                    subst n
                    exact all187
      · by_cases h : n < 207
        · by_cases h : n < 197
          · by_cases h : n < 192
            · by_cases h : n < 190
              · by_cases h : n < 189
                · have e : n = 188 := by omega
                  subst n
                  exact all188
                · have e : n = 189 := by omega
                  subst n
                  exact all189
              · by_cases h : n < 191
                · have e : n = 190 := by omega
                  subst n
                  exact all190
                · have e : n = 191 := by omega
                  subst n
                  exact all191
            · by_cases h : n < 194
              · by_cases h : n < 193
                · have e : n = 192 := by omega
                  subst n
                  exact all192
                · have e : n = 193 := by omega
                  subst n
                  exact all193
              · by_cases h : n < 195
                · have e : n = 194 := by omega
                  subst n
                  exact all194
                · by_cases h : n < 196
                  · have e : n = 195 := by omega
                    subst n
                    exact all195
                  · have e : n = 196 := by omega
                    subst n
                    exact all196
          · by_cases h : n < 202
            · by_cases h : n < 199
              · by_cases h : n < 198
                · have e : n = 197 := by omega
                  subst n
                  exact all197
                · have e : n = 198 := by omega
                  subst n
                  exact all198
              · by_cases h : n < 200
                · have e : n = 199 := by omega
                  subst n
                  exact all199
                · by_cases h : n < 201
                  · have e : n = 200 := by omega
                    subst n
                    exact all200
                  · have e : n = 201 := by omega
                    subst n
                    exact all201
            · by_cases h : n < 204
              · by_cases h : n < 203
                · have e : n = 202 := by omega
                  subst n
                  exact all202
                · have e : n = 203 := by omega
                  subst n
                  exact all203
              · by_cases h : n < 205
                · have e : n = 204 := by omega
                  subst n
                  exact all204
                · by_cases h : n < 206
                  · have e : n = 205 := by omega
                    subst n
                    exact all205
                  · have e : n = 206 := by omega
                    subst n
                    exact all206
        · by_cases h : n < 216
          · by_cases h : n < 211
            · by_cases h : n < 209
              · by_cases h : n < 208
                · have e : n = 207 := by omega
                  subst n
                  exact all207
                · have e : n = 208 := by omega
                  subst n
                  exact all208
              · by_cases h : n < 210
                · have e : n = 209 := by omega
                  subst n
                  exact all209
                · have e : n = 210 := by omega
                  subst n
                  exact all210
            · by_cases h : n < 213
              · by_cases h : n < 212
                · have e : n = 211 := by omega
                  subst n
                  exact all211
                · have e : n = 212 := by omega
                  subst n
                  exact all212
              · by_cases h : n < 214
                · have e : n = 213 := by omega
                  subst n
                  exact all213
                · by_cases h : n < 215
                  · have e : n = 214 := by omega
                    subst n
                    exact all214
                  · have e : n = 215 := by omega
                    subst n
                    exact all215
          · by_cases h : n < 221
            · by_cases h : n < 218
              · by_cases h : n < 217
                · have e : n = 216 := by omega
                  subst n
                  exact all216
                · have e : n = 217 := by omega
                  subst n
                  exact all217
              · by_cases h : n < 219
                · have e : n = 218 := by omega
                  subst n
                  exact all218
                · by_cases h : n < 220
                  · have e : n = 219 := by omega
                    subst n
                    exact all219
                  · have e : n = 220 := by omega
                    subst n
                    exact all220
            · by_cases h : n < 223
              · by_cases h : n < 222
                · have e : n = 221 := by omega
                  subst n
                  exact all221
                · have e : n = 222 := by omega
                  subst n
                  exact all222
              · by_cases h : n < 224
                · have e : n = 223 := by omega
                  subst n
                  exact all223
                · by_cases h : n < 225
                  · have e : n = 224 := by omega
                    subst n
                    exact all224
                  · have e : n = 225 := by omega
                    subst n
                    exact all225
    · by_cases h : n < 263
      · by_cases h : n < 244
        · by_cases h : n < 235
          · by_cases h : n < 230
            · by_cases h : n < 228
              · by_cases h : n < 227
                · have e : n = 226 := by omega
                  subst n
                  exact all226
                · have e : n = 227 := by omega
                  subst n
                  exact all227
              · by_cases h : n < 229
                · have e : n = 228 := by omega
                  subst n
                  exact all228
                · have e : n = 229 := by omega
                  subst n
                  exact all229
            · by_cases h : n < 232
              · by_cases h : n < 231
                · have e : n = 230 := by omega
                  subst n
                  exact all230
                · have e : n = 231 := by omega
                  subst n
                  exact all231
              · by_cases h : n < 233
                · have e : n = 232 := by omega
                  subst n
                  exact all232
                · by_cases h : n < 234
                  · have e : n = 233 := by omega
                    subst n
                    exact all233
                  · have e : n = 234 := by omega
                    subst n
                    exact all234
          · by_cases h : n < 239
            · by_cases h : n < 237
              · by_cases h : n < 236
                · have e : n = 235 := by omega
                  subst n
                  exact all235
                · have e : n = 236 := by omega
                  subst n
                  exact all236
              · by_cases h : n < 238
                · have e : n = 237 := by omega
                  subst n
                  exact all237
                · have e : n = 238 := by omega
                  subst n
                  exact all238
            · by_cases h : n < 241
              · by_cases h : n < 240
                · have e : n = 239 := by omega
                  subst n
                  exact all239
                · have e : n = 240 := by omega
                  subst n
                  exact all240
              · by_cases h : n < 242
                · have e : n = 241 := by omega
                  subst n
                  exact all241
                · by_cases h : n < 243
                  · have e : n = 242 := by omega
                    subst n
                    exact all242
                  · have e : n = 243 := by omega
                    subst n
                    exact all243
        · by_cases h : n < 253
          · by_cases h : n < 248
            · by_cases h : n < 246
              · by_cases h : n < 245
                · have e : n = 244 := by omega
                  subst n
                  exact all244
                · have e : n = 245 := by omega
                  subst n
                  exact all245
              · by_cases h : n < 247
                · have e : n = 246 := by omega
                  subst n
                  exact all246
                · have e : n = 247 := by omega
                  subst n
                  exact all247
            · by_cases h : n < 250
              · by_cases h : n < 249
                · have e : n = 248 := by omega
                  subst n
                  exact all248
                · have e : n = 249 := by omega
                  subst n
                  exact all249
              · by_cases h : n < 251
                · have e : n = 250 := by omega
                  subst n
                  exact all250
                · by_cases h : n < 252
                  · have e : n = 251 := by omega
                    subst n
                    exact all251
                  · have e : n = 252 := by omega
                    subst n
                    exact all252
          · by_cases h : n < 258
            · by_cases h : n < 255
              · by_cases h : n < 254
                · have e : n = 253 := by omega
                  subst n
                  exact all253
                · have e : n = 254 := by omega
                  subst n
                  exact all254
              · by_cases h : n < 256
                · have e : n = 255 := by omega
                  subst n
                  exact all255
                · by_cases h : n < 257
                  · have e : n = 256 := by omega
                    subst n
                    exact all256
                  · have e : n = 257 := by omega
                    subst n
                    exact all257
            · by_cases h : n < 260
              · by_cases h : n < 259
                · have e : n = 258 := by omega
                  subst n
                  exact all258
                · have e : n = 259 := by omega
                  subst n
                  exact all259
              · by_cases h : n < 261
                · have e : n = 260 := by omega
                  subst n
                  exact all260
                · by_cases h : n < 262
                  · have e : n = 261 := by omega
                    subst n
                    exact all261
                  · have e : n = 262 := by omega
                    subst n
                    exact all262
      · by_cases h : n < 282
        · by_cases h : n < 272
          · by_cases h : n < 267
            · by_cases h : n < 265
              · by_cases h : n < 264
                · have e : n = 263 := by omega
                  subst n
                  exact all263
                · have e : n = 264 := by omega
                  subst n
                  exact all264
              · by_cases h : n < 266
                · have e : n = 265 := by omega
                  subst n
                  exact all265
                · have e : n = 266 := by omega
                  subst n
                  exact all266
            · by_cases h : n < 269
              · by_cases h : n < 268
                · have e : n = 267 := by omega
                  subst n
                  exact all267
                · have e : n = 268 := by omega
                  subst n
                  exact all268
              · by_cases h : n < 270
                · have e : n = 269 := by omega
                  subst n
                  exact all269
                · by_cases h : n < 271
                  · have e : n = 270 := by omega
                    subst n
                    exact all270
                  · have e : n = 271 := by omega
                    subst n
                    exact all271
          · by_cases h : n < 277
            · by_cases h : n < 274
              · by_cases h : n < 273
                · have e : n = 272 := by omega
                  subst n
                  exact all272
                · have e : n = 273 := by omega
                  subst n
                  exact all273
              · by_cases h : n < 275
                · have e : n = 274 := by omega
                  subst n
                  exact all274
                · by_cases h : n < 276
                  · have e : n = 275 := by omega
                    subst n
                    exact all275
                  · have e : n = 276 := by omega
                    subst n
                    exact all276
            · by_cases h : n < 279
              · by_cases h : n < 278
                · have e : n = 277 := by omega
                  subst n
                  exact all277
                · have e : n = 278 := by omega
                  subst n
                  exact all278
              · by_cases h : n < 280
                · have e : n = 279 := by omega
                  subst n
                  exact all279
                · by_cases h : n < 281
                  · have e : n = 280 := by omega
                    subst n
                    exact all280
                  · have e : n = 281 := by omega
                    subst n
                    exact all281
        · by_cases h : n < 291
          · by_cases h : n < 286
            · by_cases h : n < 284
              · by_cases h : n < 283
                · have e : n = 282 := by omega
                  subst n
                  exact all282
                · have e : n = 283 := by omega
                  subst n
                  exact all283
              · by_cases h : n < 285
                · have e : n = 284 := by omega
                  subst n
                  exact all284
                · have e : n = 285 := by omega
                  subst n
                  exact all285
            · by_cases h : n < 288
              · by_cases h : n < 287
                · have e : n = 286 := by omega
                  subst n
                  exact all286
                · have e : n = 287 := by omega
                  subst n
                  exact all287
              · by_cases h : n < 289
                · have e : n = 288 := by omega
                  subst n
                  exact all288
                · by_cases h : n < 290
                  · have e : n = 289 := by omega
                    subst n
                    exact all289
                  · have e : n = 290 := by omega
                    subst n
                    exact all290
          · by_cases h : n < 296
            · by_cases h : n < 293
              · by_cases h : n < 292
                · have e : n = 291 := by omega
                  subst n
                  exact all291
                · have e : n = 292 := by omega
                  subst n
                  exact all292
              · by_cases h : n < 294
                · have e : n = 293 := by omega
                  subst n
                  exact all293
                · by_cases h : n < 295
                  · have e : n = 294 := by omega
                    subst n
                    exact all294
                  · have e : n = 295 := by omega
                    subst n
                    exact all295
            · by_cases h : n < 298
              · by_cases h : n < 297
                · have e : n = 296 := by omega
                  subst n
                  exact all296
                · have e : n = 297 := by omega
                  subst n
                  exact all297
              · by_cases h : n < 299
                · have e : n = 298 := by omega
                  subst n
                  exact all298
                · by_cases h : n < 300
                  · have e : n = 299 := by omega
                    subst n
                    exact all299
                  · have e : n = 300 := by omega
                    subst n
                    exact all300
end OMA.ResidueCensus
theorem OMA.solution : OMA.R_oeis_a237643_R1.H1 := by
  intro n hn hi r hr
  by_cases h : n=1
  · subst n
    have he : r=0 := by omega
    subst r
    exact ⟨1,by decide,by change 1 ≤ 2 * Nat.nth Nat.Prime 0; rw [Nat.nth_prime_zero_eq_two]; decide,by simp⟩
  · exact OMA.ResidueCensus.range n (by omega) hi r hr
