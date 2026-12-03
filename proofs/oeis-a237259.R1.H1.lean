import OMAReductions.R_oeis_a237259_R1
import Mathlib

/-! Certify only the prime indices used by the witnesses. Counting the odd
primes between successive table values recovers the rank at each value.
The sieve and population-count lemmas are adapted from Ian Qvist’s merged proof of
OeisA238281.conjecture_3.R1.H1 (commit 63ff7dfe5f9a820fe2b058d808a3adb25dfca014).
A separate table supplies a lower twin prime and
a prime-indexed lower twin prime for each n from 3 through 3000. Its exponent b
certifies 2^b ≤ (3n)^16, giving the required strict logarithmic bound. -/

namespace ReverseTwin.PrimeProgression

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

end ReverseTwin.PrimeProgression

namespace ReverseTwin.PrimePopulation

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

end ReverseTwin.PrimePopulation

namespace ReverseTwin.PrimePopulation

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

end ReverseTwin.PrimePopulation

/- The test uses each odd trial divisor up through the relevant square root. -/
namespace ReverseTwin.PrimeSieveBase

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

end ReverseTwin.PrimeSieveBase

namespace ReverseTwin.PrimePopulation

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

end ReverseTwin.PrimePopulation

namespace ReverseTwin.PrimeProgression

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

end ReverseTwin.PrimeProgression

namespace ReverseTwin.PrimePopulation

theorem sliceOdd_exact {ps : List ℕ} {bound markDepth base width left span : ℕ}
    (roster : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hw : width<2^markDepth) (cap : 2*(base+width)≤(bound+1)^2)
    (inside : left+span ≤ width) :
    sliceOdd (ReverseTwin.PrimeProgression.composite ps markDepth base width) left span =
      Nat.count (fun i => (2*(base+left+i)+1).Prime) span := by
  let word := ReverseTwin.PrimeProgression.composite ps markDepth base width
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
      (ReverseTwin.PrimeProgression.unmarked_iff_prime roster complete hw (by omega) cap).mp hm⟩
  · intro ⟨hi, hp⟩
    exact ⟨hi, (ReverseTwin.PrimeProgression.unmarked_iff_prime roster complete hw (by omega) cap).mpr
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

end ReverseTwin.PrimePopulation

namespace IteratedTwinWitness

open OMA.S_oeis_a237259 ReverseTwin.PrimePopulation ReverseTwin.PrimeProgression
private def primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem primes_exact : primes = ReverseTwin.PrimeSieveBase.smallPrimes 564 24 := by decide +kernel

private theorem primes_prime : ∀ p ∈ primes, p.Prime ∧ p%2=1 := by
  intro p hp
  rw [primes_exact] at hp
  exact ⟨ReverseTwin.PrimeSieveBase.prime_of_mem_smallPrimes (by decide) hp,
    by unfold ReverseTwin.PrimeSieveBase.smallPrimes ReverseTwin.PrimeSieveBase.checks at hp
       simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hp
       exact hp.2.1.2⟩

private theorem primes_complete : ∀ p ≤ 564, p.Prime → p%2=1 → p ∈ primes := by
  rw [primes_exact]
  intro p hp hprime hodd
  exact ReverseTwin.PrimeSieveBase.mem_smallPrimes hp hprime hodd

private def mask : ℕ :=
  (0xbecfbdbf7fbffedfaff36ffe97ffff9f7f76d7e92ffefff6f7f9f7fefd6dbe6bfdffff6edb5fb6fbc97ffffd75be4fbdf6ff3ef77bf7f7ebfedbdd7dfbef76be7bfcf6dde7b35feedeff6dfbefbcdefdbddafbbff7ebfff7efb5dedffed779fddf5bbfbf5d76daddafdfdfbebf69bffe7ffcb36bf7f7ef7fbe7b75d6f9feffdbf4ff7befffcdffbf7bfebf6b7fffdff4f7edfebfcf3fff5fff9eed3fd2fdfef3ff77bbfd37fecf3e967bfefeddbfb7ef7efefdefdf7bb6deffadf3fbf7ffcd7ebedffddeefbcfffd6dd75ff6fb5bfff7edaffe4ff5b76fbfd35daffffbefb3ef77bfdbf5feef6eff7db6bfd9efb6efed9f7b76d76fedfafbaef7cbffd7edffbeebb79e7dfddbfffcbb7ff69affe7fecbffd7fdbcf6f9b5fb6f7fd7ff65bb6fb4ffff7df3f9eebfeffefaffaddfff3ff77f6cdf5ff5bf7df6f7efe7feeb7df76fadd7ffbfbfe9e7bfdf2ffb5f3cf7fdffdeddbfbbcfffb7cdfd9b7b7fff7bbdfefdadf3fd7fd6df75fb6bbff77ffcfef9f7bf4bfe9fff77fefbf69eef3efe5db5ff7dfefaed779bff759f79bff3ffe7fffb7fbbcdfdbf5f7cdf6beddf5be7fb5be7feef3fbedf35befdffff5dbef7edf6d3ff279bdb7edffb2fd77fbcbfefe7dbed7dbbeb7eb7fb7dffddecfbf967ffcdf7badfffb7fd3ef379f5ff5feedadf6ddaebb7f6f97ef3fbbdff4f6efbfffdbf5f35fff9eedeffefb7e97eb7fda79eff7dd6fdffdb7ba6fbdbf7fecfefffdf3eb77dbfd2dfbefb6ffebfff2fbf5bf5d6ebfed7fbf5f36be79aedbdde6bfcdfefedfeffeff3f9ef9efdfffb5bbd97edeff77fe6fb7ff7befd7ddbeb76d679fffb5dfdf36fee97fde79fcffebf7b3cf6f9bfbfdf77facde5feefffdeebfcffdbffbbdb66f6edb79f7b36f7fbadd3ffbdf779eefbcf6dfb5bbfd7fdbffefdf5ff6fe79acd7dbb6f75fffb2ffb7badfbc967f7fff7badbffd67d3fd37fecb7cb76dbfff5fbdfb6fe6fbffa5fefbbdd7edfff6d9f6bfddf7f3cd6dfa7b769f7b7efb7bfff7ebe697ff77facff7df6f6cd3fbfdb77f6f9ffd2dfbcff6d6ff3efb7fbdbbcf7ffeede79bcf3cdeffeff2fda7f7d9f6fecffd9b4fbff7fd7cd35feebf797ef3fdafde6ffdb77badfa7dfdb76b7ef3df3d9a7b7ddff92efeffb7f3f9e7d7cd6d9fff7c9ffbaedf5be5ffefe7bfed7dbeebf5de7ffcdafdf7bb6f77faddafdfcb3ef7ebbcf65da5b74f7efaefe7dffb35deff7ffaddf6bf6df6b2dfb59bff3eb6e9fdd3fbb5ffdfeef2cfe7de4fb7bf79edd2ddbff3f9fedbef25bf7f77def96ff6dbbcfbcbff96ffbd9a6bf5d76b7ddf7da4f7d97697ef7fbb6ffff67d2cd3fdefb36beedbdde7fedbb697fb3cf679afb76d7edaef75ff4bf4bf793cfbdfaeb75b77bbddaf9b4f7cb66decdbdbfcfb5d77d2ed679eebb5b769edfa5fbcb36de697df279b5b3cd7e92ed659b4b3491 <<< 0) +
  (0xffbfff2dfb7fffb7efbcdfddacffe9ffd6df7dffcfb79effacd6fbf4fb4ffffadfaffbdf37bf7f3ff3fdedbb4dff9fedf7bbdbfffffdfddefde7ffeff6ffcff7be4ffdf7fd6edfdff6ff7b7fd3dfa7feebbffffffffa5dffbfeb67dfffb5da7b75ffeb2ff65dfcfffde7b7df6fdbfff6dffbadff7fbef3d9e7beedffbbdbfff7ed6efb7bedb7fffefeff2fdefbbe9ff9feff5ffdf3ff7fdbfd6dfbff3dbeff7ddbdbeeffcbf6b6cff7df7fbf9ffb7ff7dff6bfffe6d7dfafdfdfbffe6fbfdbfffdf37feebfdf7dba7ffed7ffbfdeffbdbb7de797fdfddb7f76f7fbfddf7be6f7db7edecdffbffbf5ffed2efffdfefbfb6fbbff75dfdbfeb7ebfdf67fedf76f7fb2edf59f5b7d9f79affafdbfbf7f76bfcdedffff3fff79eed3fffffbddeff3fdf7ffdf3cf6fbedff5dfebf7f6ed3ff3fbbdfffd7fd6ed67db5f34bfffacfeffb7f7edfff3fff79e7fbff67feefb5fe7bfff6ffeefffdfcb7dbe7ffdfb7dffff7f7f97dfad9fdf7edfedbff65ff6ff79e7f3ef6fbbeff6ff7fecda79b4fbff6edfffb7fbebfdffefaef7fdefb76f76dfdfbddfebbebffd3cfbdfedfb6deefbff65dfdfffbefbafd3fbeff759f6f7efedfe6ffdfe6ffdd7dbbfbf7bf6defd6fbecfb4feffafdffffff36b77f7cff7fb7bb5fef93ffffbb5bbdfffb7cdedff6b7ef7efeffa7fbffbcd7ef7fd3dfefbfdd6ffbef6fbf5fbfbffbeddb7dfff77dfeffdff5fb7bbdfeebffd7f9b7f7d9f7feefbfffefffd77b7fdbf9eff7ebee96ddb7bedfb5f6efadfbffefb3db76beffe5dbefbfb6ed3ff7ffe7b37ffe97ed6fbf4bbcdffbeffefdf7f7eff7ffcfbfdb6f7e9f7bfdffdfecbbfb77f7dfbfdf6f74be79addeffbcff6fefdbffb79bfffed7fd6eff79f6bbcdf7bfdd3f9bffff97fb3dff7bfcfbfb6effefb7be7fb7fffd7dd27df7fbfffebfdf2dfadf3f9f6d7df35fbdb7efeff6eff7fbef75de7fafd7dfb7b7cf7efbfdefbe7ffe9e79eed3ffecbf596fdfffefdf6b74fffdbfd2fffdbbff7fdbdfe5dedbb5fefdbeffd9fff749eff3fd7ddeeff4f76feeffffe7fbf9f697df3dfbeff7fe7dfdf6fffdf37bef9ffd3fffcf7fd76bfef2dbb5ffef7fbbefe7dfeff6bef97edadbeff77d7fb3dfa7dbcfbef76ffcffdbbcffdbeefefd67df7bbcf6ffbfffffedbf6df6f3dffdbedb36f6e92fdf59bffffbf7bbefeddefb7d97ff3fdbf9feffff66bfdfb7faeffdbf7dfff27dfffbdff7fffdadfbfbb7df6fbdf77bffbfeffed7ffef9fcbf7beffadd6dfbebfdd7efbefe5be7fbe9feb6df77beffb7967feefbf9e4fffbff9adf3fdecf37deff7df3dff7f37fef9eefedffcfbcfffd7ef3f9aff7dff7becdb5fedf7cfee96ff77bb6bfd9fffeff77fe5f37f77fefdbddbfbffb6e9bdfed9fdff6d6ff3ed77ffdf37dffdffd7dbefff59fefacfe7df5fffb6edfef7ffb6bff97edadfff <<< 8192) +
  (0xfdfcbb7fefbefda7dedf3fbfedffffdfedf3cf7ff2ef7d9f6b7f9ffffff2fbe7ff5dfebfddff9b5ffed66f7efbffa7bf7dfefaffe7dfef7df77fbffaddfdbffde7bfdf6ffeffb6ffffaedf5dbfb77fefbefdbfde7b7cffff2ffa79feffcbf7b7ef77bedff7b6edadfffdfef7cf7f9bfde7dffbb6b77bfdfbfbf7fbffef96ed77fb7ffcdeffeffaffffbffbf7fbefbdbbff3cd7fffcfb5ff5ff7d67f7ed6fdfef3fb77bffdf5defb7ed67ffdf7fbfff3ef7f9bff67bffbbdff7d3dfedbbfff59fefbcffdbfffbddf6b7fffffb7fb7beed2ffffdf5b7efffdedfaddfef7fbf79fefafbbdff6defffff6dfbdfbefeff2ef3dfaeff5f7effffb79feffcd67fffdbfbbffffb7fd7dd6fdf7bbfb77dfdd7fdefbbe9fefbeff79f5ffed6ef2fffddfdfb69f7daddfffafffefffb3dfb7ffffffbe696efffbf4fbddf7ffcd77be7f7dbef9affb5facf77bfeffcffdfbfffffee92ff6fffeb7fdffbbcfedfa7b7cbfff3ffbfdf6ffedefdfdd37ffffffde6ffddf7bffbf7f6fbeff77fbfbf7bffd7cfbfdbdfbdf6ef6edff9ffff5be7bbffadfb7f76f77b2edbdfecfffdffbecfbffbffbdd7ed2ddaffe5b7dbf7beddfddbcffeff7d3efad9efbfddfffbede7bfdff4bf7f3ef2dbf7f76b77f7cdfffaeffede7feef7fff6fbdd6fdacdafdfffb5fe6dfdf7dfbdfff9f79bffb7bbfffdfefb6fde5bbcfb4fefb3dfafffebfed77f6dfeffbefbdb7ff6fd7dfa6fb5befdfdd77dfffbcbffffff3dfefb76ff7f7cf7ddb5f7dffe97fffdffeb77fffffedbffbeb7fbfebeede7fe5f7db7ff7ff37faffb5dfefeefffbf5bb6f679bff77deefbfb77b7ff75dfff75f7ffbedf7bfef35ffffbdd7fdefbf7977f3fdafbbffffde69eef77bfcbfdbf6d6ef7fff4ff5ffefedf6ffbcbf7dfedbdf6fbfdf77f7f9eede5dbfb3f9f7bfcdeffe6bf7ffffbffff9a7f7fffefedff7fa6bf5f6efbff37dfebb6f7ebfff6fffdfbfb77ffdfa5ff5b7ffffdeef77bb7f7f9f7f3fffdfffbfd9fff6edefdf7f3d96f9eefb5badff7f6ff7efbfdecbfcfee9fffaffbdff6fe7bbdf7fdfdbfef7ffaef7f9bdbfdbffd7cd6f9f7b7ef7efbefe59f6fbdfeebeddb7fbdbbff77d7dd77be5ffebf69edfefffffb7bfef3ff6ddbfbb7defbeeff5ffef7edff9efdedbffbfe976f6edf7fbdf7cff7b7df37fecbffdf6dfcffffffb7fffffefda7fafff696f9fdfffbe7bf5f6efbfdefdf5b7fde7dedffdbfefffdf6bbefb5decfbd9ffd7ffffbfcfbdff6fefdb7fe4ffdf7ffbfd3ddeeff7b76dfcff7fb5f37fffb6ff679f5f3eff7bbfdffbe6f7ef76f2fded9bff7e9fff7df3dbe5fffffffaff67dffbfff6ffaddf7faff76dff9fcfb7fa7b3dfeef7ff7fff6bb4be79aedfdfaeff7b77bafffdfadf7eff697cfb7be7ffff7ff7dd779fef3fff6dfdde7fafbb7bf6d7cfbf9bfb3ff7fbffd67ffcbb5d <<< 16384) +
  (0xfe7feff7ffe7bf5b7efbdfafff5fbfb7f9eff7ffbdff597fdbed779eff77bfe9fddbffeff7ef67fbdf37fafffedfef3fdfdfffbbfbf7d3ffedbaef7cf7effffefdedfff9f6fffd7fbbffffb77f3fd77fffb76fff9fdfa7ffdfbfdefd7ffafdb7bfefffbfefedbffff6be7f7ed6fbbeff6f77b6cff5de7fbed679eff7fbb6ffdb7ed7fd7f9efb3ef6ededfa7dfebfff6fffdf3fdfffbfd7ef6ff6ddfff3ffff93cfffde6ff6ffebbdffddfef7fbeef7ddffbf5ffdbf6defdb7bfdfbdbffdafdaddffff6feff7fff5ff5f74ffeffffefdb6f3fdfff2cf7fdfef7eb77feddf59f6fbfb7fbfff77bfdbfdbfffbffb7fedbf7f6ededdb5fadff7fe6d7ff75fb5f37feffeedff9fdbf59fffeddffbbff77dffffefe7beeffddfffeddf5ff6ffffeef6fd2f9e7fbdffffbdfefdbcbfeb77f7ef7f9e7b76d6fbfffffdf6fbebfffeedfdfbfbf7bfef6dfbffaff7cdfff6effffe6fbdb7fd3cdbfffebbebf7fbdfb7feeffff77f7ffeffefb7ddfed7edfddbff35dff9adfffbf6bfdffebeffe5fb4ffcf76deef37bbfffffeef7fd6f9e7bf7f77bbfd6dfbdbb79ffb3cfb7df5ff6fee9aefffffff7ffff9fddbfbb7f7db77fafff7fbcffdb7fb6fff7ffebff9e7dedde7de5ffefeebffff7ffdb3ed76bfcfe5feff3dffedaedf5fbff7ebffd7fdbf9feffdb77bfede5bbff7ed76beef7dfaebfffeedfdf3ffe7ff7b7fdefffdfbfbb7b7f9fcfffbf5f3ddeff3fde7dbdfb5df7deefafdf6bffff6b7fdb7becf3e9fefefdfdba7ff5b7fdedfe7bf6f75ffebfdf37fefff7977b3ef2dfbdb7efeef6ef7ffbff7dfff97ef3ffe7bfdd7fbfddef9b6fffbe7ffedbdff7fbf96ff2eff7fedbb4b76dffdfffbeb7edeed3ff679edfbdfffdbeff7bf7fbefe7ffdf7fbbff749feffdfffdedfbcb6fffddfdff7bb7ff6facfffbeeff5bf7bbff3dffebbfdfebfff7ddb7f7ff6ebfff6dff7f36feff2fd7d9febf4bffbfedbf9acffed6fdfdd77fb7bbfdfffeffefbf5f7dbeffbddffdefbff9eedfff77df5bfcd6ffaeff7dbff76bf7ffdf3fdbeffebf6b6cfa7feff3ff7fd7ff7ffbebfdd6ffaff6fff5fbdfe79fff67ffebbf9ef9fefafba7bbfd7ffefd7fbb5b7eff7f3ed7f9ffbfeb7ff7efbdfb6f3edfedfff75fefff5d6ef3efb7befffebfefffff5decffffeefbcffddafbf7fefb2fdedff6ff7fef9edffdbeff7e9ffbbefeddbff3dbf79efdbdfe7fbffe6ffdd6fdf7b7fb76fafdf7dfeb77f66fbef359b7ff7fef93effdff5ff6fe7befd2ffefb7e9ffbffff79f5f7ffeebfcfb7fedfbf9fedeef6fbfffbeb7efbfdfdffdf7fd7fdfff65bfff35f7ef6ffff9feff6dffd6fd7fbaef7fd7ef3fff5bf7ffeff6dfcd77bb7bbf97ef3ff67fffbf4f67ffdfb7fbdf77d6f97ffbd9f7f7efef97ff6dfbdbffff79ecdffdfebf5dfebecfe7fe5ffd9ffdeff3fbbfff7d66fecfb <<< 24576) +
  (0x7f9fdfbfb77feff7ffaefbef7fd3efb5fe7bbddffffed65fb7bbfffff6ff7fbeefff9f6b7dffddbcfffff6f7fd3fbbdbffdf7fafdb7fe4f74befbffdeffadb3effff7efe7dedfb4fef9effefbf4b3edff9bdd7fff7bfef7effcfe7fe7fbff7fdfedfdbefbbff76f7df67be7f7eb7e9bfff5fffb7fdf7fbff3ddb7ff5fffd3efedbf4fb69effeefbffffffc97fbeffe5baefbdfe7bedffffbefffdfed7df2fdf7bbebf7bbfd6fdfef3ffeedbff65dbff77f7ff7fd77ffffbcffffbef7fba7bfebf7f7edb59ffffefeededffffadff7f7ef6cfef9ffb3ef77dfff3dffeffff7fdbffb5bfdbfdfeebffde7db5bfcfeffbff7fdeef7ef77f6eff7fafffdbffd7ef7ffbebf7befd7dd67de6ffdf6ffadff5fadb37f6ebfcf37ff7f7cffff6ef75dfdbffdf793ed3ffbef7fd7efaffffbbefbff6fb6fdf7ffcfb7ff6dffde7ff7b3dfeffadfaffbfbfeff6dfcff7ff5bfdfeff2ff75fb6f77feff3fdfdde7ff7bfff7edff9adf7fb7ffffd3dfedff5de7ffff77ffcb35f7ffadfefffdfbfbfefbffadbb7ff7def97ed7fdbefbcdfff6dfaf9b6f77ff7ffffb7ff4f3ef7edeedfdfefbbfbf7d6cfefbe6fbfbffbffd7fffebbe9ffffff7fbadff6d7ebafdf5bffbfdde7dfcf2ddf7fffbfff7cfbdfb6f7fd6f9feff7faeffd9fff2fdafffdb7eb77fefff7decbbef67b7dfff9bfb7fd7fdaff7ffbef75fffdefdbdde7ff5ffff7dfb7ff6fbdbe6ffddbffa7bb7deedfedbfffdb7dbfefafffddecf7fd7fb7dfbfdfdbfffffbbffffbb6fffdf7f3fd3fdafbfebf6beddf5badf3dffff6ffbfff5ffdb77dbef67be5ff6bfffeff75fbfff6bef9bfff7bffff5f7efaffedff7b3f9ff93dffffa6ffdfffb3cfaffb5f7dff6d7ddfdbbfbbdf67dbedbfbe7fbefeffbff65dbff77f7effffaffedf3ef7ff7fd67fbdbbd9f79ffd6d9a7bffb7ff2efaffeff7fd6ed7ef7ffeefbdff7f7df379efb3efe6fbdf3dfacff7ffef7efeffefbbff7fd6ff7d9f7fb79ffbeeffdbe6ffcdf7b7ffef9bff7ff6ebeeff7feebb7f67f2fdbf9fcb7dff7dbdf7fdecb7fff7fbcff7dffbfcf7e9befffdf4ffcfffbedfbfbbfff7ffeffffbfdffffc9eed6ff75ffcfb5dfffaffaffffff4f76fbfda7ffdf37f77bfffedbfff3ddeefffdfdff7bb4de7f7ffff9bff7ed7fb6efe7df5fbdff6ffdfbfbf7ff5defdbcdaffe5bffff7bfdff7feff7ffe7fbff7dda7fffdefdbffe7df7f7dbeff7ffeddf6bf597ffbddfdfbdfbdf6fb6fd37bbdfbdff7ffdff7df6fbcf77deddf7daebffb7e9bcf77feffb5fffdfefe7bf7f7c9ff9befaf9eeff7ff6faedefbfdffebf797dd7ffedbf79effbefb7ffdf3dbeefafdfffbdfbefeedfcfefbadfbddffd6eff7fbdff6be7d6ffffbbff7fff7fbfff7daeffefff97edf5ff6bbfffef3fdb7fe6ffdfefdfdd35feffbefefffcf2d9f7bfed7ebeef7d9fdb74 <<< 32768) +
  (0xcfffbedffdbb7ffdffff7edffbfeffef6ffecffdfb6ff7d77fffd779e4fbfbff9edffffeff7ff7effcffffa7ff4dee9ffdf79ffff5befb7ffbd9a7ffff7ff3fdffdfef7fbffdecf37ff7bf7feeffff7fbf4bbdbf6ffdff5fbfffed7fd3ff3ddedbbcdfff6fff5bfdffffef9bffafff7bfeb77baddf7dfeffeffefecdfffaefb5ffef3df7f9f7bbeffffeff7fdbdffebef9fdf3dfedb7fdeebeffffdbcf37bffdeddadbfffffdfebafdbfbeefbdd7fdffd75bfcfbdbeef7efffdf7b7ff76daff67dbdf3effef7dff5ba5f77fffdbed6fffef3fbffd7efeffe6bf5dfebadffdff5fbfb7fffcfffbbdbf7be7d3cfefffdbf7f66dbff3fdfff37d6f9fdfefbbffbdf6fffefe7ffeb3dff7f6efeffe7bf5d7fbafde7ba7f7fdffdfcffdffcffdff7f3fdfffffbbff6ffbfd2ffedff6967f7fffddf7ff6dfffeed7dff4ff69e7bfff7ddeff7d9fef6edbfdb7ffffeedfff37bf6ffdbffd2eff7beef3df6efefdbddbcf3ef67d7ffefbe7b7ffffd7ef7d9fff7dbe7d2edadfbfb7efffbfddad9fdfbcbfef7ff75ffdbffdeeffedbffe6b75fefbfffedffebf796ffbdfaffbff77dfeffff77bfff769fffbefefdbfff4bfef7dfadba7fffdffb6ddfffadbbfff6f7fd679e6ffcfe7ffffefdefbbedffdfdfb5bf7ff7f6ef3fdedffffbfdffb6ff3fdf6f7cff7f7fffdfa5f7dfeebfff3fff4bfd9f6ffffeffeef77f77defd35fbdfbff6fdfefe5dbff74d6fb6fd7fdfdbbcdffdfef6f9efbf5f76fffffffeef3cbfedfdd37ff4fffb66fbdfbfdedf7ebf6dbddfffefbf7bfebbffb5fadfbfffefefd6dbf5f3edeffaedaffeff7eff7f6fdedbbdffc966bfdffdbeeffffefd2ddfffe7f3ffffdffdefdbff37fffd7dfbfdffffcf6ffbefff9febf7dfffeeffffefbffbf7bfffbfdf4f7ebe7f7dfb7ff6bbfbfeffddafff7f75fe7fadd77fecf37bff97ff2d9fdb3fdeefffdedbf5ff7ff7fefdafdbebfe9fff3dffd9fff3fbe7d7fdf7feebff9fefbef77de5ffffffbaddbffbfff7d7ef7ef77fafbfffff9fff7ddbeffd9ffbbdfbdbbeff7bf7bbcfa7bfdf7e97fb6ed7ffeebf5deff6dfa7ffdbbffff9edf77ffffff9ffb7effffb5b3cffefbfff7fbfb77dff9bfd7d9f6bfedffbfddafff7fbf9779fdfffbecfff9fef6ffffdf5bb7be6ffff7dfbefb796ffbefbdbeff7cf6fdfff6fffff3cfffdfcfedffef7edf6fadfefdaff3ffffbfff77fbcfb5fefd6edb7bf6f3efff9fff2ddffff7f77b3df779fdff6d6fffeffd9b7ffedffd7efffdbef77dfebefdeffbff7ebeffeff3fbefff7be7faefb7dfcbfeffffeffb7dedb76f67b7ffbf9fff7dffe9efde59f5ffeffffeffbfbafb75f7ff7edbfbfdffdffef7cdffff7bff9f6dbfd3ffe4ffdffffedfefdaef7fd67bfcffddb5f36ffffbffedfbef3dfffdbff7dbfeb74f7eb7ddef9effffffedfdf37ba5fff97ef6cf <<< 40960) +
  (0xf779ecffebe6fedfedffffffb76dfdfffdf7ffedfff7ef77dfebbdfffbafd2fff6bf7ffeffedadffcf7fbefb7edbdfbefb5dfffffdbfdefbf4fe7bfdd3fffdffef7ff3fff7ff7bfcffefaeffdfbfbfeffff3dd3fbe7ffff77ffffedfaffbe96697ddb7facff7de7d2dfbfdf7f7df66bbffbfdfdf7ff77dfdf3fbfffffd7ff6fdffbfcfb69f7f7fffdbfeffdfffbffdbfffcfbcd7ff6cf7fba6bf7b77fbfdefdeef76f7f9bfff7dffbfebf6bfff6ffbff36f7e9bff779b7f7f9effefffddbebf7df6faffffdbefbe97fdffd75feffffbffdafdbfbfff37bff9edff5ffffb7f67b7dffffadf3ffffbeeff5db4bbdfe7f7efff9b7ffedfebfcff7ffefffd6fb7edbdba5bf7b7ff3df3fdfeb7dfffffff7fdfcf7fdeebbdfafbffff7fefffef7fffdfb5df7f6fffdffeff6ff6f6ddefde4f3df7ebffff7bfebffffef3ff7f9efbb5f7fdaff3dffef3f9eef7ffb5df5bffdeef6ff7dfbffbfde7ffcf7d9bef76ffef7efbffbef7fd6797edbdfb4bb7fffdbfd67feef7df7f9fffbffedb7ffffdfdfafbafbf4ffff2ff7fbbeffcff7d7ffffba7f77f7ef6dde5dfeffdd7f9fef7fbfebf7977fbdff7bf5ff6feedefd3dffff7ebefdbff2fdb7f7ff6ffbed7fbfdffffff9fffedfaefffffffeffb5dfdfbfff6bfddfdfeebf7dfffefd7f9efb3ebfefbffefdfcbbefefd7ffb59bfff7fefd3ff65df6ff5befb2efbd9fff7fffff2dfffbf7fff9eededfb7fb5bbfde7d6df2fbfdffcb7f9bfdfffecfb7f7fffffe7dbfbf6d7ef7efeddfdf77fffbefffffe6f7fb7ffbddedfafffdb6ffffdbfba7bb5dffdfefbfff6bbdb67fadd7ffffbb79f79fdf7ffb7ff6fffdefff7fffb75ff7dfdf6dfbfb7fdf7bfcff5ffcfbdbe7f7edb5bbcbfddf7f7ffafdfef36f7effdf67dffffeff6f3effdff5f3ef6ffffd67ff7ff5bef9ffd6dfe7ffdb7efbeda79e5f7fff6f7effdffcbff9efdfefffffdff5f6fbeddffdbff76b6ebfeff7ffdf7edfff3ef65fffbbfbf7dfcffffffb7effff6dfffbfdffd9779fedffff6ff7f7effcfe7ffeb7dfefbfdfaffecfffffffbff2dfb5fffd7edffd75dbdff4feffbdfaffe7bfff77feefbf9bfffd9eebefd37bfefbdfefd3ff379fdf75be7defdbfdeebffdf6b7ff2fff7bbfdff9afd7fbbeff7befdfdd7fbbeffe97ef3edbdfeffbddf7f6fd7dbbdfffb66dfffffbe5bf7be7bbff25feeff7dffdbef7dbffbf6d7edffffffb7fb7de7dfeffdbbfff5bfebfefffbaff7fff79efd37bbdfbdf7ffedde7dfcbf7bfefedf75fffbffb7eb7efe7feffb7fffbeedffdfdf3fdefffedfdbfeb7dff6b6efedff6fffbe69fef7dbfdff7d7ffadd77fe5ffef7fbfff77feeb7ed7f9fffbffefbfcdeef7fff7bbffbc9f7b7ed7ffbeff6bf6fbfdedde7f3cb7e9fefbffe6ffdbfffecfa7feffb7fe7dbffbffbcff7bf7dfdf6ddbdfbdd7f9eeffdff4bf <<< 49152) +
  (0x75feff7cffdbafbfff7fffffefdfcfbed7fd7effffefffdb6ffecd679fffbdffedfddaffedbbef77f7cf7fde5fb6fffd7ff7d9beff7de7f7dffdff6ffdf76beddfdbfdfffd76feff3fbb7fffbeffffdeffedbbebf7dffff7ffcf3ff7e9bffefda7bbcdffbaed7fdfcffdfefdbffeffa6bf7fffb3efadfefffff66feedffbefbf7deed3cf779fdff7ff6faffa7dbfffff6f9fffbffbdbb4fffbbfd77ffdf3ffe7bfedadbefb7f9f6befff59f6f7fd7efeff3fbbcfbfbf6dfff67dfffffb7efbffbfdbff7fdeeffffaddedbfcf7ffbfdfddb7b37de7b6edbffe6b75fffbbeffdfb6fffb7ff7fd7ffbdff7deffacfb7be6ffcf7fbffdbfdbdff7fe7ffdfa7ffffbff6fb7fdeffffffcdf7d7ffffbfeb75bf6f7ddfffbef7f9eff7fff5bffbfd96efafdefbffbffff7bafdb5ffff7efee97df7ffbff77d7fdeff7dff6b759effffd7fba6ffcf7ff7ffffbbdf3effef6dfb5fb5fbdde7daffb7ffff7df7f9efff7fbefb7f77d7dfefdeff75f7fbbfdf79f6bf7fffbbdf2dbbfff7bffbefdf59fff7fff79efffffb7ff5ff6f2cf6fdfebf5bf6bffdefffeffef6ff3efeffafb7df7e9fffffff5f34fffb2dfbffe7f7fbf6f3dfeddbcffef7fdfffffbfebb5bfefbddf7ff7ff7bfebafdf5fffbfe977dbffbdbbfb7dfeef3ffe5ff7bf59f7feef6ddf6bfcbfffbfdf5feffbdff7beedf7fefff7f6effddbfdeff7ef6fffddafdeefffd7f9bef6ddfffbefeef3ff7fbbfff79ffffcf3fdfebffb7fb2efb7fadffffe69ffdfdff4ffdff6d7dff7de4fffb7f9fdfbfdfefbf9e69bdfafff5f3edefbfedfdfbdffffff9ffdffff6f7ef7ffbffa7be7f7cdf6dfddfdbb7fbfb67fbfdffde7b37b6ebfddf5dfffbffffbbcfb7dfdffffefd3ff7f9b6bfefffd2ef3ddefb77d7eb6dfffdf5fbcfeebfcfb7bf6ff5f7fdeedb7dfff77ffefffff5fbeb77dffbfdf7fdbdbfff7ef7ef6fbf5bfffeff6df3dfe6ffedfef3ddeffecfffdefbfcf75fafbf79f7defdff9e7b7cbfededff7fedb3fbfef7efffff7fbcfffbffd7fffef7c9ffdffdadffff75bf7ffcffd9e5fbef76dffffffb7fffd7ed2dfefbfdf7dfe7dfffb5dffbbfd6ebbffef9fdfb7dffb7effffbff76bffb7cf7dfaeff7ffffeffafda7ffd9ffbfcdfdff7fffbeffaddafffff3cbf7feffb7decbffde6ffcfbddbdb7fd6fb3ff67dfdffcffffeddff9efb74ffffffdb5fbffbf9eeffcf7dffefbdde7f7ede7ff5fffb77bbfff7fbcbf6ffebbef6ffa5f77fefdfefeddfdb3ffffdbdf7dfe6ff6ff7ffffefdfffbc9ffdfddf7bf5bf7dffdbdf77beffffbf6befd7fffef3ef77fbdfed9efffff6fdfeffd9fdfff9fff3dd2f9afb77d7ef2cdb7bb7fffbf7f6ffb7fbcbbfdeedffdefdfff3dfffbbff7fffcff6d67b3ff7fdefbf7deff7fde7fb5bfdff7daffff9bebffb7ffbffefbedffdf7edfef3fbaebb7ffeffc <<< 57344) +
  (0xcfffdeeb7effedbdf77dadff7bff9bcfbfdfdf7cfffdeedefff7f3fdff96ffefbbebff9fffeedafdf6ffef7fb7ff7fbfcbbff77feedffbfdff5f66ffffbffefbf6f7fb3ef7dffdbbcdfeffef7fbbdb7fbeffbffbfdbfbf4dfef3cff5fe5fbf9fff6ff7fbfffb5f77fedf2fffcfb7f67fbfdafffcfbefff97dfa7bf7b75deef6ff77bfefbffffd7edfddbfffdb7efeffffdbefbfdffb7fdb7be7ff7b6ffbdfbfde5ffff77befff7dbdb7edf7bbfff5dfffbfdfeb6edff9fff7efe7fbdf7dfa7ff5fffbbfdf5deff7db6ff7fdfffa4ffdffff7ffe7bffb7fbf7fadfedffffbffe6ffffe5bb7b7dffff7ef77df7bbf9ffbeefeffa7f7ef76b3edbdbfdffdbefdfffbffaffffd6ff2ed7ffffbfeff7faffe5fbfff7bffffffef9adfbdfffd6ffe5ffebffdf79fdf3ffbff7cffefeffffde6f3fb76d6efffbfffbfbfedbfdf7befbfff77fefff7fffb76dfeb7ef37ffdf7cfffdaef77df7f7fde7fadfbdffff779febfddeffa6fffdf79eef35fafbb5befdffff7deff3cfeffbfd7ffbdbffdf6ffff75bfdbb6feef3ef7f9febffdefdbff6dbfeff7fffb6ffffdeffbe9ff97ff35fbfbfdbe7fbcfbffecbf5ff79eddedfffb3fb6fffffaffadff4d6ffbfdf7dbebfefefb7efbdbf7b7ed77f7fdf7ffff3ebffffef75be7ff5fefdbddf7bffb7fbefdfff6ddeefb6feff3fffddefb3fdffdefff7bb5ffcff7b7efadfe6ff5bfeb2dfedffeffffe7deeffffbcfbfdf7dfffefbffffef77fefdbfdadfb7fefbbff2fffdffdd7ffffd7fbf6bbeff7dacd7dfffb7ebffbbcfedff4fbf9ffbefd77fedfffd67ffefb79fdbf5ffedbff37dbeffff76f7ffbdbb7f3fffe9feff5ffdf7edfff6fdeddffffdbf6f7ffadfb7ffeff7dfddbffb5bffbf6d7ed6f9feff7ff6ffdf7fdeeb76ffed7df3ffe7bfffffbfff65dbdf37ffffeed7f9eefff9fffeefe7db7f3f9fffecfffbf4fffbf7dadd77bfcf77b7fbafd2fdbef76b77b7ffafbf7bf6f7ebefdffdbff7dbff9efdedfbfffcffffeefe7db7ffddefbfff7dbffbf7d67fafff7be7bf6b66bbdf7ffbff7eff793efe5fedf3ff7e9fef7fbfcb7efeffbcfafbbff7fdf7fbefbfdedfbcf77bffff5ffcbbff7ededf3fff7fbeffefbdffddfcbbfff7ffefa5bfffffffed7eff7ffdbfefe7ffcd6f9b7fff97fb6fdfddb7f7edeeffeffffa6bfdb76ffff6f9f5fbfff7ffffaffbdf7f9effbeffffbdb3edfebeefe7fffbf7df7f3ff7fdbefffd77fefdf5dfff3ef67f7fd37bbefffbefd7efafffebb6f7ebfdf6ffbffbfd6e9feff7fb7ff4dfefeffffffcb3dfef9aef7dbf7b75d7fbffffdba5f7ddffbfff3fbedff7d6fdfcfefdf5ff6f6ebfff7ffafb7effeb7fff7de7ffdfefffef7d9b7fbd9fffbef3ffffbf4df7b7dfe5bf7f7ffe7dedff7bfeff7ff7daef3ffe6b7fbfffbddbfffeb76bffdfcff7bbdfffdffb7efe7bfff <<< 65536) +
  (0xffddffbbdfefbafffeff6fbfdadbbefffb6ff7ffbfff4bbfffefecdefff5f7ef6f9fffffdedff7df6fbcff5fe7bbfffff3fffd9fdbbf9ffdeffbdbeeffdb77b3fff5dfff3dd7eb7ddb7feefb7deefefdaffe5bfdbfefedf7fdbff3fff7f7fffffa7bb6dffbbeffffffff7ff7bfdf7fdbfffed77f6cfbdffcf7ffe6bfff77ff7ff59eef3cfbfffdffdfe7dfdf77facff7d6fd7fff79bffffd7fdefdff9bdfb7fefd7ffafbfeffff77bafdfffb7f7db76feefbfbe7fffbffd7fd3fbfefbeb7fbbffa7dfdf3ef6fb7cf3d9fdf75ffefbfffddfcfffbeff7edbdfb7bf7ff6bffffffbdf7ef6ff7ed7fbffbff966ffefe7deeffcffffedff7dfff3ebf6ffdf65dadffcfefdafde5ffff36fffbfcdef9feff5dfeb6ffb7bf5fbffef9eff77fb7fffffed7ef67de6bffff6feff6fdffff6bfefbff7fbf5fbffefd7edffffdf7ede79fdfffdffff6f7efadfb7bb5f7ef77dfeffffedfbdf7effdd37befff7bffbbfde5feefbffeff3efeffffb7ff7fbeed77ffff7f9ffdaefbdffeb77bf6ffcffddbefffff79fef3dfffffdde7f7fd6ffedbfeffe9fdfefffdf3ff6fd7df27db5f3cd7fbafdffbb7fb7feffacfbfdb7ffdd7ff3ffef9f7ffffeef6ff3fbfffbfb77d7dd37dfef75feebeffffdfef7f97fdfffbf9fffffdeedfef7dffffbcbef9efffffffb7dd77bfeff79feffdd7fffffffffefff97ff3cfefbeebf6bffdbdd3ddaff76bffdbef6f9efbfcfefbbffefbbdff7bf7d2dffffb7bf5dffbfdff7decf7fd6efeff7fff4fbff7fdeedf7bffff6b7ffefda7feeff7f779fefedfb5ffddef9ffdff9bff3d9fff7fdffbb7ffdff7f6effdfaff7dbeef7df3dff5fbf9fff3ff2fff7f7ef66dafdfdffeb7fffe9befe7fe7b7ffeffeffffffdbb5bf7fbeffffeeff7d7fbffdbffacf3df7fbeedbdbe7ffddf6f6ff6fff6b3df7ffffff7ffff7ebfedfefa5dffffffeebbff6d9fffbcff7fedd2f9eff76f7effedbfffef7efe7b6ff3fff5ffd9f7fbffff9fcfb4f7ebafdffffff7eb7fdfef77dbdbb7fffdffdf7fbcbf7fe79efdfffe7ffcfffb2fdf7fe6ffebf7d7cffffafbf7b6edfddb7fe5bfdbeebeddbddfdb7fdfeb7ffb79ffbf4ffff7ef6ffb4bffbefbfcdafbfefffdfffecffdfa7f3df67ffef7dbacfbff7edfffb7de7ff7fefdeffffdefffed7f97df77fbdbf6ffeffff75fb6ff4bfff7edff9f7ffff77f2cdaffeff7fdffdecdbdbbefffdeeffcfefdfef3dbfedbff3dffdf7fd77bfcfa7fefffffff97fdffdfcf779e7f6cfffdfeff4df6fadff7bbdfbef7fbecf7ffbfbf7be6f7ff679f7bbcbfedbdfb7ffebbf96effdfed9bffbeffef3fdfdff4f7f9ff97ff6dfefffdbffbedfafbfdf3eff7bfdd7dbf6ffddfff3ff7ffedfbff66ffdfa5dfdfffdf6f3ffffbbfbfefffbeff7fffeff5bffdfdf6ddaeff5f7fb7efe7bf7fbeb7ff7dfb5bffbf7f6ffe <<< 73728) +
  (0xbdfff9feffeffffeffa7fbdff7f67bbefa5dfdbb4fffffefed9b6ffdfffb6ff3ffa7f7cdfef7fde79bdfbfb77fefd77bbebbfd7ef3efb7ff6bfff6fbbfdeffadfffb6ff7ff75dedffedeebbfffdfbff7d9ef96efafdbff7cb76fbffaffffffe9effffd7dbacbffd67fedfefbe6fbff67fefdafffef3fb7fdbefff9e7f77f7fd7eff7bf7bf79ff9fff3fbfeffdf7eb7efadfa5ffffe7f7dfb5ffcff5fffffdf3fff7ff7fefbfffefdbff7fb6edfffe5befff5fffdefd7fbfdfbeff7f6cffffb7fffd7ebbdfffffdffd97fb6fff7fb4ff5f7ffeefffde7b3cffedbffe7dffbffdefbfcf37fbfb3edef96effd9fff7cbefb7efadfa6bf5ffffbfdbdbb6f7dfe6ffedfffe6ff796ff2ffe7dfcfbcff7bedfefdbdbbfdfff3ff2fff5fbdd7ef7efe7bfefffbfff7fd7fdbeff7b7effdde7ffefbfb7fb7dfbdbfffbfdffffffffbefff7fe79bff7ffbdf3fff7f7cfbdbbfbfddffbbff7ffb4fbefeff7ff6fdafb7ebf7f7cffffb7fffd6f9efdf7fb7fbff7fdecff7deeff4feffbffbffefbb6feffbdf35be7ffcf7efaeffffbdbbedffdbdf7ddf7ff4bfff3efeddf5f3dd7fbeff7ffbefb5dfffaddefffff3ffffffff3dffffbe9fed7efffde7f36fffbaffffdf6ffdbf7f3ff6dbaffffbfffffdb5daffbff6fdfff77bfebbff6ef6edefdf5bb7beefbff3dfefffffe6d3df7ffbfb77deedefd7fdfdff4bf7fbcfadff7ffebf7bfeff5beeffffffdeedbffeebb7dffd7dd6fffcbffbf6deff67dbebbeffff7df6f9efbffdee9fef7dffcff7ffffbefbfdbff779fefffdffde4fffdfff7df3ffa5fb7f7fffdfafff6ffdf6efeddbdfaeffeb67bbfff5beffbff6edfedffdffb7cfffb6fdefff6fffbfeb7cde5bf7ffdbf7d7ed75fb7bbdf7ffbfdf79feff6f7fbbfdf5fffb76bf6bfcfffdfdb76fffb6efe7fbffbf9efdaef6dff7f77f7effddffbadf7efffdfef7ffaeff5f66dffdffdecffcff7faff77feff7ebf797efffde5f7effff6ffef9b7fb7dfffffdffbeeff6df6feffafffdf3efe7ffff7fbb5ffddeff6cfeffeff7fffedfddfffbebb7b7fdfdfafffff77f7fbfedf5ffdbb7bffdfdfeffffb7dd76f3fffffeeffcdf7dfeff7ffdbf7feed3dfaffffff6fefffddf7fecbb7b7efbffff9efb3ffff9befffbbfb7ebf7bfff2ddf6b7fd76f2effddb7fbfdf7bffff5ba4ff7f77f3ffff9fdff7bf79efdf5dacbffd6ffbffffff7f7efffbeed6fffdb3fff7f2efefdf7bfdf7fb7efb5fffffdfeff7fdf5bbfff7fefdbdfffbf5bfeffebedf7fdfffbffe693ffedfbfffedef9fef67bb5f7fff7b6edbffffb75f7fb7dfa7fb7ffff7ebfddffbbefffbfff7ed7fde6bfffe7dffdefffff7fbefffff37beffbfd7ff7effdbfdbf7bffd2ff7dbeffffdfef7ffb7fe5f3dbffdeddbfbfefbddf7dfcf67feef77bff9fffaffaff7edf7f7dfa59bfffff7fbbfdf79b6 <<< 81920) +
  (0xfbf5fefb3fd7f9ffbfdbf7bffffddffffedffd7df37ff7ffffeedacf7fdffb7ff6effdd6fffdb7e97fffcf6dfb5fb7ffffeeff5bfef749ffbedfbfdfffffff6fbffff9f7f7ebf7befdfdfb6fbfff6f3ef77ffeb7dbefbffdafffcbfed6ff7efb7fa5fb7fffbafdfffbfb7ddff93ff7ddaffffd7fbfedadff4f7db7fffeff7befff7f6fdffd77ffdf7fbfffedfefffdfbffff97ff7fffdbfdf7fbbff6fbb5f3efffdefdefdffb74fffffdda79f6fff9f6bfddb7bf5ff7ff7f7efffdf4bfebf7bbffedfbffb7d6ef7ffed9b7bfef7ffbfdffbf5ffffefb3fdeddbffffbfefeddf7fadf7cdefbfddbffe5bfdb7efedf77bf7bb6ffffeffbdfffb3e9efd3dfaddefffcffff3fff7ff7f76bffd3fd3dffff75df6bfffe5fbefbfbeef6dffffb5bbfb77feefeffeff75ffffbffa5ffcf77bff9fffbddafb3efffdbff7fdfcf7e9f79edfed9a6fffbffffffef9ffffcfefffcfb5ffffbfbeff2fd7fdeff7ef76dbffbfdffffffeebbcff7ffdbb7d7ed7ed6ffffb3dfff9eef6ffb7f74bfff6edfdffff7ffffffedf5fe7bfddeefafdf7bedffff7ffbff7dfeeffebfff7dff5fffbb6f6f9fefefbf6bfd9fff6ff3fff7bf7bfefadff7bbdffcbf6f7ff7dfedbbf9f6d7ff2fbf6f3efee9efff5ffff7e9f7b7ff7dfeff3df7ffffffdbfcffcdf7f7ffaf9b7f7fdffb2fde5ffef7df7effef75bb6bffbfefbedffdfdfffb77ffddefdfdb7ef6fbfef77fbdb75deefbeffffffbbddf7d6fffdfffffffffbadffdfbdf7fd6f9efdb7bfdff7ffedffdf7ffef7df7fbbdf27fffbffbf7dfdfedfffb37feef6efeddb6fbcffff7ffaffffbf4dfebaddff9a5f7fdee9fedfdfedfffff7dfffbffedb3dfefffff6ffbcbf7b7f9bef77fa7fbdfefd3eff7fffffffe7bfdfbfdffb7cffff7ffb79fdf7db779fdff5ffcbbfff6d6fff7feebf5b7edfdf35ffdbf6bfebfefe79bfbbff7e9efdf5dbcbffdeffbff6ffe7b75977ffddbdffefbffefffcd7fff5fb5dffdffdefbfffb6f6ebeddffdefb36dffdbff2ffe7bbfffef3ff7fdfdb37ffffeffeffb6f77b7fbfcfe5fe7ffed76fffdb7fe7bf7f6ffeeffffeff7ebefbfdf67dfef7fdf79bffaffbfb7ff6efefd77fb5ffd9f7b7ff3dffeb7ffffb7efbfffcfffffe9eddffbffbffdfedacfffff5f34f76fbdf3ffffbb6befb7ef3d9edff5f7ffffdf7ff7f7fff7ffcffddf6bf7ff7fbefaffa6ffdb7fdedf7fbbdfbdbffdfffe7bf6ffcbe7defd6ddfefbeff7b7efe5fbdf76fff9fffef9bffbeff7fbfd6ffeeffcf77fbcdf59efffcf6f9fcfbfbf7bf7d76f7cfe7fffbffbff9efd37deeb7fbff9fff7fde5fffffebefdef9ffffcff7fbef3dffefffffff2fdaffbdffd9e6f7ffbfbfdffff6ff3ff77dfcfffff7bffffdffdf7ff7fffdf2fdbff3fdfffbff7dff7fb6fffffedfd9bff76dfef7ffbfdbff7ddefdedfb5fe6ff5f66f <<< 90112) +
  (0xdbefffffdbb6fee9fddbdffef7efffffffffbfdb3fdfedfffeddbebfffffdbff7dbb7bf5dfff7efeffffffebeffffd7dfe5ff7f6ffbddbfdfeffeff7bfffbfdeffb797fffcf2ddffffedefbafffdbf5f7f9eff2fd7fdffbf79f7f7fffd9bffbefeedffdfffaffbdbf6feddf7ff6f3cbf6deffe7fefffebfed3cf7fff7ffff6ff7ede5bfffbebf7d7cdfffbeffddf6bffff7dfdf7dfe7ffffbffb5ffdd6fdbffbfbf4f7ffe7dffd3fdfdbf6f6ebfefe5fafbf5d7ebafff7fbfb7ddffd6df6fde7bfff7ffadfbf9aefbfd7ff7ff3dbf7fbdf77f3ffbf9e5fb7bf7feffb7deef7ffeefbdf2dfb7b7dfff96efedbbcfbdbf7dffdfffeff77ff7bbffa7ffcfff97fdfcfbfffdbfff77dfff7fdeeffcf7edefff5feff3effeffef679affb4feeffefe5df7ffebf7bfdd3fbbff76b7fbffffd9eef7dffedeefbffecbff97edbddfffffbbff7efbdf3ffedff7fe7bfff67bbdfbdffebfedf5bfcb3ede7b6fdeffeeffed7ff3cffdbb7fbefe7dfff35fefffdf6effff6fbfebbebfeffffe7dbdb3ef77fffffd9b5ff5fffbfffffdfffffde7d7fdafffff77f77fbedbdbf7ffd977f7eff5bffff5de6f7cfafbedb74ffefffdffffcbbfd76dbefe7bf5b3effefffd7fff7bf6ffff7fd7fffeff7ffff2dfeddf5fbfff6beef7dfb5bf7beed2ff37fffbfdf77defffdfbfbf79efdfdfb7baff76fefb7fde7dffff5bffdfddafff7f7cffffbfda7bfff3fbf7dfff7dffeff7be7d7fdbfffeb3ff6ffbfd35fffbfed66ffcf779fffffdfefffffffbcf76bffdbfffddf7ff5b77becfedffef3effebefdffbe7fbf96fffffefffffb4befdefff7dedfbfdffffffff9eff3cffed3fde79fcb3fbf7ffefedba7ff7bfffbffbffffffedf7f6df7dbb7fbf9efdfef3fdfeff6ff7feffa5fafbffbf7dbff3dbbff7ef7fbfef7ffbef7ffefffededbfebf5f7fbfcfbfffdf7dfefd7fffffe6fbdf7fd3eff7bfebfdbeedefd75faeffff7e93efb5be7bf7dffbbfdedbbffb7df7baffbdfffb7c9feffcfbffbcfbfff7feeffdff6fffd7effcdefff5f7dfe7dbffeffefb7fd7f97dffffe7fb5def9bfdffff7bbddffffddefdeff7eff7ffefb5daffffffefffdfdbfdbfff6ff3ddb7bedffebfefeffb5ffef76df6ffdfbfff7ff7feeb6ed7fff6fff9efbfefaffbff7d977f6ffe79eeffef76beffbfbfcff7f77fffdff9e5ffeb7fbedd7fdbfbf6feeffeffdbf7fffd7efbffe7ffffb7fefffef2fbffbfed76f2efff9ffffdde696dffffeefffbf7fbefefdf6bf7bf6bfdfeffafff7df7b3ff3dfafb7efff9efdefbfebfcdeff3ffafdbfffdf7fbeddefff5f7ebffffcd3dfb6fbf97fffffb7ff5ffdb76fbffe7dedbffd6ffbef3ffa7f7dfefdfff7ffbeff5fffb3cf7d9fff7cbf6bafdefbf5ffffe7defdbfbedbf5ffef7ede7ffeffff77dbff67fbfb7eff7ffcff7df7bbdf6ff2fdfffb <<< 98304) +
  (0xbff77fefbffdfdba7bf6bf7bbdfafdb5fffbefffffbdffdfb7fe6ffede7bf4fbdb6fbfff2ffbfb7e9fedfffbfff7bfcdeedaff7fdfcb3fff7baddfd9efff7ff6fadff59feffedfef7dd3fbffffdd7ef6ffbfbefff7bfebefff5ffffffbfebfeffdfffbbfffff7ef7ddbff779ff9fcdafbe6ffe9f7faefe5dbff7df76deddfffffff5fefdedfe7df7f3ef76dfdfe7faefffbffdfdff7fffff6ffed3fff7ffdff4bf7b6efefbffffedffb6edb7beefffdfe9fdff7ff5ff79fedfefbf9f7bfeffedffdfdffef7efe7b7efffbadff5f7ff7fffdfb6fb6fefb3df7ffeff7dff7bbefff9e7f3fbeffeedf7fffbbd9eff3effffe5fb5bf7fafff5fffff79fe93fffdde7ff6fefd2ffffff4bb7bf7bfef3dbffbf7ffefeeff5feef3edefb7fff7fbfbffdf7f6efb7dfdbbfffebeddf7dedffff7efbdfedbedfb7feffffd77ff7bb5dffdbdf6fbeebfedfebfcfefbfff3ef6edfdf7ffedffdfe7f7fffffecb37ffffbff2dffff7efe7dfffafbfffbefff97effdfbefb7fe7b7fdffbf6ffcdf6f7ddafdb4fbcd7ffffff7fafff5f7ff3cfbfde7f7cf7edbdf6fffdbf6fe7f7ff65dbffffdfedfff7fdf5ffdbefdfffaffb7f7dbfffbffbfdfdfbdf6f9eedb7faffbff7fffff2fffcf3ef7e9fffeddfcfb7d779fffa7bfffbfdfeffeff5fb7bffbffdeed2dfffb7cbfff3fdfdbf7fbcfffbeefb7bb7fff9e6ffffffff7b77feffbdf6ddecbff9f7ffffffbb5b3df7ffbfffffbfffd9f7d2ef2f9fefffd7eb7dfbdffefbdf6ed7fffffbffbdbf6f6efe7ffff3ff7ffbdd77faeb7fb7fdbdf7fffdffefffbeedf5bfdfffffff6ffff9afff4df6f2dfb7feef7fd77b7ef3dff4bbfd6fdfed3ffe7fbdb77defffdfadbf7dffd7dfaffe7fbedeeffffe7bbebffdfff6fffdfefff7bf7f6ddf7dbef7cfee9fcdfdbfdffff7efeed6fdefbf7fefbefd37ffebfedef97df77dfff3fd6ebfff7f9b7bf4fefbbddbffffffff77ffefedfbff7fdffb6dfb5ff4bbff7ffbfdff9efffebff9bffffdeffb7ffefbdffddb7bfed6fdbfdffdffffcbe7ffff3fdefff6ff7bbcfbdfe4f7cbf69ffff7fbefb5f67ffedbfffeb7ffefbeffedffcf7fb7fdfff379ffbfddefbffdf59feb77df7f7ff7fba6ffef7ffecfe7ffdfbfbefffdff7bfebfd9ffdfef3ffefff5ffefedfffdbfbbfb76d7dff7bffbf7ffff3ff6fdf6fbdbfff6ddedffebffd7efefdfffa6ffdbfffefffdfbdfffdefd6fdf79f5ffeff6bbff67fefbbeff6fbef7ffffb75feef3fdffff7bf7dffffffedff7ff5ffeffddfdfaff7ed7f97dd7fbadfffdfed6df77ff5fbffe7fbdf3ddfcfb6df6ffff77bbdf7ffffbefdffdfdbfd9ffbefdfdbaffffd7fb7dde7be5fbebfe97ef7fbf6ffdf7edbff77ffff7ef6effffffdeebf79f7bfffafdbdfffdefdbefffff7b77fe7beef7dfe6ff7b7fb6edefbbffbd9f7fedf7dffdfb5ff7 <<< 106496) +
  (0x6dbfd77ffcf7fbf79bffe5ffcfffb66fbffa7fffbfcd7fb7ffffdfebfddf7badffffefff69ffbfcffdff5f7fff6b7ffbffffbf5ffffaefaf9fcbffbffdbff6dfbef77d7f9fff2fdfdbb7f6edfeffdfbef76dffb7dd6f9f7b7dbfef2dfffbb5ffcff7feff3dbeefbfd7ffffdefbedfbfbfeffdfb7feff76df7bfef7dbefffffff93ffe7ff5f77bff96ffefdb6bfff76bbffa7bfcf7ff7ff7fff7bffff5ff6dfedbfff6bbefe7bbdfafffff7fdf7bfdfffff5f7ff7ed7ffffdb7bbdbffdfcfeffeebfdf76bafdf7ffff7fbe7bfdd7dfa6ffdbf6fedfbffeffbfff6fafdfdffebff9efdfef7fbbdfbcfffffefef9bdf7dde7d7fdadbf7ff6d7ef3dfffdf7f7fd77d7dd7fffcbbff67f6ffa7feffb7befbbffe7ffcff6b6ef7dff79affbff7ff6efffbf7bffbf79bcfbdfbfbfff76f7ffefdbcfbdbefbfdfbffedff5b77dbffbfdfef77f779fdff7fffbb7df6ffffafbffffddfe9bff7fff5f74fffffedbffaff7ddfebbefefde4ffed77fefdbdfaffffbf6fecdf7ff5ff5ffefedfe7deff7ffeef7dfbddf7bf5d6fbfefffbfef36fff97ffbdfafffef7ef7dda7ffeffdd7fdeff7fff6fbfbffd6fff7ff7fb5fe7fefd3fdbebbffefbbff7dfe5fb7deefeef7dffff7fbffdfcf7fdfeb77df7f6ffbffacffddeedfdffdbf7bb7b6ffbdd37bfffb5be7ffff37deebfe977ffeff7bfdbfcdfffbfff7bf5fbebffdbcdefffff7df7ffbddfdffffbff7fdffffffeeffdbeff7df6fbf5b7effefefdffdbcb76fffffcfe5fbdffddfef3fffdfffbbe9e79ffffffb7ff59ffbeeded9feffdbefdfeffffbdfbff77d7ff37beffbff77daffffdadffeb7ffbfff7de7ffff7ef7eff5ff7bb7bfffaffbfdf7f7ff77fbcfb7feffff9fe97fff5ffdffdff6f3ffffbf6f7eff6fafd6ffadffff67ffffbffeffbefff9fefefffcf7fdf7fadf7ffffb7ddffbeddfffa5fbcf67dfdfbdfbffb7d7effcd77beffb7b6efffdefdbffbfbf79fdffd9e7f7dffed2fff7fffff7feff3dd3ffb6f7dff7fedda5bf6fbddeff7edfdffdfbff7ef7efff9fcb7ffe7fbdfbffffffeff7d7ffeffa5fb7feffaef77fffb3ffffbfefbffffbf4f7fffdfadbe5ffebf7dfdf77bfeff7be7f3ffafffdf3fffffbfffdffcffeff7dbdfb7bb7ff5deffeffe7bfff3dfefb7fdefbf7b7fd7fbffdefdf7ffcdf6fecff7bf5bffbffd7ffffdffffef7f9fdfeffefbb7de6ffcffffb5ffff6fd7fd7fbbfb7dfe7d3ef7fdfffffff7bbffbfbfdf7f977bfdd75fafff7be7f3fde7defffdf779fddbfdafb3ffeff7ffbffeffffdff9fff7dfbef7cfe7feef7f9affffdfef3efeddf7ffd96ff7ef7ffbdff7b7fffdfbfff4f7dfffdbff75faff7fffe97efaf9f7f37deefeff6dbbdfbffffb6fdbdbeebf5f7ffefdff9fcfbcffff6fffffe6bfdbf7facd67df7b75befffff35fbef37fee9fef7ddf7fbdffef7ed6ff <<< 114688) +
  (0xdb6f37ff7bfcffdff7ff69f7ffffbfff6ffff7ff7ff75fbebfdfeedeffefffcb7dfeedafdbffedfbffffd7df65ff7fbdffedeedffbfef7fdefb7fffffe7ffff7ffbefb79fdf7e9f7d7ef77bfefffbf6f2effffe7f7fbeedffdaffffb7fd7fbfeffdbaff35f7fffedfdbbeffc9f7dffdffdefbfffffb7fff7fa6f3ddfffefff7feeffff7ff6cde7ff7fb6bffdffffdffebb7beff3dff7fbdbfedefdefd759fdff6fffdedfbddffffd9ffbbdfbd9ffffdfefbfffb7ffffbd9eff6ed37ffcffdfffffffefdeef76d77bfff3fff7f7ff7fdfedfddfdff6befd6dfafdffb7697ffbedf7df6ffdd7fbfedbfbb5fbfbfefecf3fdfdbffbeeffdfbffbebf7d769bfffdbfff75ffe9bffedffeff7bf792ffbffffb77fffffdfa5fe7f7eff7dfdff7ffeffdff7f2efefdf5bfff67fbdfe7dfef7eb6ef7ef7f9fffbedeffbfdfddbfbbfbfffefdffbf7bfddfff3efafffff7fbe7ffdfbfffcffdf7ffbdd7ffedfbcf6ffbffbfdadf3ffeff7ffe7fedfbeffedbff7ffffffddf79bedfdfaebffbf7feefe79fffbe9efdffd3dff7bbdd67fffdffff5bf7bfebfff7ddaebfebff9fdff7ffdb75f7e9efdffdbfff7defbfefeffffffd977feefa79bffbeb6fdefdb7fadff5f7ededd7fbe7f7df76beffe5ffdf76bfedbcfefdffff5f7fd7ffeffffbfeff7ffcfffbf7bffb7fb6effffefffdde7feeffffa7bfdfefdbff7fffdf7fb67dbfd6dfeff3eff79bff75fbfff5def9eedf7bbfbf7fe7fbdf2ffa6fffb7ef6dffdbbefbff76d6fffdbe6fb7fefdfffefff5fbffffffff2ffbffb7feff7effffbdff5dffbeff67db6bbffff96ffffdf6ffed7ebfdffdffeffed7fb7ff7fbbffbffeff6edf7deef77ff7fbfd6ffadbffbfef7efefbadb75ffffbff7ffffbbebeff7cffd9ffbf6b77fafde7feff3ffeffefffdbffbf7bf7f3cfffff6ff5b76fbddadffdb3effedfff6dffdffed7ff2ffe79fcb7cdf7b7ffbfdf6f74dfefffdefde5f3fff7ffeff5fbebbfb76deffe79f6fb7b6efffdffdffff7ffff7ffff9effffdeef7edffffeff7fffdbff7ddbffffff7ffefedffdfbfdfefecdb5fb7fbf97fd7fdf7ffef74bfedfdfbfdfdfbef6ff7ffb7df7ffff7eb7fdff9bebf4ffff7ef2d9ffbf6f7ffbefb7ff7ffebfebedf7dbffff797fd6ef7fdffbfefffdbdfffffffb79779bdf7dbbfbb5ffebefd7dbfdffefe7dbefaddefff6bffbffdafbf6f7ff6fbfdfb7ffdbbd9ffdefdf7ffcfbcf6ffaff3fdefb76deefbff27fffbf5ffefbef6ffb7fbf9f7fbcf7fdefb7e9ffffcfeffa4f7dffedfcf7fbffff7df6fbefe7bedff4fffbbff7fdeefb7feef7ffffbffffdf7e9ffff7ff6ffddffdacd6ddeffffff6fecdedbafffddfe9fedffbfcbff977feefbfdf5f3effebfff7fffdf7fdefb7ef3ffefb7fd6ff6ededfb7f7f9e7feffeffefffedffb2fdffbfff3cfeff7cfffbfffb7df <<< 122880) +
  (0xfff2cf7fdffbffbfedffdedfeefffff7bbffadde7f7efff97fd77ff7f77defbeff6fffefffff7f6cdffdf7fbfbfe9fffb5bffff7d7ff6fd3fffcbfcf7f9fdfefdbdffffff9bdffffbdfffdffbaff6f9f7f76bfff6edbffffffcf7ef7dfffbf5ffefeebfef3dbfdfbff76d2ffff9f5ffdfefdfffe7fffbb7ff69bffafff7bf5f7fdbed7fffefbf9f7d6fd7ffbfbfed77bfeff5bbff7effeffdd7ffe4bfdd77dbedff9ecb7efefffffbdfbfff7b7ffbef77dffbbedeff7ff679bffb7deff7cfff9a7ff5ff6bfdfbfdfcfbdfffb7dffdff6ff7f66dfcfffff5ffdb77dffdeffbeb77dffbfeff5bb5b3edffd6fff7dfdf3ebf7dbfffdfeff75fffffefbffeff7e9eff7fdffffebbfbfffbfdb7dfdbf7be7deddfddfcbf7befbbffefdf7bfdd7ff3ef6f9feffefffdbfdbdfbfffdf77befffffbcfbebefffeff7ff6bf7ffefeffeffffffff77bffde7fecf3fbfeffffedbffbbfd7edffded9f5fbffe7b3df7ffb7b77f77f7fffffa7ffede7feff3ffbdffddfffbfdffbf5fbcbffdfffbffafff6d77f3ef65bafbfdf7f96eff5ffcf35dfffbdffffbfffdbf7bfcdffbe7ffdf77f6ff7dbaefbfd7fdfcfeffedff7bfffedf3fdfdbff9febfffbf9edf77dffbfefefff5b7fbffffef2fbbef7edfffaedfffe7fbeff7defdfdbbdfffb6efeddefdffffdfeefbff37ffcfbeff7bbef7ddbff7dfeed6fde5df7fbfbfff3ddbfbf7ffddfff6edf5df7f3ffe7b6eff7ff5bf79effeffe7dffb3ffefdbffeddfdffed77ffdfffffff75fefbbfd6fbfdff7deff6ffbfdbeff5f76ffffefbfef3dbfe96fff7bb7bfffeffedfb79eefb4f7ffbdfbffeffb6fe7b7ff2fdafffef6ebefdffbfcff49ffb2df3dfaefffbfffbfdbffb7fffbffdecf3dbb7ffdff7fffdfffffff7ffffeddf5fbfbffd77bfdfeffbdfffdffb7edfffbdffffe7fbefed9b7bf6ffebfddb7bfdfbcf66ffff35be5bbf9eedbefb7bfcb7ebe7bfdf67dbcf3fbfefbffbd9ffb7dffe9efd6dff7ff59fffefffffefbfeff6f6dfadfb6fbcdffd7ff3fbfebfff77ffff77be4b77f6efffd7dffffbffefffcf3ffe7ffedeffbef67fbfffe9efbbff7fbffff6ff6feefb7dacffd97f97edfdffebfffefffdde7bf6f7db7fdbffbddefb37fffffffff9b7ffdd6fd3ffe7fbdf7ddffd6fd7fbffffcbfeffffa7be6f7ff7effedb7bedbff9f7ffffbfbf5b7efe7bfdf7fdaef7fff79fdfe5dedbb5dfffeffffdfdb7dfe7faff6ffe7ffff7ff7fdbfffdf7fdf6b7ddffbedfb7ffffbdfffde7ffcb7efbddf7dbff3fb7ff7ffa7bb7f3dfef97edfd9fdffffe7feedfffffbfed7ffbcfb7fb6ffebe6f7cfffffdbb7de7d7efffffdff7b7e9eff7dfaef77d7fffef77bedb77f7ff7efffbffbbefffbafdbffbfffdf7ff3fffd9bdfbebeffecdfdbffbf7f7ef3ff67beffbdffeffdf75feff3edeef7fff7bbfb7effedfffe5 <<< 131072) +
  (0x7fb7fbdfffbbed6dbbeb7fdfff7ffefde6fbfffffffdf7fedfbdff7dbff77ffdb77ffedaff27fafbbfd6fd7df7f9e7bbfd7ff7fffddbdfb7be7b7ffbfbffffdbfff3fff5ffdf7fb7fbfedbfbfebfddf6fafd7ffffff7fffdffdeddbef7fbf7ffffb7deff7ffffb2ffffbb6ffcbff9fedfddb6f7fffffbffefdaffffbefbfff7dfeebfdf6efeff6fff7b37bf6dbfff5ffeffebefbbdfbffadb3dfefdfffefbf5f77ff7bbfdfdfeef77ffff3ffbdbbffff9e7beffbdbffbf5dfffffdff9f7bbebfebefff7dfff77f6ffbcfbfbe7ffdfffffed7ddfefb7deffefd3fdffffe977bedfffdb7f7ebfffeef77fa7ff7ffed3efbfffcbffb76dfdd7fffdffeff7bbff3dbfdf7ff6ffefff5bffb34fffd2dfaffffbfd97fbeefe7ff4fbdff6f7ef75ff7bfffffffedefdeefb7feffaff6dffdffef66d3df7dfb7b7effffeeff7db4bfffffbfdd7fbb6bfffffbefdbfff5fbebf7f7fff7fefbb7bf7f6ffbfbeefb7ff7beddeffacfffbfebbcff79e7f35fffd7ef679feb3dbffdfcfedfffbff9f6f6fdfffb7f7f9fffeed7fba7fffffff6df77de7ffdbefdbffedfbdfb7fe7bfffadfbdffef6fdfed779ffffefffbfefbfbafff7f7ffeffffdbeffff7ed6cfffbbefb7fffdfdfffbeef3ffffbfdfbfdffbbeffff3dffffefbffffed7fffdbb6ffede7bedf2fdfff7db77baffbddb7ffcf7ffffd7dbbfffff7fffffefdfff7fbefbedde7fbef76f7effdfefdaff3fffed3ff6fdb5bbcbffdbdfafbe7fffbfffbeffffedfffff7ffddfffefff7ffef3edffdeebf4ffebeffffffff7ffe7d7ffffbb5bbfdef9effedbfcf3f9f7ffef2fdbebfeffeb6dfefbffffeffff7ffbfbe4fffdffdbff77dfef7dfe6fbdf77feff77f7fbfefbfff7bfcfeffeff67db5ff6ff792cdfdbeeffcdfef7ffe5fbef7df6f9fedbdff7fb7b7fdeefbfbfff7fbff9bfda5ffef7fbe6bfcfb7fbdffcdeff7fdffdfebbefffbfffef9ffb7eb76ffcdffbfeffef7fbfff37fe6ff59fefbff77be7ff7f7fffddbffeffffffff7efbdffffffd7ef3fd7fdbeb7cbf7ffdffdfe6f7ebf7ffffa5feefbfd7edfefbffa7fffffed6dd37bffffeff7bedd7fffffffb6ffbff7dfa7f36fffbfffe5df6fffbe7bbffffff7bf7f7ff2cff7dbfffddeebfdf7dfb4fffb7fdeef2fff5b76f6fdeff3fffdfb796fd3efff9fdb3dd7fbfffffffff35ffffbfdafdf6bfedf6ffcdedff7f3ff76ffdfbfffefb7bfef7ffbfdf5bbdb6ebefd77dfdbfedffffcf77fefb74feeffff7dfb5b37fef9affeddf7ff7dffffcffffbff7cf6ff6ffbffadfb5f77d7ffffdeeff4fffbbffb7faef7ef7fbbff6fffdff6f7ff6ffffdf6f7fdff9fef7fdeebfdb7ef6dfa7bfdf7ffe7ffddf7bb7bffffefeefb7ffffbfffffbddfddbfff6d67bfffefff7fb7f6ffbfffdfffb37de7dfedfdda6ffff7ef3ffbfbe7f7fdf7d6cff7bfcbb7f <<< 139264) +
  (0x9f7ffffbfffdbb6bfefefdf7dffffffeedbefbdfeffbfd7ffbedfdbfff35fefbbdffdba6f7ebfff7fdfdffff7ed76dffff5beeff5f76f7ffbfdfcbffbfeffddefffdb37fffdbeffffe7b7fd6fffedfd9fffbeffffecfffdffbfe9fff7dfbf9efffedfedfffb5fffbb7ff7f6df7f9fcff7be7baffafffdf7fd77ffffa7fafb3ddeff7ffeffb7bfedef9fdd7fdffb7d977bffff7da5ffdf7ffecffdfaefffbeffffdefbfeff7fe7fbffbdfaff7ef679bcffdff7bf7dfff7ff7ffb5b379fff7efffdbffffffebaefbdbbefffdefdefdfffefffdff7f7dfe7dfdf76fffffff7ffbff7f97fbfdf65feffb6ffff6edf7ffef7fdfff7ef3fbf6ffcffffbedad9bdffffef9fcdfdfeeff79f7dfffe7deff7fffe9bff6fdbdb7eb7f9befffbfdfbdf7fd3efffbbdffffff9efdffbafb77df6f6ffb79f7fbef779fcfffbffff5b77ffefe7fe7bbdbefffddfffeefb7df7ffdffdfb7bffffedaef7fbfdff7de7b3ff3ffffff7ff6fbddafbfdf7fbeffeed37feeff596ffeede7defffefefdffdb7defffffffd7df67bbffbff7eb2ffff9fefb6bffd2fd7dfe7f7fb7fbbddb7dedfbff7ff7ddf7fefbfffe6fafdb7beebfcff6bedfe7fbdbbfdfff3ff7fdbfff6dfeffede7ff7ffddef97ef6fbafbf7ff7fedfbdfeff7dff7defdffbf7fbfd7ef7cd7ffe5ffcbfedbdfe5defffe9feb7fff7beffbcd6ffafdeddb5f7effffefffdfffb75ff7fecfeffaffbd977b6cf7fbf6fb7dfefedda7ffef7df77dffdf7ffeff7f7fbfefad9b5f7fffedffdffdfdfbedf7fffffffefbfcf76fbfffdbbff3f97ff7fdf7ffffffbffffef27dfffb7b7edaffbdffcf7fbfebfff65ffff77feebeedfddfef74fffffdfffba7f75f7fb7edffbfcfbf9f7f7fffdff4bfddfff2ff6fbf5fffff6fedf7dfbfbfeb6effcffffafbbedfff3ef7ddfebb5be7ffddedbe7f77ffeb3efbfffff7c9eff7ff75fbfbfff7fd7dd3f9ffbfff76bbffe5ffdf3eff7bfefefffdff6f7ef6eff7bbffb7deffafdffff7ffedffb7ddf79fcf7fbfff6fdfffe7ffdf6efbff27ff7ffcfeebfdd3ffafb7ff6ffbff7ffbfb7ddffdeffeddf7ff5bff9edf6ffffff6ffffeffffbb6ffcfe7feff3ffbdfbf967dfdff7bf6fb5ff7ffffefffdbffdffdfcf7ffaffb5f7fd7fdffbf7bf79efdfcf2ffffffdb7ff7edf7bbff3fd7effdff5faefffbeeffcfafdffbfff77dfddffdfefb6b6fbbfffffbdfb7f6f9eff7fbfdb7edf7ffffbffefff6d7efffff7feef7fbfefefd7dbefff5fffd3cfffbeef3fffffffde5dfebff97ebbcf6ffb5fb7dffdffff59fcb7fff797ef2fffebffffffeededfffffdf76bfcdbfbbeff7ff7feefbfdfdf7ff6fdedfeffbef36fffb3ff27bb5b7dfffdeef77ff7ff5bfff7ffffffef7fd7efbffaffffffdfe6bedffdffdbffbf6ffddb7df7bfdfe7dfffeffedf7ffe6ffef2fff7b3dffe9ffd7 <<< 147456) +
  (0xfd7cd3fffcff7f7ffeff75fffbb69fff3cfb7bbff77dfffaef65ffdbfdffff7cdffdbfb7ddf7ffdde7fb4fffff796fffdfefbbddf7fffdfffe7b77f7fbbddf7ffeb7eff7d7df7f9b7ffcfeef6ef6ffffbf4deff3efafbffff6d7fffdffd9bff3fbf7b7fdf7fbdff5feffadff7dfcff5beebeffefdbffbef7edfdfa7ffdffef6fbefffddbcffedffbfddffdfff75ffff2dfb7ffdf7ebf6bfef75fe6bffbefdbcfbfbe7fbebefbfffefffefbed7ff7ff6f9ffffff7fb6fdfddf7bff9ffb7ffaffb7bf7ff7ffdffdfb7ffcdefdffd75fbffffdefd7fd37beffb7f7efedffdfbeff7f67ffff37defffdfffd2fd6ddbffbfbe7feefadfffbf5ffffbfda59eefbf9efbeed7ffaffbfffff6fdff9f6b7dff7bbff3fdbdbb7d6eb7ffbdfffb7ffffffef7dbbff779efdaefedfeeffdd7ffffde5fa7fbff6fffffb7fedfbdd7ff2cfffdf7ff6fe7ffff7fdbfbf6f7fb3ff2fffdff4fefb3fde7ff7bbffffbfdffdfb6bf7dfeb7dfe7fecfbf9eebecd3fffeffffefdbede7ff5f37f7ffbfdb7fffffefef9ffffdbf5f7ffff96ffe7ff4bfdbffffedfffe6b7cbffffffeffb7ffdf7effdf7dbedff5 <<< 155648)

private theorem mask_eq : mask = composite primes 18 0 159000 := by decide +kernel

private def flag (p : ℕ) : Bool :=
  decide (p = 2) || (decide (p % 2 = 1 ∧ p / 2 < 159000) && !mask.testBit (p/2))

private theorem flag_sound {p : ℕ} (h : flag p = true) : p.Prime := by
  simp only [flag, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨hr, hi⟩, hb⟩
  · exact h ▸ Nat.prime_two
  · rw [mask_eq] at hb
    have h' := (unmarked_iff_prime primes_prime primes_complete
      (show 159000 < 2^18 by decide) hi (by decide)).mp hb
    simpa only [Nat.zero_add, show 2*(p/2)+1=p by omega] using h'

private def ranks : Array ℕ := #[
  0xd600700032801a000b20060002980170008e0050001d80110005600380014800d0003a0028000880070001a0018000580050000e00100002800300006000800010001,
  0x2720104009b80400026600fc008c803c0022a00ec00868039001de00d0007180310018a00b4005f802b0016600a4005680280012a008c00448021000e200780036801d,
  0x50201d001348071004ca01c0012c806e004ae01b40120806a0047201a00119806700412018800e7805a0039a016400d7805300346014400ba804a002c2011c00ad8045,
  0x8ba02ec022180b60084a02c8020c80b00080e02b401fd80ab006e2026001ac8094006760240019a808e006520230017380840059e02000150807a0052601e001418075,
  0xd5a042c0350810900cb60408032a810100c4603e002e780ec00b9203a802d580e600b260384029380d700a2a0350027f80cf009fa0338024980c1008fe02f8023180bc,
  0x107e04f80419813d0104204e40407813700fd604cc03e9813000f9e04bc03e1812c00f7604ac03ce812800ee6049003a5811d00e3e0464037d811500d9a043c035c810c,
  0x15ce065805728195015820648054b818b014f606140524817e013ea05d404e38170012ee05a004ac81640129e058804a681610120e056004828157011de055004348145,
  0x1d360828072c820101c9607fc071381fb01c3a07e406f981f401b9a07b8068f81d901a020754067181cf0181606e405fd81b70179606c405e181b001606066805788198,
  0x23a209a808d28265022c6097408ac825b0228a096408518248020f20904081e823c0204a08e407fd823301fde08c807f4823101fb208c007a6821e01db608440761820e,
  0x2a220b1c0a3782b7028d60ad80a2282b3027e60aac09f682aa0275e0a8c09ce82a1027220a7c09c5829e026320a38095c82850256a0a10095982830243a09c408eb826b,
  0x345e0d840d02835b033fa0d640cf68358032620d140c568336030ce0cb00c2a832b02fc20c740bd9831702eee0c400ba0830d02d6a0bec0b0982e702c1e0b980aa082cf,
  0x3e360fb80f5683e003ce20f6c0f2683d803c2e0f480ea083b503a460ec40e6483aa039320e940df783930374e0e340dce838c0369e0e0c0d7983770355a0dbc0d268364,
  0x46a2118c1193845d045b61154111884440436610c810cb842f0430a10b410ad84290426a1090107d84200408e1030100e84070403610180fdd83fe03f2e0fe00fb383f3,
  0x502613a8138b84ce04dea1334137784cc04daa1328136584c904d921320131d84b704b2e1290128c8499049ea124c1265848d048f2120c12338481048be120011c78469,
  0x5902157c161185560581e155016048553057ce153815b78544055c614d4156685330557214c0152f852605402147c14f9851e053c6146c14eb851a053561458146c84ff,
  0x5fce16e817ee85b905eae16b017a685aa05e8a16a0179485a605e4e1694172b858e05c4a16201700858205ba6160016d0857a05b1215e0166d8568059661590164f8562,
  0x6b1e19581ac6865506b0219501aa8864d0695e18fc1a4e863d06742188c19b3861d0660e18501959860a0655a1824190e85fa062fe17a8189c85e1060e21720181185c0,
  0x74261b341cf286c8073ba1b1c1cd386c1073221af41c7f86ad070a61a681bf8868f06efe1a1c1ba4868206c2219901af3866006b8619741ade865b06b6e19681ad08659,
  0x80da1de020308776080861dcc1f5e874b07d421d241f40874707cc61d101f19874107b761cd01e8f872107a321c7c1e81871d077121bcc1db886f0076be1bbc1d6686de,
  0x8c86203c22bb87f808aaa1fd8220487d3087d61f3c21f387ce087261f1421c587c30864a1eec216987b40856a1ec4211187a1084321e7c2102879d083561e5020b2878f,
  0x940621ac24f28869092aa2178248c8858090d6212c242d884a09032210c23f6883d08f0e20cc23b7882f08e9a20b023a5882b08df220882369881e08d62206823408815,
  0xa052243027fe890709fb2241427e7890409f52240027c888fe09eea23e4278388ef09df623b826a888c0098ce22ac25df88940970a223c25b6888d09626221025438877,
  0xae2627082b2e89ae0ac9a26b42b2589ac0ac46269c2af989a10ab0a26602a7b89880a8a625dc29fd896c0a70e258029a289590a5d6254c2963894f0a54a252828bc892a,
  0xb81e28f82e058a3d0b7fa28e82df88a380b52a286c2d1d8a140b41a28342d008a0c0b3ea28282cf48a070b28a27dc2c7c89f10b18e27b02c3789e10aefa272c2baf89c7,
  0xc2aa2b04309c8abf0c1ea2ae430358aad0c0462a9c2ffd8aa50bec62a5c2fae8a960bdfa2a342f5d8a8b0bc5629ec2ea78a610ba2629682e448a4d0b8ea29242e378a48,
  0xcbf62cd432d28b2f0c9562c5832008b030c7662bec31a08af10c65e2bc0317f8aeb0c5f62ba831748ae90c5b62b9c316a8ae50c4822b6031138ad60c43a2b5030e38acc,
  0xdb9a2fec36148bcb0d77a2f0c35828bb20d4ea2e9c351e8ba30d36a2e5c34a38b8c0d25e2e2834588b7c0d0d62ddc341d8b6d0cf562d8433c88b600cea22d6833238b3e,
  0x12e1a3fa44b1d8fd9120823d3445ec8edb115663b0c44848e9b10c7e396442e98e4b10846389c41ea8e1d1048637cc40648dcd0f39a347c3c4a8d010eeba338c37498c0b,
  0x17d6a4e745f2d939117c0e4e2c5c9c931916a1a4ae45a7192b515c9a487455b891d71561647445324916314bba45644f5e90a3139ae41e44d2a903d1328e40944b9b8fef,
  0x1ec0a62b4795e98671e4366154767397e11d58a5ecc740c97771cc365d046ff896b51b2da583c673d951118f7651bc63b9946b18b3e5114612593f3184064fb45fc393af,
  0x2525e750493dd9d23247d2732490ec9c99234766fbc8b979ba722db66e7489d59b4f21ee66bcc86339aad20ff2693483639a2f20a466814825e99fd2081267b47de19931,
  0x2b5be865cad06a1852af2e856cab02a1352a71e83eca5a4a047292f68074a4aea01b28a267eeca1a29f97282527d9c9eed9f1b2729e7ab49b639e7126a5e793499569e17,
  0x3302e9bd4cbdea6ef32d2e9b54cb1ba6cb32c569b24c79aa63b3104e965cc137a5192fdb2932cbd74a4792f43a919cbcf0a45f2e17a8e3cb46ea2db2c24288c4adf6a1b3,
  0x3a95ab08ce9edac0f3a726b024e8fdabe73989eadbce2eeaae33897aab34e21caab938002a97cddc0aa013759aa7ccdd03a9e337372a75cdbdda9ab34a7aa04cccb0a717,
  0x4004ebf74fcecaf573f2f2bd34fc83af453efaabca4fbe4af273dc36b95cf5f3ae253d486b804f419add33cb7ab684f26cad893b986b36ced74acb33b42eb27cec5dac81,
  0x489a6d68521fab58f4869ad605206bb551472bad2bd1c45b49d45316cd9d12a9b3074431acacd10a2b2ad43516c87509c1b17f420e2c4e5037cb071406c6c08d0058afe7,
  0x5177eee254564bb715139aed7d4126bacd4eecee7953b8cb9dd4e8dae69d39c4b9914c8fae14d2fddb7f14b4c6ddfd2bd8b7494932ad84523d4b5e748c82d70d22e1b5b7,
  0x5c4170ad56d81c2235b57708656cc4c2055ab2706ad6943c16558df301b56340c0615648efaf55890bea155faefa055752be63557cef8cd5332bdbb53de2f47d4ee5bd03,
  0x6507b21ad9397c85b648fb2065912ac7ed6383f1dbd8d2bc74d634971d2d8b18c6f9628c71b4d8989c6b1621471a0581dfc5776044f1555783ac3e75d96b0e4d71d1c2d3,
  0x70caf40a5c118cfcf701573ea5bfbfcf916fc5f3dd5bc47cefb6c7a33545ac87cc676a1f32efda723cb85699fb2db5a432cb13682df2a1d9d66ca03665ab25559811c919,
  0x7e467631df6eed86f7c4335df5ee72d7137a88b5975e9bfd64d7a6e7592de860d62379d3357cde4b8d585785db53dddb73d3fb761ff4e1dd4d7d2eb74cff4a95cb95d179,
  0x854cf753e13c5dd13841af72260fcfdc6f835df703e0d62dc0b834536ff60ceadbf18129f6a560273da3b804fb683600fcda01802df67d60066d9e97f0df6515fa45d8f9,
  0x8e4db8bfe3915e2fb8e2bf8ba634b3e2418d0a7889e33ede21d8c61b871e2e8ce1558b75784e62c22e0f58a2ff81ae26f4e023898677fee224ddf5d87fcb7bf61e42debb,
  0x99d07a8f663f9e9b5985bba51e60c0e92f97607a2c65bb9e86b96a37a0ee56cde7ab959339e4654a2e751939b3991e4c89e5fb92a3b9696440ae4ab8f7cb8ece3a77e32f,
  0x9b063ac16689aea75]

private def witnesses : Array ℕ := #[
  0x15c15020011580a0180615008014061480a0180414008014041380a018021300a0180112408014011180600c021080600c010f804008010e402004010c80100001000000000000000000000000000000,
  0x1a02b0400119c240300619c250340419824030041942503402190250340118c240300118816024071841502007180020040b17c160240617815020061741602404170150200416816024021641602401,
  0x1c83b050061c42b0400a1c43b050041c0250340b1c03b050021bc3b050011bc250340a1b82e044071b42b040071b404008131b02e044061b02b040061ac2e044041a82b040041a82e044021a42e04401,
  0x1e02e044121e05206c021e05206c011dc3b0500b1dc25034131dc2e0440f1d83b0500a1d82e0440e1d42b0400e1d415020151d43b050081d0250340f1d0240300f1cc3b050071cc2b0400b1c81502013,
  0x1f869088041f464084061f469088021f469088011f45d07c071f064084021f064084011f05d07c061ec2e044151ec5d07c041ec5206c071e85d07c021e85d07c011e85b074021e45b074011e45206c04,
  0x2087609804208690880b20476098022047609801204690880a2042e0441c2005b0740e200640840a20069088082002b0401a1fc5d07c0b1fc69088071fc5b0740b1fc5d07c0a1f869088061f85b0740a,
  0x218890a804214860a006214890a802214890a801214760980a214860a002210860a00121064084122107609808210690880f20c040082720c760980720c640840f20c5d07c1220876098062085b07412,
  0x224980c804220890a80b220980c802220980c8012208b0b008220920c0042203b0502321c920c00221c920c00121c760980f21c8e0b40421c890a8072188e0b4022188e0b4012188b0b0022188b0b001,
  0x22c920c00e22ca20d00722ca00cc0822c8e0b40f22ca20d00622ca00cc07228a20d0042288b0b00e228a20d002228a20d001228a00cc04228980c807224a00cc02224a00cc01224980c806224640841a,
  0x2388b0b018238a20d00e238980c813234a00cc0f234980c812234a00cc0e2348e0b415234a20d00b2348b0b015234980c80f230a20d00a230a00cc0b2308e0b413230860a016230a20d008230860a015,
  0x240a20d016240980c819240a20d0152408e0b41c240a00cc1623c8b0b01c23ca00cc1523c5206c2b23ca20d01323c920c01823ca20d01223c8e0b419238a00cc13238920c017238a00cc12238a20d00f,
  0x248cf10002248cf10001248ce0fc01248a00cc1c248890a823244980c81e244a00cc1a244a20d019244690882b244980c81c244a20d018244a00cc19244980c81a2406908829240a20d0172408e0b41e,
  0x250ce0fc0b250d510808250cf1000a250ce0fc0a250d51080724c2b0403b24ccf1000824cd51080624c8b0b02524cd51080424cce0fc0724cd51080224cd510801248ce0fc06248cf10004248ce0fc04,
  0x258cf10013258ce0fc13254d51080f254e011008254d51080e2546908837254e011007254cf1000f254ce0fc0f254e011006254d51080b254e011004250a00cc24250e011002250e011001250cf1000b,
  0x25cce0fc1925cd51081725ccf1001825cd51081625ce01100f25cd51081525ce01100e25cce0fc17258cf10016258ce0fc16258cf10015258d510813258e01100b258d5108122588e0b42e258e01100a,
  0x2650912c062648e0b4362650912c04260e0110172610912c022610912c01260640843d260e011015260ce0fc1c260890a835260d510819260ce0fc1a260860a035260e01101325ca20d02b25ce011012,
  0x26912134082691a13c022691a13c0126912134072690e13007268980c83726912134062690e1300626512134042650e13004265121340226512134012650e130012650912c07264d51081e264e011018,
  0x26d2c1500126d2514c0426d0e1300f26d2514c0226d2514c0126cd51082526d1f1440726d1a13c0826c890a83b26d1f1440626d1a13c0726d1f1440426d121340a2691f144022691f144012691a13c04,
  0x275381600227538160012753715c012751a13c12271321580227132158012712d15404270e0110252712d154022712d154012711a13c0e2712c150062712514c072712c150042710912c152712c15002,
  0x27947178012793f170062793c168082793f17004279121341a2793f170022753f170012753715c082753c168062753b164062753c168042753b164042753c168022753c168012753b164012753715c04,
  0x27d4e1800727d471780a27d381601227d4e1800627d3f1700b27d4e1800427d3b1640e27d4e1800227d4e18001279381600e2793715c0e27947178062793b1640b27947178042793f170072794717802,
  0x2815e18c062815d188062815e18c042815d188042815e18c022815e18c012815d188012813f170122815818402281581840127d381601527d3715c1527d3f1700f27d4e1800827d471780b27d3b16412,
  0x2856719c0628564198072856719c0428562194072856719c022856719c0128564198042855d1880a28564198022856419801285621940228162194012813b164192815e18c072815d188072814717813,
  0x2895818416289641980e289701a0082896719c0b2895e18c13289701a0072896719c0a289641980b289701a006289621940b289701a0042855e18c0f285701a002285701a0012856419808285581840f,
  0x28d851ac0728d891b00228d891b00128d851ac0628d811a80828d851ac0428d6719c1228d851ac0228d851ac0128d2d1542728d811a806289701a00b289811a8042896719c0e289811a802289811a801,
  0x2919c1c404291621941c2919c1c4022919c1c4012919a1c0022919a1c001291951bc02291951bc01291941b801291851ac0a28d8f1b40228d8f1b40128d701a01328d891b00628d701a01228d891b004,
  0x295941b80e2959c1c40b2956719c202959a1c00b2959c1c40a295951bc0b2959a1c00a295851ac132919c1c408291941b80a2919a1c0082919c1c407291951bc082919a1c0072919c1c406291951bc07,
  0x299951bc15299b01d404299ad1c808299b01d402299b01d401295af1d002295af1d001295ae1cc06295ad1c806295ae1cc04295ad1c804295ae1cc02295ae1cc01295ad1c801295941b80f295951bc0e,
  0x29d951bc1a2999c1c419299b01d40b299ad1c80f299af1d00b299b01d40a2999a1c018299af1d00a2999c1c417299b01d408299ae1cc0b299af1d008299b01d407299ae1cc0a299af1d007299b01d406,
  0x29db21dc0729db31e00429dad1c81729db31e00229db31e00129db21dc0429db11d80729db21dc0229db21dc0129db11d80629db01d40f29db11d80429db01d40e29db11d80229db11d80129d891b020,
  0x2a1b21dc0e2a1941b8252a1b31e00b2a1ad1c81c2a1b11d80f2a1b31e00a2a1b21dc0b2a1af1d0182a1951bc232a1b31e0082a1ae1cc192a1b01d4162a1b31e00729db21dc0829dad1c81829db31e006,
  0x2a5b41e40a2a5b71f0022a5b71f0012a5b61ec022a5b61ec012a5b31e0122a5b51e8042a1b41e4072a1b51e8022a1b51e8012a1b41e4062a18f1b4272a1b41e4042a1b11d8132a1b41e4022a1b41e401,
  0x2a9ba1fc042a5b91f8082a5ba1fc022a5ba1fc012a5b91f8072a5b61ec0a2a5b81f4072a5b91f8062a59c1c42b2a5b91f8042a5b71f0072a5b91f8022a5b91f8012a5b81f4022a5b81f4012a5b71f004,
  0x2a9bb2000a2a9bc204082a9b91f80f2a9b71f0122a9bc204072a9b61ec122a9b81f40e2a9bc204062a9ba1fc082a9bc204042a9bb200062a9bc204022a9bc204012a9b91f80a2a9bb200022a9bb20001,
  0x2adbd2080a2adb91f8172adbc2040f2adb91f8162adbd208082adbb2000f2adae1cc312adbd208072adb41e41a2adba1fc0f2a9bd208062a9ba1fc0e2a9bd208042a9bc2040a2a9bd208022a9bd20801,
  0x2b1c2220022adc2220012adbe20c082adc121c022adc121c012adbe20c072adc0214062adbf210062adc0214042adbf210042adc0214022adc0214012adbf210012adbe20c012adbb200132adb81f418,
  0x2b1c4228062b1c3224082b1c4228042b1c02140e2b1c4228022b1c4228012b1c2220082b1c3224062b1bd208152b1c3224042b1bf2100b2b1c3224022b1c3224012b1bf2100a2b1c2220042b1c121c06,
  0x2b5c6234012b5c5230022b5c5230012b5c42280b2b5c32240e2b5c121c122b5c42280a2b5c22200f2b1bd2081a2b1c22200e2b1c4228082b1bf210132b1c121c0e2b1c4228072b1be20c122b1c22200b,
  0x2b5c723c042b5c8240022b5c8240012b5c723c012b5c4228132b5c6234082b5c4228122b5c5230082b5c6234072b5c121c172b5c5230072b5c6234062b5c0214182b5c6234042b5be20c182b5c623402,
  0x2b9c82400b2b9c9244082b9c32241c2b9c82400a2b9c9244072b9c32241a2b9c62340f2b9c9244062b9c723c082b9c9244042b9c8240072b9c9244022b9c9244012b5c8240062b5c723c062b5c824004,
  0x2bdcb250072bdca24c072b9c92440f2b9cb250062b9ca24c062b9cb250042b9ca24c042b9cb250022b9cb250012b9ca24c012b9c92440b2b9c723c0e2b9c0214232b9c92440a2b9c42281a2b9c623413,
  0x2bdcc2540a2bdca24c0e2bdc62341e2bdc9244162bdcc254082bdc9244152bdcb2500b2bdcc254072bdc723c172bdcb2500a2bdcc254062bdc9244132bdcc254042bdcb250082bdcc254022bdcc25401,
  0x2c1d1268042c1d226c022c1d226c012c1d1268012c1cf260072bdd0264062bdce25c072bdd0264042bdca24c132bdd0264022bdd0264012bdcf260022bdcf260012bdce25c022bdce25c012bdcd25801,
  0x2c1d226c0b2c1d5278062c1d4274062c1d5278042c1d4274042c1d5278022c1d5278012c1d4274012c1d1268082c1d3270022c1d3270012c1d1268072c1ce25c0b2c1d226c062c1d1268062c1d226c04,
  0x2c5d32700f2c5d627c062c5d32700e2c5d627c042c5d52780b2c5d627c022c5d627c012c1d52780a2c1d42740a2c1d12680f2c1d226c0e2c1d5278082c1d4274082c1cf260122c1d5278072c1d427407,
  0x2c5d4274152c5d3270162c5cf2601c2c5d3270152c5d627c0b2c5d5278132c5d4274132c5d627c0a2c5d4274122c5d3270132c5d1268162c5d627c082c5d52780f2c5d42740f2c5d627c072c5d42740e,
  0x2c9d42741a2c9c32243b2c9d7284062c9d32701a2c9d7284042c9d627c132c9d7284022c5d7284012c5d4274182c5d12681c2c5c92442f2c5d5278172c5d627c0f2c5d5278162c5d627c0e2c5d527815,
  0x2c9cc2542e2c9d828c022c9d828c012c9d5278202c9d627c192c9d72840b2c9cb2502f2c9d627c182c9d72840a2c9d42741e2c9ca24c2e2c9d627c172c9d7284082c9d627c162c9cd258242c9d728407,
  0x2cdd9290012cdcf2602b2cdd226c272cdd828c0a2cdd0264292cdd5278242c9d7284132c9d828c082c9d7284122c9d3270242c9d828c072c9d3270232c9d627c1c2c9d828c062c9ce25c272c9d828c04,
  0x2cddc29c012cddb298062cdda294082cddb298042cdd3270292cddb298022cddb298012cdd627c232cdda294062cdcd258312cdda294042cdd9290062cdda294022cdda294012cdd7284162cdd929002,
  0x2d1de2a4022d1de2a4012d1dd2a0012d1da2940f2cddb2980b2cddc29c082cdd92900f2cddb2980a2cddc29c072cdd828c162cdc121c4a2cddc29c062cdd42742b2cddc29c042cddb298072cddc29c02,
  0x2d1dd2a00b2d1dc29c122d1df2a8062d1dd2a00a2d1df2a8042d1db298132d1df2a8022d1df2a8012d1dc29c0e2d1de2a4072d1dd2a0072d1d828c1a2d1de2a4062d1dd2a0062d1de2a4042d1dd2a004,
  0x2d1e02ac072d1dd2a0132d1de2a4122d1e02ac062d1db298192d1e02ac042d1da2941a2d1e02ac022d1e02ac012d1de2a40e2d1dd2a00e2d1db298172d1df2a8082d1db298162d1da294182d1df2a807,
  0x2d5e12b0062d5e32b8022d5e32b8012d5e22b4022d5e22b4012d5e12b0012d5e02ac0b2d5dd2a0172d5df2a8122d5e02ac0a2d5de2a4152d5dd2a0152d5db2981c2d5e02ac082d5dc29c192d5df2a80e,
  0x2d5e32b80b2d5e52c0072d5e22b40b2d5e32b80a2d5e52c0062d5e22b40a2d5e52c0042d5e42bc062d5e52c0022d5e52c0012d5e32b8072d5e42bc022d5e42bc012d5e32b8062d5e02ac0f2d5e32b804,
  0x2d9de2a4242d9e72c8062d9e42bc0f2d9e72c8042d9e42bc0e2d9e72c8022d9e72c8012d9e52c00b2d9e32b80f2d9e62c4062d5e52c00a2d5e62c4042d5e22b40e2d5e62c4022d5e62c4012d5e02ac16,
  0x2d9ea2d4012d9e92d0012d9e82cc072d9e42bc162d9e72c80b2d9e82cc062d9e62c40e2d9e82cc042d9e52c0132d9e82cc022d9e82cc012d9e72c8082d9e62c40b2d9e42bc122d9e72c8072d9e62c40a,
  0x2dde82cc0f2ddea2d40a2ddeb2d8072d9e62c4172d9e32b81e2d9eb2d8062d9e92d0082d9eb2d8042d9ea2d4072d9eb2d8022d9eb2d8012d9ea2d4062d9e92d0062d9ea2d4042d9e92d0042d9ea2d402,
  0x2dded2e0042ddea2d4122dded2e0022dded2e0012dde72c8192ddec2dc042ddea2d40f2ddec2dc022ddec2dc012dde92d00e2dddb298362ddeb2d80a2dde62c4192dde72c8162ddea2d40b2ddeb2d808,
  0x2ddef2e8072ddee2e4082dde92d0182ddef2e8062ddee2e4072ddef2e8042ddec2dc0b2ddef2e8022ddef2e8012ddee2e4042dde92d0152ddee2e4022ddee2e4012ddec2dc082dded2e0062ddea2d413,
  0x2e1ef2e80e2e1ec2dc152e1ee2e40f2e1eb2d81a2e1ee2e40e2e1e72c8242e1ef2e80b2e1ec2dc132e1eb2d8192e1ef2e80a2ddee2e40b2dded2e00e2dde82cc1e2ddef2e8082ddec2dc0f2ddeb2d817,
  0x2e1f12f0062e1f22f4022e1f22f4012e1f02ec072e1f12f0022e1f12f0012e1f02ec062e1ef2e8132e1f02ec042e1ef2e8122e1f02ec022e1f02ec012e1ed2e0152e1ee2e4122e1ef2e80f2e1ec2dc16,
  0x2e1f22f40b2e1f02ec0f2e1f32f8082e1f22f40a2e1e82cc292e1f32f8072e1f12f00a2e1f22f4082e1f32f8062e1f02ec0b2e1f32f8042e1eb2d8232e1f32f8022e1f32f8012e1ec2dc1c2e1f22f404,
  0x2e5f6304062e5f22f4132e5f6304042e5f32f80f2e5f6304022e5f6304012e5f12f0122e5f5300042e5f22f40f2e5f5300022e5f5300012e5f32f80b2e5f42fc042e5f12f00e2e5f42fc022e1f42fc01,
  0x2e5fa314022e5fa314012e5f830c062e5f9310042e5f830c042e5f9310022e5f9310012e5f830c012e5f53000b2e5f22f4162e5f7308062e5f53000a2e5f7308042e5f6304072e5f7308022e5f730801,
  0x2e9f7308122e9f5300162e9fa3140a2e5f5300152e5f93100b2e5f830c0b2e5fa314082e5f93100a2e5f830c0a2e5fa314072e5dd2a0492e5f9310082e5fa314062e5f73080b2e5fa314042e5f830c07,
  0x2e9fe324012e9fd320042e9fb318082e9fd320022e9fd320012e9fb318072e9fc31c042e9fa3140f2e9fc31c022e9fc31c012e9fb318042e9f5300182e9fb318022e9fb318012e9f93100e2e9fa3140b,
  0x2ea0032c082e9fe3240a2e9fd3200b2ea0032c072e9f9310192e9fe324082ea0032c062e9fc31c0b2ea0032c042e9ff328062ea0032c022ea0032c012e9fd320072e9ff328022e9ff328012e9fe32402,
  0x2edfc31c162ee01330072edfc31c152ee0032c0e2ea01330062e9fd320122ea01330042e9fa3141c2ea01330022ea01330012e9fd3200f2e9f5300232ea0032c0a2e9f830c1c2e9fe3240b2e9ff3280a,
  0x2ee02334072ee013300e2ee0032c162ee02334062ee0032c152ee02334042edfb3181a2ee02334022ee02334012edfe324152ee013300a2edfd320162ee0032c122edff328132ee01330082edff32812,
  0x2ee023340e2ee03340042ee01330152ee03340022ee03340012edf02ec392ee023340b2edff3281a2ee01330132ee023340a2ee01330122edfc31c1e2ee0032c182ee02334082edfe324192ee013300f,
  0x2f1f9310312f202334152f2033400b2edfd320242edf93102f2ee033400a2edfb318252ee02334132ee0032c202ee03340082ee01330182edff328202ee03340072ee0032c1e2ee023340f2ee0334006,
  0x2f207350012f205348082f20634c072f203340132f205348072f20634c062f202334192f20634c042f204344062f20634c022f20634c012f205348022f205348012f204344012f1f5300362f20233416,
  0x2f20634c0f2f208358042f20634c0e2f208358022f208358012f207350082f1f42fc3a2f1fc31c2f2f207350072f203340172f2053480b2f207350062f1f9310352f207350042f2043440a2f20735002,
  0x2f5f22f4452f20935c072f2083580b2f20634c152f20935c062f2083580a2f20935c042f202334242f20935c022f20935c012f2033401c2f20634c122f208358072f205348122f2073500b2f20835806,
  0x2f60634c1c2f60a360062f6053481c2f60a360042f5ff328352f60a360022f60a360012f60935c0b2f60634c192f607350152f60935c0a2f60634c182f6083580e2f605348182f60935c082f60735013,
  0x2f60f374012f60e370012f60d36c022f60d36c012f60c368012f60b364012f6073501c2f60a3600a2f60935c132f608358172f60935c122f60a360082f60634c1e2f608358152f60a360072f60935c0f,
  0x2f6103780a2f60f3740a2f60e3700a2f60b3640b2f610378082f60f374082f60e370082f610378072f60f374072f60e370072f610378062f60f374062f610378042f60f374042f610378022f61037801,
  0x2fa1137c042fa0f374122fa1137c022fa1137c012fa0d36c122fa103780f2fa0f3740f2fa103780e2fa0f3740e2fa0e3700e2fa0c3680f2f60d36c0e2f60c3680e2f6103780b2f60f3740b2f60e3700b,
  0x2fa10378182fa1137c0b2fa0e370182fa0b364192fa1137c0a2fa0f374172fa10378162fa0f374162fa1137c082fa0f374152fa0e370152fa1137c072fa0d36c152fa0c368152fa1137c062fa0f37413,
  0x2fa0d36c202fa103781e2fa1137c132fa0e3701e2fa1137c122fa103781c2fa0f3741c2fa0e3701c2fa103781a2fa1137c0f2fa0e3701a2fa1137c0e2fa0d36c1a2fa10378192fa0f374192fa0e37019,
  0x2fe13388042fe1438c022fe1438c012fe13388012fa12384042fa0c368232fa12384022fa12384012fa1137c172fa033403b2fa1137c162fa04344382fa1137c152fa0f374202fa0e370202fa0a36025,
  0x2fe153900a2fe133880b2fe17398062fe16394082fe17398042fe123840b2fe17398022fe17398012fe13388082fe16394062fe15390062fe16394042fe15390042fe16394022fe16394012fe1539001,
  0x2fe1a3a4072fe1438c132fe193a0072fe1a3a4062fe163940f2fe1a3a4042fe163940e2fe1a3a4022fe1a3a4012fe193a0022fe193a0012fe133880e2fe1839c022fe1839c012fe0c368292fe1739807,
  0x2fe1a3a40e2fe1b3a8072fe193a00e2fe1839c0f2fe1b3a8062fe1839c0e2fe1b3a8042fe16394152fe1b3a8022fe1b3a8012fe13388162fe193a00a2fe13388152fe1a3a4082fe1839c0a2fe193a008,
  0x3021c3ac0a3021e3b4073021f3b806302193a0153021f3b8043021d3b0063021f3b8023021f3b8013021e3b4023021e3b4012fe1d3b0012fe193a0122fe1c3ac042fe15390192fe1c3ac022fe1c3ac01,
  0x302233c806302223c407302233c804302213c007302233c802302233c801302223c4043021e3b40b302223c402302223c401302213c002302213c0013021f3b808302203bc02302203bc013021f3b807,
  0x302253d004302223c40e302253d002302253d001302243cc02302243cc01302233c80a302223c40b3021f3b812302213c00b302233c8083021d3b012302213c00a302233c807302223c408302203bc0a,
  0x302283dc06302253d00b302283dc04302273d807302283dc02302283dc01302273d806302203bc15302273d8043021a3a423302273d802302273d801302263d402302263d401302253d006302223c40f,
  0x306293e00a306273d80f306253d013306283dc0b306293e008306263d40e306283dc0a306293e0073061b3a824306273d80b306293e006306263d40b306293e004306283dc07302293e002302293e001,
  0x3062e3f4023062e3f4013062d3f0023062d3f0013062c3ec023062c3ec013062b3e8023062b3e8013062a3e4013061d3b024306273d813306283dc0f306273d812306293e00b306263d412306223c41c,
  0x306303fc043062f3f804306303fc02306303fc013062f3f8013062b3e80b3062e3f408306243cc1e3062d3f0083062e3f4073062c3ec083062d3f0073062e3f4063062c3ec073062e3f4043062b3e807,
  0x3063240406306303fc0b3063240404306223c429306324040230632404013062c3ec123062e3f40f30631400063062f3f8083063140004306303fc0730631400023063140001306303fc063062f3f806,
  0x30a2b3e81a30a2d3f01930a303fc1330a324040b30a303fc1230a314000e30a324040a30a223c42f30a2e3f41630a303fc0f30a324040830a314000b30a2f3f80e30a324040730a314000a3062a3e416,
  0x30a3440c0430a334080830a3440c0230a3440c0130a334080730a2f3f81830a324041230a334080630a303fc1730a334080430a303fc1630a334080230a334080130a324040e30a314001230a2e3f419,
  0x30a354100430a3440c0b30a354100230a354100130a3440c0a30a303fc1e30a324041830a2a3e42430a3440c0830a303fc1c30a334080b30a3440c0730a324041630a334080a30a3440c0630a293e027,
  0x30a374180430a364140430a374180230a374180130a364140130a334081530a1d3b03e30a324041e30a354100830a3440c0f30a314002030a354100730a2d3f02530a334081230a354100630a314001e,
  0x30e394200130e3841c0730e364140b30e303fc2730e3841c0630e364140a30e3841c0430e283dc3730e3841c0230e3841c0130e3440c1630e374180730e364140730a334081830a374180630a3641406,
  0x30e3440c2030e394200a30e374181330e364141330e374181230e394200830e0b3646430e3841c0b30e394200730e374180f30e3841c0a30e394200630e364140e30e394200430e3841c0830e3942002,
  0x30e3a4280130e394201230e3841c1530e324042f30e374181830e364141830e394200f30e314003130e394200e30e364141730e3841c1230e364141630e374181530e364141530e394200b30e3841c0f,
  0x30e3c4300130e3a4280a30e3841c1a30e3b42c0830e354102330e3a4280830e3b42c0730e394201630e3a4280730e3b42c0630e3841c1830e3b42c0430e374181a30e3b42c0230e3b42c0130e3a42802,
  0x3124144c013123f44004312404440231240444013123f440013123c430083123e43c023123e43c0130e3d4340230e3d4340130e334082f30e3c4300630e3b42c0b30e3c4300430e3a4280b30e3c43002,
  0x3123340836312434540731242450083123b42c173124345406312424500731243454043123d4340b3124345402312434540131242450043124144c063124245002312424500131240444063124144c02,
  0x3123e43c15312434540e3124044413312424500f3124044412312424500e3124144c0f312434540b3124144c0e312404440f312434540a312424500b3123f4400e3123e43c0f31243454083123e43c0e,
  0x31244458083124545c0631243454153124545c0431242450163124545c023124545c013124144c1631244458043124144c153124445802312444580131242450133123f440153124245012312434540f,
  0x3124746404312444580f312474640231247464013124545c0b312404441e31246460073124545c0a3123641436312464600631243454183124646004312444580a312464600231246460013123d4341c,
  0x3164445817316474640b31644458163163f44024316474640a3164545c13316464600e3164545c1231647464083163c4302531644458133164746407316464600b3164144c203164746406316464600a,
  0x3164846c01316444581c3164746413316464601731647464123164646016316424502531646460153164345424316474640f3164345423316474640e3164445818316464601331642450233164646012,
  0x3164b478063164a474063164b478043164a474043164b478023164b478013164a4740131649470063164846c0731649470043164746416316494700231649470013164846c043163f440293164846c02,
  0x31647464203164846c12316494700f3164b4780b3164a4740b316474641e3164b4780a3164a4740a3164846c0e316474641c3164b478083164a47408316474641a3164b478073164a474073163440c48,
  0x31a4c4800a31a494701731a474642431a494701631a4c480083164a474133164b478123164c480073163f440363164846c153164c480063164b4780f3164c480043164b4780e3164c480023164c48001,
  0x31a4c4801231a394204731a4f48c0731a4d4840831a4a4741931a4f48c0631a4d4840731a4f48c0431a4e4880631a4f48c0231a4f48c0131a4d4840431a4e4880231a4e4880131a4d4840131a4a47415,
  0x31a4f48c0f31a4846c2331a4f48c0e31a4e4880f31a4d4840f31a4e4880e31a4d4840e31a4b4781e31a4f48c0b31a494702031a404443a31a4f48c0a31a4d4840b31a4846c2031a4e4880a31a4f48c08,
  0x31a504900131a4f48c1631a4e4881731a4f48c1531a4e4881631a4d4841631a4e4881531a4d4841531a4c4801a31a4f48c1331a4545c3631a4f48c1231a4e4881331a4d4841331a4e4881231a4d48412,
  0x31a4f48c1c31a514980831a444583a31a4f48c1a31a514980731a504900831a4e4881a31a514980631a504900731a514980431a4846c2931a514980231a514980131a504900431a4e4881831a5049002,
  0x31e4a4743131e5249c0731e514980f31e4b4782f31e5249c0631e464603a31a5249c0431a4f48c2031a5249c0231a5249c0131a514980b31a4d4842031a4f48c1e31a514980a31a504900b31a4e4881e,
  0x31e4c4802e31e574b00231e574b00131e564ac0231e564ac0131e554a80231e554a80131e534a00631e544a40231e544a40131e5249c0a31e534a00231e534a00131e514981231e5249c0831e5049013,
  0x31e574b00b31e544a40e31e564ac0b31e574b00a31e554a80b31e564ac0a31e504901c31e574b00831e5249c1331e564ac0831e574b00731e554a80831e564ac0731e574b00631e554a80731e574b004,
  0x31e544a41631e574b01331e544a41531e574b01231e4f48c3131e564ac1231e424504e31e554a81231e574b00f31e514982031e574b00e31e534a01331e564ac0e31e534a01231e554a80e31e544a40f,
  0x31e594bc0631e4e4883631e594bc0431e574b01831e594bc0231e594bc0131e584b80231e584b80131e4a4743c31e574b01631e544a41831e574b01531e4b4783a31e564ac1531e544a41731e554a815,
  0x3224947043322564ac203225249c25322594bc0b322574b01e31e584b80b31e594bc0a31e4e4883931e584b80a31e534a02031e594bc0831e574b01a31e584b80831e594bc0731e534a01e31e584b807,
  0x3225c4c8013225b4c407322544a4253225a4c0083225b4c406322564ac233225b4c404322554a8233225b4c4023225b4c401322544a4233225a4c0043224545c503225a4c0023225a4c001322584b80e,
  0x322584b81a3225e4d008322574b0273225d4cc083225e4d0073225c4c8083225d4cc073225e4d0063225c4c8073225e4d0043225b4c40a3225e4d0023225e4d0013225d4cc023225d4cc013225c4c802,
  0x3225b4c416322604d8073225e4d00f3225a4c017322604d8063225a4c016322604d8043225f4d406322604d802322604d8013225e4d00b3225f4d4023225f4d4013225e4d00a3225c4c80b3225d4cc0a,
  0x322614e407322604d80e3225f4d40f322614e4063225f4d40e322614e404322594bc23322614e402322614e4013225c4c815322604d80a3225e4d0133225a4c0193225f4d40a322604d8083225d4cc12,
  0x322624e80a3225f4d417322604d8153225f4d416322624e8083225f4d415322614e40b322624e807322604d813322614e40a322624e8063225f4d413322624e804322614e408322624e802322624e801,
  0x326624e812326614e415326604d81a326594bc2f3265049043326624e80f326594bc2e326624e80e3265b4c424326614e412326604d8183265d4cc20326584b82b326624e80b326614e40f3225a4c023,
  0x326644f806326614e41a326644f8043265b4c429326644f802326644f801326634f402326634f401326624e815326614e4183265149845326604d81e326534a03d326614e417326624e813326614e416,
  0x326534a043326624e81e326604d825326644f80b3265249c46326634f40b326644f80a3265b4c42f326634f40a326594bc36326644f8083265f4d424326634f408326644f807326614e41c326634f407,
  0x3266650404326614e42532666504023266650401326644f8133266550004326644f81232665500023266550001326614e4233265e4d02f326644f80f326624e820326644f80e3265c4c82f326634f40e,
  0x3266a514023266a5140132669510013266850c073266750808326634f4193266850c0632667508073266850c04326655000a3266850c023266850c013266750804326655000832667508023266750801,
  0x32a6c5200132a6850c0f32a6a5140a32a6b5180832a665041232a675080f3266b5180732669510083265d4cc393266b5180632669510073266b518043266a514063266b518023266b518013266951004,
  0x32a6e5280432a6f52c0232a6f52c0132a6e5280132a6b5180f32a6d5240632a6b5180e32a6d5240432a6c5200732a6d5240232a6d5240132a6c5200632a6b5180b32a6c5200432a675081332a6c52002,
  0x32a705300632a6e5280b32a705300432a6f52c0a32a705300232a705300132a6c5200f32a6f52c0832a6e5280832a695101632a6f52c0732a6e5280732a6850c1832a6f52c0632a6e5280632a6f52c04,
  0x32a715340a32a7253c0232a7253c0132a705300b32a715340832a6c5201732a705300a32a715340732a6f52c0f32a6e5280f32a715340632a6e5280e32a715340432a705300732a715340232a7153401,
  0x32a7253c0b32a735400632a6c5201e32a735400432a705301332a735400232a735400132a7253c0832a6e5281732a6f52c1632a7253c0732a705300f32a6e5281532a7253c0632a6c5201932a7253c04,
  0x32a755480132a745440732a695102732a7253c1232a745440632a6e5281e32a745440432a735400a32a745440232a745440132a7253c0e32a735400832a705301632a6c5202032a735400732a6b51823,
  0x32e7253c1932e775500732e705302032e7654c0832e775500632e755480832e775500432e745440b32e775500232a775500132a745440a32a7654c0432a735400f32a7654c0232a7654c0132a7554802,
  0x32e745441632e785540232e785540132e6e5282732e7654c0f32e6c5202b32e7654c0e32e775500b32e755480e32e665043532e775500a32e735401732e7654c0b32e735401632e775500832e7654c0a,
  0x32e785540b32e755481832e775501532e785540a32e6e5282e32e7654c1632e695103632e785540832e775501332e755481532e785540732e6d5242e32e735401c32e785540632e745441732e7855404,
  0x32e7654c1e32e785541332e795580832e785541232e7654c1c32e795580732e755481c32e775501932e795580632e755481a32e795580432e745441e32e795580232e795580132e775501732e7654c18,
  0x32e785541932e755482332e745442532e795580f32e6f52c3732e795580e32e775502032e785541732e745442432e785541632e745442332e795580b32e7253c2932e755482032e795580a32e775501c,
  0x32e755482732e715343732e795581732e745442932e795581632e715343532e795581532e7654c2532e785541c32e755482532e775502332e785541a32e795581332e7654c2432e795581232e7654c23,
  0x3327a55c0a3327b564043326f52c3d3327b564023327b56401332755482b332795581a32e7a55c0732e7654c2932e775502732e7a55c0632e795581932e7a55c0432e715343832e7a55c0232e7a55c01,
  0x3327f57c023327f57c013327d56c0833277550313327e570063327d56c073327e570043327c568073327e570023327e570013327d56c0433278554253327d56c023327d56c013327c568023327c56801,
  0x3327c568123327e5700e3327f57c0a3327d56c0f3327a55c173327d56c0e3327f57c083327e5700b3327a55c153327f57c073327e5700a3327d56c0b3327f57c063327c5680b3327f57c043327454435,
  0x33280580043327a55c1e332805800233280580013327d56c163327b564183327d56c153327f57c0f3327e570133327f57c0e3327e570123327b564163327d56c133327b564153327d56c123327f57c0b,
  0x3327a55c23332805800b3327f57c183327d56c1c332805800a3327c5681c3327f57c173327e570193328058008332745443d3327f57c1533280580073327a55c203327c5681933280580063326e52848,
  0x332815840433279558363328158402332815840133280580123327b564233327e570203327f57c1c3327a55c25332805800f3327f57c1a332805800e3327c5682033274544413327a55c243327f57c19,
  0x3367f57c24336815840b3328258c07332675085f332815840a3328258c063327d56c253328258c0433281584083328258c023328258c01332815840733280580153327b5642533281584063327a55c27,
  0x3368459802336845980133683594083367e570293368158412336835940733678554413367d56c293368359406336815840f33683594043368258c0a336835940233683594013367b564293368258c08,
  0x33678554453368258c16336845980a336835940f3368158418336835940e33684598083367e5702f336815841733684598073368158416336835940b33684598063367c5682f3368459804336795583c,
  0x336855a0063367d56c36336855a0043368258c1a336855a002336855a0013368359415336845980f3368258c19336845980e3367b564353368258c1833683594133367a55c383368359412336845980b,
  0x336865a406336805802f336865a404336855a00b336865a402336865a401336855a00a3368258c2033684598163367c56839336855a00833683594193368258c1e336855a00733683594183367e57035,
  0x3368a5b401336895b0013367d56c3b336885ac04336875a807336885ac02336885ac01336875a806336624e878336875a804336865a408336875a802336875a801336865a40733679558473368459819,
  0x3368b5b80a3368a5b40a336895b00a336855a0193368b5b8083368a5b408336895b0083368b5b8073368a5b407336895b0073368b5b8063368a5b4063368b5b8043368a5b4043368b5b8023368b5b801,
  0x33a8c5bc0833a8d5c40233a8d5c40133a8c5bc0733a8258c3133a8b5b80f33a8c5bc063368b5b80e3368c5bc04336895b00e3368c5bc023368c5bc01336885ac0f3368b5b80b3368a5b40b336895b00b,
  0x33a8d5c40b33a8c5bc0f33a895b01833a8d5c40a33a8b5b81733a8a5b41733a8b5b81633a8d5c40833a8b5b81533a8c5bc0b33a8d5c40733a885ac1733a8c5bc0a33a8d5c40633a8b5b81333a8d5c404,
  0x33a8f5cc0233a8f5cc0133a8c5bc1633a8d5c41233a8e5c80733a8b5b81c33a8a5b41c33a8e5c80633a8d5c40f33a8e5c80433a8d5c40e33a8e5c80233a8e5c80133a8b5b81933a8a5b41933a895b019,
  0x33a8d5c41933a915d40633a8f5cc0a33a915d40433a905d00733a915d40233a915d40133a905d00633a815843b33a905d00433a8e5c80b33a905d00233a905d00133a8e5c80a33a8f5cc0433a855a029,
  0x33a955e40133a945e00133a935dc0233a935dc0133a915d40b33a925d80233a925d80133a915d40a33a8d5c41c33a8f5cc0e33a905d00b33a915d40833a875a82733a905d00a33a915d40733a8f5cc0b,
  0x33a8b5b82e33a975ec0233a975ec0133a905d01633a965e80633a955e40833a965e80433a925d80a33a965e80233a965e80133a8f5cc1533a955e40633a945e00633a955e40433a945e00433a955e402,
  0x33a975ec0b33a965e80e33a945e01233a975ec0a33a935dc1233a925d81333a955e40f33a975ec0833a955e40e33a945e00e33a975ec0733a935dc0e33a925d80f33a975ec0633a965e80833a975ec04,
  0x33e9a5f80133e975ec1333e995f40233e995f40133e985f00233e985f00133e945e01733e955e41633e975ec0f33a955e41533a975ec0e33a925d81733a935dc1533a925d81633a905d01e33a965e80f,
  0x33e9d6080133e9a5f80a33e9c6000433e985f00b33e9c6000233e9c6000133e985f00a33e9b5fc0733e9a5f80733e975ec1633e9b5fc0633e9a5f80633e9b5fc0433e9a5f80433e9b5fc0233e9b5fc01,
  0x33e9e60c0433e9d6080a33e9e60c0233e9e60c0133e995f41233e9d6080833e9c6000a33e9b5fc0e33e9d6080733e995f40f33e9c6000833e9d6080633e905d02733e9d6080433e9a5f80b33e9d60802,
  0x33e9b5fc1833e9f6100833e965e82533e985f01933e9f6100733e9a5f81733e9d6080f33e9f6100633e9e60c0833e9f6100433e995f41633e9f6100233e9f6100133e9c6000e33e9e60c0633e9a5f813,
  0x33e995f42033e9d6081833e9f6100f33e9c6001933e9f6100e33e9d6081733e9c6001833e9d6081633e9b5fc1a33e9e60c0f33e9f6100b33e9e60c0e33e9c6001633e9f6100a33e9c6001533e9d60813,
  0x33ea161c0133ea06180233ea06180133e9f6101633e9e60c1833e9f6101533e9d6081c33e9c6001e33e9e60c1733e9d6081a33e9e60c1633e9f6101333e9e60c1533e9f6101233e9d6081933e945e02f,
  0x33ea06180b33ea161c0a33ea26200633ea06180a33ea26200433ea161c0833ea26200233ea26200133ea161c0733e9e60c1c33ea06180733ea161c0633e9e60c1a33ea161c0433e9b5fc2433ea161c02,
  0x342a563001342a462c063429e60c24342a462c043429e60c2333ea462c0233ea462c0133ea36280233ea36280133e9f6102033ea06180e33e965e83733ea26200833e995f42933ea161c0b33ea262007,
  0x342a36280e342a663404342955e43c342a663402342a663401342a563008342a36280b342a462c0a342a563007342a36280a3429d60829342a5630063429e60c25342a563004342a462c07342a563002,
  0x342a964002342a964001342a66340b342a763808342a863c07342a66340a342a763807342a863c06342a56300e342a863c043429d60831342a863c02342a863c01342a763802342a763801342a663406,
  0x342ac64c06342aa64407342ac64c04342a663413342ac64c02342ac64c01342ab64802342ab64801342aa64402342aa64401342a863c0b342a462c17342a964006342a863c0a342a964004342a76380a,
  0x342ae65c04342af66002342af66001342ae65c01342ad65801342ab6480b342ac64c0a342aa6440b342ab6480a342a96400e342ac64c08342a863c13342ab64808342ac64c07342aa64408342ab64807,
  0x342af6600b342b166c02342b166c01342af6600a342ae65c0a342b066407342ac64c12342af66008342b066406342ad65808342b066404342ae65c07342b066402342b066401342ae65c06342af66004,
  0x342b166c0b342af66013342ae65c13342b166c0a342ae65c12342b06640e342ac64c18342b166c08342af6600f342ae65c0f342b166c07342b06640b342ad6580e342b166c06342b06640a342b166c04,
  0x342af66019342b166c13342b267406342b166c12342b267404342ad65818342b267402342b267401342b166c0f342af66016342b166c0e342af66015342b066413342ad65815342b066412342aa6441c,
  0x346b166c19346ad65820346aa64425346b166c18346af6601e346b26740b346b06641a346b166c17346b26740a346b166c16346ad6581c346b166c15342b267408342ad6581a342b066418342b267407,
  0x346b467c07346af66024346ae65c24346b467c06346b166c1e346b467c04346b367807346b467c02346b467c01346b367806346b066420346b367804346a76382f346b367802346b367801346b26740e,
  0x346b56800a346b166c24346af66027346b166c23346b568008346b267419346b467c0b346b568007346b267418346b467c0a346b568006346af66025346b568004346b467c08346b568002346b568001,
  0x346b668404346b467c15346b668402346b668401346b267420346b56800f346a863c39346b56800e346ae65c2b346b467c12346a863c38346b166c25346af66029346b56800b346b467c0f346b367812,
  0x346b969001346b868c08346b768808346b166c2e346b868c07346b768807346b568016346b868c06346b768806346b868c04346b768804346b868c02346b868c01346b768801346b668406346b467c16,
  0x346bb69802346bb69801346b868c0f346ba69404346b868c0e346ba69402346ba69401346b267427346b969007346b66840f346b868c0b346b969006346b166c31346b969004346b76880a346b969002,
  0x346bd6a002346bd6a001346bc69c02346bc69c01346ba6940b346b868c15346bb69808346ba6940a346b96900e346bb69807346b668416346ba69408346bb69806346b868c12346bb69804346b367823,
  0x346bb69813346be6a406346bd6a00a346be6a404346bc69c0a346be6a402346be6a401346bb6980f346bc69c08346bd6a007346b868c19346bc69c07346bd6a006346b868c18346bd6a004346bb6980b,
  0x34abd6a01334ac06ac0634abf6a80734ac06ac0434abe6a40b34ac06ac0234ac06ac0134abf6a80434abb6981634abf6a80234abf6a80134abe6a40834ab36782f34aba69416346be6a407346bd6a00b,
  0x34ac06ac0a34ac16b00434ab56803134ac16b00234ac16b00134abe6a40f34ab96902034ac06ac0734abf6a808]


private def rankWord (t : ℕ) : ℕ := (ranks[t/16]! >>> (34*(t%16))) % 17179869184
private def index (t : ℕ) : ℕ := rankWord t % 32768
private def value (t : ℕ) : ℕ := rankWord t / 32768
private def slots (p : ℕ) : ℕ := (p+1)/2

private def rankStep (i : ℕ) : Bool :=
  let p := value i
  let q := value (i+1)
  let base := slots p
  let span := slots q - base
  flag q && decide (2 ≤ p ∧ p ≤ q ∧ slots q ≤ 159000 ∧
    index (i+1) = index i + sliceOdd mask base span)

private def word (n : ℕ) : ℕ := (witnesses[n/16]! >>> (40*(n%16))) % 1099511627776
private def first (n : ℕ) := word n % 1024
private def second (n : ℕ) := (word n >>> 10) % 1024
private def third (n : ℕ) := (word n >>> 20) % 1024
private def exponent (n : ℕ) := word n >>> 30
private def witness (n : ℕ) := index (first n)

private def rowOK (n : ℕ) : Bool :=
  let m := witness n
  (flag (value (first n) + 2) && flag (value (third n) + 2)) &&
    decide (first n ≤ 705 ∧ second n ≤ 705 ∧ third n ≤ 705 ∧
      0 < m ∧ m < n ∧ index (second n) = n-m ∧ index (third n) = value (second n) ∧
      2^(exponent n) ≤ (3*n)^16 ∧ m^2 * 16000^2 < 4*n*(693*exponent n)^2)

private def valid (i : ℕ) : Bool :=
  (if i < 705 then rankStep i else true) &&
    (if 3 ≤ i ∧ i ≤ 3000 then rowOK i else true)

private theorem block_0 : ∀ j : Fin 64, valid (0*64+j.val) = true := by decide +kernel
private theorem block_1 : ∀ j : Fin 64, valid (1*64+j.val) = true := by decide +kernel
private theorem block_2 : ∀ j : Fin 64, valid (2*64+j.val) = true := by decide +kernel
private theorem block_3 : ∀ j : Fin 64, valid (3*64+j.val) = true := by decide +kernel
private theorem block_4 : ∀ j : Fin 64, valid (4*64+j.val) = true := by decide +kernel
private theorem block_5 : ∀ j : Fin 64, valid (5*64+j.val) = true := by decide +kernel
private theorem block_6 : ∀ j : Fin 64, valid (6*64+j.val) = true := by decide +kernel
private theorem block_7 : ∀ j : Fin 64, valid (7*64+j.val) = true := by decide +kernel
private theorem block_8 : ∀ j : Fin 64, valid (8*64+j.val) = true := by decide +kernel
private theorem block_9 : ∀ j : Fin 64, valid (9*64+j.val) = true := by decide +kernel
private theorem block_10 : ∀ j : Fin 64, valid (10*64+j.val) = true := by decide +kernel
private theorem block_11 : ∀ j : Fin 64, valid (11*64+j.val) = true := by decide +kernel
private theorem block_12 : ∀ j : Fin 64, valid (12*64+j.val) = true := by decide +kernel
private theorem block_13 : ∀ j : Fin 64, valid (13*64+j.val) = true := by decide +kernel
private theorem block_14 : ∀ j : Fin 64, valid (14*64+j.val) = true := by decide +kernel
private theorem block_15 : ∀ j : Fin 64, valid (15*64+j.val) = true := by decide +kernel
private theorem block_16 : ∀ j : Fin 64, valid (16*64+j.val) = true := by decide +kernel
private theorem block_17 : ∀ j : Fin 64, valid (17*64+j.val) = true := by decide +kernel
private theorem block_18 : ∀ j : Fin 64, valid (18*64+j.val) = true := by decide +kernel
private theorem block_19 : ∀ j : Fin 64, valid (19*64+j.val) = true := by decide +kernel
private theorem block_20 : ∀ j : Fin 64, valid (20*64+j.val) = true := by decide +kernel
private theorem block_21 : ∀ j : Fin 64, valid (21*64+j.val) = true := by decide +kernel
private theorem block_22 : ∀ j : Fin 64, valid (22*64+j.val) = true := by decide +kernel
private theorem block_23 : ∀ j : Fin 64, valid (23*64+j.val) = true := by decide +kernel
private theorem block_24 : ∀ j : Fin 64, valid (24*64+j.val) = true := by decide +kernel
private theorem block_25 : ∀ j : Fin 64, valid (25*64+j.val) = true := by decide +kernel
private theorem block_26 : ∀ j : Fin 64, valid (26*64+j.val) = true := by decide +kernel
private theorem block_27 : ∀ j : Fin 64, valid (27*64+j.val) = true := by decide +kernel
private theorem block_28 : ∀ j : Fin 64, valid (28*64+j.val) = true := by decide +kernel
private theorem block_29 : ∀ j : Fin 64, valid (29*64+j.val) = true := by decide +kernel
private theorem block_30 : ∀ j : Fin 64, valid (30*64+j.val) = true := by decide +kernel
private theorem block_31 : ∀ j : Fin 64, valid (31*64+j.val) = true := by decide +kernel
private theorem block_32 : ∀ j : Fin 64, valid (32*64+j.val) = true := by decide +kernel
private theorem block_33 : ∀ j : Fin 64, valid (33*64+j.val) = true := by decide +kernel
private theorem block_34 : ∀ j : Fin 64, valid (34*64+j.val) = true := by decide +kernel
private theorem block_35 : ∀ j : Fin 64, valid (35*64+j.val) = true := by decide +kernel
private theorem block_36 : ∀ j : Fin 64, valid (36*64+j.val) = true := by decide +kernel
private theorem block_37 : ∀ j : Fin 64, valid (37*64+j.val) = true := by decide +kernel
private theorem block_38 : ∀ j : Fin 64, valid (38*64+j.val) = true := by decide +kernel
private theorem block_39 : ∀ j : Fin 64, valid (39*64+j.val) = true := by decide +kernel
private theorem block_40 : ∀ j : Fin 64, valid (40*64+j.val) = true := by decide +kernel
private theorem block_41 : ∀ j : Fin 64, valid (41*64+j.val) = true := by decide +kernel
private theorem block_42 : ∀ j : Fin 64, valid (42*64+j.val) = true := by decide +kernel
private theorem block_43 : ∀ j : Fin 64, valid (43*64+j.val) = true := by decide +kernel
private theorem block_44 : ∀ j : Fin 64, valid (44*64+j.val) = true := by decide +kernel
private theorem block_45 : ∀ j : Fin 64, valid (45*64+j.val) = true := by decide +kernel
private theorem block_46 : ∀ j : Fin 64, valid (46*64+j.val) = true := by decide +kernel
private theorem block_47 : ∀ j : Fin 64, valid (47*64+j.val) = true := by decide +kernel
private theorem chunks : ∀ a : Fin 48, ∀ i : Fin 64,
    valid (a.val * 64 + i.val) = true := by
  intro a
  fin_cases a
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30
  · exact block_31
  · exact block_32
  · exact block_33
  · exact block_34
  · exact block_35
  · exact block_36
  · exact block_37
  · exact block_38
  · exact block_39
  · exact block_40
  · exact block_41
  · exact block_42
  · exact block_43
  · exact block_44
  · exact block_45
  · exact block_46
  · exact block_47

private theorem valid_at (n : ℕ) (hn : n ≤ 3000) : valid n = true := by
  let a : Fin 48 := ⟨n / 64, by omega⟩
  let i : Fin 64 := ⟨n % 64, Nat.mod_lt _ (by decide)⟩
  have h := chunks a i
  change valid (n / 64 * 64 + n % 64) = true at h
  simpa only [show n / 64 * 64 + n % 64 = n by omega] using h


private theorem count_irrel (P : ℕ → Prop) (k : ℕ) {d₁ d₂ : DecidablePred P} :
    @Nat.count P d₁ k = @Nat.count P d₂ k := by
  rw [Subsingleton.elim d₁ d₂]

private theorem rank_correct (t : ℕ) (ht : t ≤ 705) :
    (value t).Prime ∧ (value t).primeCounting = index t := by
  induction t with
  | zero => decide +kernel
  | succ i ih =>
    have hv := valid_at i (by omega)
    simp only [valid, Bool.and_eq_true, if_pos (show i < 705 by omega)] at hv
    have hr := hv.1
    simp only [rankStep, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hq, hp2, hpq, hlim, he⟩ := hr
    obtain ⟨_, hprev⟩ := ih (by omega)
    have hs : slots (value i) ≤ slots (value (i+1)) := by unfold slots; omega
    have hid : slots (value i) + (slots (value (i+1)) - slots (value i)) ≤ 159000 := by omega
    have hh := sliceOdd_exact primes_prime primes_complete (base:=0) (markDepth:=18)
      (show 159000 < 2^18 by decide) (by decide) hid
    rw [← mask_eq] at hh
    simp only [Nat.zero_add] at hh
    have hd := from_two_endpoints hp2 hpq
    change (value (i+1)).primeCounting - (value i).primeCounting = _ at hd
    have hcount := hd.trans ((count_irrel _ _).trans hh.symm)
    have hm := Nat.monotone_primeCounting hpq
    exact ⟨flag_sound hq, by omega⟩

private theorem indexed (t : ℕ) (ht : t ≤ 705) : prime (index t) = value t := by
  obtain ⟨hp,hc⟩ := rank_correct t ht
  rw [Nat.primeCounting_eq_primeCounting'_succ] at hc
  unfold Nat.primeCounting' at hc
  rw [Nat.count_succ, if_pos hp] at hc
  unfold prime
  rw [show index t - 1 = Nat.count Nat.Prime (value t) by omega]
  exact Nat.nth_count hp

private theorem scaled_bound (n m b : ℕ) (hn : 0 < n)
    (hp : 2^b ≤ (3*n)^16) (hs : m^2 * 16000^2 < 4*n*(693*b)^2) :
    (m : ℝ) < Real.sqrt (4*n) * Real.log (3*n) := by
  have hpow : (2:ℝ)^b ≤ (3*(n:ℝ))^16 := by exact_mod_cast hp
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^b) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  have h2 : (693:ℝ)/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : (693*(b:ℝ))/16000 ≤ Real.log (3*n) := by
    have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (b:ℝ) by positivity)
    norm_num at hl
    linarith
  have hsq : (m:ℝ)^2 * 16000^2 < 4*(n:ℝ)*(693*(b:ℝ))^2 := by exact_mod_cast hs
  have hrt := Real.sq_sqrt (show 0 ≤ 4*(n:ℝ) by positivity)
  have heq : (Real.sqrt (4*(n:ℝ)) * (693*b/16000))^2 =
      (4*(n:ℝ))*(693*b)^2/16000^2 := by
    rw [mul_pow, div_pow, hrt]
    ring
  have hlt : (m:ℝ) < Real.sqrt (4*(n:ℝ))*(693*b/16000) := by
    by_contra! hc
    have hsq' := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt (4*(n:ℝ))*(693*b/16000)) hc 2
    rw [heq] at hsq'
    linarith
  exact hlt.trans_le (mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _))

end IteratedTwinWitness

open IteratedTwinWitness OMA.S_oeis_a237259

theorem OMA.solution : OMA.R_oeis_a237259_R1.H1 := by
  intro n hn hn'
  have he : Real.sqrt (4 * (n:ℝ)) = 2 * Real.sqrt n := by
    rw [Real.sqrt_mul (by norm_num)]
    norm_num
  rw [← he]
  by_cases hsmall : n ≤ 2
  · have ha : a n ≤ n := by
      unfold a
      by_cases h : ({m : ℕ | 0 < m ∧ m < n ∧ (prime m + 2).Prime ∧
        (prime (prime (n-m)) + 2).Prime} : Set ℕ).Nonempty
      · exact (Nat.sInf_mem h).2.1.le
      · rw [Set.not_nonempty_iff_eq_empty.mp h]; simp
    have hl : 1 < Real.log (3*n) := by
      have h₃ : (3:ℝ) ≤ 3*n := by exact_mod_cast (show 3 ≤ 3*n by omega)
      exact (show 1 < Real.log 3 by linarith [Real.log_three_gt_d9]).trans_le
        (Real.log_le_log (by norm_num) h₃)
    have hr : (n:ℝ) ≤ Real.sqrt (4*n) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (show n^2 ≤ 4*n by interval_cases n <;> decide)
    calc (a n:ℝ) ≤ n := by exact_mod_cast ha
      _ ≤ Real.sqrt (4*n) := hr
      _ < Real.sqrt (4*n) * Real.log (3*n) := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hl
          (Real.sqrt_pos.2 (show 0 < 4*(n:ℝ) by positivity))

  · have hv := valid_at n hn'
    simp only [valid, Bool.and_eq_true] at hv
    have h := hv.2
    simp only [if_pos (show 3 ≤ n ∧ n ≤ 3000 by omega), rowOK, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hpp,hpq⟩,hfirst,hsecond,hthird,hm1,hmn,hk₂,hk₃,hlog,hsq⟩ := h
    have hgood : a n ≤ witness n := by
      apply Nat.sInf_le
      refine ⟨hm1,hmn,?_,?_⟩
      · change (prime (index (first n)) + 2).Prime
        rw [indexed (first n) hfirst]
        exact flag_sound hpp
      · rw [← hk₂, indexed (second n) hsecond, ← hk₃, indexed (third n) hthird]
        exact flag_sound hpq
    exact (show (a n:ℝ) ≤ witness n by exact_mod_cast hgood).trans_lt
      (scaled_bound n (witness n) (exponent n) hn hlog hsq)
