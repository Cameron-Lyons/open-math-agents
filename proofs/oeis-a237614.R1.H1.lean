import OMAReductions.R_oeis_a237614_R1

/-! A segmented sieve certifies exact odd-prime counts at the endpoints in the witness table. The packed-count lemmas are adapted from the merged proof for OeisA238568.conjecture_5.R1.H1. -/

namespace OMA.PackedConvolution

open Finset

def pack (base count : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range count, f i * base^i

theorem pack_succ (base count : ℕ) (f : ℕ → ℕ) :
    pack base (count+1) f = f 0 + base * pack base count (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', add_comm, Finset.mul_sum]
  simp only [pow_zero, mul_one, add_right_inj]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']
  ring

theorem digit_pack {base count i : ℕ} (f : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ j < count, f j < base) (hi : i < count) :
    pack base count f / base^i % base = f i := by
  induction count generalizing f i with
  | zero => omega
  | succ count ih =>
    rw [pack_succ]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (bound 0 (by omega))
    | succ i =>
      have hzero : f 0 / base = 0 := Nat.div_eq_of_lt (bound 0 (by omega))
      rw [pow_succ' base i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ positive,
        hzero, Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => bound (j+1) (by omega)) (by omega)

def convolution (m n : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range m, ∑ j ∈ range n, if k = i+j then f i*g j else 0

theorem pack_mul (base m n : ℕ) (f g : ℕ → ℕ) :
    pack base m f * pack base n g = pack base (m+n) (convolution m n f g) := by
  unfold pack convolution
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    ∑ i ∈ range m, ∑ j ∈ range n, (f i*base^i)*(g j*base^j) =
        ∑ i ∈ range m, ∑ j ∈ range n, ∑ k ∈ range (m+n),
          (if k=i+j then f i*g j else 0)*base^k := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have ht : i+j ∈ range (m+n) := by
        have := mem_range.mp hi
        have := mem_range.mp hj
        rw [mem_range]
        omega
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos ht, pow_add]
      ring
    _ = ∑ i ∈ range m, ∑ k ∈ range (m+n), ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k ∈ range (m+n), ∑ i ∈ range m, ∑ j ∈ range n,
        (if k=i+j then f i*g j else 0)*base^k := Finset.sum_comm
    _ = ∑ k ∈ range (m+n),
        (∑ i ∈ range m, ∑ j ∈ range n, if k=i+j then f i*g j else 0)*base^k := by
      simp_rw [Finset.sum_mul]

theorem digit_mul {base m n k : ℕ} (f g : ℕ → ℕ) (positive : 0 < base)
    (bound : ∀ j < m+n, convolution m n f g j < base) (hi : k < m+n) :
    pack base m f * pack base n g / base^k % base = convolution m n f g k := by
  rw [pack_mul]
  exact digit_pack _ positive bound hi


theorem pack_lt_pow {base count : ℕ} (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < base) :
    pack base count f < base^count := by
  induction count generalizing f with
  | zero => simp [pack]
  | succ count ih =>
    rw [pack_succ]
    let rest := pack base count (fun i => f (i+1))
    have tail : rest < base^count := ih _ (fun i hi => bound _ (by omega))
    have head : f 0 < base := bound 0 (by omega)
    change f 0 + base * rest < base^(count+1)
    calc
      _ < base + base*rest := Nat.add_lt_add_right head _
      _ = base*(rest+1) := by ring
      _ ≤ base*base^count := Nat.mul_le_mul_left _ (by omega)
      _ = base^(count+1) := (pow_succ' base count).symm

theorem pack_bit_in_lane (width count : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i < count, f i < 2^width) {i bit : ℕ} (hi : i < count) (hb : bit < width) :
    (pack (2^width) count f).testBit (width*i+bit) = (f i).testBit bit := by
  let word := pack (2^width) count f
  calc
    word.testBit (width*i+bit) = (word / 2^(width*i)).testBit bit := by
      simpa only [Nat.add_comm] using (Nat.testBit_div_two_pow (n := width*i) word bit).symm
    _ = ((word / (2^width)^i)%2^width).testBit bit := by
      rw [Nat.pow_mul, Nat.testBit_mod_two_pow]
      simp [hb]
    _ = (f i).testBit bit := by
      rw [show word / (2^width)^i % 2^width = f i from digit_pack f (by positivity) bound hi]

theorem pack_testBit (width count : ℕ) (f : ℕ → ℕ)
    (widthPos : 0 < width) (bound : ∀ i < count, f i < 2^width) (j : ℕ) :
    (pack (2^width) count f).testBit j =
      if j/width<count then (f (j/width)).testBit (j%width) else false := by
  have address : width*(j/width)+j%width = j := by
    simpa [Nat.add_comm] using Nat.mod_add_div j width
  by_cases inside : j/width < count
  · rw [if_pos inside]
    calc
      _ = (pack (2^width) count f).testBit (width*(j/width)+j%width) :=
        congrArg (fun b => (pack (2^width) count f).testBit b) address.symm
      _ = _ := pack_bit_in_lane width count f bound inside (Nat.mod_lt _ widthPos)
  · rw [if_neg inside]
    have pos : width*count ≤ j := (Nat.mul_le_mul_left width (Nat.le_of_not_gt inside)).trans
      (by omega)
    apply Nat.testBit_lt_two_pow
    calc
      pack (2^width) count f < (2^width)^count := pack_lt_pow _ bound
      _ = 2^(width*count) := Nat.pow_mul 2 width count |>.symm
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pos

end OMA.PackedConvolution

namespace OMA.SquareCountPilot

def repeatedBits (stride count : ℕ) : ℕ :=
  match count with
  | 0 => 0
  | 1 => 1
  | 2 => 1 + (1 <<< stride)
  | 3 => 1 + (1 <<< stride) + (1 <<< (2 * stride))
  | m + 4 => ((1 <<< (stride * (m + 4))) - 1) / ((1 <<< stride) - 1)


open Finset

theorem repeatedBits_eq_sum {stride : ℕ} (positive : 0 < stride) (count : ℕ) :
    repeatedBits stride count = ∑ i ∈ range count, 2^(stride*i) := by
  match count with
  | 0 => simp [repeatedBits]
  | 1 => simp [repeatedBits]
  | 2 => simp [repeatedBits, sum_range_succ, Nat.shiftLeft_eq]
  | 3 => simp [repeatedBits, sum_range_succ, Nat.shiftLeft_eq, Nat.mul_comm stride 2]
  | n + 4 =>
    have hb : 2 ≤ 2 ^ stride := Nat.one_lt_two_pow (Nat.ne_of_gt positive)
    simp only [repeatedBits, Nat.shiftLeft_eq, one_mul]
    rw [pow_mul, ← Nat.geomSum_eq hb]
    simp only [pow_mul]

private theorem geometric_lt {stride : ℕ} (positive : 0 < stride) (count : ℕ) :
    (∑ i ∈ range count, 2^(stride*i)) < 2^(stride*count) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    calc
      (∑ i ∈ range count, 2^(stride*i)) + 2^(stride*count) < 2^(stride*count)*2 := by omega
      _ ≤ 2^(stride*count)*2^stride := Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (Nat.ne_of_gt positive))

private theorem testBit_geometric {stride : ℕ} (positive : 0 < stride) (count index : ℕ) :
    (∑ i ∈ range count, 2^(stride*i)).testBit index = true ↔
      ∃ i < count, stride*i = index := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ, Nat.add_comm]
    rw [← Nat.mul_one (2^(stride*count)),
      Nat.testBit_two_pow_mul_add 1 (geometric_lt positive count)]
    by_cases before : index < stride*count
    · rw [if_pos before, ih]
      constructor
      · rintro ⟨i, hi, eq⟩
        exact ⟨i, by omega, eq⟩
      · rintro ⟨i, hi, eq⟩
        refine ⟨i, ?_, eq⟩
        by_contra! ge
        exact (Nat.not_lt_of_ge (eq ▸ Nat.mul_le_mul_left stride ge)) before
    · rw [if_neg before, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · intro diff
        exact ⟨count, Nat.lt_succ_self _, by omega⟩
      · rintro ⟨i, hi, eq⟩
        by_contra! diff
        have bound := Nat.mul_le_mul_left stride (show i ≤ count by omega)
        omega

theorem testBit_repeatedBits {stride : ℕ} (positive : 0 < stride) (count index : ℕ) :
    (repeatedBits stride count).testBit index = true ↔ ∃ i < count, stride*i = index := by
  rw [repeatedBits_eq_sum positive]
  exact testBit_geometric positive count index

end OMA.SquareCountPilot

namespace OMA.PrimeProgression

abbrev Bit (word i : ℕ) := word.testBit i = true

def repeatMarks (p _depth k : ℕ) : ℕ :=
  if p=0 then if k=0 then 0 else 1 else OMA.SquareCountPilot.repeatedBits p k

private theorem or_bit {a b i : ℕ} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by simp [Bit]

private theorem shift_bit {a s i : ℕ} : Bit (a <<< s) i ↔ s ≤ i ∧ Bit a (i-s) := by simp [Bit]

private theorem one_mark {s i : ℕ} : Bit (1 <<< s) i ↔ i = s := by
  rw [shift_bit]
  by_cases h : s ≤ i
  · simp only [h, true_and, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  · simp [h]
    omega

theorem repeatMarks_bit (p d k i : ℕ) (_hk : k < 2^d) :
    Bit (repeatMarks p d k) i ↔ ∃ j < k, i = p*j := by
  by_cases hp : p=0
  · subst p
    by_cases hz : k=0
    · subst k
      simp [repeatMarks, Bit]
    · simp [repeatMarks, hz, Bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
      intro hi
      exact ⟨0, by omega⟩
  · simpa only [repeatMarks, if_neg hp, Bit, eq_comm] using
      (OMA.SquareCountPilot.testBit_repeatedBits (by omega : 0<p) k i)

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

namespace OMA.PrimeProgression

def checkedComposite (ps : List ℕ) (depth base width : ℕ) : ℕ :=
  ps.foldl (fun mask p => mask ||| primeMarks p depth base width)
    (if base=0 then 1 else 0)

theorem checkedComposite_eq (ps : List ℕ) (depth base width : ℕ) :
    checkedComposite ps depth base width = composite ps depth base width := by
  unfold checkedComposite composite
  have pure := List.foldl_eq_foldr (f := (· ||| ·))
    (l := ps.map (fun p => primeMarks p depth base width))
    (a := if base=0 then 1 else 0)
  simpa only [List.foldl_map, List.foldr_map] using pure

end OMA.PrimeProgression

namespace OMA.PrimeProgression

def fastOffset (p base : ℕ) : ℕ :=
  let first := p*p/2
  let start := max base first
  (start-base)+(p-(start-first)%p)%p

private theorem ceil_mul (p x : ℕ) (hp : 0<p) :
    p*((x+(p-1))/p) = x+(p-x%p)%p := by
  let q := x/p
  let r := x%p
  have divided : r+p*q=x := Nat.mod_add_div x p
  have hr : r<p := Nat.mod_lt _ hp
  have shape : x+(p-1) = p*q+(r+(p-1)) := by omega
  rw [shape,Nat.mul_add_div hp]
  change p*(q+(r+(p-1))/p)=x+(p-r)%p
  by_cases hz : r=0
  · rw [hz, zero_add, Nat.div_eq_of_lt (by omega : p-1<p), add_zero,
      Nat.sub_zero, Nat.mod_self, add_zero]
    omega
  · have hlow : 1 ≤ (r+(p-1))/p :=
      (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hhigh : (r+(p-1))/p < 2 :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have he : (r+(p-1))/p = 1 := by omega
    rw [he, Nat.mul_succ, Nat.mod_eq_of_lt (by omega : p-r<p)]
    omega

private theorem fastOffset_eq {p : ℕ} (hp : 0<p) (base : ℕ) :
    fastOffset p base = firstOffset p base := by
  unfold fastOffset firstOffset
  rw [ceil_mul _ _ hp]
  let first := p*p/2
  change max base first-base+(p-(max base first-first)%p)%p =
    first+(base-first+(p-(base-first)%p)%p)-base
  by_cases h : base ≤ first
  · rw [max_eq_right h, Nat.sub_eq_zero_of_le h]
    simp
  · rw [max_eq_left (by omega : first ≤ base)]
    omega

def strike (base width acc p : ℕ) : ℕ :=
  let offset := fastOffset p base
  if offset < width then
    let marks := OMA.SquareCountPilot.repeatedBits p (1+(width-1-offset)/p) <<< offset
    acc ||| marks
  else acc

private theorem strike_eq {p : ℕ} (hp : 0 < p) (depth base width acc : ℕ) :
    strike base width acc p = acc ||| primeMarks p depth base width := by
  unfold strike primeMarks
  rw [fastOffset_eq hp]
  by_cases h : firstOffset p base < width
  · simp [h, repeatMarks, Nat.ne_of_gt hp]
  · simp [h]

def fastComposite (ps : List ℕ) (base width : ℕ) : ℕ :=
  ps.foldl (strike base width) (if base=0 then 1 else 0)

private theorem strike_fold_eq {ps : List ℕ} (positive : ∀ p ∈ ps, 0<p)
    (depth base width acc : ℕ) :
    ps.foldl (strike base width) acc =
      ps.foldl (fun word p => word ||| primeMarks p depth base width) acc := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.foldl_cons]
    rw [strike_eq (positive p (by simp)) depth]
    exact ih (fun q hq => positive q (List.mem_cons_of_mem _ hq)) _

theorem fastComposite_eq {ps : List ℕ} (positive : ∀ p ∈ ps, 0<p)
    (depth base width : ℕ) :
    fastComposite ps base width = composite ps depth base width := by
  unfold fastComposite
  rw [strike_fold_eq positive depth]
  exact checkedComposite_eq ps depth base width

end OMA.PrimeProgression

namespace OMA.PackedConvolution

open Finset

private theorem pack_bitwise (width count : ℕ) (op : Bool → Bool → Bool)
    (opZero : op false false = false) (f g : ℕ → ℕ) (positive : 0 < width)
    (hf : ∀ i < count, f i < 2^width) (hg : ∀ i < count, g i < 2^width) :
    Nat.bitwise op (pack (2^width) count f) (pack (2^width) count g) =
      pack (2^width) count (fun i => Nat.bitwise op (f i) (g i)) := by
  have hfg : ∀ i < count, Nat.bitwise op (f i) (g i) < 2^width :=
    fun i hi => Nat.bitwise_lt_two_pow (hf i hi) (hg i hi)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_bitwise opZero, pack_testBit _ _ _ positive hf,
    pack_testBit _ _ _ positive hg, pack_testBit _ _ _ positive hfg]
  by_cases h : j/width < count
  · simp [h,Nat.testBit_bitwise opZero]
  · simp [h,opZero]

private theorem pack_and (width count : ℕ) (f g : ℕ → ℕ) (positive : 0 < width)
    (hf : ∀ i < count, f i < 2^width) (hg : ∀ i < count, g i < 2^width) :
    (pack (2^width) count f) &&& (pack (2^width) count g) =
      pack (2^width) count (fun i => f i &&& g i) :=
  pack_bitwise width count Bool.and rfl f g positive hf hg

private theorem pack_or (width count : ℕ) (f g : ℕ → ℕ) (positive : 0 < width)
    (hf : ∀ i < count, f i < 2^width) (hg : ∀ i < count, g i < 2^width) :
    (pack (2^width) count f) ||| (pack (2^width) count g) =
      pack (2^width) count (fun i => f i ||| g i) :=
  pack_bitwise width count Bool.or rfl f g positive hf hg

theorem pack_shiftLeft (base count shift : ℕ) (f : ℕ → ℕ) :
    (pack base count f) <<< shift = pack base count (fun i => f i <<< shift) := by
  simp only [pack,Nat.shiftLeft_eq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem shifted_lt {x old shift cap : ℕ} (hx : x < 2^old) (hcap : old+shift ≤ cap) :
    x <<< shift < 2^cap := by
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2^old*2^shift := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2^(old+shift) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hcap

private theorem high_half {x block : ℕ} (bound : x < 2^(2*block)) :
    x &&& ((2^block-1) <<< block) = (x >>> block) <<< block := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases hb : block ≤ j
  · simp only [hb,decide_true,Bool.true_and,show block+(j-block)=j by omega]
    by_cases hj : j-block < block
    · simp [hj]
    · have hx : x < 2^j := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
      simp [Nat.testBit_lt_two_pow hx]
  · simp [hb]

/-- Regroup the low and high halves of each radix digit as consecutive digits. -/
theorem pack_pairs (base count : ℕ) (low high : ℕ → ℕ) :
    pack (base^2) count (fun i => low i + base*high i) =
      pack base (2*count) (fun i => if i%2=0 then low (i/2) else high (i/2)) := by
  induction count generalizing low high with
  | zero => simp [pack]
  | succ count ih =>
    let pair := fun i : ℕ => if i%2=0 then low (i/2) else high (i/2)
    have hzero : pair 0 = low 0 := by simp [pair]
    have hone : pair (0+1) = high 0 := by simp [pair]
    have shift : (fun i => pair (i+1+1)) =
        (fun i => if i%2=0 then low (i/2+1) else high (i/2+1)) := by
      funext i
      simp only [pair, show (i+1+1)%2=i%2 by omega, show (i+1+1)/2=i/2+1 by omega]
    change pack (base^2) (count+1) (fun i => low i + base*high i) = pack base (2*(count+1)) pair
    rw [show 2*(count+1)=(2*count+1)+1 by omega,
      pack_succ (base^2) count, pack_succ base (2*count+1), pack_succ base (2*count),
      hzero, hone, shift, ← ih (fun i => low (i+1)) (fun i => high (i+1))]
    ring

/-- Expand each pair of adjacent blocks to two separate radix positions. -/
theorem spreadStep_eq_of_mask {lane block groups guard : ℕ} (f : ℕ → ℕ)
    (hlane : 0<lane) (hblock : 0<block) (hf : ∀ i < groups, f i < 2^(2*block))
    (hguard : guard = pack (2^(lane*(2*block))) groups (fun _ => 2^block-1)) :
    let word := pack (2^(lane*(2*block))) groups f
    (word &&& guard) ||| ((word &&& (guard <<< block)) <<< ((lane-1)*block)) =
      pack (2^(lane*block)) (2*groups)
        (fun i => if i%2=0 then f (i/2)%2^block else f (i/2)/2^block) := by
  let w := lane*block
  let width := lane*(2*block)
  let base := (2 : ℕ)^width
  let half := (2 : ℕ)^block
  have hw : block ≤ w := by
    simpa only [one_mul] using Nat.mul_le_mul_right block (show 1 ≤ lane by omega)
  have hwidth : width = 2*w := by dsimp [width,w]; ring
  have len : 0 < width := by dsimp [width]; positivity
  have half_lt : half-1 < half := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have extend : 2*block ≤ width := by rw [hwidth]; omega
  have grow : block+(lane-1)*block=w := by
    dsimp [w]
    rw [Nat.sub_mul,one_mul]
    change block ≤ lane*block at hw
    omega
  have fits : ∀ i < groups, f i < 2^width :=
    fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) extend)
  have maskFits : ∀ _i : ℕ, _i < groups → half-1 < 2^width :=
    fun _ _ => half_lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  have hiMaskFits : ∀ _i : ℕ, _i < groups → (half-1) <<< block < 2^width :=
    fun _ _ => shifted_lt half_lt (by omega)
  let lo := fun i => f i % half
  let hi := fun i => (f i / half) <<< w
  have hlo (i : ℕ) : lo i < 2^w :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hw)
  have hlo' (i : ℕ) (_ : i<groups) : lo i < 2^width :=
    (hlo i).trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  have hhi (i : ℕ) (hin : i<groups) : hi i < 2^width := by
    apply shifted_lt _ (by omega : block+w ≤ width)
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add]
    simpa only [two_mul] using hf i hin
  have lower : (pack base groups f) &&& guard = pack base groups lo := by
    rw [show guard = pack (2^width) groups (fun _ => half-1) from hguard]
    rw [pack_and width groups f (fun _ => half-1) len fits maskFits]
    simp only [lo,half,base,Nat.and_two_pow_sub_one_eq_mod]
  have upper : ((pack base groups f) &&& (guard <<< block)) <<< ((lane-1)*block) = pack base groups hi := by
    rw [show guard = pack (2^width) groups (fun _ => half-1) from hguard,pack_shiftLeft,
      pack_and width groups f (fun _ => (half-1) <<< block) len fits hiMaskFits,pack_shiftLeft]
    unfold pack
    apply Finset.sum_congr rfl
    intro i hmem
    change ((f i &&& ((half-1) <<< block)) <<< ((lane-1)*block))*base^i = hi i*base^i
    rw [show f i &&& ((half-1) <<< block) = (f i >>> block) <<< block from high_half (hf i (mem_range.mp hmem))]
    apply congrArg (fun value => value*base^i)
    simp only [hi,half,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_assoc,← pow_add,grow]
  have both : (pack base groups lo) ||| (pack base groups hi) =
      pack base groups (fun i => lo i + 2^w*(f i / half)) := by
    rw [pack_or width groups lo hi len hlo' hhi]
    unfold pack
    apply Finset.sum_congr rfl
    intro i _
    change (lo i ||| ((f i / half) <<< w))*base^i = (lo i + 2^w*(f i / half))*base^i
    rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (hlo i),Nat.shiftLeft_eq]
    congr 1
    ring
  change ((pack base groups f) &&& guard) |||
      (((pack base groups f) &&& (guard <<< block)) <<< ((lane-1)*block)) = _
  rw [lower,upper,both,show base=(2^w)^2 by dsimp [base]; rw [hwidth,Nat.mul_comm 2 w,Nat.pow_mul]]
  exact pack_pairs (2^w) groups lo (fun i => f i / half)

end OMA.PackedConvolution

namespace OMA.SquareCountPilot

open Finset OMA.PackedConvolution

def spreadStep (lane bits scale word : ℕ) : ℕ :=
  let block := 1 <<< scale
  let groups := 1 <<< (bits - 1 - scale)
  let guard := ((1 <<< block) - 1) * repeatedBits (lane * (2 * block)) groups
  (word &&& guard) ||| ((word &&& (guard <<< block)) <<< ((lane-1)*block))

def spread (lane bits word : ℕ) : ℕ :=
  (List.range bits).reverse.foldl (spreadStep lane bits |> fun step n i => step i n) word

private def rawDigit (source block i : ℕ) : ℕ := source / 2^(block*i) % 2^block

private theorem split_rawDigit (source block i : ℕ) :
    (if i%2=0 then rawDigit source (2*block) (i/2) % 2^block
      else rawDigit source (2*block) (i/2) / 2^block) = rawDigit source block i := by
  have address : block*i = 2*block*(i/2) + block*(i%2) := by
    calc
      block*i = block*(2*(i/2)+i%2) := congrArg (fun n => block*n) (by omega)
      _ = _ := by ring
  have splitPower : (2:ℕ)^(2*block) = 2^block*2^block := by rw [two_mul,pow_add]
  by_cases even : i%2=0
  · rw [if_pos even]
    simp only [even,mul_zero,add_zero] at address
    unfold rawDigit
    rw [address,splitPower,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  · rw [if_neg even]
    have odd : i%2=1 := by omega
    simp only [odd,mul_one] at address
    unfold rawDigit
    rw [splitPower,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_add,address]

private theorem guard_pack (lane block groups : ℕ) (positive : 0 < lane*(2*block)) :
    (2^block-1) * repeatedBits (lane*(2*block)) groups =
      pack (2^(lane*(2*block))) groups (fun _ => 2^block-1) := by
  rw [repeatedBits_eq_sum positive,Finset.mul_sum]
  unfold pack
  simp only [pow_mul]

private theorem spreadStep_eq (lane bits scale source : ℕ) (hlane : 0<lane) :
    spreadStep lane bits scale
      (pack (2^(lane*(2*2^scale))) (2^(bits-1-scale)) (rawDigit source (2*2^scale))) =
      pack (2^(lane*2^scale)) (2*2^(bits-1-scale)) (rawDigit source (2^scale)) := by
  unfold spreadStep
  have powerShift (n : ℕ) : (1 : ℕ) <<< n = 2^n := by simp [Nat.shiftLeft_eq]
  simp only [powerShift]
  let block := (2:ℕ)^scale
  let groups := (2:ℕ)^(bits-1-scale)
  have hp : 0<block := Nat.two_pow_pos _
  have hg := guard_pack lane block groups (by positivity)
  have hf : ∀ i < groups, rawDigit source (2*block) i < 2^(2*block) :=
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)
  change _ = pack (2^(lane*block)) (2*groups) (rawDigit source block)
  refine (spreadStep_eq_of_mask (rawDigit source (2*block)) hlane hp hf hg).trans ?_
  exact congrArg (pack (2^(lane*block)) (2*groups)) (funext (split_rawDigit source block))

private theorem spread_fold (lane bits stages source : ℕ) (hlane : 0<lane) (hstages : stages≤bits) :
    (List.range stages).reverse.foldl (fun word i => spreadStep lane bits i word)
      (pack (2^(lane*2^stages)) (2^(bits-stages)) (rawDigit source (2^stages))) =
      pack (2^lane) (2^bits) (rawDigit source 1) := by
  induction stages with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    have step : spreadStep lane bits i
        (pack (2^(lane*2^(i+1))) (2^(bits-(i+1))) (rawDigit source (2^(i+1)))) =
        pack (2^(lane*2^i)) (2^(bits-i)) (rawDigit source (2^i)) := by
      rw [show (2:ℕ)^(i+1)=2*2^i by exact pow_succ' 2 i,
        show bits-(i+1)=bits-1-i by omega, spreadStep_eq _ _ _ _ hlane]
      rw [show bits-i=(bits-1-i)+1 by omega,pow_succ']
    rw [step]
    exact ih (by omega)

theorem spread_eq_pack (lane bits source : ℕ) (hlane : 0<lane) (hsize : source < 2^(2^bits)) :
    spread lane bits source = pack (2^lane) (2^bits) (fun i => source / 2^i % 2) := by
  have start : source = pack (2^(lane*2^bits)) (2^(bits-bits)) (rawDigit source (2^bits)) := by
    simp [pack,rawDigit,Nat.mod_eq_of_lt hsize]
  unfold spread
  calc
    _ = (List.range bits).reverse.foldl (fun word i => spreadStep lane bits i word)
        (pack (2^(lane*2^bits)) (2^(bits-bits)) (rawDigit source (2^bits))) :=
      congrArg ((List.range bits).reverse.foldl (fun word i => spreadStep lane bits i word)) start
    _ = pack (2^lane) (2^bits) (rawDigit source 1) := spread_fold lane bits bits source hlane le_rfl
    _ = pack (2^lane) (2^bits) (fun i => source / 2^i % 2) :=
      congrArg (pack (2^lane) (2^bits)) (funext (fun i => by simp [rawDigit]))

end OMA.SquareCountPilot

namespace OMA.PackedPrimeCensus

open Finset OMA.PackedConvolution

def bitValue (word i : ℕ) : ℕ := word / 2^i % 2

theorem bitValue_le (word i : ℕ) : bitValue word i ≤ 1 := by
  unfold bitValue
  have := Nat.mod_lt (word / 2^i) (by decide : 0 < 2)
  omega

theorem bitValue_eq (word i : ℕ) : bitValue word i = (word.testBit i).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := bitValue_le word i
  unfold bitValue at *
  rcases Nat.mod_two_eq_zero_or_one (word / 2^i) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem convolve_ones (f : ℕ → ℕ) (m n k : ℕ) :
    OMA.PackedConvolution.convolution m n f (fun _ => 1) k =
      ∑ i ∈ range m, if i ≤ k ∧ k - i < n then f i else 0 := by
  unfold OMA.PackedConvolution.convolution
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ≤ k
  · have eq (j : ℕ) : k = i+j ↔ j = k-i := by omega
    simp_rw [eq, mul_one]
    simp [Finset.sum_ite_eq', Finset.mem_range, hi]
  · have neq (j : ℕ) : ¬ k = i+j := by omega
    simp [hi, neq]

private theorem convolve_ones_bound (word m n k : ℕ) :
    OMA.PackedConvolution.convolution m n (bitValue word) (fun _ => 1) k ≤ m := by
  rw [convolve_ones]
  calc
    _ ≤ ∑ i ∈ range m, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact bitValue_le word i
      · exact Nat.zero_le _
    _ = m := by simp

private theorem convolve_ones_prefix {word m n k : ℕ} (hm : k < m) (hn : k < n) :
    OMA.PackedConvolution.convolution m n (bitValue word) (fun _ => 1) k =
      ∑ i ∈ range (k+1), bitValue word i := by
  rw [convolve_ones]
  calc
    _ = ∑ i ∈ range (k+1), if i ≤ k ∧ k-i < n then bitValue word i else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      rw [Finset.mem_range] at hi
      have hn' : ¬ i ≤ k := by omega
      simp [hn']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ k := by simpa [Finset.mem_range] using hi
      have hb : k-i < n := (Nat.sub_le _ _).trans_lt hn
      simp [hi',hb]

def laneDigit (lane word k : ℕ) : ℕ := word / (2^lane)^k % 2^lane

private theorem laneDigit_zero (lane word : ℕ) :
    laneDigit lane (word <<< lane) 0 = 0 := by
  simp [laneDigit, Nat.shiftLeft_eq]

private theorem laneDigit_succ (lane word k : ℕ) :
    laneDigit lane (word <<< lane) (k+1) = laneDigit lane word k := by
  unfold laneDigit
  rw [Nat.shiftLeft_eq, pow_succ' (2^lane) k, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (Nat.two_pow_pos lane)]

theorem cumulative_digit {lane size width word k : ℕ}
    (hbase : size < 2^lane) (hsize : width ≤ size) (hk : k ≤ width) :
    laneDigit lane
      ((pack (2^lane) size (bitValue word) * pack (2^lane) width (fun _ => 1)) <<< lane) k =
      ∑ j ∈ range k, bitValue word j := by
  cases k with
  | zero => simp [laneDigit_zero]
  | succ k =>
    rw [laneDigit_succ]
    unfold laneDigit
    rw [digit_mul _ _ (Nat.two_pow_pos lane)
      (fun j _ => (convolve_ones_bound word size width j).trans_lt hbase) (by omega)]
    exact convolve_ones_prefix (by omega) (by omega)

private theorem laneDigit_mask (lane word k : ℕ) :
    laneDigit lane word k = (word >>> (lane*k)) &&& ((1 <<< lane)-1) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.pow_mul]
  rfl

theorem laneDigit_and (lane a b k : ℕ) :
    laneDigit lane (a &&& b) k = laneDigit lane a k &&& laneDigit lane b k := by
  simp only [laneDigit_mask]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  cases ha : a.testBit (lane*k+i) <;>
    cases hb : b.testBit (lane*k+i) <;>
    cases hc : (((1 : ℕ) <<< lane)-1).testBit i <;> simp

theorem laneDigit_or (lane a b k : ℕ) :
    laneDigit lane (a ||| b) k = laneDigit lane a k ||| laneDigit lane b k := by
  simp only [laneDigit_mask]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
  cases ha : a.testBit (lane*k+i) <;>
    cases hb : b.testBit (lane*k+i) <;>
    cases hc : (((1 : ℕ) <<< lane)-1).testBit i <;> simp

theorem laneDigit_shift {lane value src dst : ℕ} (hval : value < 2^lane) :
    laneDigit lane (value <<< (lane*src)) dst = if dst=src then value else 0 := by
  rw [laneDigit_mask]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < lane
  · by_cases h : dst = src
    · subst src
      simp [hi, show lane*dst ≤ lane*dst+i by omega, show lane*dst+i-lane*dst=i by omega]
    · rw [if_neg h]
      simp only [hi, decide_true, Bool.and_true, Nat.zero_testBit]
      rcases lt_or_gt_of_ne h with hlt|hgt
      · have hm := Nat.mul_le_mul_left lane (show dst+1 ≤ src by omega)
        rw [Nat.mul_succ] at hm
        simp [show ¬ lane*src ≤ lane*dst+i by omega]
      · have hm := Nat.mul_le_mul_left lane (show src+1 ≤ dst by omega)
        rw [Nat.mul_succ] at hm
        have hb : value < 2^(lane*dst+i-lane*src) :=
          hval.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        simp [Nat.testBit_lt_two_pow hb]
  · have hv : value.testBit i = false := Nat.testBit_lt_two_pow
      (hval.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    by_cases h : dst = src <;> simp [hi,h,hv]

private theorem laneDigit_and_full (lane word k : ℕ) :
    laneDigit lane word k &&& (2^lane-1) = laneDigit lane word k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos lane))

end OMA.PackedPrimeCensus

namespace OMA.PackedPrimeCensus

def selectLanes (lane : ℕ) (value : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | row :: rest => (value row <<< (lane * row.1)) ||| selectLanes lane value rest

private theorem laneDigit_select_absent {lane index : ℕ} (value : ℕ × ℕ → ℕ)
    {rows : List (ℕ × ℕ)} (bounds : ∀ row ∈ rows, value row < 2^lane)
    (absent : index ∉ rows.map Prod.fst) :
    laneDigit lane (selectLanes lane value rows) index = 0 := by
  induction rows with
  | nil => simp [selectLanes, laneDigit]
  | cons head tail ih =>
    have hhead : index ≠ head.1 := fun h => absent (by simp [h])
    have htail : index ∉ tail.map Prod.fst := fun h => absent (by simp [h])
    rw [selectLanes, laneDigit_or, laneDigit_shift (bounds head (by simp)), if_neg hhead,
      ih (fun row hr => bounds row (List.mem_cons_of_mem _ hr)) htail]
    simp

private theorem laneDigit_select {lane : ℕ} (value : ℕ × ℕ → ℕ)
    {rows : List (ℕ × ℕ)} {row : ℕ × ℕ} (member : row ∈ rows)
    (unique : (rows.map Prod.fst).Nodup) (bounds : ∀ q ∈ rows, value q < 2^lane) :
    laneDigit lane (selectLanes lane value rows) row.1 = value row := by
  induction rows with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rw [selectLanes, laneDigit_or, laneDigit_shift (bounds head (by simp))]
    rcases List.mem_cons.mp member with he|ht
    · subst head
      rw [if_pos rfl, laneDigit_select_absent value
        (fun q hq => bounds q (List.mem_cons_of_mem _ hq)) unique.1]
      simp
    · have unequal : row.1 ≠ head.1 := fun ho =>
        unique.1 (ho ▸ List.mem_map.mpr ⟨row,ht,rfl⟩)
      rw [if_neg unequal, ih ht unique.2 (fun q hq => bounds q (List.mem_cons_of_mem _ hq))]
      simp

private def selectors (lane : ℕ) (rows : List (ℕ × ℕ)) : ℕ × ℕ :=
  rows.foldl (fun acc row =>
    let off := lane * row.1
    (acc.1 ||| (((1 <<< lane)-1) <<< off), acc.2 ||| (row.2 <<< off))) (0,0)

private theorem selectors_fold (lane : ℕ) (rows : List (ℕ × ℕ)) (a b : ℕ) :
    rows.foldl (fun acc row =>
      let off := lane * row.1
      (acc.1 ||| (((1 <<< lane)-1) <<< off), acc.2 ||| (row.2 <<< off))) (a,b) =
    (a ||| selectLanes lane (fun _ => (1 <<< lane)-1) rows,
     b ||| selectLanes lane Prod.snd rows) := by
  induction rows generalizing a b with
  | nil => simp [selectLanes]
  | cons row tail ih =>
    rw [List.foldl_cons, ih]
    simp [selectLanes, Nat.or_assoc]

private theorem selectors_spec (lane : ℕ) (rows : List (ℕ × ℕ)) :
    selectors lane rows =
      (selectLanes lane (fun _ => (1 <<< lane)-1) rows, selectLanes lane Prod.snd rows) := by
  unfold selectors
  rw [selectors_fold]
  simp

def matchLanes (lane word : ℕ) (rows : List (ℕ × ℕ)) : Prop :=
  let cuts := selectors lane rows
  (word &&& cuts.1) = cuts.2

instance (lane word : ℕ) (rows : List (ℕ × ℕ)) : Decidable (matchLanes lane word rows) := by
  unfold matchLanes
  infer_instance

theorem matchLanes_sound {lane word : ℕ} {rows : List (ℕ × ℕ)} {row : ℕ × ℕ}
    (member : row ∈ rows) (unique : (rows.map Prod.fst).Nodup)
    (bounds : ∀ q ∈ rows, q.2 < 2^lane) (checked : matchLanes lane word rows) :
    laneDigit lane word row.1 = row.2 := by
  unfold matchLanes at checked
  rw [selectors_spec] at checked
  have eq := congrArg (fun x => laneDigit lane x row.1) checked
  rw [laneDigit_and, laneDigit_select _ member unique (fun _ _ => by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have := Nat.two_pow_pos lane
    omega), laneDigit_select _ member unique bounds, Nat.shiftLeft_eq, Nat.one_mul,
    laneDigit_and_full] at eq
  exact eq

end OMA.PackedPrimeCensus

namespace OMA.PackedPrimeCensus

open Finset
open OMA.PackedConvolution OMA.SquareCountPilot
open OMA.PrimePopulation OMA.PrimeProgression

def laneCounts (lane depth width word : ℕ) : ℕ :=
  (spread lane depth (word &&& ((1 <<< width)-1)) * repeatedBits lane width) <<< lane

private theorem repeatedBits_pack {lane : ℕ} (positive : 0 < lane) (width : ℕ) :
    repeatedBits lane width = pack (2^lane) width (fun _ => 1) := by
  rw [repeatedBits_eq_sum positive]
  unfold pack
  simp [Nat.pow_mul]

theorem laneCounts_sound {lane depth width k : ℕ} (word : ℕ)
    (hpos : 0 < lane) (hwidth : width ≤ 2^depth) (hcap : 2^depth < 2^lane)
    (hk : k ≤ width) :
    laneDigit lane (laneCounts lane depth width word) k = population k word := by
  let cropped := word &&& ((1 <<< width)-1)
  have hl : cropped < 2^(2^depth) := by
    have hsmall : cropped < 2^width := by
      unfold cropped
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact hsmall.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hwidth)
  unfold laneCounts
  rw [spread_eq_pack lane depth cropped hpos hl, repeatedBits_pack hpos]
  change laneDigit lane
    ((pack (2^lane) (2^depth) (bitValue cropped) *
      pack (2^lane) width (fun _ => 1)) <<< lane) k = _
  rw [cumulative_digit (word := cropped) hcap hwidth hk]
  unfold population
  apply Finset.sum_congr rfl
  intro j hj
  have hinside : j < width := (Finset.mem_range.mp hj).trans_le hk
  rw [bitValue_eq]
  simp [cropped, Nat.shiftLeft_eq, hinside]

end OMA.PackedPrimeCensus

namespace OMA.PrimeCountSums

open OMA.PrimePopulation OMA.PrimeProgression OMA.PackedPrimeCensus

def rowSlot (record : ℕ) : ℕ := record % 2^24

def rowCount (record : ℕ) : ℕ := record / 2^24

def packedEvent (data i : ℕ) : ℕ := (data >>> (45*i)) % 2^45

private def rankEntry (base anchor data i : ℕ) : ℕ × ℕ :=
  let row := packedEvent data i
  let offset := rowSlot row-base
  (offset, offset-(rowCount row-anchor))

private def rankRows (base anchor data length : ℕ) : List (ℕ × ℕ) :=
  (List.range length).map (rankEntry base anchor data)

private def increasingTail : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b::rest => decide (a<b) && increasingTail b rest

private theorem increasingTail_sound {a : ℕ} {items : List ℕ} (ok : increasingTail a items = true) :
    List.Pairwise (· < ·) (a::items) := by
  induction items generalizing a with
  | nil => simp
  | cons b rest ih =>
    simp only [increasingTail,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    have tail := ih ok.2
    refine List.pairwise_cons.mpr ⟨?_,tail⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ok.1
    · exact ok.1.trans ((List.pairwise_cons.mp tail).1 j hj)

private def increasing : List ℕ → Bool
  | [] => true
  | a::items => increasingTail a items

private theorem increasing_nodup {items : List ℕ} (ok : increasing items = true) : items.Nodup := by
  cases items with
  | nil => simp
  | cons a items => exact (increasingTail_sound ok).imp (fun h => ne_of_lt h)

private def rankGuard (lane base width anchor data i : ℕ) : Prop :=
  let row := packedEvent data i
  let offset := rowSlot row-base
  base ≤ rowSlot row ∧ offset ≤ width ∧ anchor ≤ rowCount row ∧
    rowCount row-anchor ≤ offset ∧ (rankEntry base anchor data i).2 < 2^lane

private instance (lane base width anchor data i : ℕ) : Decidable (rankGuard lane base width anchor data i) := by
  unfold rankGuard
  infer_instance

def fastPage (ps : List ℕ) (lane depth base width anchor data length : ℕ) : Prop :=
  let rows := rankRows base anchor data length
  increasing (rows.map Prod.fst) = true ∧
    (List.range length).all (fun i => decide (rankGuard lane base width anchor data i)) = true ∧
    matchLanes lane (laneCounts lane depth width (fastComposite ps base width)) rows

instance (ps : List ℕ) (lane depth base width anchor data length : ℕ) :
    Decidable (fastPage ps lane depth base width anchor data length) := by
  unfold fastPage
  infer_instance

theorem fastPage_sound {ps : List ℕ} {bound lane depth base width anchor data length : ℕ}
    (roster : ∀ p ∈ ps, p.Prime ∧ p%2=1)
    (complete : ∀ p ≤ bound, p.Prime → p%2=1 → p ∈ ps)
    (hwidth : width < 2^depth) (hlane : 0 < lane) (hdepth : 2^depth < 2^lane)
    (hcap : 2*(base+width) ≤ (bound+1)^2) (hrank : oddCount base = anchor)
    (valid : fastPage ps lane depth base width anchor data length) :
    ∀ i < length, oddCount (rowSlot (packedEvent data i)) = rowCount (packedEvent data i) := by
  intro i hi
  let row := packedEvent data i
  let slots := rowSlot row
  let count := rowCount row
  let offset := slots-base
  let word := OMA.PrimeProgression.composite ps depth base width
  obtain ⟨ascending,checks,same⟩ := valid
  have unique := increasing_nodup ascending
  have guard (j : ℕ) (hj : j < length) : rankGuard lane base width anchor data j :=
    of_decide_eq_true (List.all_eq_true.mp checks j (List.mem_range.mpr hj))
  obtain ⟨above,hfit,hadjust,hentry,_⟩ := guard i hi
  change base ≤ slots at above
  change offset ≤ width at hfit
  change anchor ≤ count at hadjust
  change count-anchor ≤ offset at hentry
  have member : rankEntry base anchor data i ∈ rankRows base anchor data length :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have fit (q : ℕ × ℕ) (hq : q ∈ rankRows base anchor data length) : q.2 < 2^lane := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact (guard j (List.mem_range.mp hj)).2.2.2.2
  have hvalue := matchLanes_sound member unique fit same
  have hcounts := laneCounts_sound (fastComposite ps base width) hlane hwidth.le hdepth hfit
  change laneDigit lane (laneCounts lane depth width (fastComposite ps base width)) offset =
    offset-(count-anchor) at hvalue
  have pop : population offset word = offset-(count-anchor) := by
    have h := hcounts.symm.trans hvalue
    rw [fastComposite_eq (fun p hp => (roster p hp).1.pos) depth base width] at h
    exact h
  have hlocal := sliceOdd_exact roster complete hwidth hcap (left:=0) (span:=offset) (by simpa using hfit)
  simp only [Nat.add_zero] at hlocal
  have hslice : sliceOdd word 0 offset = offset-population offset word := by
    unfold sliceOdd
    rw [Nat.shiftRight_zero,prefixPop_exact (depth_bound offset)]
  have hadd : oddCount slots = oddCount base + Nat.count (fun i => (2*(base+i)+1).Prime) offset := by
    unfold oddCount
    conv_lhs => rw [show slots=base+offset by dsimp [offset]; omega]
    rw [Nat.count_add]
  change oddCount slots = count
  rw [hadd,← hlocal,hslice,pop,hrank]
  omega

end OMA.PrimeCountSums

namespace OMA.PrimeCountSums

open OMA.PrimePopulation

private def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem roster_eq : primes = OMA.PrimeSieveBase.smallPrimes 2501 50 := by decide +kernel

private theorem roster_prime : ∀ p ∈ primes, p.Prime ∧ p%2=1 := by
  intro p hp
  rw [roster_eq] at hp
  exact ⟨OMA.PrimeSieveBase.prime_of_mem_smallPrimes (by decide) hp,
    by unfold OMA.PrimeSieveBase.smallPrimes OMA.PrimeSieveBase.checks at hp
       simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hp
       exact hp.2.1.2⟩

private theorem roster_complete : ∀ p ≤ 2501, p.Prime → p%2=1 → p ∈ primes := by
  rw [roster_eq]
  intro p hp hprime hodd
  exact OMA.PrimeSieveBase.mem_smallPrimes hp hprime hodd

private def pageSize : ℕ := 64

private def GoodPage (data : ℕ) : Prop :=
  ∀ i < pageSize, oddCount (rowSlot (packedEvent data i)) = rowCount (packedEvent data i)

private theorem padded_page {data length : ℕ} (fit : data < 2^(45*length))
    (good : ∀ i < length, oddCount (rowSlot (packedEvent data i)) = rowCount (packedEvent data i)) :
    GoodPage data := by
  intro i _
  by_cases hi : i < length
  · exact good i hi
  · have waste : data / 2^(45*i) = 0 := by
      apply Nat.div_eq_of_lt
      exact fit.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 45 (by omega)))
    simp [packedEvent,Nat.shiftRight_eq_div_pow,waste,rowSlot,rowCount,oddCount]

private theorem cons_good_page {page : ℕ} {pages : List ℕ} (head : GoodPage page)
    (tail : ∀ q ∈ pages, GoodPage q) : ∀ q ∈ page::pages, GoodPage q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · exact head
  · exact tail q hq

private theorem lookup_good_page {pages : List ℕ} (valid : ∀ q ∈ pages, GoodPage q) (i : ℕ) :
    GoodPage (pages.getD i 0) := by
  induction pages generalizing i with
  | nil => exact padded_page (length:=0) (data:=0) (by decide) (by omega)
  | cons page pages ih =>
    cases i with
    | zero => exact valid page (by simp)
    | succ i => exact ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)) i

private def eventAt (pages : List ℕ) (i : ℕ) : ℕ :=
  packedEvent (pages.getD (i/pageSize) 0) (i%pageSize)

private theorem eventAt_sound {pages : List ℕ} (valid : ∀ q ∈ pages, GoodPage q) (i : ℕ) :
    oddCount (rowSlot (eventAt pages i)) = rowCount (eventAt pages i) :=
  lookup_good_page valid (i/pageSize) (i%pageSize) (Nat.mod_lt _ (by decide))

private def GoodWitness (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < Nat.nth Nat.Prime (n-1) ∧ n ∣ (k*n).primeCounting

private def checkWitness (pages : List ℕ) (n row : ℕ) : Bool :=
  let k := row % 8192
  let left := eventAt pages (row / 8192 % 8192)
  let right := eventAt pages (row / 2^26 % 8192)
  let quotient := row / 2^39
  decide (2 ≤ n ∧ 0 < k ∧ rowSlot left = (k+1)/2 ∧ rowCount left+1 < n ∧
    rowSlot right = (k*n+1)/2 ∧ 1+rowCount right = n*quotient)

private theorem checkWitness_sound {pages : List ℕ} (good : ∀ q ∈ pages, GoodPage q)
    {n row : ℕ} (ok : checkWitness pages n row = true) : GoodWitness n := by
  let k := row % 8192
  let left := eventAt pages (row / 8192 % 8192)
  let right := eventAt pages (row / 2^26 % 8192)
  let quotient := row / 2^39
  obtain ⟨hn,hk,hl,hi,hr,hs⟩ := of_decide_eq_true ok
  change 0 < k at hk
  change rowSlot left = (k+1)/2 at hl
  change rowCount left+1 < n at hi
  change rowSlot right = (k*n+1)/2 at hr
  change 1+rowCount right = n*quotient at hs
  have l := eventAt_sound good (row / 8192 % 8192)
  have r := eventAt_sound good (row / 2^26 % 8192)
  change oddCount (rowSlot left) = rowCount left at l
  change oddCount (rowSlot right) = rowCount right at r
  have hp : 2 ≤ k*n := by
    calc
      2 ≤ n := hn
      _ ≤ k*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ k from hk)
  refine ⟨k, hk, index_bound (by omega) ?_, quotient, ?_⟩
  · by_cases hk2 : 2 ≤ k
    · rw [oddCount_eq_primeCounting hk2, ←hl, l]
      omega
    · have h1 : k=1 := by omega
      rw [h1,Nat.primeCounting_one]
      omega
  · rw [oddCount_eq_primeCounting hp, ←hr, r, hs]

private def checkWitnesses (pages : List ℕ) (n word : ℕ) : ℕ → Bool
  | 0 => true
  | length+1 => checkWitness pages n (word%2^49) &&
      checkWitnesses pages (n+1) (word/2^49) length

private theorem checkWitnesses_sound {pages : List ℕ}
    (pagesGood : ∀ q ∈ pages, GoodPage q)
    {first word length : ℕ} (verified : checkWitnesses pages first word length = true) :
    ∀ n, first ≤ n → n < first+length → GoodWitness n := by
  induction length generalizing first word with
  | zero => omega
  | succ length ih =>
    rw [checkWitnesses,Bool.and_eq_true_iff] at verified
    intro n hlo hhi
    by_cases eq : n=first
    · subst n
      exact checkWitness_sound pagesGood verified.1
    · exact ih verified.2 n (by omega) (by omega)

private theorem join_witness {a b c : ℕ}
    (left : ∀ n, a≤n → n<b → GoodWitness n) (right : ∀ n, b≤n → n<c → GoodWitness n) :
    ∀ n, a≤n → n<c → GoodWitness n := by
  intro n hlo hhi
  by_cases hb : n<b
  · exact left n hlo hb
  · exact right n (by omega) hhi

private def page0Data : ℕ := 0xf0000200000740000fc0003a00007c0001d00003d0000e80001e0000740000ec0003a0000740001d0000390000e00001c0000700000dc0003600006c0001a0000350000d00001a0000640000cc00030000064000180000310000b80001800005c0000bc0002e00005c0001700002d0000b0000160000580000ac0002c000054000150000290000a80001400005000009c0002800004c000140000250000980001200004800008c00024000044000110000210000880001000004400007c0002000003c0000f00001d0000780000e00003c00006c0001c0000340000e0000190000700000c00003400005c0001a00002c0000c0000150000580000a00002c00004c000140000240000a0000110000500000800002400003c0001000001c0000800000d0000400000600001c00002c0000e000014000060000090000280000400001400001c0000800000c000030000050000180000200000800000c0000200000400000000001
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page0Checked : PLift (fastPage primes 8 7 0 64 0 page0Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page0 (anchor : oddCount 0 = 0) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page0Data i)) = rowCount (packedEvent page0Data i) :=
  fastPage_sound (width:=64) (bound:=2501) (base:=0) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page0Checked.down
private theorem page0Good : GoodPage page0Data := by
  have ha : oddCount 0 = 0 := by simp [oddCount]
  exact padded_page (by decide +kernel) (page0 ha)
private def page1Data : ℕ := 0x1c8000440000e000021c0006e00010c000370000850001b8000420000d800020c0006c000104000360000810001a8000400000d40001fc0006a0000fc0003400007d0001a00003e0000d00001ec000680000f4000330000780001900003b8000c80001d8000620000e800030000072000178000388000bc0001c00005c0000de0002e00006d000170000360000b80001ac0005a0000d00002d000067000168000330000b40001940005a0000c80002c000063000158000310000ac000184000540000c00002900005f0001480002f0000a4000174000520000b80002900005b0001400002d00009c0001640004e0000b0000270000570001300002b0000980001540004c0000a80002500005300012800029000090000144000480000a00002400004f0001180002700008c000134000460000980002200004b000108000250000840001240004200008e000210000460001000002280007c00010c0003e0000840001e000041
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page1Checked : PLift (fastPage primes 8 7 64 72 30 page1Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page1 (anchor : oddCount 64 = 30) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page1Data i)) = rowCount (packedEvent page1Data i) :=
  fastPage_sound (width:=72) (bound:=2501) (base:=64) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page1Checked.down
private theorem page1Good : GoodPage page1Data := by
  have ha : oddCount 64 = 30 := by exact page0Good 63 (by decide)
  exact padded_page (by decide +kernel) (page1 ha)
private def page2Data : ℕ := 0x2800006900013c0003440009e0001a00004f0000cf000278000668001380003300009c0001960004e0000c9000268000640001300003180009800018a0004c0000c4000258000600001280002fc0009200017a000490000bc0002480005d8001200002e800090000172000480000b80002380005b00011c0002d40008e000168000460000b3000230000590001180002c40008a00015e000440000ae0002180005680010c0002b000086000156000430000aa000218000548001080002a00008400014e000420000a60002080005280010400029000082000146000410000a2000208000508001040002800008200013e0004000009e0002000004e8000fc0002700007c0001360003e00009a0001e80004c8000f400025c0007a00012c0003d0000950001e80004a0000f400024c000780001240003c0000910001e0000480000f000023c0007800011c0003b00008d0001d0000460000e800022c0007200011400039000089
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page2Checked : PLift (fastPage primes 8 7 136 74 57 page2Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page2 (anchor : oddCount 136 = 57) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page2Data i)) = rowCount (packedEvent page2Data i) :=
  fastPage_sound (width:=74) (bound:=2501) (base:=136) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page2Checked.down
private theorem page2Good : GoodPage page2Data := by
  have ha : oddCount 136 = 57 := by exact page1Good 63 (by decide)
  exact padded_page (by decide +kernel) (page2 ha)
private def page3Data : ℕ := 0x358000950001ac0004a4000d400024e00069000125000348000920001a400048c000d2000244000690001210003400008f8001a0000478000ce00023a0006600011c0003280008c800194000460000c800022c000640001150003200008a00019000044c000c80002240006300011100031800088000188000434000c40002180006200010b00031000085000188000420000c400020e0006200010600030800082800180000410000c000020600060000102000300000808001800003fc000be0001fc0005f0000fd0002f80007e0001780003ec000bc0001f40005d0000f80002e80007b8001700003d4000b80001e80005b0000f30002d80007900016c0003c0000b40001de0005a0000ee0002d0000760001680003ac000b00001ce000570000e60002b00007200015800038c000ac0001c4000550000e00002a80006f800150000374000a60001b6000530000da0002900006c00014400035c000a20001aa000510000d3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page3Checked : PLift (fastPage primes 8 7 210 88 80 page3Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page3 (anchor : oddCount 210 = 80) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page3Data i)) = rowCount (packedEvent page3Data i) :=
  fastPage_sound (width:=88) (bound:=2501) (base:=210) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page3Checked.down
private theorem page3Good : GoodPage page3Data := by
  have ha : oddCount 210 = 80 := by exact page2Good 63 (by decide)
  exact padded_page (by decide +kernel) (page3 ha)
private def page4Data : ℕ := 0x470000ce80023400066c001180003340008c000198000458000ca800228000650001140003200008a00018f000448000c70002240006300011200031600088000189000440000c40002200006100010e00030400087000181000430000c00002180005fc0010c0002fa0008500017c000420000bd0002100005e4001060002ec00081000171000400000b70002000005b4000fe0002d00007e0001670003f0000b30001f8000590000fc0002c60007d0001620003e8000b08001f0000578000f80002ba0007c00015c0003e0000ad0001ec00055c000f60002ac0007a0001530003c8000a90001e0000540000f000029a0007800014b0003b8000a50001d8000520000ec00028e000750001460003a8000a28001d4000510000e80002860007200013e0003900009e8001c80004f0000e20002760007100013a0003880009c0001c40004d8000e000026a0006f000134000370000990001b40004bc000da00025c0006c00012c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page4Checked : PLift (fastPage primes 8 7 298 115 107 page4Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page4 (anchor : oddCount 298 = 107) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page4Data i)) = rowCount (packedEvent page4Data i) :=
  fastPage_sound (width:=115) (bound:=2501) (base:=298) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page4Checked.down
private theorem page4Good : GoodPage page4Data := by
  have ha : oddCount 298 = 107 := by exact page3Good 63 (by decide)
  exact padded_page (by decide +kernel) (page4 ha)
private def page5Data : ℕ := 0x5d0001188002e80008c00017200045c000b900022b0005c0001148002dc0008980016a000444000b300021e0005980010e8002cc00087000166000434000b30002190005980010c0002c800085800160000424000b0000210000580001078002c00008380015e00041a000ae00020c000570001058002b80008200015a00040c000aa0001fe000548000fe8002a40007f00014e0003f0000a70001f3000530000f90002980007c00014a0003de000a30001e8000518000f3800288000790001420003c4000a10001de000500000ed00027c0007640013e0003b00009e0001d50004e8000ea000270000740001360003940009b0001c90004d8000e400026800071c0013400038c000990001c40004c8000e00002640006f80013200037a000960001b70004a8000da0002540006c80012a000360000940001ae000498000d68002480006ac00122000350000910001a7000488000d3000240000684001200003400009000019f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page5Checked : PLift (fastPage primes 9 8 413 148 142 page5Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page5 (anchor : oddCount 413 = 142) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page5Data i)) = rowCount (packedEvent page5Data i) :=
  fastPage_sound (width:=148) (bound:=2501) (base:=413) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page5Checked.down
private theorem page5Good : GoodPage page5Data := by
  have ha : oddCount 413 = 142 := by exact page4Good 63 (by decide)
  exact padded_page (by decide +kernel) (page5 ha)
private def page6Data : ℕ := 0x830001a4800408000ccc0020200066400101000331000808001978003fc000ca8001fc000650000fb0003230007d8001908003e4000c68001ec000622000f500030c000798001838003c0000bf4001de0005f0000ee0002f3000770001780003b4000bb4001da0005d8000e90002e50007400017100039c000b70001c60005a4000de0002c70006f000162800378000b0c001ba00057e000dc0002bb0006e00015d000370000ad0001b8000566000db0002b10006d800157800360000aa0001b000054a000d80002a30006c00015000035c000a54001aa000520000d500028f00069000145000348000a24001a2000510000cc00027d0006600013e0003300009ec001980004f2000ca00027000063800133000318000984001880004b8000c400025a0006180012b80030800094c001820004a2000c000024d0005f0001220002f800090800178000478000bc00023b0005e00011c8002f00008dc00176000468000bb000233
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page6Checked : PLift (fastPage primes 10 9 561 280 186 page6Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page6 (anchor : oddCount 561 = 186) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page6Data i)) = rowCount (packedEvent page6Data i) :=
  fastPage_sound (width:=280) (bound:=2501) (base:=561) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page6Checked.down
private theorem page6Good : GoodPage page6Data := by
  have ha : oddCount 561 = 186 := by exact page5Good 63 (by decide)
  exact padded_page (by decide +kernel) (page6 ha)
private def page7Data : ℕ := 0xde0003100006e400182c00370000c10001b7000604000db0003008006d80017f80036a000bfa001b40005fa000d78002f10006b00017600034e000b88001a70005c2000d18002d70006840016a00033c000b2a0019d000592000c60002a980061c001510002fc000a6000179000514000bb8002858005d800141c002ec000a0600176000500000bb00027f8005d40013f0002e20009ea0016f0004e4000b60002698005a0001310002c80009620015b000497000a7000233000528001168002900008a20014700044e000a300022380051800110c0028c0008840014500043a000a200021c0005100010d40028400085e0013e0004230009d80020b8004dc0010400026a000806001300003ef000940001e900048c000ef00023600074a0011900039b0008c8001cc000464000e540022e00071c0011700038c0008b0001c4800454000dfc002220006e40010f00036c000850001ac000424000d48002100006a20010600034a
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page7Checked : PLift (fastPage primes 11 10 841 727 262 page7Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page7 (anchor : oddCount 841 = 262) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page7Data i)) = rowCount (packedEvent page7Data i) :=
  fastPage_sound (width:=727) (bound:=2501) (base:=841) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page7Checked.down
private theorem page7Good : GoodPage page7Data := by
  have ha : oddCount 841 = 262 := by exact page6Good 63 (by decide)
  exact padded_page (by decide +kernel) (page7 ha)
private def page8Data : ℕ := 0x2df800c0a0015f8005b9c00af6002db40056d001689002ad800b1a00150c0056e400a7e002b50005370015870028f000a830014740053ec00a260029a40050e0014be00284800a548013dc005128009ca002802004be0013400025600097b801294004b50008fe0024600042200108c00210800844001080004210008380020e8003e8000f7e001e3800772000ea40039940072a001c1800383000dac001bc8006c7800dc4003598006d0001a860034b000cc7001a3800654000ce80031a8006340017d000314000bd1001870005dd000c18002e04005ee0016a4002ed000b2200168000555000afc0029800054c0013de002800009500013f8004a40009d400246c004d60011ec0025400088d001288004410009380021dc0047a001056002250007d0001120003e4000890001f100042e000f1a001fa000716000f980037e80079c001b4c003ce000da4001e10006c0000e780033a8007340019b800396000cba001bf000630
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page8Checked : PLift (fastPage primes 14 13 1568 4596 444 page8Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page8 (anchor : oddCount 1568 = 444) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page8Data i)) = rowCount (packedEvent page8Data i) :=
  fastPage_sound (width:=4596) (bound:=2501) (base:=1568) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page8Checked.down
private theorem page8Good : GoodPage page8Data := by
  have ha : oddCount 1568 = 444 := by exact page7Good 63 (by decide)
  exact padded_page (by decide +kernel) (page8 ha)
private def page9Data : ℕ := 0x7af802446803d700121e801eac0090a200f4f004830007970023d0803bcc01198801dbe008c0000de20040ce006e500202f00371c01014001b8800808400d93003f4300677001dfb80331c00ec740195e00755c00ca4003a5c00635801c920030cc00e01801808006e4c00bf90036e5005f6801b57002f7c00d98001786006bda00bac003560005cf801a85002d2400cd780167e00666000b0f00323e005778018ce002b3c00c3fc0158e00619200ac20030b6005458017bb0028d800b7e0013720056e40098f002aa2004c180153680246000a1a00120a004ffc009050027f6004778013c40022c40099a001126004bc60087f0025800041e0011fe8020d0008f4001052004740007e3002253003d78010a8001e5c0083a000ef200409200767001ff1003a4000faa001c3c0078f400de2003b88006da001d540036a000e988019fc006e8000cb00035b6006280019f000310800ce100184800660c00c100032b200603001944
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page9Checked : PLift (fastPage primes 15 14 6164 12409 1471 page9Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page9 (anchor : oddCount 6164 = 1471) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page9Data i)) = rowCount (packedEvent page9Data i) :=
  fastPage_sound (width:=12409) (bound:=2501) (base:=6164) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page9Checked.down
private theorem page9Good : GoodPage page9Data := by
  have ha : oddCount 6164 = 1471 := by exact page8Good 63 (by decide)
  exact padded_page (by decide +kernel) (page9 ha)
private def page10Data : ℕ := 0xc49003d358060fc01e1f80305600f04c017dd00766b00be2803ae9005f0801d6ec02f4200e9f80178600746600bb48039e2805cb001ca1002e3e00e45c016f700716900b778038a0805a8c01be8802c7400db2201625006d1a00af20035df80566c01a8fc02af600d2f00155f0068df00a908033c680545c019d700298c00cb28014730063f100a348031db8050fc018ae00287600c54a01408006190009f8803090004f700182ac0279a00c0c4013c3006022009ce802fae804d880178a80268200bace01337005d3600991802e6a804c3c0171d00255400b4760127500590c0091f802bea0048dc015eb80240c00ad58011d30055a4008e5002ab40046ec0154800236c00aa10011a90054af0089f80293d0044bc0148b8021fe00a290010ef0050fc0086b00283a80431001407c0216e009faa010a3004f760084d0027990040dc0134280206a009a020102f004ce40081580266880407c013260020320098f80100f004c4c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page10Checked : PLift (fastPage primes 15 14 18573 12766 3935 page10Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page10 (anchor : oddCount 18573 = 3935) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page10Data i)) = rowCount (packedEvent page10Data i) :=
  fastPage_sound (width:=12766) (bound:=2501) (base:=18573) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page10Checked.down
private theorem page10Good : GoodPage page10Data := by
  have ha : oddCount 18573 = 3935 := by exact page9Good 63 (by decide)
  exact padded_page (by decide +kernel) (page10 ha)
private def page11Data : ℕ := 0x128380606f8093ec030284049aa017f94024a300be880124f005f3700910402f0e4047fe017580023e700ba44011cf805c58008cf002d9c8045fc016a50022c000b3f00114b00597080891802c468042d201586c0215b00abcd010a88055cd00845402a994041fe0153c0020e400a92c0105d00542a00827c029ea004090014b760204500a5a40101a8052a580803c0291e003fd601473401ecb009d6800f47804dff8079dc026e1403c7601343a01d6f0095a400e858049bc00722c0242d00390e01213401c4f008f5500e238047968070a40239b80382c011c0601c04008da800df7804692806f8c0233640378201188001b9b008b6200dbf804570006dac0229ec036c201149201b5d008a2900d9f8044c3806c7c0223980362201112a01b0600885e00d6c80439c006b18021b200357e010d2c01a2a00834b00d0600415e80651c01f9a00328c00fcc601945007e5e00ca0003f228064f401f8d80327800fc62018ef007c64
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page11Checked : PLift (fastPage primes 16 15 31339 18036 6290 page11Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page11 (anchor : oddCount 31339 = 6290) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page11Data i)) = rowCount (packedEvent page11Data i) :=
  fastPage_sound (width:=18036) (bound:=2501) (base:=31339) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page11Checked.down
private theorem page11Good : GoodPage page11Data := by
  have ha : oddCount 31339 = 6290 := by exact page10Good 63 (by decide)
  exact padded_page (by decide +kernel) (page11 ha)
private def page12Data : ℕ := 0x19ff808c4000cf94045f880672e022ba0033630114b8019af808a5680cd240450b0065ba022392032c601113b0195400883f00c788042fa4063980216b4031b9010af4018d300854700c65c042930062c802122c0313401082a0188c8083c180c434041ccc0613a0208e6030500102d7018120080db80c00804040405f9e01ff9802fae00feed017b8007ebc80bd1803f24005e5a01f7f802f2000fbc501788807dad80bbb003ea9c05d3c01f1cc02e8900f86b01743007c2a00b80c03d4dc05b1a01e50602d6500f18b0169f00785e00b21c03b24c0584201d4a602c0c00e9e4015ef80746400af3403a1a4055dc01c68202ad700e2b70156a00714e80aa6403855c0550c01c1e602a7300e08301522806fb900a7780373f40534401b7140298800db11014aa806cfa00a4b80364080520601b0080288d00d5430133900647580998c0321f004ca201903c025d900c59c012ce80621e809584030b6004a560183360250d00c10b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page12Checked : PLift (fastPage primes 16 15 49375 22433 9479 page12Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page12 (anchor : oddCount 49375 = 9479) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page12Data i)) = rowCount (packedEvent page12Data i) :=
  fastPage_sound (width:=22433) (bound:=2501) (base:=49375) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page12Checked.down
private theorem page12Good : GoodPage page12Data := by
  have ha : oddCount 49375 = 9479 := by exact page11Good 63 (by decide)
  exact padded_page (by decide +kernel) (page12 ha)
private def page13Data : ℕ := 0x124980661fc090d203283c047e7019104023e680c839811e64063c9008e6e03195804703018b520235480c4ae81196c061d3008be60309700453b0180800229b00c02e81139c05f9b80895002f9e80440f01792e021b780bac0010c7405ce080848e02dca604231016ddd0210b80b6ad01062c05a898082ac02d1c8040e50166310205f80b2a401015c058c0007a56029f8803c8f014c3401e2680a55a00f03805247c0779e028ed803b570144be01d6c80a0c080eb340504a80756602813803a7e013f6401cbf809cb000e5b804e3a80725e026f1c0391b01371d01c8b809b7a80e2f004d2a0070ae0264be0383f0131dc01bf88097f180dc4404aa2806dfc025446036e101297701b4b0093f080d95c0499f006c82024bcc0355d0120ab01aa380901a00d4f0047fe40699e023ac8034ac011c9f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page13Checked : PLift (fastPage primes 16 15 71808 32767 13311 page13Data 55) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page13 (anchor : oddCount 71808 = 13311) :
    ∀ i < 55, oddCount (rowSlot (packedEvent page13Data i)) = rowCount (packedEvent page13Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=71808) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page13Checked.down
private theorem page13Good : GoodPage page13Data := by
  have ha : oddCount 71808 = 13311 := by exact page12Good 63 (by decide)
  exact padded_page (by decide +kernel) (page13 ha)
private def page14Data : ℕ := 0xbb8e0430fc05dbf02184002eb0010acc0175640855c00ba7a0429a005d0502139002e678109140172e40846740b7800416e205af602070002d7901037081698c080d9c0b32c03fcc80599301fe4702c9f00fe1081642807eb280b1d803f3ea058b201f8ab02c5800fc4e01625407e0180b0ce03eda00584f01f64702c1580fa98015c3c07b9900ac6803d2020561b01e84802a8680f0fd0154040786d80a9e403c2c2053b701d9ac0298780eae9814b14074ff40a53a03a6200527901d22c0293280e8d08148880740ac0a3e2039d80051c901cdd40289f80e526814348071e380a09c0388420503a01c3bc0277f80de30013b8c06ef0c09dbe03775804edb01bb960275580dd2c013aa806e93c09d0003729404df501b5f5026f200dacb01317406b148098760356ea04b6301a6300252180cf8c01288c0678c40935e0336d80497f019a60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page14Checked : PLift (fastPage primes 16 15 104575 32767 18726 page14Data 58) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page14 (anchor : oddCount 104575 = 18726) :
    ∀ i < 58, oddCount (rowSlot (packedEvent page14Data i)) = rowCount (packedEvent page14Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=104575) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page14Checked.down
private theorem page14Good : GoodPage page14Data := by
  have ha : oddCount 104575 = 18726 := by exact page13Good 54 (by decide)
  exact padded_page (by decide +kernel) (page14 ha)
private def page15Data : ℕ := 0x1c8440a61f40e22e0524380710d0291dd0379d81431c01bb8c0a10700dce005027a06e0e027f04036d8813e4301b60c09edc80d8ee04e9d206c400273950350681330781a4e00983fc0d1d604bde8068af025d78033fe812c6c019abc0943c00caea0492b4064ef0245e003269012295818f7808fbbc0c602047298061cd0231c0030c70118078185ac08bd580c2c6045de00611b022d0e02ff98112ff017e44088ec40bda6043de005eb3021e18
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page15Checked : PLift (fastPage primes 16 15 137342 32767 24007 page15Data 31) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page15 (anchor : oddCount 137342 = 24007) :
    ∀ i < 31, oddCount (rowSlot (packedEvent page15Data i)) = rowCount (packedEvent page15Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=137342) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page15Checked.down
private theorem page15Good : GoodPage page15Data := by
  have ha : oddCount 137342 = 24007 := by exact page14Good 57 (by decide)
  exact padded_page (by decide +kernel) (page15 ha)
private def page16Data : ℕ := 0x217ac0c61f010b10062bc00857803157a0424181878602116c0c37601085e061978083db030aa70416b0181fa820b080c0dfc1047e06008c0823603000c040f7817f2b01ff340bc3340ff7605e0b607e5302e73b03f1581731801f5e00b86e00f81e05b1bc07b3002d2fe03d628167fd81e7ac0b2a640f38e05938c0799b02c8b003c390160be81e1180b00400f062057efe0782302bf1903b44015a4f01d6ec0abeb40eb26055d50074c102a97c03a0a81529581d00c0a93080e5da053c080729f029c0d
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page16Checked : PLift (fastPage primes 16 15 170109 32767 29201 page16Data 35) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page16 (anchor : oddCount 170109 = 29201) :
    ∀ i < 35, oddCount (rowSlot (packedEvent page16Data i)) = rowCount (packedEvent page16Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=170109) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page16Checked.down
private theorem page16Good : GoodPage page16Data := by
  have ha : oddCount 170109 = 29201 := by exact page15Good 30 (by decide)
  exact padded_page (by decide +kernel) (page16 ha)
private def page17Data : ℕ := 0x2668c0e61ec131e6072880098e90393d304c2b81c84502601c0e392812bb606ffcc095c3037f4404ab601be74824f840dc9e81274606e1a00933f036ea80493381b4798248280d9930122ce06c480090ec035f720483e81ae440241400d6df01204606b4e008f9d0356c10478901a98602397c0d3b4011cb2069d3c08e19034d0d046f381a5fc0235d40d254811a0a068d5408cff0346800462281a0d0022b240cdf9c11306065fae08942032e270449d0196e78223fc0cb1781108e064fe80879a032366043bd81914c821d500c865410e400640c20860f03197c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page17Checked : PLift (fastPage primes 16 15 202876 32767 34283 page17Data 39) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page17 (anchor : oddCount 202876 = 34283) :
    ∀ i < 39, oddCount (rowSlot (packedEvent page17Data i)) = rowCount (packedEvent page17Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=202876) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page17Checked.down
private theorem page17Good : GoodPage page17Data := by
  have ha : oddCount 202876 = 34283 := by exact page16Good 34 (by decide)
  exact padded_page (by decide +kernel) (page17 ha)
private def page18Data : ℕ := 0x2b4cc1061e815a0e082eea0ac7404138b0560482085902aee4103b1c1525a07fc060a6f903f017052df81f3d70294240f8cc0149e607c5240a36703d8540518b81eb14828bbc0f541413f1e077e3809cb803ac5604e5b81d6280272180eaca81361a0742ea09a0f039b3e
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page18Checked : PLift (fastPage primes 16 15 235643 32767 39331 page18Data 19) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page18 (anchor : oddCount 235643 = 39331) :
    ∀ i < 19, oddCount (rowSlot (packedEvent page18Data i)) = rowCount (packedEvent page18Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=235643) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page18Checked.down
private theorem page18Good : GoodPage page18Data := by
  have ha : oddCount 235643 = 39331 := by exact page17Good 38 (by decide)
  exact padded_page (by decide +kernel) (page18 ha)
private def page19Data : ℕ := 0x301fc1261e4180b2092f560bfd104941d05fcf82496002fdb01245c017e960921120bdff04880005e50823f5482e7a411b4181739e08d8980b9b4046bc305c2082310e02dd5811703016abc089e3c0b498044a2e059ff0222f602c3ac10c5c416122085e820af7f0427f8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page19Checked : PLift (fastPage primes 16 15 268410 32767 44339 page19Data 19) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page19 (anchor : oddCount 268410 = 44339) :
    ∀ i < 19, oddCount (rowSlot (packedEvent page19Data i)) = rowCount (packedEvent page19Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=268410) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page19Checked.down
private theorem page19Good : GoodPage page19Data := by
  have ha : oddCount 268410 = 44339 := by exact page18Good 18 (by decide)
  exact padded_page (by decide +kernel) (page19 ha)
private def page20Data : ℕ := 0x1a7220a30f00d28b0511bc06892028437833bdc13e7e819b2809e10c0cd5f04ef4006563826e9e032af01373f0191d409a2640c8c504d02b0641b026617831c9413129418dd80986620c61d04bdb3062cf825d3a03163c12e84818a90096ffc0c54504b7de0626d825a988310dc12c4d8187f2095f060c3bf04ae10061d28256b5830cf412ab10184b40949ae0c197049fb6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page20Checked : PLift (fastPage primes 16 15 301177 32767 49279 page20Data 26) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page20 (anchor : oddCount 301177 = 49279) :
    ∀ i < 26, oddCount (rowSlot (packedEvent page20Data i)) = rowCount (packedEvent page20Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=301177) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page20Checked.down
private theorem page20Good : GoodPage page20Data := by
  have ha : oddCount 301177 = 49279 := by exact page19Good 18 (by decide)
  exact padded_page (by decide +kernel) (page20 ha)
private def page21Data : ℕ := 0x1cd3c0b30ee0e65f0596c00730982ca740392d8162e701bede0acfd60dd2705591006e6b82ab6c0370681546cc1b8300aa33e0dbdd05503206da402a622036b781526301b53e0a8ff00da6c0546cb06cf302a17683671c1508901b3720a838e0d7c50534a106bde829a3b8359d414b1681ab7e0a4e7a0d57f0525c0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page21Checked : PLift (fastPage primes 16 15 333944 32767 54161 page21Data 22) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page21 (anchor : oddCount 333944 = 54161) :
    ∀ i < 22, oddCount (rowSlot (packedEvent page21Data i)) = rowCount (packedEvent page21Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=333944) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page21Checked.down
private theorem page21Good : GoodPage page21Data := by
  have ha : oddCount 333944 = 54161 := by exact page20Good 25 (by decide)
  exact padded_page (by decide +kernel) (page21 ha)
private def page22Data : ℕ := 0x3e6181861d81f1040c23800f8660610f507bdd83062b83d8ec180a401e91e0bee300f40d05f3c70778782e91403bb641742a01d6ce0b73300eb0705b6fc0750402d81c03a4e416a8941d12e0b4b460e89305a590
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page22Checked : PLift (fastPage primes 16 15 366711 32767 59038 page22Data 15) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page22 (anchor : oddCount 366711 = 59038) :
    ∀ i < 15, oddCount (rowSlot (packedEvent page22Data i)) = rowCount (packedEvent page22Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=366711) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page22Checked.down
private theorem page22Good : GoodPage page22Data := by
  have ha : oddCount 366711 = 59038 := by exact page21Good 21 (by decide)
  exact padded_page (by decide +kernel) (page22 ha)
private def page23Data : ℕ := 0x8622834c3a842ec41a5180214d20d178e10a06068946083c8033c1e841a2419c4e420ca40cdf50105b7066b98082a203343e840fe4197e24206560cb3ac1021f0652d007f93831f9c03f81418dd1c1fb920c6b7e0fb7f0625d7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page23Checked : PLift (fastPage primes 16 15 399478 32767 63878 page23Data 16) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page23 (anchor : oddCount 399478 = 63878) :
    ∀ i < 16, oddCount (rowSlot (packedEvent page23Data i)) = rowCount (packedEvent page23Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=399478) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page23Checked.down
private theorem page23Good : GoodPage page23Data := by
  have ha : oddCount 399478 = 63878 := by exact page22Good 14 (by decide)
  exact padded_page (by decide +kernel) (page23 ha)
private def page24Data : ℕ := 0x11f0207187408ed783879d8470b41c157422fe60dd0f81177d06e57608af4036d0d844c2c1b19d421af00d40ca10d6c06a016
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page24Checked : PLift (fastPage primes 16 15 432245 32767 68677 page24Data 9) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page24 (anchor : oddCount 432245 = 68677) :
    ∀ i < 9, oddCount (rowSlot (packedEvent page24Data i)) = rowCount (packedEvent page24Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=432245) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page24Checked.down
private theorem page24Good : GoodPage page24Data := by
  have ha : oddCount 432245 = 68677 := by exact page23Good 15 (by decide)
  exact padded_page (by decide +kernel) (page24 ha)
private def page25Data : ℕ := 0x1315e0798730975783c2dc04b0e41dd044254b60ecebc12a490766e7094ae03b03704a15c1d6580250120eae8a127bf07557c091e5839cd584895c1cbdec243f60e5a9411f0907189f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page25Checked : PLift (fastPage primes 16 15 465012 32767 73474 page25Data 13) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page25 (anchor : oddCount 465012 = 73474) :
    ∀ i < 13, oddCount (rowSlot (packedEvent page25Data i)) = rowCount (packedEvent page25Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=465012) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page25Checked.down
private theorem page25Good : GoodPage page25Data := by
  have ha : oddCount 465012 = 73474 := by exact page24Good 8 (by decide)
  exact padded_page (by decide +kernel) (page25 ha)
private def page26Data : ℕ := 0xa1ec840c39050d4420523827c7e0fe20013c7707e46209d0183e99a04e75c1f48b0266d60f4c8e131990799f7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page26Checked : PLift (fastPage primes 16 15 497779 32767 78174 page26Data 8) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page26 (anchor : oddCount 497779 = 78174) :
    ∀ i < 8, oddCount (rowSlot (packedEvent page26Data i)) = rowCount (packedEvent page26Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=497779) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page26Checked.down
private theorem page26Good : GoodPage page26Data := by
  have ha : oddCount 497779 = 78174 := by exact page25Good 12 (by decide)
  exact padded_page (by decide +kernel) (page26 ha)
private def page27Data : ℕ := 0xab27844c388552e82233ec2a736110a181534f0882d80a72f84309d053894217e6029b7810b94a149a5084067
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page27Checked : PLift (fastPage primes 16 15 530546 32767 82905 page27Data 8) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page27 (anchor : oddCount 530546 = 82905) :
    ∀ i < 8, oddCount (rowSlot (packedEvent page27Data i)) = rowCount (packedEvent page27Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=530546) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page27Checked.down
private theorem page27Good : GoodPage page27Data := by
  have ha : oddCount 530546 = 82905 := by exact page26Good 7 (by decide)
  exact padded_page (by decide +kernel) (page27 ha)
private def page28Data : ℕ := 0xb46d048c38059d8c243a082c9e011fba215fe908db550af1e8467f20578cc233e702ba40118ffa15d0008c753
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page28Checked : PLift (fastPage primes 16 15 563313 32767 87631 page28Data 8) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page28 (anchor : oddCount 563313 = 87631) :
    ∀ i < 8, oddCount (rowSlot (packedEvent page28Data i)) = rowCount (packedEvent page28Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=563313) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page28Checked.down
private theorem page28Good : GoodPage page28Data := by
  have ha : oddCount 563313 = 87631 := by exact page27Good 7 (by decide)
  exact padded_page (by decide +kernel) (page28 ha)
private def page29Data : ℕ := 0x5ebcc2661bc2ec9e12f06816e2f093ea8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page29Checked : PLift (fastPage primes 16 15 596080 32767 92378 page29Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page29 (anchor : oddCount 596080 = 92378) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page29Data i)) = rowCount (packedEvent page29Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=596080) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page29Checked.down
private theorem page29Good : GoodPage page29Data := by
  have ha : oddCount 596080 = 92378 := by exact page28Good 7 (by decide)
  exact padded_page (by decide +kernel) (page29 ha)
private def page30Data : ℕ := 0x18d300a186e0c24e04ee0806047c270e70300e6137d9417da909aafa
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page30Checked : PLift (fastPage primes 16 15 628847 32767 97011 page30Data 5) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page30 (anchor : oddCount 628847 = 97011) :
    ∀ i < 5, oddCount (rowSlot (packedEvent page30Data i)) = rowCount (packedEvent page30Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=628847) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page30Checked.down
private theorem page30Good : GoodPage page30Data := by
  have ha : oddCount 628847 = 97011 := by exact page29Good 2 (by decide)
  exact padded_page (by decide +kernel) (page30 ha)
private def page31Data : ℕ := 0xcf9d854c36866f082a00ac331c614d798196de0a5d5e0c9a8852204864c7c290a403216614639818de70a1dbc
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page31Checked : PLift (fastPage primes 16 15 661614 32767 101680 page31Data 8) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page31 (anchor : oddCount 661614 = 101680) :
    ∀ i < 8, oddCount (rowSlot (packedEvent page31Data i)) = rowCount (packedEvent page31Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=661614) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page31Checked.down
private theorem page31Good : GoodPage page31Data := by
  have ha : oddCount 661614 = 101680 := by exact page30Good 4 (by decide)
  exact padded_page (by decide +kernel) (page31 ha)
private def page32Data : ℕ := 0x1b1520b186c0d86e858a9506bc982c23a4344701559fe19f750a9a16
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page32Checked : PLift (fastPage primes 16 15 694381 32767 106299 page32Data 5) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page32 (anchor : oddCount 694381 = 106299) :
    ∀ i < 5, oddCount (rowSlot (packedEvent page32Data i)) = rowCount (packedEvent page32Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=694381) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page32Checked.down
private theorem page32Good : GoodPage page32Data := by
  have ha : oddCount 694381 = 106299 := by exact page31Good 7 (by decide)
  exact padded_page (by decide +kernel) (page32 ha)
private def page33Data : ℕ := 0x1c3790b986b0e17f85ca7c86fdfc2df0dc37a4e16d7721bc970b67ae
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page33Checked : PLift (fastPage primes 16 15 727148 32767 110930 page33Data 5) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page33 (anchor : oddCount 727148 = 110930) :
    ∀ i < 5, oddCount (rowSlot (packedEvent page33Data i)) = rowCount (packedEvent page33Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=727148) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page33Checked.down
private theorem page33Good : GoodPage page33Data := by
  have ha : oddCount 727148 = 110930 := by exact page32Good 4 (by decide)
  exact padded_page (by decide +kernel) (page33 ha)
private def page34Data : ℕ := 0x1d53b0c186a0e68f85ef1c072f202f5170394181790c81c7000bb285
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page34Checked : PLift (fastPage primes 16 15 759915 32767 115577 page34Data 5) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page34 (anchor : oddCount 759915 = 115577) :
    ∀ i < 5, oddCount (rowSlot (packedEvent page34Data i)) = rowCount (packedEvent page34Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=759915) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page34Checked.down
private theorem page34Good : GoodPage page34Data := by
  have ha : oddCount 759915 = 115577 := by exact page33Good 4 (by decide)
  exact padded_page (by decide +kernel) (page34 ha)
private def page35Data : ℕ := 0x3ce361930d21e3080c7a8b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page35Checked : PLift (fastPage primes 16 15 792682 32767 120123 page35Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page35 (anchor : oddCount 792682 = 120123) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page35Data i)) = rowCount (packedEvent page35Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=792682) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page35Checked.down
private theorem page35Good : GoodPage page35Data := by
  have ha : oddCount 792682 = 120123 := by exact page34Good 4 (by decide)
  exact padded_page (by decide +kernel) (page35 ha)
private def page36Data : ℕ := 0x1f9000d18680f68806618307af3832e7243d5e81968881e8420ca08b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page36Checked : PLift (fastPage primes 16 15 825449 32767 124699 page36Data 5) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page36 (anchor : oddCount 825449 = 124699) :
    ∀ i < 5, oddCount (rowSlot (packedEvent page36Data i)) = rowCount (packedEvent page36Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=825449) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page36Checked.down
private theorem page36Good : GoodPage page36Data := by
  have ha : oddCount 825449 = 124699 := by exact page35Good 1 (by decide)
  exact padded_page (by decide +kernel) (page36 ha)
private def page37Data : ℕ := 0x20ab70d98671040586c2e107f7cc34f2683f70e1a56401f9210d195a
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page37Checked : PLift (fastPage primes 16 15 858216 32767 129280 page37Data 5) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page37 (anchor : oddCount 858216 = 129280) :
    ∀ i < 5, oddCount (rowSlot (packedEvent page37Data i)) = rowCount (packedEvent page37Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=858216) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page37Checked.down
private theorem page37Good : GoodPage page37Data := by
  have ha : oddCount 858216 = 129280 := by exact page36Good 4 (by decide)
  exact padded_page (by decide +kernel) (page37 ha)
private def page38Data : ℕ := 0x21c810e1866
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page38Checked : PLift (fastPage primes 16 15 890983 32767 133815 page38Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page38 (anchor : oddCount 890983 = 133815) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page38Data i)) = rowCount (packedEvent page38Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=890983) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page38Checked.down
private theorem page38Good : GoodPage page38Data := by
  have ha : oddCount 890983 = 133815 := by exact page37Good 4 (by decide)
  exact padded_page (by decide +kernel) (page38 ha)
private def page39Data : ℕ := 0x22e550e9865115ed07436388987c39744043a1a1c388221cbf0e1a3b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page39Checked : PLift (fastPage primes 16 15 923750 32767 138369 page39Data 5) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page39 (anchor : oddCount 923750 = 138369) :
    ∀ i < 5, oddCount (rowSlot (packedEvent page39Data i)) = rowCount (packedEvent page39Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=923750) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page39Checked.down
private theorem page39Good : GoodPage page39Data := by
  have ha : oddCount 923750 = 138369 := by exact page38Good 0 (by decide)
  exact padded_page (by decide +kernel) (page39 ha)
private def page40Data : ℕ := 0x8ff943c61904789a1dfa92236480ed185
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page40Checked : PLift (fastPage primes 16 15 956517 32767 142933 page40Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page40 (anchor : oddCount 956517 = 142933) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page40Data i)) = rowCount (packedEvent page40Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=956517) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page40Checked.down
private theorem page40Good : GoodPage page40Data := by
  have ha : oddCount 956517 = 142933 := by exact page39Good 4 (by decide)
  exact padded_page (by decide +kernel) (page40 ha)
private def page41Data : ℕ := 0x946f43e618c494461ec2ac242970f2b7f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page41Checked : PLift (fastPage primes 16 15 989284 32767 147429 page41Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page41 (anchor : oddCount 989284 = 147429) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page41Data i)) = rowCount (packedEvent page41Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=989284) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page41Checked.down
private theorem page41Good : GoodPage page41Data := by
  have ha : oddCount 989284 = 147429 := by exact page40Good 2 (by decide)
  exact padded_page (by decide +kernel) (page41 ha)
private def page42Data : ℕ := 0x4c67c2030c42632710178a130a48805288973c43fab484b32e1fa33c2551d0fb197
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page42Checked : PLift (fastPage primes 16 15 1022051 32767 151997 page42Data 6) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page42 (anchor : oddCount 1022051 = 151997) :
    ∀ i < 6, oddCount (rowSlot (packedEvent page42Data i)) = rowCount (packedEvent page42Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1022051) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page42Checked.down
private theorem page42Good : GoodPage page42Data := by
  have ha : oddCount 1022051 = 151997 := by exact page41Good 2 (by decide)
  exact padded_page (by decide +kernel) (page42 ha)
private def page43Data : ℕ := 0x274d7109861138fe88419f89bd0841bfd84d84e20b2782640d101e7f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page43Checked : PLift (fastPage primes 16 15 1054818 32767 156478 page43Data 5) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page43 (anchor : oddCount 1054818 = 156478) :
    ∀ i < 5, oddCount (rowSlot (packedEvent page43Data i)) = rowCount (packedEvent page43Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1054818) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page43Checked.down
private theorem page43Good : GoodPage page43Data := by
  have ha : oddCount 1054818 = 156478 := by exact page42Good 5 (by decide)
  exact padded_page (by decide +kernel) (page43 ha)
private def page44Data : ℕ := 0x14323088c300a16cc44505c50af62224b0275a5109e04
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page44Checked : PLift (fastPage primes 16 15 1087585 32767 160983 page44Data 4) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page44 (anchor : oddCount 1087585 = 160983) :
    ∀ i < 4, oddCount (rowSlot (packedEvent page44Data i)) = rowCount (packedEvent page44Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1087585) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page44Checked.down
private theorem page44Good : GoodPage page44Data := by
  have ha : oddCount 1087585 = 160983 := by exact page43Good 4 (by decide)
  exact padded_page (by decide +kernel) (page44 ha)
private def page45Data : ℕ := 0xa5f3446617c52f6c232f90287b71122f9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page45Checked : PLift (fastPage primes 16 15 1120352 32767 165446 page45Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page45 (anchor : oddCount 1120352 = 165446) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page45Data i)) = rowCount (packedEvent page45Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1120352) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page45Checked.down
private theorem page45Good : GoodPage page45Data := by
  have ha : oddCount 1120352 = 165446 := by exact page44Good 3 (by decide)
  exact padded_page (by decide +kernel) (page45 ha)
private def page46Data : ℕ := 0x552402430bc2a8c3121592
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page46Checked : PLift (fastPage primes 16 15 1153119 32767 169933 page46Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page46 (anchor : oddCount 1153119 = 169933) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page46Data i)) = rowCount (packedEvent page46Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1153119) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page46Checked.down
private theorem page46Good : GoodPage page46Data := by
  have ha : oddCount 1153119 = 169933 := by exact page45Good 2 (by decide)
  exact padded_page (by decide +kernel) (page46 ha)
private def page47Data : ℕ := 0x574f82530ba2ba6f1297da
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page47Checked : PLift (fastPage primes 16 15 1185886 32767 174368 page47Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page47 (anchor : oddCount 1185886 = 174368) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page47Data i)) = rowCount (packedEvent page47Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1185886) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page47Checked.down
private theorem page47Good : GoodPage page47Data := by
  have ha : oddCount 1185886 = 174368 := by exact page46Good 1 (by decide)
  exact padded_page (by decide +kernel) (page47 ha)
private def page48Data : ℕ := 0x597ca2630b82c54812e7d4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page48Checked : PLift (fastPage primes 16 15 1218653 32767 178812 page48Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page48 (anchor : oddCount 1218653 = 178812) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page48Data i)) = rowCount (packedEvent page48Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1218653) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page48Checked.down
private theorem page48Good : GoodPage page48Data := by
  have ha : oddCount 1218653 = 178812 := by exact page47Good 1 (by decide)
  exact padded_page (by decide +kernel) (page48 ha)
private def page49Data : ℕ := 0x2dd3a13985b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page49Checked : PLift (fastPage primes 16 15 1251420 32767 183269 page49Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page49 (anchor : oddCount 1251420 = 183269) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page49Data i)) = rowCount (packedEvent page49Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1251420) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page49Checked.down
private theorem page49Good : GoodPage page49Data := by
  have ha : oddCount 1251420 = 183269 := by exact page48Good 1 (by decide)
  exact padded_page (by decide +kernel) (page49 ha)
private def page50Data : ℕ := 0xbbab85061685d02827d0782de05139e44
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page50Checked : PLift (fastPage primes 16 15 1284187 32767 187706 page50Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page50 (anchor : oddCount 1284187 = 187706) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page50Data i)) = rowCount (packedEvent page50Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1284187) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page50Checked.down
private theorem page50Good : GoodPage page50Data := by
  have ha : oddCount 1284187 = 187706 := by exact page49Good 0 (by decide)
  exact padded_page (by decide +kernel) (page50 ha)
private def page51Data : ℕ := 0x2fffe149859
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page51Checked : PLift (fastPage primes 16 15 1316954 32767 192174 page51Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page51 (anchor : oddCount 1316954 = 192174) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page51Data i)) = rowCount (packedEvent page51Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1316954) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page51Checked.down
private theorem page51Good : GoodPage page51Data := by
  have ha : oddCount 1316954 = 192174 := by exact page50Good 2 (by decide)
  exact padded_page (by decide +kernel) (page51 ha)
private def page52Data : ℕ := 0xc44bc54616061f7e2a1c0030ec01506c6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page52Checked : PLift (fastPage primes 16 15 1349721 32767 196606 page52Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page52 (anchor : oddCount 1349721 = 196606) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page52Data i)) = rowCount (packedEvent page52Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1349721) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page52Checked.down
private theorem page52Good : GoodPage page52Data := by
  have ha : oddCount 1349721 = 196606 := by exact page51Good 0 (by decide)
  exact padded_page (by decide +kernel) (page52 ha)
private def page53Data : ℕ := 0xc8a2056615c6345a2ab700313041525e9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page53Checked : PLift (fastPage primes 16 15 1382488 32767 201007 page53Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page53 (anchor : oddCount 1382488 = 201007) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page53Data i)) = rowCount (packedEvent page53Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1382488) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page53Checked.down
private theorem page53Good : GoodPage page53Data := by
  have ha : oddCount 1382488 = 201007 := by exact page52Good 2 (by decide)
  exact padded_page (by decide +kernel) (page53 ha)
private def page54Data : ℕ := 0x333b0161856
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page54Checked : PLift (fastPage primes 16 15 1415255 32767 205448 page54Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page54 (anchor : oddCount 1415255 = 205448) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page54Data i)) = rowCount (packedEvent page54Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1415255) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page54Checked.down
private theorem page54Good : GoodPage page54Data := by
  have ha : oddCount 1415255 = 205448 := by exact page53Good 2 (by decide)
  exact padded_page (by decide +kernel) (page54 ha)
private def page55Data : ℕ := 0x689862d30aa33ec3166aa5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page55Checked : PLift (fastPage primes 16 15 1448022 32767 209840 page55Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page55 (anchor : oddCount 1448022 = 209840) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page55Data i)) = rowCount (packedEvent page55Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1448022) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page55Checked.down
private theorem page55Good : GoodPage page55Data := by
  have ha : oddCount 1448022 = 209840 := by exact page54Good 0 (by decide)
  exact padded_page (by decide +kernel) (page55 ha)
private def page56Data : ℕ := 0x6abfc2e30a83478116ac3f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page56Checked : PLift (fastPage primes 16 15 1480789 32767 214211 page56Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page56 (anchor : oddCount 1480789 = 214211) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page56Data i)) = rowCount (packedEvent page56Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1480789) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page56Checked.down
private theorem page56Good : GoodPage page56Data := by
  have ha : oddCount 1480789 = 214211 := by exact page55Good 1 (by decide)
  exact padded_page (by decide +kernel) (page56 ha)
private def page57Data : ℕ := 0xd9ca85e614c6c7722efe763637a177d4d
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page57Checked : PLift (fastPage primes 16 15 1513556 32767 218622 page57Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page57 (anchor : oddCount 1513556 = 218622) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page57Data i)) = rowCount (packedEvent page57Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1513556) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page57Checked.down
private theorem page57Good : GoodPage page57Data := by
  have ha : oddCount 1513556 = 218622 := by exact page56Good 1 (by decide)
  exact padded_page (by decide +kernel) (page57 ha)
private def page58Data : ℕ := 0x37849181852
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page58Checked : PLift (fastPage primes 16 15 1546323 32767 223018 page58Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page58 (anchor : oddCount 1546323 = 223018) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page58Data i)) = rowCount (packedEvent page58Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1546323) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page58Checked.down
private theorem page58Good : GoodPage page58Data := by
  have ha : oddCount 1546323 = 223018 := by exact page57Good 2 (by decide)
  exact padded_page (by decide +kernel) (page58 ha)
private def page59Data : ℕ := 0x38987189851
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page59Checked : PLift (fastPage primes 16 15 1579090 32767 227401 page59Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page59 (anchor : oddCount 1579090 = 227401) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page59Data i)) = rowCount (packedEvent page59Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1579090) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page59Checked.down
private theorem page59Good : GoodPage page59Data := by
  have ha : oddCount 1579090 = 227401 := by exact page58Good 0 (by decide)
  exact padded_page (by decide +kernel) (page59 ha)
private def page60Data : ℕ := 0x39aa5191850
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page60Checked : PLift (fastPage primes 16 15 1611857 32767 231815 page60Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page60 (anchor : oddCount 1611857 = 231815) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page60Data i)) = rowCount (packedEvent page60Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1611857) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page60Checked.down
private theorem page60Good : GoodPage page60Data := by
  have ha : oddCount 1611857 = 231815 := by exact page59Good 0 (by decide)
  exact padded_page (by decide +kernel) (page60 ha)
private def page61Data : ℕ := 0x3ab9919984f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page61Checked : PLift (fastPage primes 16 15 1644624 32767 236197 page61Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page61 (anchor : oddCount 1644624 = 236197) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page61Data i)) = rowCount (packedEvent page61Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1644624) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page61Checked.down
private theorem page61Good : GoodPage page61Data := by
  have ha : oddCount 1644624 = 236197 := by exact page60Good 0 (by decide)
  exact padded_page (by decide +kernel) (page61 ha)
private def page62Data : ℕ := 0x7795434309c3b08719bdec
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page62Checked : PLift (fastPage primes 16 15 1677391 32767 240537 page62Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page62 (anchor : oddCount 1677391 = 240537) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page62Data i)) = rowCount (packedEvent page62Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1677391) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page62Checked.down
private theorem page62Good : GoodPage page62Data := by
  have ha : oddCount 1677391 = 240537 := by exact page61Good 0 (by decide)
  exact padded_page (by decide +kernel) (page62 ha)
private def page63Data : ℕ := 0x79afc35309a3befb1a298c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page63Checked : PLift (fastPage primes 16 15 1710158 32767 244906 page63Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page63 (anchor : oddCount 1710158 = 244906) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page63Data i)) = rowCount (packedEvent page63Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1710158) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page63Checked.down
private theorem page63Good : GoodPage page63Data := by
  have ha : oddCount 1710158 = 244906 := by exact page62Good 1 (by decide)
  exact padded_page (by decide +kernel) (page63 ha)
private def page64Data : ℕ := 0x3de381b184c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page64Checked : PLift (fastPage primes 16 15 1742925 32767 249214 page64Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page64 (anchor : oddCount 1742925 = 249214) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page64Data i)) = rowCount (packedEvent page64Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1742925) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page64Checked.down
private theorem page64Good : GoodPage page64Data := by
  have ha : oddCount 1742925 = 249214 := by exact page63Good 1 (by decide)
  exact padded_page (by decide +kernel) (page64 ha)
private def page65Data : ℕ := 0x7deb83730963e3cf1b4208
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page65Checked : PLift (fastPage primes 16 15 1775692 32767 253496 page65Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page65 (anchor : oddCount 1775692 = 253496) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page65Data i)) = rowCount (packedEvent page65Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1775692) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page65Checked.down
private theorem page65Good : GoodPage page65Data := by
  have ha : oddCount 1775692 = 253496 := by exact page64Good 0 (by decide)
  exact padded_page (by decide +kernel) (page65 ha)
private def page66Data : ℕ := 0x8009a3830943f3bf1bb880
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page66Checked : PLift (fastPage primes 16 15 1808459 32767 257884 page66Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page66 (anchor : oddCount 1808459 = 257884) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page66Data i)) = rowCount (packedEvent page66Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1808459) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page66Checked.down
private theorem page66Good : GoodPage page66Data := by
  have ha : oddCount 1808459 = 257884 := by exact page65Good 1 (by decide)
  exact padded_page (by decide +kernel) (page66 ha)
private def page67Data : ℕ := 0x4114a1c9849
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page67Checked : PLift (fastPage primes 16 15 1841226 32767 262221 page67Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page67 (anchor : oddCount 1841226 = 262221) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page67Data i)) = rowCount (packedEvent page67Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1841226) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page67Checked.down
private theorem page67Good : GoodPage page67Data := by
  have ha : oddCount 1841226 = 262221 := by exact page66Good 1 (by decide)
  exact padded_page (by decide +kernel) (page67 ha)
private def page68Data : ℕ := 0x422211d1848
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page68Checked : PLift (fastPage primes 16 15 1873993 32767 266570 page68Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page68 (anchor : oddCount 1873993 = 266570) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page68Data i)) = rowCount (packedEvent page68Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1873993) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page68Checked.down
private theorem page68Good : GoodPage page68Data := by
  have ha : oddCount 1873993 = 266570 := by exact page67Good 0 (by decide)
  exact padded_page (by decide +kernel) (page68 ha)
private def page69Data : ℕ := 0x433021d9847
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page69Checked : PLift (fastPage primes 16 15 1906760 32767 270881 page69Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page69 (anchor : oddCount 1906760 = 270881) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page69Data i)) = rowCount (packedEvent page69Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1906760) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page69Checked.down
private theorem page69Good : GoodPage page69Data := by
  have ha : oddCount 1906760 = 270881 := by exact page68Good 0 (by decide)
  exact padded_page (by decide +kernel) (page69 ha)
private def page70Data : ℕ := 0x11101478611887fde3bf300434391da11c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page70Checked : PLift (fastPage primes 16 15 1939527 32767 275202 page70Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page70 (anchor : oddCount 1939527 = 275202) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page70Data i)) = rowCount (packedEvent page70Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1939527) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page70Checked.down
private theorem page70Good : GoodPage page70Data := by
  have ha : oddCount 1939527 = 275202 := by exact page69Good 0 (by decide)
  exact padded_page (by decide +kernel) (page70 ha)
private def page71Data : ℕ := 0x454a51e9845
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page71Checked : PLift (fastPage primes 16 15 1972294 32767 279557 page71Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page71 (anchor : oddCount 1972294 = 279557) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page71Data i)) = rowCount (packedEvent page71Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=1972294) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page71Checked.down
private theorem page71Good : GoodPage page71Data := by
  have ha : oddCount 1972294 = 279557 := by exact page70Good 2 (by decide)
  exact padded_page (by decide +kernel) (page71 ha)
private def page72Data : ℕ := 0x465a41f1844
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page72Checked : PLift (fastPage primes 16 15 2005061 32767 283813 page72Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page72 (anchor : oddCount 2005061 = 283813) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page72Data i)) = rowCount (packedEvent page72Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2005061) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page72Checked.down
private theorem page72Good : GoodPage page72Data := by
  have ha : oddCount 2005061 = 283813 := by exact page71Good 0 (by decide)
  exact padded_page (by decide +kernel) (page72 ha)
private def page73Data : ℕ := 0x476491f9843
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page73Checked : PLift (fastPage primes 16 15 2037828 32767 288164 page73Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page73 (anchor : oddCount 2037828 = 288164) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page73Data i)) = rowCount (packedEvent page73Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2037828) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page73Checked.down
private theorem page73Good : GoodPage page73Data := by
  have ha : oddCount 2037828 = 288164 := by exact page72Good 0 (by decide)
  exact padded_page (by decide +kernel) (page73 ha)
private def page74Data : ℕ := 0x48744201842
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page74Checked : PLift (fastPage primes 16 15 2070595 32767 292425 page74Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page74 (anchor : oddCount 2070595 = 292425) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page74Data i)) = rowCount (packedEvent page74Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2070595) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page74Checked.down
private theorem page74Good : GoodPage page74Data := by
  have ha : oddCount 2070595 = 292425 := by exact page73Good 0 (by decide)
  exact padded_page (by decide +kernel) (page74 ha)
private def page75Data : ℕ := 0x497f0209841
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page75Checked : PLift (fastPage primes 16 15 2103362 32767 296772 page75Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page75 (anchor : oddCount 2103362 = 296772) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page75Data i)) = rowCount (packedEvent page75Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2103362) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page75Checked.down
private theorem page75Good : GoodPage page75Data := by
  have ha : oddCount 2103362 = 296772 := by exact page74Good 0 (by decide)
  exact padded_page (by decide +kernel) (page75 ha)
private def page76Data : ℕ := 0x4a898211840
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page76Checked : PLift (fastPage primes 16 15 2136129 32767 301040 page76Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page76 (anchor : oddCount 2136129 = 301040) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page76Data i)) = rowCount (packedEvent page76Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2136129) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page76Checked.down
private theorem page76Good : GoodPage page76Data := by
  have ha : oddCount 2136129 = 301040 := by exact page75Good 0 (by decide)
  exact padded_page (by decide +kernel) (page76 ha)
private def page77Data : ℕ := 0x4b93421983f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page77Checked : PLift (fastPage primes 16 15 2168896 32767 305304 page77Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page77 (anchor : oddCount 2168896 = 305304) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page77Data i)) = rowCount (packedEvent page77Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2168896) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page77Checked.down
private theorem page77Good : GoodPage page77Data := by
  have ha : oddCount 2168896 = 305304 := by exact page76Good 0 (by decide)
  exact padded_page (by decide +kernel) (page77 ha)
private def page78Data : ℕ := 0x4ca3122183e
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page78Checked : PLift (fastPage primes 16 15 2201663 32767 309556 page78Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page78 (anchor : oddCount 2201663 = 309556) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page78Data i)) = rowCount (packedEvent page78Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2201663) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page78Checked.down
private theorem page78Good : GoodPage page78Data := by
  have ha : oddCount 2201663 = 309556 := by exact page77Good 0 (by decide)
  exact padded_page (by decide +kernel) (page78 ha)
private def page79Data : ℕ := 0x4dad122983d
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page79Checked : PLift (fastPage primes 16 15 2234430 32767 313905 page79Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page79 (anchor : oddCount 2234430 = 313905) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page79Data i)) = rowCount (packedEvent page79Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2234430) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page79Checked.down
private theorem page79Good : GoodPage page79Data := by
  have ha : oddCount 2234430 = 313905 := by exact page78Good 0 (by decide)
  exact padded_page (by decide +kernel) (page79 ha)
private def page80Data : ℕ := 0x4eb8123183c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page80Checked : PLift (fastPage primes 16 15 2267197 32767 318161 page80Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page80 (anchor : oddCount 2267197 = 318161) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page80Data i)) = rowCount (packedEvent page80Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2267197) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page80Checked.down
private theorem page80Good : GoodPage page80Data := by
  have ha : oddCount 2267197 = 318161 := by exact page79Good 0 (by decide)
  exact padded_page (by decide +kernel) (page80 ha)
private def page81Data : ℕ := 0x4fc1c23983b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page81Checked : PLift (fastPage primes 16 15 2299964 32767 322433 page81Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page81 (anchor : oddCount 2299964 = 322433) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page81Data i)) = rowCount (packedEvent page81Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2299964) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page81Checked.down
private theorem page81Good : GoodPage page81Data := by
  have ha : oddCount 2299964 = 322433 := by exact page80Good 0 (by decide)
  exact padded_page (by decide +kernel) (page81 ha)
private def page82Data : ℕ := 0x50ce624183a
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page82Checked : PLift (fastPage primes 16 15 2332731 32767 326684 page82Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page82 (anchor : oddCount 2332731 = 326684) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page82Data i)) = rowCount (packedEvent page82Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2332731) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page82Checked.down
private theorem page82Good : GoodPage page82Data := by
  have ha : oddCount 2332731 = 326684 := by exact page81Good 0 (by decide)
  exact padded_page (by decide +kernel) (page82 ha)
private def page83Data : ℕ := 0x51d6a249839
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page83Checked : PLift (fastPage primes 16 15 2365498 32767 330982 page83Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page83 (anchor : oddCount 2365498 = 330982) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page83Data i)) = rowCount (packedEvent page83Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2365498) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page83Checked.down
private theorem page83Good : GoodPage page83Data := by
  have ha : oddCount 2365498 = 330982 := by exact page82Good 0 (by decide)
  exact padded_page (by decide +kernel) (page83 ha)
private def page84Data : ℕ := 0x52e18251838
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page84Checked : PLift (fastPage primes 16 15 2398265 32767 335210 page84Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page84 (anchor : oddCount 2398265 = 335210) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page84Data i)) = rowCount (packedEvent page84Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2398265) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page84Checked.down
private theorem page84Good : GoodPage page84Data := by
  have ha : oddCount 2398265 = 335210 := by exact page83Good 0 (by decide)
  exact padded_page (by decide +kernel) (page84 ha)
private def page85Data : ℕ := 0x53ee4259837
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page85Checked : PLift (fastPage primes 16 15 2431032 32767 339480 page85Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page85 (anchor : oddCount 2431032 = 339480) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page85Data i)) = rowCount (packedEvent page85Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2431032) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page85Checked.down
private theorem page85Good : GoodPage page85Data := by
  have ha : oddCount 2431032 = 339480 := by exact page84Good 0 (by decide)
  exact padded_page (by decide +kernel) (page85 ha)
private def page86Data : ℕ := 0x54fb3261836
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page86Checked : PLift (fastPage primes 16 15 2463799 32767 343780 page86Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page86 (anchor : oddCount 2463799 = 343780) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page86Data i)) = rowCount (packedEvent page86Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2463799) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page86Checked.down
private theorem page86Good : GoodPage page86Data := by
  have ha : oddCount 2463799 = 343780 := by exact page85Good 0 (by decide)
  exact padded_page (by decide +kernel) (page86 ha)
private def page87Data : ℕ := 0x56031269835
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page87Checked : PLift (fastPage primes 16 15 2496566 32767 348083 page87Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page87 (anchor : oddCount 2496566 = 348083) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page87Data i)) = rowCount (packedEvent page87Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2496566) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page87Checked.down
private theorem page87Good : GoodPage page87Data := by
  have ha : oddCount 2496566 = 348083 := by exact page86Good 0 (by decide)
  exact padded_page (by decide +kernel) (page87 ha)
private def page88Data : ℕ := 0xae1704e3068566cf26cba4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page88Checked : PLift (fastPage primes 16 15 2529333 32767 352305 page88Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page88 (anchor : oddCount 2529333 = 352305) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page88Data i)) = rowCount (packedEvent page88Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2529333) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page88Checked.down
private theorem page88Good : GoodPage page88Data := by
  have ha : oddCount 2529333 = 352305 := by exact page87Good 0 (by decide)
  exact padded_page (by decide +kernel) (page88 ha)
private def page89Data : ℕ := 0x58128279833
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page89Checked : PLift (fastPage primes 16 15 2562100 32767 356536 page89Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page89 (anchor : oddCount 2562100 = 356536) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page89Data i)) = rowCount (packedEvent page89Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2562100) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page89Checked.down
private theorem page89Good : GoodPage page89Data := by
  have ha : oddCount 2562100 = 356536 := by exact page88Good 1 (by decide)
  exact padded_page (by decide +kernel) (page89 ha)
private def page90Data : ℕ := 0x591e2281832
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page90Checked : PLift (fastPage primes 16 15 2594867 32767 360744 page90Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page90 (anchor : oddCount 2594867 = 360744) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page90Data i)) = rowCount (packedEvent page90Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2594867) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page90Checked.down
private theorem page90Good : GoodPage page90Data := by
  have ha : oddCount 2594867 = 360744 := by exact page89Good 0 (by decide)
  exact padded_page (by decide +kernel) (page90 ha)
private def page91Data : ℕ := 0x5a255289831
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page91Checked : PLift (fastPage primes 16 15 2627634 32767 365026 page91Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page91 (anchor : oddCount 2627634 = 365026) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page91Data i)) = rowCount (packedEvent page91Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2627634) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page91Checked.down
private theorem page91Good : GoodPage page91Data := by
  have ha : oddCount 2627634 = 365026 := by exact page90Good 0 (by decide)
  exact padded_page (by decide +kernel) (page91 ha)
private def page92Data : ℕ := 0x5b2f1291830
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page92Checked : PLift (fastPage primes 16 15 2660401 32767 369237 page92Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page92 (anchor : oddCount 2660401 = 369237) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page92Data i)) = rowCount (packedEvent page92Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2660401) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page92Checked.down
private theorem page92Good : GoodPage page92Data := by
  have ha : oddCount 2660401 = 369237 := by exact page91Good 0 (by decide)
  exact padded_page (by decide +kernel) (page92 ha)
private def page93Data : ℕ := 0x5c36d29982f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page93Checked : PLift (fastPage primes 16 15 2693168 32767 373489 page93Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page93 (anchor : oddCount 2693168 = 373489) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page93Data i)) = rowCount (packedEvent page93Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2693168) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page93Checked.down
private theorem page93Good : GoodPage page93Data := by
  have ha : oddCount 2693168 = 373489 := by exact page92Good 0 (by decide)
  exact padded_page (by decide +kernel) (page93 ha)
private def page94Data : ℕ := 0x5d3d42a182e
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page94Checked : PLift (fastPage primes 16 15 2725935 32767 377709 page94Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page94 (anchor : oddCount 2725935 = 377709) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page94Data i)) = rowCount (packedEvent page94Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2725935) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page94Checked.down
private theorem page94Good : GoodPage page94Data := by
  have ha : oddCount 2725935 = 377709 := by exact page93Good 0 (by decide)
  exact padded_page (by decide +kernel) (page94 ha)
private def page95Data : ℕ := 0x5e42e2a982d
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page95Checked : PLift (fastPage primes 16 15 2758702 32767 381908 page95Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page95 (anchor : oddCount 2758702 = 381908) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page95Data i)) = rowCount (packedEvent page95Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2758702) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page95Checked.down
private theorem page95Good : GoodPage page95Data := by
  have ha : oddCount 2758702 = 381908 := by exact page94Good 0 (by decide)
  exact padded_page (by decide +kernel) (page95 ha)
private def page96Data : ℕ := 0x5f48e2b182c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page96Checked : PLift (fastPage primes 16 15 2791469 32767 386094 page96Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page96 (anchor : oddCount 2791469 = 386094) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page96Data i)) = rowCount (packedEvent page96Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2791469) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page96Checked.down
private theorem page96Good : GoodPage page96Data := by
  have ha : oddCount 2791469 = 386094 := by exact page95Good 0 (by decide)
  exact padded_page (by decide +kernel) (page96 ha)
private def page97Data : ℕ := 0x6050c2b982b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page97Checked : PLift (fastPage primes 16 15 2824236 32767 390286 page97Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page97 (anchor : oddCount 2824236 = 390286) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page97Data i)) = rowCount (packedEvent page97Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2824236) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page97Checked.down
private theorem page97Good : GoodPage page97Data := by
  have ha : oddCount 2824236 = 390286 := by exact page96Good 0 (by decide)
  exact padded_page (by decide +kernel) (page97 ha)
private def page98Data : ℕ := 0x615612c182a
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page98Checked : PLift (fastPage primes 16 15 2857003 32767 394508 page98Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page98 (anchor : oddCount 2857003 = 394508) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page98Data i)) = rowCount (packedEvent page98Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2857003) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page98Checked.down
private theorem page98Good : GoodPage page98Data := by
  have ha : oddCount 2857003 = 394508 := by exact page97Good 0 (by decide)
  exact padded_page (by decide +kernel) (page98 ha)
private def page99Data : ℕ := 0x625ba2c9829
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page99Checked : PLift (fastPage primes 16 15 2889770 32767 398689 page99Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page99 (anchor : oddCount 2889770 = 398689) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page99Data i)) = rowCount (packedEvent page99Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2889770) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page99Checked.down
private theorem page99Good : GoodPage page99Data := by
  have ha : oddCount 2889770 = 398689 := by exact page98Good 0 (by decide)
  exact padded_page (by decide +kernel) (page99 ha)
private def page100Data : ℕ := 0x6364d2d1828
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page100Checked : PLift (fastPage primes 16 15 2922537 32767 402874 page100Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page100 (anchor : oddCount 2922537 = 402874) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page100Data i)) = rowCount (packedEvent page100Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2922537) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page100Checked.down
private theorem page100Good : GoodPage page100Data := by
  have ha : oddCount 2922537 = 402874 := by exact page99Good 0 (by decide)
  exact padded_page (by decide +kernel) (page100 ha)
private def page101Data : ℕ := 0x646bb2d9827
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page101Checked : PLift (fastPage primes 16 15 2955304 32767 407117 page101Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page101 (anchor : oddCount 2955304 = 407117) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page101Data i)) = rowCount (packedEvent page101Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2955304) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page101Checked.down
private theorem page101Good : GoodPage page101Data := by
  have ha : oddCount 2955304 = 407117 := by exact page100Good 0 (by decide)
  exact padded_page (by decide +kernel) (page101 ha)
private def page102Data : ℕ := 0x657202e1826
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page102Checked : PLift (fastPage primes 16 15 2988071 32767 411323 page102Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page102 (anchor : oddCount 2988071 = 411323) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page102Data i)) = rowCount (packedEvent page102Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=2988071) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page102Checked.down
private theorem page102Good : GoodPage page102Data := by
  have ha : oddCount 2988071 = 411323 := by exact page101Good 0 (by decide)
  exact padded_page (by decide +kernel) (page102 ha)
private def page103Data : ℕ := 0x6677d2e9825
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page103Checked : PLift (fastPage primes 16 15 3020838 32767 415520 page103Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page103 (anchor : oddCount 3020838 = 415520) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page103Data i)) = rowCount (packedEvent page103Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=3020838) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page103Checked.down
private theorem page103Good : GoodPage page103Data := by
  have ha : oddCount 3020838 = 415520 := by exact page102Good 0 (by decide)
  exact padded_page (by decide +kernel) (page103 ha)
private def page104Data : ℕ := 0x677f02f1824
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page104Checked : PLift (fastPage primes 16 15 3053605 32767 419709 page104Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page104 (anchor : oddCount 3053605 = 419709) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page104Data i)) = rowCount (packedEvent page104Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=3053605) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page104Checked.down
private theorem page104Good : GoodPage page104Data := by
  have ha : oddCount 3053605 = 419709 := by exact page103Good 0 (by decide)
  exact padded_page (by decide +kernel) (page104 ha)
private def page105Data : ℕ := 0x688252f9823
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page105Checked : PLift (fastPage primes 16 15 3086372 32767 423920 page105Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page105 (anchor : oddCount 3086372 = 423920) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page105Data i)) = rowCount (packedEvent page105Data i) :=
  fastPage_sound (width:=32767) (bound:=2501) (base:=3086372) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page105Checked.down
private theorem page105Good : GoodPage page105Data := by
  have ha : oddCount 3086372 = 423920 := by exact page104Good 0 (by decide)
  exact padded_page (by decide +kernel) (page105 ha)
private def page106Data : ℕ := 0x68bdf2fb584
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page106Checked : PLift (fastPage primes 14 13 3119139 7521 428069 page106Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page106 (anchor : oddCount 3119139 = 428069) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page106Data i)) = rowCount (packedEvent page106Data i) :=
  fastPage_sound (width:=7521) (bound:=2501) (base:=3119139) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page106Checked.down
private theorem page106Good : GoodPage page106Data := by
  have ha : oddCount 3119139 = 428069 := by exact page105Good 0 (by decide)
  exact padded_page (by decide +kernel) (page106 ha)
private theorem empty_pages : ∀ q ∈ ([] : List ℕ), GoodPage q := by simp
private def pages0 : List ℕ := [page0Data,page1Data,page2Data,page3Data,page4Data,page5Data,page6Data,page7Data]
private theorem pages0Good : ∀ q ∈ pages0, GoodPage q := (cons_good_page page0Good (cons_good_page page1Good (cons_good_page page2Good (cons_good_page page3Good (cons_good_page page4Good (cons_good_page page5Good (cons_good_page page6Good (cons_good_page page7Good empty_pages))))))))
private def pages8 : List ℕ := [page8Data,page9Data,page10Data,page11Data,page12Data,page13Data,page14Data,page15Data]
private theorem pages8Good : ∀ q ∈ pages8, GoodPage q := (cons_good_page page8Good (cons_good_page page9Good (cons_good_page page10Good (cons_good_page page11Good (cons_good_page page12Good (cons_good_page page13Good (cons_good_page page14Good (cons_good_page page15Good empty_pages))))))))
private def pages16 : List ℕ := [page16Data,page17Data,page18Data,page19Data,page20Data,page21Data,page22Data,page23Data]
private theorem pages16Good : ∀ q ∈ pages16, GoodPage q := (cons_good_page page16Good (cons_good_page page17Good (cons_good_page page18Good (cons_good_page page19Good (cons_good_page page20Good (cons_good_page page21Good (cons_good_page page22Good (cons_good_page page23Good empty_pages))))))))
private def pages24 : List ℕ := [page24Data,page25Data,page26Data,page27Data,page28Data,page29Data,page30Data,page31Data]
private theorem pages24Good : ∀ q ∈ pages24, GoodPage q := (cons_good_page page24Good (cons_good_page page25Good (cons_good_page page26Good (cons_good_page page27Good (cons_good_page page28Good (cons_good_page page29Good (cons_good_page page30Good (cons_good_page page31Good empty_pages))))))))
private def pages32 : List ℕ := [page32Data,page33Data,page34Data,page35Data,page36Data,page37Data,page38Data,page39Data]
private theorem pages32Good : ∀ q ∈ pages32, GoodPage q := (cons_good_page page32Good (cons_good_page page33Good (cons_good_page page34Good (cons_good_page page35Good (cons_good_page page36Good (cons_good_page page37Good (cons_good_page page38Good (cons_good_page page39Good empty_pages))))))))
private def pages40 : List ℕ := [page40Data,page41Data,page42Data,page43Data,page44Data,page45Data,page46Data,page47Data]
private theorem pages40Good : ∀ q ∈ pages40, GoodPage q := (cons_good_page page40Good (cons_good_page page41Good (cons_good_page page42Good (cons_good_page page43Good (cons_good_page page44Good (cons_good_page page45Good (cons_good_page page46Good (cons_good_page page47Good empty_pages))))))))
private def pages48 : List ℕ := [page48Data,page49Data,page50Data,page51Data,page52Data,page53Data,page54Data,page55Data]
private theorem pages48Good : ∀ q ∈ pages48, GoodPage q := (cons_good_page page48Good (cons_good_page page49Good (cons_good_page page50Good (cons_good_page page51Good (cons_good_page page52Good (cons_good_page page53Good (cons_good_page page54Good (cons_good_page page55Good empty_pages))))))))
private def pages56 : List ℕ := [page56Data,page57Data,page58Data,page59Data,page60Data,page61Data,page62Data,page63Data]
private theorem pages56Good : ∀ q ∈ pages56, GoodPage q := (cons_good_page page56Good (cons_good_page page57Good (cons_good_page page58Good (cons_good_page page59Good (cons_good_page page60Good (cons_good_page page61Good (cons_good_page page62Good (cons_good_page page63Good empty_pages))))))))
private def pages64 : List ℕ := [page64Data,page65Data,page66Data,page67Data,page68Data,page69Data,page70Data,page71Data]
private theorem pages64Good : ∀ q ∈ pages64, GoodPage q := (cons_good_page page64Good (cons_good_page page65Good (cons_good_page page66Good (cons_good_page page67Good (cons_good_page page68Good (cons_good_page page69Good (cons_good_page page70Good (cons_good_page page71Good empty_pages))))))))
private def pages72 : List ℕ := [page72Data,page73Data,page74Data,page75Data,page76Data,page77Data,page78Data,page79Data]
private theorem pages72Good : ∀ q ∈ pages72, GoodPage q := (cons_good_page page72Good (cons_good_page page73Good (cons_good_page page74Good (cons_good_page page75Good (cons_good_page page76Good (cons_good_page page77Good (cons_good_page page78Good (cons_good_page page79Good empty_pages))))))))
private def pages80 : List ℕ := [page80Data,page81Data,page82Data,page83Data,page84Data,page85Data,page86Data,page87Data]
private theorem pages80Good : ∀ q ∈ pages80, GoodPage q := (cons_good_page page80Good (cons_good_page page81Good (cons_good_page page82Good (cons_good_page page83Good (cons_good_page page84Good (cons_good_page page85Good (cons_good_page page86Good (cons_good_page page87Good empty_pages))))))))
private def pages88 : List ℕ := [page88Data,page89Data,page90Data,page91Data,page92Data,page93Data,page94Data,page95Data]
private theorem pages88Good : ∀ q ∈ pages88, GoodPage q := (cons_good_page page88Good (cons_good_page page89Good (cons_good_page page90Good (cons_good_page page91Good (cons_good_page page92Good (cons_good_page page93Good (cons_good_page page94Good (cons_good_page page95Good empty_pages))))))))
private def pages96 : List ℕ := [page96Data,page97Data,page98Data,page99Data,page100Data,page101Data,page102Data,page103Data]
private theorem pages96Good : ∀ q ∈ pages96, GoodPage q := (cons_good_page page96Good (cons_good_page page97Good (cons_good_page page98Good (cons_good_page page99Good (cons_good_page page100Good (cons_good_page page101Good (cons_good_page page102Good (cons_good_page page103Good empty_pages))))))))
private def pages104 : List ℕ := [page104Data,page105Data,page106Data]
private theorem pages104Good : ∀ q ∈ pages104, GoodPage q := (cons_good_page page104Good (cons_good_page page105Good (cons_good_page page106Good empty_pages)))
private theorem append_good_pages {a b : List ℕ} (left : ∀ q ∈ a, GoodPage q)
    (right : ∀ q ∈ b, GoodPage q) : ∀ q ∈ a++b, GoodPage q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact left q h
  · exact right q h

private def allPages : List ℕ := pages0 ++ pages8 ++ pages16 ++ pages24 ++ pages32 ++ pages40 ++ pages48 ++ pages56 ++ pages64 ++ pages72 ++ pages80 ++ pages88 ++ pages96 ++ pages104
private theorem allPagesGood : ∀ q ∈ allPages, GoodPage q := (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages pages0Good pages8Good) pages16Good) pages24Good) pages32Good) pages40Good) pages48Good) pages56Good) pages64Good) pages72Good) pages80Good) pages88Good) pages96Good) pages104Good)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness2Checked : PLift (checkWitnesses allPages 2 0x813600400501c200018818c060be80440480080ec00200401c32001501580810400500580407f002802c0385e402802a00406200100200202f000801002032801001201826c00e00f0080b800400480c11300800840608400400420181d400c00e00c0de00600700606a00300380201d800c01001816000c00d00c0a400600680402f001802001008000400600803800200300401a00100180401b001801c03013001401601808000a00b00801c0020030020030000008010010000004008004000002 32 = true) := ⟨by decide +kernel⟩
private theorem witness2 : ∀ n, 2 ≤ n → n < 34 → GoodWitness n := checkWitnesses_sound allPagesGood witness2Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness34Checked : PLift (checkWitnesses allPages 34 0x5046a04f052016216014814c030c100200240185f40100120143a0010010804113002802c02087801401604080c038039008210005005804104002802c0208100140160103f800a00b0081f600500580c1d200980a002079801401605883004e0500203dc01b01b83022d02f0308040c0802c0300487c003c03e00c25c008008806129004004403093802002202059401601801432600f00f80c1b10090098060d6004804c0306a402402601834a0120130040a9002002802052801001401028000800a 32 = true) := ⟨by decide +kernel⟩
private theorem witness34 : ∀ n, 34 ≤ n → n < 66 → GoodWitness n := checkWitnesses_sound allPagesGood witness34Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness66Checked : PLift (checkWitnesses allPages 66 0x2444202202301822d01801840810c807807a01060400a00c0082fa00500602023f0210218020bc80140180105d800a00c02844602602700a1fc008808c040f000340360186f001201300c37200900980416500280301312201341400388340320330344520330340061b1004804c18126019419e0186b00120130344500330338061a9004804c0a10c00940980186940120130183f20140150020a9001001401053800800a00829400400504c46e04b04e0020a000100140104f000800a00826c004005 32 = true) := ⟨by decide +kernel⟩
private theorem witness66 : ∀ n, 66 ≤ n → n < 98 → GoodWitness n := checkWitnesses_sound allPagesGood witness66Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness98Checked : PLift (checkWitnesses allPages 98 0x2846602802902225402402580e12480ec0f002884802402503448a03603700a21100900942013f823825c09095409a09f02044e01f01f80e21f00d00d80a11700a00a20c09900d00da02445202302403827103c840c2414182842ac180ab019e1d7040494043044818239018818c13129814014c0207f001a01c00c3b200900a02424e02582702113b82402680608c80600620584b205f0618061d200480500710b806806a0c09700cc0d60504a00540570122240110118061078054058048888044046 32 = true) := ⟨by decide +kernel⟩
private theorem witness98 : ∀ n, 98 ≤ n → n < 130 → GoodWitness n := checkWitnesses_sound allPagesGood witness98Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness130Checked : PLift (checkWitnesses allPages 130 0x905640a70b182626a02a02b80b12380b80bc0b09d00c80cd02848602902a01223d012812c0510d004804c05090005205401844a0170178542c005f868c07115006c0700288600240260c05ae0d40f283828403e0428030fe802802a0187e401401504c4c005305602826502c02d83416f83984200b09b80c40ca0083940060068041c900300340a11e00a40a60a09840b00b50444b404904b84028d04784c809118009009203889803603702445e02402483a27a04004440a11b00a00a40508d4050052 32 = true) := ⟨by decide +kernel⟩
private theorem witness130 : ∀ n, 130 ≤ n → n < 162 → GoodWitness n := checkWitnesses_sound allPagesGood witness130Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness162Checked : PLift (checkWitnesses allPages 162 0xcc60e0e810a8582ed06507140b12900bc0c005894405e0600043040020030021810010018010bf800800c0085f400400607054a08008881023f010810c0c12a80d00d40085e40040060444da04b04e00217600100182215d827c2a202888c02602706c53207a08281a25701c81cc3c18484284f005893405e05f0404c404604883028203603901713f01a01b22b0d402b03a905c4f606806c80216500100180811c00800840789740840860384b003d03e01824f01981a01c14a01f821a060938066068 32 = true) := ⟨by decide +kernel⟩
private theorem witness162 : ∀ n, 162 ≤ n → n < 194 → GoodWitness n := checkWitnesses_sound allPagesGood witness162Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness194Checked : PLift (checkWitnesses allPages 194 0x304be03503602227902682801715201a81c00b8a8c0d40e00083fc0060070041fc0030038020fc801801c100b3c13014308059c0980a181224e01301382417082b02de0a0a240ba0bf05051005d05f80c23200c00c404110003c03e0d8ac00f810a018462018018810246010811014141817017c118b6814c1620b85fa0d20ef81825c01a81ac0c12d80d40d605094005605706854e07607f01c26301f81fc03108002802c01883c01401600c41c00a00b00e23b00e00e809124009809a100af812a13e 32 = true) := ⟨by decide +kernel⟩
private theorem witness194 : ∀ n, 194 ≤ n → n < 226 → GoodWitness n := checkWitnesses_sound allPagesGood witness194Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness226Checked : PLift (checkWitnesses allPages 226 0x4050004904c06833f07988c42b189832c38e03892403a03c08c5e60aa0b503a2de04504980c13480d80dc0b0ab40ce0d80344e003b03c06e34307f894c1b16381fc21e0809fc09209705053605e06102829a02f03082217402942ba238d982683120c86460e810b04c2f705a86285f1d385dc8720b0aa00ce0d702049802202281826401b01b40f13a81101180308f403003206c57e07e0868482ea05685c81d1640224246090a0c0a60ab04850205305583e2d404984e41414901741800f8b40126139 32 = true) := ⟨by decide +kernel⟩
private theorem witness226 : ∀ n, 226 ≤ n → n < 258 → GoodWitness n := checkWitnesses_sound allPagesGood witness226Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness258Checked : PLift (checkWitnesses allPages 258 0x284cc02d02d814265016816c1f17a025c2820d0b7c0f61080886080a70b181626e0190194531d8856c766258e6428a3500b46620d30f181c27c02082101214f815415e088a6009e0a40ac63e0cc0e582028f0250264101470128132180cec1c22050885f40a60b082028d025026410146012813205097c05805a0a86320c70df0462fc05585b04d1c885286c6088a4009e0a300c43a00b00b87435908609ec0310e002c02e0288d802802900c43600b00b80a23500a00a40511a00500520288cc028029 32 = true) := ⟨by decide +kernel⟩
private theorem witness258 : ∀ n, 258 ≤ n → n < 290 → GoodWitness n := checkWitnesses_sound allPagesGood witness258Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness290Checked : PLift (checkWitnesses allPages 290 0x7860609309c8963b80a38d68491d805086820509bc05a05c04c57005b05e07236e08589e81616681a41bc02890c02802a09c6500be0d084831705905f8051210050054130c7817219501448201401500a24000a00a88824386f8ccc0f8c001301430c06a20e41058362e60410454381b284184d60c0b700e20f302c4e603203301225f01401443e1ba846c568138c7017a19f09c6360bd0cf81c284021021413157816c1760609d806e0700a46440c50db02029702502681f17b025c282108c08144158 32 = true) := ⟨by decide +kernel⟩
private theorem witness290 : ∀ n, 290 ≤ n → n < 322 → GoodWitness n := checkWitnesses_sound allPagesGood witness290Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness322Checked : PLift (checkWitnesses allPages 322 0xc45800b00c0282d3031032803114802c0300f0c2412813c04456c05105405a35d06b87b82319382bc2ec060a1807007203050603803901828201c01c81f186026828e080ab009809d11876a13919009e3d10aa0e480f1510118124078a8408c09201047401001080823900800842619a02e83300208e002002104856e05605902c2dd035037c9f28a873cf4803896003c03e0685e207d08600c24f00c80d00d14380f40f80c0b8c0e40f50605c407207a80c24e00c80d02118682902b8128c8016c18b 32 = true) := ⟨by decide +kernel⟩
private theorem witness322 : ∀ n, 322 ≤ n → n < 354 → GoodWitness n := checkWitnesses_sound allPagesGood witness322Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness354Checked : PLift (checkWitnesses allPages 354 0x7c64209c0a58302f903a03e41817c01d01f21c8e7c21a2861388061521c706a38b07f89501d18a82402661f8ed024a2d00bc6d60e310504a34605c06441917d81e4208098b540ba0c001449601501581026701201240612b006806a080ad409809e1247a41441a685035306206d010159813013c0309540340350d07040fa1228222bd02902a4301b4039c4282a90242c63e30e872811214781e2aa023824c12161015c1680e8c2011e1310505ac06206508a3c309b0c5c0d14a80f80fa1a0dd01f2244 32 = true) := ⟨by decide +kernel⟩
private theorem witness354 : ∀ n, 354 ≤ n → n < 386 → GoodWitness n := checkWitnesses_sound allPagesGood witness354Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness386Checked : PLift (checkWitnesses allPages 386 0x1708c217a22600824600800880a14280bc0be050a0c05e05f0846840a80b293258a0e71de0311c503bc44e2d11542e64300204e402402503c32904b85042c1b683583d20409c404804a1fca221b430b85a37006d07d4361cf040c4c8068a9c07e07f0545d806706c0863d00990c1c15175819c1b01a8e5c20025706c61c08608e8723a30870a200913c00a40a82b10782cc3f808466e0a70b18122760148150331c383dc47a178dc81c820c0ac6c20d00ed8202be026827c5320905807a0138d581821aa 32 = true) := ⟨by decide +kernel⟩
private theorem witness386 : ∀ n, 386 ≤ n → n < 418 → GoodWitness n := checkWitnesses_sound allPagesGood witness386Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness418Checked : PLift (checkWitnesses allPages 418 0x11881e13e19a85438006707545322c05847ba2c92042e442b0d075c0fe1288b84850bd9148301cd83ac43e0087f80060070043fa0030038021fc001801c010fd800c00e0087e40060070043f00030038e850a0d416341f1a0027829e098b9c0be0c312081a1431a60182a601d01d40f161812012c1d0f1822a29a14088015b1d98202c9027028407134007c0802d11802ea4340b870c0e0102056371069077c5020e8568762120d6016a18a15c8a61692058ec5000d4968c1e197825c2840d0c40102113 32 = true) := ⟨by decide +kernel⟩
private theorem witness418 : ∀ n, 418 ≤ n → n < 450 → GoodWitness n := checkWitnesses_sound allPagesGood witness418Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness450Checked : PLift (checkWitnesses allPages 450 0x5861606d0740262f703003140914580a80ac26113c2a038802451402a02b0663c107d89201818d01dc1fe35943033251f06c66c08809104e37406206cc301d203b0444068af008008100c47c00c00c80623d00600646326206309683093043104991aca0219828e8242ea02d02e41e1a2826428a35133432a50f03055c03a03b0162a001a81ac2c1c703603de128d9017619903c59404904b84435c05785d4932e38730e6c050a4805e0600405b804e05106e3c408509dc8d2c60714dc603097c034036 32 = true) := ⟨by decide +kernel⟩
private theorem witness450 : ∀ n, 450 ≤ n → n < 482 → GoodWitness n := checkWitnesses_sound allPagesGood witness450Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness482Checked : PLift (checkWitnesses allPages 482 0x1188961411a00be4cc0c3922006136006c06e3c161c35a5d80184d601b01b83433d04184601d1a902502780d0cf010611806867408308c0ce5130c893c4802e006dcc840309a40360370b07400d90f98162ad01a81b03a1ee045c5460f8d6c14015403458204004109845c0a88e2c3c2010478578521a103a682e02853a03003081429c01801840e165811411a050a6c0600610ac72c0d40f301429a0180184351e5840c4c6188ed01e42300bc7540e910b84836805b863c1a197020c22e0c8c8c0fa10b 32 = true) := ⟨by decide +kernel⟩
private theorem witness482 : ∀ n, 482 ≤ n → n < 514 → GoodWitness n := checkWitnesses_sound allPagesGood witness482Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness514Checked : PLift (checkWitnesses allPages 514 0x4860a05b05e08645209c0c74321e983e4486170f141cc21002855603003100a25f00b00b43c20a047c5840a8c640d40df05463006a06f8fa5c80da9888a0361874500a1a0f5420225b1048841301811727810f0a5840914c80ac0ae2c931c2f043c0084560070080d45490cc947c1117a815416034950c32c511184a1a18a25284838105c06480512f005805a0e0d3c11e13110083212b1798343410420464081430094098040a1004a04c0f482012316601028201281304120d04bc5fe040a0004a04c 32 = true) := ⟨by decide +kernel⟩
private theorem witness514 : ∀ n, 514 ≤ n → n < 546 → GoodWitness n := checkWitnesses_sound allPagesGood witness514Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness546Checked : PLift (checkWitnesses allPages 546 0xc47b20f511c8202f90280298311ec03d4472098c480c40c904c62206206481a2df02082105626805b88363015043124a10a876c0d20f003a35e04b05001f1b482882b03095083164ae0ec83011c15c04c39c06106b8712c68698b0a0c8d200fe10f01c4fa02002100e27c0100108191a381fc21e0d8d5c1161272ecf881e24c388a46109f8ce4792e486c4be04319043826a202c57403603682e33203983dc0f17481281341b100821227605864a06e0758804460960bdc4222684d0622090c180b60bc 32 = true) := ⟨by decide +kernel⟩
private theorem witness546 : ∀ n, 546 ≤ n → n < 578 → GoodWitness n := checkWitnesses_sound allPagesGood witness546Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness578Checked : PLift (checkWitnesses allPages 578 0x847120ae0b990c6850e19ac07430106a8b6e0f0dc013a14e02857203103185e3da07608881e1b7827429c1910141f624806069a07a08283034c03d0414191aa02002220f8dd414615a09c75e0c70de9b49410f92d403320383fc4a8130e8c1861b00f88a812817103835f04884d40915480ac0b022120c27833005465806b07080c27600d80e0221c402c82fc2b141c2de41d03c5e404b04d81029701301340814b009809a1d10702342ad06469c07f08808848009e0cbc1a1ab02142380d0d5410a11c 32 = true) := ⟨by decide +kernel⟩
private theorem witness578 : ∀ n, 578 ≤ n → n < 610 → GoodWitness n := checkWitnesses_sound allPagesGood witness578Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness610Checked : PLift (checkWitnesses allPages 610 0x30d2001eb50b0984cc0ab0e801a1b0021c23e21923027632904c64c06306580a26f00b00b813192018c19627940c2bc3c70706d809209b84038f05485a0201c682a42d0058b3406e06f02c5980370378182e001e01e8211c902b82e81790041da22403c5f604b04e02431702e82fc1218b017417e35971833653f05868806f07702c34303783b81519c01ac1c47027003ecbaf08872a0b30c005e3dd076888c191ad020022422121c27a33316ca8e18023282832903303586e2e50684acc1890101ec23c 32 = true) := ⟨by decide +kernel⟩
private theorem witness610 : ∀ n, 610 ≤ n → n < 642 → GoodWitness n := checkWitnesses_sound allPagesGood witness610Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness642Checked : PLift (checkWitnesses allPages 642 0x15caa417621c0924cf0a70df01319a818c198098cd00c60cc04c6660630660e864b0d59710261e4831436a048adc0580592f52021e44e4034367043848013198018c19837990034a57d144a2e1641f305a4020728834211ce82bc2ec068bc40840861a4c0219a29500624f00600683522204204e81910541fa24d1c0c0e1a72c48563d606c87cc161a581c01de100e4c15416911c9861491af80624e00600680a16200c40c81b912822228d0d484210813989c5060ae0eec8b3808718dfc138f201901c0 32 = true) := ⟨by decide +kernel⟩
private theorem witness642 : ∀ n, 642 ≤ n → n < 674 → GoodWitness n := checkWitnesses_sound allPagesGood witness642Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness674Checked : PLift (checkWitnesses allPages 674 0xc083a0f411b8142d30190194392410464558050b480640650285a203203281e30902602782c20403804066daa003e8b8307070a09309d0da6460d115a0211d682c02f05221003ac86a10c98a13c19780c28600e00e4251e50304354030a0c0380390cc89010212e80c28200e00e4061408070072088c740b00b50b080c0df1010c25c50c71304231db82dc320118ed416e1900305ca03d03d8764830900b101c1c1824c272150f6c1aa1e80d08921051348e06440d416380412f80440482a15402d4410 32 = true) := ⟨by decide +kernel⟩
private theorem witness674 : ∀ n, 674 ≤ n → n < 706 → GoodWitness n := checkWitnesses_sound allPagesGood witness674Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness706Checked : PLift (checkWitnesses allPages 706 0x7c7560a60b082835303403680815a009c09e040acc04e04f1dcd8c1b22fc91e7c50e69d2847289052c6d02c97042fa45b2f93821e54f48ac5890ba10c82f21003c44580c0da00f810a04465605805b05640c06d87e011195016016c1e923c2502e207071809409d8423b305885e40916280b00b4048b0805805a465a8020978d0945160a98e3c502a885887be050b580640653615021f35ae06244507d0914562c305cc8601e92342502e101c53c02102203437404404881a1b982202443f9c0c37a664 32 = true) := ⟨by decide +kernel⟩
private theorem witness706 : ∀ n, 706 ≤ n → n < 738 → GoodWitness n := checkWitnesses_sound allPagesGood witness706Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness738Checked : PLift (checkWitnesses allPages 738 0x124a961501c385e44c07908bc66340065ca26088ce40b20b710ca1e13e19b09454f0aa8e503122d03ec49013900c1961c707474209b0a48443cc05a0620bf50007a13fe6d2c043eab880d490810c13e058417071081c542c585b483417110c1d82210d08ca107137aa7040109ca3c2920503483c030981831e4cb0947a80c20d68f67060db18ccff6408819b4a21940827a3340fc98c12f17f88850b0a10d04663228654a1e098d280c80ce04c6920640670102b5013813c261eb83183726a2a103e2b2a 32 = true) := ⟨by decide +kernel⟩
private theorem witness738 : ∀ n, 738 ≤ n → n < 770 → GoodWitness n := checkWitnesses_sound allPagesGood witness738Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness770Checked : PLift (checkWitnesses allPages 770 0x138b1015f1e71027c20df9a440916c80b40b61490581a61e30245b002d02d8383a204a84f85a302060c8e214104419c1d603060203e03e85e45907908c038248846054c060bfc07c07d0305fc03e03e85641e06e87f06434086509f40c0e040fa10c07475209b0a503038003e84301d1d4026c2940e8e9813614a1d4e0a1b02f2864463080095ca64a0077113823951029836d104a1213718e0985540ac8ec04c2a985647601791401e422f03861e04704a03238404184602c20f83884102c97382fc460 32 = true) := ⟨by decide +kernel⟩
private theorem witness770 : ∀ n, 770 ≤ n → n < 802 → GoodWitness n := checkWitnesses_sound allPagesGood witness770Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness802Checked : PLift (checkWitnesses allPages 802 0x144b961671fd00424600400445330005ac82a2d190c3084750f8a2012d17c866489082099c482c0853c6fe3e9f0c37665d0908040bf0d22a518110a4a802e22f03b844a16915c1d22180b48ac0e910c05a45507488601c1d6025827e0209c80240250ac88e0de0ff0965870ab8e9c1a1cd022824c46210439672f01c56202202280827100900940d185010c1127db504408d8002058c02702808a5460a30d546a3610678aa00d8e7811e1322e14801e34d30be6490c692dc8a401871ce2253250c3ba8a2 32 = true) := ⟨by decide +kernel⟩
private theorem witness802 : ∀ n, 802 ≤ n → n < 834 → GoodWitness n := checkWitnesses_sound allPagesGood witness802Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness834Checked : PLift (checkWitnesses allPages 834 0xe8a0a1211631469c20eca20c6336086489ec19923820a269409c822076fc83a3c604e85342c22e839441a349c1033a5491ecf8c1b83230ee7c00d99834402a084d462c050bc00660670285de03303385a46007508682e23203bc44e0b8e180f01020e89a212116283e3ce05405980a17700cc0ce622d003daa5f0c891410112d82435803003140f19881381422897342d03fb10ca9c14019e97aac10f327dc141b101a41ba078cbc09c0a1154c0617421883a3c004e05306b3800680ac41711841dc226 32 = true) := ⟨by decide +kernel⟩
private theorem witness834 : ∀ n, 834 ≤ n → n < 866 → GoodWitness n := checkWitnesses_sound allPagesGood witness834Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness866Checked : PLift (checkWitnesses allPages 866 0xd499010d14307a5400950bc48042106fcd24642f003deaa605c7200790818e67c10d717683726704585402e9a183144a603865a04804b05c48507808a427220833439c1c942023a2ba2151041c436c06048b07c890c7d40106f8ccc0a0da80d20de08c8160bb0cd1c8d010ffb1003a287048858e1b932c22c29f2351801cd3a48122e401681705732385ec8a22918142d240c28d3861da44288a5840a40d6c3426104284ee5f2c083d4a0d0c090c0f81210d87400d195d024207030034c1210341801a6 32 = true) := ⟨by decide +kernel⟩
private theorem witness866 : ∀ n, 866 ≤ n → n < 898 → GoodWitness n := checkWitnesses_sound allPagesGood witness866Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness898Checked : PLift (checkWitnesses allPages 898 0x118b8414c1b686c50408a0a54bc5c0079d3fa2999282e041f06c78e09109b0ae6830be115807160808808c030ab803a03b2b95861e049708e5c30a68de8894810720e2e0b8e600f21040808000af0ba88258009d0ca0db68007dd788060c5007e07f06876408c094a39080105be4005149805c06050a8043ae86f2051021c235180a29200b80c005148805c060040b700500510205b60280288d47410cf9574ee70008099b640210c3806930c49200fe12880625f006806cbd5a087a540a1a932821a286 32 = true) := ⟨by decide +kernel⟩
private theorem witness898 : ∀ n, 898 ≤ n → n < 930 → GoodWitness n := checkWitnesses_sound allPagesGood witness898Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness930Checked : PLift (checkWitnesses allPages 930 0xe8a8a1241668323b804304782622883243886f37003f4bfb08c8360bc0ce84c44f06487103b2a684985b41d953024c2da09889c0c90e20f88830de19883f2c184cc62011104c16e19003867c04904b8d07820ce15187b44006e8ca645250839472a3adc8020165d08c5c40a60db8181d282002220c0e9010011106878408c095024363030831c0d1940110116050bf00660680a08b60d10ee8604c007d0918874818718dfa53aa0c3be8cb0a48be0d60f5142a410ec21cc7340086bcbbe823e00410e2c 32 = true) := ⟨by decide +kernel⟩
private theorem witness930 : ∀ n, 930 ≤ n → n < 962 → GoodWitness n := checkWitnesses_sound allPagesGood witness930Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness962Checked : PLift (checkWitnesses allPages 962 0xd4a2a11014606a5140880a303026483f04920f100814a15e2f99001ec5140a46840b6105c452e605286c80d8f3c124138194f06199290369a8010f634c392a5047c5827d3f0040ada40e4a9011f16086e51808c0a984e32405887be2619082ba3c346a30020a7c38b26c40c291dc0917900b80ba4faa083aa85e0a08c40d20ef87c5850988c10bb60007993f02b9b002fa45b02c61a03903a0a66820b8908ca556107791682d1b1430c48405070806a0700ba7020c592b83e2c104c4606058c2c072074 32 = true) := ⟨by decide +kernel⟩
private theorem witness962 : ∀ n, 962 ≤ n → n < 994 → GoodWitness n := checkWitnesses_sound allPagesGood witness962Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness994Checked : PLift (checkWitnesses allPages 994 0x2c560010acf741a1e682342584eab003a8845188f0019327b85448806e07e8a2580076d11a35a000348576 7 = true) := ⟨by decide +kernel⟩
private theorem witness994 : ∀ n, 994 ≤ n → n < 1001 → GoodWitness n := checkWitnesses_sound allPagesGood witness994Checked.down
private theorem completed : ∀ n, 2 ≤ n → n < 1001 → GoodWitness n := (join_witness (join_witness (join_witness (join_witness (join_witness witness2 witness34) (join_witness witness66 witness98)) (join_witness (join_witness witness130 witness162) (join_witness witness194 witness226))) (join_witness (join_witness (join_witness witness258 witness290) (join_witness witness322 witness354)) (join_witness (join_witness witness386 witness418) (join_witness witness450 witness482)))) (join_witness (join_witness (join_witness (join_witness witness514 witness546) (join_witness witness578 witness610)) (join_witness (join_witness witness642 witness674) (join_witness witness706 witness738))) (join_witness (join_witness (join_witness witness770 witness802) (join_witness witness834 witness866)) (join_witness (join_witness witness898 witness930) (join_witness witness962 witness994)))))

end OMA.PrimeCountSums

theorem OMA.solution : OMA.R_oeis_a237614_R1.H1 := by
  intro n hn hi
  by_cases h : n = 1
  · subst n
    exact ⟨1, by decide, (Nat.prime_nth_prime 0).two_le, one_dvd _⟩
  · exact OMA.PrimeCountSums.completed n (by omega) (by omega)
