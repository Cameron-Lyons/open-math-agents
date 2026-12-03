import OMAReductions.R_oeis_a237612_R1

/-! A segmented sieve certifies exact odd-prime counts at the endpoints in Sun’s witness table. The packed-count lemmas are adapted from the merged proof for OeisA238568.conjecture_5.R1.H1. -/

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

private def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem roster_eq : primes = OMA.PrimeSieveBase.smallPrimes 2000 44 := by decide +kernel

private theorem roster_prime : ∀ p ∈ primes, p.Prime ∧ p%2=1 := by
  intro p hp
  rw [roster_eq] at hp
  exact ⟨OMA.PrimeSieveBase.prime_of_mem_smallPrimes (by decide) hp,
    by unfold OMA.PrimeSieveBase.smallPrimes OMA.PrimeSieveBase.checks at hp
       simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at hp
       exact hp.2.1.2⟩

private theorem roster_complete : ∀ p ≤ 2000, p.Prime → p%2=1 → p ∈ primes := by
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
  ∃ k : ℕ, 0 < k ∧ k < Nat.nth Nat.Prime (n-1) ∧ IsSquare ((k*n).primeCounting)

private def checkWitness (pages : List ℕ) (n row : ℕ) : Bool :=
  let k := row % 8192
  let left := eventAt pages (row / 8192 % 8192)
  let right := eventAt pages (row / 2^26 % 8192)
  let root := row / 2^39
  decide (2 ≤ n ∧ 0 < k ∧ rowSlot left = (k+1)/2 ∧ rowCount left+1 < n ∧
    rowSlot right = (k*n+1)/2 ∧ 1+rowCount right = root*root)

private theorem checkWitness_sound {pages : List ℕ} (good : ∀ q ∈ pages, GoodPage q)
    {n row : ℕ} (ok : checkWitness pages n row = true) : GoodWitness n := by
  let k := row % 8192
  let left := eventAt pages (row / 8192 % 8192)
  let right := eventAt pages (row / 2^26 % 8192)
  let root := row / 2^39
  obtain ⟨hn,hk,hl,hi,hr,hs⟩ := of_decide_eq_true ok
  change 0 < k at hk
  change rowSlot left = (k+1)/2 at hl
  change rowCount left+1 < n at hi
  change rowSlot right = (k*n+1)/2 at hr
  change 1+rowCount right = root*root at hs
  have l := eventAt_sound good (row / 8192 % 8192)
  have r := eventAt_sound good (row / 2^26 % 8192)
  change oddCount (rowSlot left) = rowCount left at l
  change oddCount (rowSlot right) = rowCount right at r
  have hp : 2 ≤ k*n := by
    calc
      2 ≤ n := hn
      _ ≤ k*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ k from hk)
  refine ⟨k, hk, index_bound (by omega) ?_, root, ?_⟩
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
  fastPage_sound (width:=64) (bound:=2000) (base:=0) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page0Checked.down
private theorem page0Good : GoodPage page0Data := by
  have ha : oddCount 0 = 0 := by simp [oddCount]
  exact padded_page (by decide +kernel) (page0 ha)
private def page1Data : ℕ := 0x1e80004b0000f40002500007a0001260003c0000910001e0000478000f00002380007600011a0003a00008c0001b8000430000dc0002140006c000106000360000810001a8000400000d40001fc0006a0000fc0003400007c0001a00003d8000cc0001e0000640000ee000320000760001880003a0000c40001cc000600000e40002f000071000178000380000b80001b40005c0000d80002d000069000168000340000b400019c0005a0000cc0002d000064000160000318000ac000188000560000c20002a0000600001480002f8000a4000178000520000ba0002900005b0001400002d00009c0001640004e0000ae000260000560001300002a8000980001500004a0000a600025000052000120000288000900001400004800009e0002300004e0001180002680008c000130000440000960002100004a0001080002400008400011c0004200008c000200000450000f80002200007c00010c0003e0000840001e000041
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page1Checked : PLift (fastPage primes 8 7 64 86 30 page1Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page1 (anchor : oddCount 64 = 30) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page1Data i)) = rowCount (packedEvent page1Data i) :=
  fastPage_sound (width:=86) (bound:=2000) (base:=64) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page1Checked.down
private theorem page1Good : GoodPage page1Data := by
  have ha : oddCount 64 = 30 := by exact page0Good 63 (by decide)
  exact padded_page (by decide +kernel) (page1 ha)
private def page2Data : ℕ := 0x3280008c000190000458000c800022a000630001110003180008800018c00043c000c40002140006200010700030000082000180000408000c0000202000600001000002f80007f00017c0003f0000bc0001f40005d0000f70002e80007b0001700003d4000b60001e00005a0000ec0002d00007580016000039c000aa0001be000550000de0002a00006e800150000370000a60001b2000520000d80002880006b00014400034c000a00001a40004f0000cf0002780006700013c0003340009a0001900004d0000c70002600006300012c0003000009400017e000490000bd0002480005e0001240002ec00090000172000480000b80002380005a0001180002c40008a000160000450000af0002180005600010c0002a400084000150000420000a70002080005280010400029000082000144000410000a10002080005000010400027c0008000013c0003f00009c0001f00004d8000f80002680007a0001320003d000098
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page2Checked : PLift (fastPage primes 9 8 150 130 61 page2Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page2 (anchor : oddCount 150 = 61) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page2Data i)) = rowCount (packedEvent page2Data i) :=
  fastPage_sound (width:=130) (bound:=2000) (base:=150) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page2Checked.down
private theorem page2Good : GoodPage page2Data := by
  have ha : oddCount 150 = 61 := by exact page1Good 63 (by decide)
  exact padded_page (by decide +kernel) (page2 ha)
private def page3Data : ℕ := 0xa180021a00050c0010cc0028600086400143000431000a18002180004c4000fc400240000760001200003af000900001d7000480000eb4002400007580010a00035c0007f8001950003e4000c70001c0000594000dd0002bd0006c0001530003300009f0001940004de000c30002580006180012b80030c000958001860004aa000b300021b0005900010a0002a80007f8001500003f4000a80001f9000528000f680028400077c0013800039e000990001c20004c8000e08002480006ac001220003500008f00019e000460000cd0002240006340010c0002fc00083000176000418000ba8002040005c0001020002de0007e0001630003e0000ae8001f000056c000f20002a2000780001500003c0000a78001e0000538000f000029a0007800014c0003c0000a58001dc000528000e80002840007200013d0003880009c0001b80004c4000dc000260000690001220003380008e800198000470000cc00023600065000119
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page3Checked : PLift (fastPage primes 11 10 280 796 101 page3Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page3 (anchor : oddCount 280 = 101) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page3Data i)) = rowCount (packedEvent page3Data i) :=
  fastPage_sound (width:=796) (bound:=2000) (base:=280) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page3Checked.down
private theorem page3Good : GoodPage page3Data := by
  have ha : oddCount 280 = 101 := by exact page2Good 63 (by decide)
  exact padded_page (by decide +kernel) (page3 ha)
private def page4Data : ℕ := 0x2f8000c740017c000639c00be00031cc005f00018e4002d1800bc980168c005e4800b46002f20005a300178f002d1800bc700168c005e3000b46002f16005a300178a002d1800bc480156000588000ab0002c3e0055800161e002ac000b0e801320004da8009900026d2004c8001368002640009b380120c0048fc00880002224003ff000ff3001ff8007f9000ffc003fc400780001d9800383000dac001a4000656800d200032b00069000195600348000ca9001878005de800c3c002ef0005b0001590002a30009e1001518004f0000a8c00277c005460013bc0027000090f0011f80041e0008fc0020ec0047e00107400234000806001080003bb000840001dd400420000ee800210000773001080003b9000840001dc400420000ee00021000076f001080003b700078c001b0c00370000c10001b8000607000dc00030300063c0015780031e000aba0018f00055c000c78002ad8005cc0013e0002d0000988001680004c3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page4Checked : PLift (fastPage primes 14 13 1076 5300 323 page4Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page4 (anchor : oddCount 1076 = 323) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page4Data i)) = rowCount (packedEvent page4Data i) :=
  fastPage_sound (width:=5300) (bound:=2000) (base:=1076) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page4Checked.down
private theorem page4Good : GoodPage page4Data := by
  have ha : oddCount 1076 = 323 := by exact page3Good 63 (by decide)
  exact padded_page (by decide +kernel) (page4 ha)
private def page5Data : ℕ := 0x658001d580030fc00e10c0187e00708400c3f0038400061f801c1f8030fc00e0f8017a0006c5c00b630033ee005b18019f6802d8c00cfa8016c60067d000b630033e70057c0018df802a3c00be600151e005f2e00a8f002f95005478017ca0028a000b64801450005b2200a28002d90004e18015d180270c00ae8801386005742009c3002b9f004e18015ce80270c00ae6c01386005730009c3002b93004e18015c90023fc009f5c011fe004faa008a000260a0045000130480210c0090600108600482c008430024150042180120a00210c00904c010860048240084300240f003f4001135801fa00089a800fd00044d2007e8002268003f4001133001e3c0082ec00f1e00417000738001f040039c000f81801b8c00760400dc6003afe00690001c0200348000e00801a4000700000d200037fa00690001bfc0031f800d320018fc00698c00c7e0034c40063f001a610031f800d300018fc00697c00c7e0034bc005f00018e9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page5Checked : PLift (fastPage primes 15 14 6376 8648 1520 page5Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page5 (anchor : oddCount 6376 = 1520) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page5Data i)) = rowCount (packedEvent page5Data i) :=
  fastPage_sound (width:=8648) (bound:=2000) (base:=6376) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page5Checked.down
private theorem page5Good : GoodPage page5Data := by
  have ha : oddCount 6376 = 1520 := by exact page4Good 63 (by decide)
  exact padded_page (by decide +kernel) (page5 ha)
private def page6Data : ℕ := 0xb94003937805ca001c9b802d1e00de7c0168f006f3c00afc0036170057e001b0b002ac600d1fe015630068fd00ab180347d80558c01a3e802ac600d1ee015630068f600ab180347a80558c01a3d002ac600d1e6015630068f200a680032e78050fc018ae40287e00c570013b0005fc8009d8002fe3804c8c0173580264600b9aa012980059e20094c002cf0004a6001677c0253000b3ba012980059dc0094c002ced004a600167640253000b3b0012980059d50094c002ce980483c015ba80231000a7c8011880053e2008c40029f0804620014f800220600a2ae011030051560084000274b004200013a5001ffe0097ea00fff004bf2007ff8025f8803ffc012fb401f0000928200f8000494000781802360803c0c011b0001d1000883600e880044190074400220b803a2001105801d1000882200e0f0041a8006cc001fae00366000fd6801b30007eae00d23003cff00658001d5a8032c000ead00196000756600cb0003ab2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page6Checked : PLift (fastPage primes 15 14 15024 14271 3248 page6Data 64) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page6 (anchor : oddCount 15024 = 3248) :
    ∀ i < 64, oddCount (rowSlot (packedEvent page6Data i)) = rowCount (packedEvent page6Data i) :=
  fastPage_sound (width:=14271) (bound:=2000) (base:=15024) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page6Checked.down
private theorem page6Good : GoodPage page6Data := by
  have ha : oddCount 15024 = 3248 := by exact page5Good 63 (by decide)
  exact padded_page (by decide +kernel) (page6 ha)
private def page7Data : ℕ := 0x5b1201e4dc02cb800ed900151f806fa000a8fc037cf8052e001b4f8028a300d5c501451806ae180a28c03570804e1e0199260264800c7e0012c18061d280930002fcb4047fe0175780234000b694010e400573600843c02a9100421e0154860210f00aa420108780552000843c02a8fc0421e01547c0210f00aa380102c00530d007e8c0287ac03f460143d401ce300928800e718049430070e0023acc0371e01167601b8f008b3a00dc780459c006e3c022cd80334001009a019a000804c00c7f803e5380618001e524030c000f28e0186000794600c30003ca280618001e50802f8600eb8401728007273
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page7Checked : PLift (fastPage primes 16 15 29295 32767 5928 page7Data 42) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page7 (anchor : oddCount 29295 = 5928) :
    ∀ i < 42, oddCount (rowSlot (packedEvent page7Data i)) = rowCount (packedEvent page7Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=29295) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page7Checked.down
private theorem page7Good : GoodPage page7Data := by
  have ha : oddCount 29295 = 5928 := by exact page6Good 63 (by decide)
  exact padded_page (by decide +kernel) (page7 ha)
private def page8Data : ℕ := 0x217900b93681080c05b30c07ffe02c11e03fff01608c01f8000ad7000f420053c2007446027ac00393001379301c1f8098ee00e0fc04c76c06ea002581603750012c0801ba800960300cb0c0444bc0604002035c030200101ad017a1807e4180b9a003de1005cd001ef0602e6800f780
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page8Checked : PLift (fastPage primes 16 15 62062 32767 11657 page8Data 20) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page8 (anchor : oddCount 62062 = 11657) :
    ∀ i < 20, oddCount (rowSlot (packedEvent page8Data i)) = rowCount (packedEvent page8Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=62062) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page8Checked.down
private theorem page8Good : GoodPage page8Data := by
  have ha : oddCount 62062 = 11657 := by exact page7Good 41 (by decide)
  exact padded_page (by decide +kernel) (page8 ha)
private def page9Data : ℕ := 0x57b901f26c02ac780f27b014d0c075c3c0a44003a02e04fe001c17c027f000e0bb013b0c06ebbc09b5003682204b7801a6d50253180cffd81254006654c0907e0326040483f0193000241f80c97e8120fc064bec0907e0325f20483f0192f80241f80c9798120fc064bc008c46030bfc0440f0179360220780bc9981103c05e4c00881e02f25e0440f01792e0220780bc9681103c05e4b00881e02f246043080172f2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page9Checked : PLift (fastPage primes 16 15 94829 32767 17138 page9Data 29) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page9 (anchor : oddCount 94829 = 17138) :
    ∀ i < 29, oddCount (rowSlot (packedEvent page9Data i)) = rowCount (packedEvent page9Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=94829) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page9Checked.down
private theorem page9Good : GoodPage page9Data := by
  have ha : oddCount 94829 = 17138 := by exact page8Good 19 (by decide)
  exact padded_page (by decide +kernel) (page9 ha)
private def page10Data : ℕ := 0x360a01393581ae8c09bf480d21e04bfe80690f025fee03487812ff401a43c097f980cf9004af0606683024fef032a0012402818ffc08ff480bbb00431a005ca302110002d1f81014401644007ebe80b22003f5e80591001faf302c8800fd7901644007ebbc0b22003f5dc057e301f36f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page10Checked : PLift (fastPage primes 16 15 127596 32767 22457 page10Data 20) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page10 (anchor : oddCount 127596 = 22457) :
    ∀ i < 20, oddCount (rowSlot (packedEvent page10Data i)) = rowCount (packedEvent page10Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=127596) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page10Checked.down
private theorem page10Good : GoodPage page10Data := by
  have ha : oddCount 127596 = 22457 := by exact page9Good 28 (by decide)
  exact padded_page (by decide +kernel) (page10 ha)
private def page11Data : ℕ := 0x400701793501f4a00b7ee40f78605ae1007bc302d70003d300166b181e9800b35840f4c0059ab4078ff02c4ec03c7f81627401d90c0acc200e9d00554de0738f02a1e40391c014cc001c8e00a65ec0e1c60521de070e30290e50387181487181b8fc0a00280dc7e05001206cf00277f8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page11Checked : PLift (fastPage primes 16 15 160363 32767 27668 page11Data 20) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page11 (anchor : oddCount 160363 = 27668) :
    ∀ i < 20, oddCount (rowSlot (packedEvent page11Data i)) = rowCount (packedEvent page11Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=160363) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page11Checked.down
private theorem page11Good : GoodPage page11Data := by
  have ha : oddCount 160363 = 27668 := by exact page10Good 19 (by decide)
  exact padded_page (by decide +kernel) (page11 ha)
private def page12Data : ℕ := 0x93df037269048c001b17182283c0ccce01141e06666e087230320730421f8186938210fc0c3494102c605f6400816302fb1c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page12Checked : PLift (fastPage primes 16 15 193130 32767 32782 page12Data 9) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page12 (anchor : oddCount 193130 = 32782) :
    ∀ i < 9, oddCount (rowSlot (packedEvent page12Data i)) = rowCount (packedEvent page12Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=193130) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page12Checked.down
private theorem page12Good : GoodPage page12Data := by
  have ha : oddCount 193130 = 32782 := by exact page11Good 19 (by decide)
  exact padded_page (by decide +kernel) (page12 ha)
private def page13Data : ℕ := 0x53b101f934029d800fc94014b8607cf8409f6303be0704ee801d9ee0277400ecf6413ba007679209c3f03a95804d5801cfa702648c0e55f813246072afa09798038b97
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page13Checked : PLift (fastPage primes 16 15 225897 32767 37855 page13Data 12) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page13 (anchor : oddCount 225897 = 37855) :
    ∀ i < 12, oddCount (rowSlot (packedEvent page13Data i)) = rowCount (packedEvent page13Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=225897) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page13Checked.down
private theorem page13Good : GoodPage page13Data := by
  have ha : oddCount 225897 = 37855 := by exact page12Good 8 (by decide)
  exact padded_page (by decide +kernel) (page13 ha)
private def page14Data : ℕ := 0x5d5d82393382e68c11ad401734608d68a0b4900449e205a480224ef02b7a01074cc15540080eb00a8ff03fcc3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page14Checked : PLift (fastPage primes 16 15 258664 32767 42850 page14Data 8) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page14 (anchor : oddCount 258664 = 42850) :
    ∀ i < 8, oddCount (rowSlot (packedEvent page14Data i)) = rowCount (packedEvent page14Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=258664) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page14Checked.down
private theorem page14Good : GoodPage page14Data := by
  have ha : oddCount 258664 = 42850 := by exact page13Good 11 (by decide)
  exact padded_page (by decide +kernel) (page14 ha)
private def page15Data : ℕ := 0x3379813c9981961e09bede0c94804d353
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page15Checked : PLift (fastPage primes 16 15 291431 32767 47803 page15Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page15 (anchor : oddCount 291431 = 47803) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page15Data i)) = rowCount (packedEvent page15Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=291431) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page15Checked.down
private theorem page15Good : GoodPage page15Data := by
  have ha : oddCount 291431 = 47803 := by exact page14Good 7 (by decide)
  exact padded_page (by decide +kernel) (page15 ha)
private def page16Data : ℕ := 0x383fc15c9941a8200a383c0d0700503bc
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page16Checked : PLift (fastPage primes 16 15 324198 32767 52710 page16Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page16 (anchor : oddCount 324198 = 52710) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page16Data i)) = rowCount (packedEvent page16Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=324198) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page16Checked.down
private theorem page16Good : GoodPage page16Data := by
  have ha : oddCount 324198 = 52710 := by exact page15Good 2 (by decide)
  exact padded_page (by decide +kernel) (page16 ha)
private def page17Data : ℕ := 0x3cf6017c9901cd500b31900e6a80598c6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page17Checked : PLift (fastPage primes 16 15 356965 32767 57599 page17Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page17 (anchor : oddCount 356965 = 57599) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page17Data i)) = rowCount (packedEvent page17Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=356965) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page17Checked.down
private theorem page17Good : GoodPage page17Data := by
  have ha : oddCount 356965 = 57599 := by exact page16Good 2 (by decide)
  exact padded_page (by decide +kernel) (page17 ha)
private def page18Data : ℕ := 0x41ae019c98c208060cbf86102000651f1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page18Checked : PLift (fastPage primes 16 15 389732 32767 62424 page18Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page18 (anchor : oddCount 389732 = 62424) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page18Data i)) = rowCount (packedEvent page18Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=389732) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page18Checked.down
private theorem page18Good : GoodPage page18Data := by
  have ha : oddCount 389732 = 62424 := by exact page17Good 2 (by decide)
  exact padded_page (by decide +kernel) (page18 ha)
private def page19Data : ℕ := 0x465ec1bc988224a00d83081080f067bad
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page19Checked : PLift (fastPage primes 16 15 422499 32767 67256 page19Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page19 (anchor : oddCount 422499 = 67256) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page19Data i)) = rowCount (packedEvent page19Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=422499) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page19Checked.down
private theorem page19Good : GoodPage page19Data := by
  have ha : oddCount 422499 = 67256 := by exact page18Good 2 (by decide)
  exact padded_page (by decide +kernel) (page19 ha)
private def page20Data : ℕ := 0x257fe0ee4c211aa806fae4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page20Checked : PLift (fastPage primes 16 15 455266 32767 72059 page20Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page20 (anchor : oddCount 455266 = 72059) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page20Data i)) = rowCount (packedEvent page20Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=455266) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page20Checked.down
private theorem page20Good : GoodPage page20Data := by
  have ha : oddCount 455266 = 72059 := by exact page19Good 2 (by decide)
  exact padded_page (by decide +kernel) (page20 ha)
private def page21Data : ℕ := 0x27cea0fe4c013d4807ea0a
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page21Checked : PLift (fastPage primes 16 15 488033 32767 76799 page21Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page21 (anchor : oddCount 488033 = 76799) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page21Data i)) = rowCount (packedEvent page21Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=488033) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page21Checked.down
private theorem page21Good : GoodPage page21Data := by
  have ha : oddCount 488033 = 76799 := by exact page20Good 1 (by decide)
  exact padded_page (by decide +kernel) (page21 ha)
private def page22Data : ℕ := 0x150e008725f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page22Checked : PLift (fastPage primes 16 15 520800 32767 81525 page22Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page22 (anchor : oddCount 520800 = 81525) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page22Data i)) = rowCount (packedEvent page22Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=520800) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page22Checked.down
private theorem page22Good : GoodPage page22Data := by
  have ha : oddCount 520800 = 81525 := by exact page21Good 1 (by decide)
  exact padded_page (by decide +kernel) (page22 ha)
private def page23Data : ℕ := 0x2c69611e4bc161e808e8a8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page23Checked : PLift (fastPage primes 16 15 553567 32767 86240 page23Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page23 (anchor : oddCount 553567 = 86240) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page23Data i)) = rowCount (packedEvent page23Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=553567) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page23Checked.down
private theorem page23Good : GoodPage page23Data := by
  have ha : oddCount 553567 = 86240 := by exact page22Good 0 (by decide)
  exact padded_page (by decide +kernel) (page23 ha)
private def page24Data : ℕ := 0x2eafa12e4ba17028094c0e
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page24Checked : PLift (fastPage primes 16 15 586334 32767 90955 page24Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page24 (anchor : oddCount 586334 = 90955) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page24Data i)) = rowCount (packedEvent page24Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=586334) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page24Checked.down
private theorem page24Good : GoodPage page24Data := by
  have ha : oddCount 586334 = 90955 := by exact page23Good 1 (by decide)
  exact padded_page (by decide +kernel) (page24 ha)
private def page25Data : ℕ := 0x187c309f25c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page25Checked : PLift (fastPage primes 16 15 619101 32767 95613 page25Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page25 (anchor : oddCount 619101 = 95613) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page25Data i)) = rowCount (packedEvent page25Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=619101) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page25Checked.down
private theorem page25Good : GoodPage page25Data := by
  have ha : oddCount 619101 = 95613 := by exact page24Good 1 (by decide)
  exact padded_page (by decide +kernel) (page25 ha)
private def page26Data : ℕ := 0x333ac14e4b6192800a3e26
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page26Checked : PLift (fastPage primes 16 15 651868 32767 100291 page26Data 2) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page26 (anchor : oddCount 651868 = 100291) :
    ∀ i < 2, oddCount (rowSlot (packedEvent page26Data i)) = rowCount (packedEvent page26Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=651868) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page26Checked.down
private theorem page26Good : GoodPage page26Data := by
  have ha : oddCount 651868 = 100291 := by exact page25Good 0 (by decide)
  exact padded_page (by decide +kernel) (page26 ha)
private def page27Data : ℕ := 0x6afcc2bc96833e46152f6819f230a97b0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page27Checked : PLift (fastPage primes 16 15 684635 32767 104918 page27Data 3) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page27 (anchor : oddCount 684635 = 104918) :
    ∀ i < 3, oddCount (rowSlot (packedEvent page27Data i)) = rowCount (packedEvent page27Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=684635) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page27Checked.down
private theorem page27Good : GoodPage page27Data := by
  have ha : oddCount 684635 = 104918 := by exact page26Good 1 (by decide)
  exact padded_page (by decide +kernel) (page27 ha)
private def page28Data : ℕ := 0x1be020b7259
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page28Checked : PLift (fastPage primes 16 15 717402 32767 109555 page28Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page28 (anchor : oddCount 717402 = 109555) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page28Data i)) = rowCount (packedEvent page28Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=717402) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page28Checked.down
private theorem page28Good : GoodPage page28Data := by
  have ha : oddCount 717402 = 109555 := by exact page27Good 2 (by decide)
  exact padded_page (by decide +kernel) (page28 ha)
private def page29Data : ℕ := 0x1cffa0bf258
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page29Checked : PLift (fastPage primes 16 15 750169 32767 114178 page29Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page29 (anchor : oddCount 750169 = 114178) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page29Data i)) = rowCount (packedEvent page29Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=750169) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page29Checked.down
private theorem page29Good : GoodPage page29Data := by
  have ha : oddCount 750169 = 114178 := by exact page28Good 0 (by decide)
  exact padded_page (by decide +kernel) (page29 ha)
private def page30Data : ℕ := 0x1e1d10c7257
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page30Checked : PLift (fastPage primes 16 15 782936 32767 118778 page30Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page30 (anchor : oddCount 782936 = 118778) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page30Data i)) = rowCount (packedEvent page30Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=782936) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page30Checked.down
private theorem page30Good : GoodPage page30Data := by
  have ha : oddCount 782936 = 118778 := by exact page29Good 0 (by decide)
  exact padded_page (by decide +kernel) (page30 ha)
private def page31Data : ℕ := 0x1f3a50cf256
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page31Checked : PLift (fastPage primes 16 15 815703 32767 123345 page31Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page31 (anchor : oddCount 815703 = 123345) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page31Data i)) = rowCount (packedEvent page31Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=815703) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page31Checked.down
private theorem page31Good : GoodPage page31Data := by
  have ha : oddCount 815703 = 123345 := by exact page30Good 0 (by decide)
  exact padded_page (by decide +kernel) (page31 ha)
private def page32Data : ℕ := 0x2055c0d7255
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page32Checked : PLift (fastPage primes 16 15 848470 32767 127909 page32Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page32 (anchor : oddCount 848470 = 127909) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page32Data i)) = rowCount (packedEvent page32Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=848470) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page32Checked.down
private theorem page32Good : GoodPage page32Data := by
  have ha : oddCount 848470 = 127909 := by exact page31Good 0 (by decide)
  exact padded_page (by decide +kernel) (page32 ha)
private def page33Data : ℕ := 0x217400df254
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page33Checked : PLift (fastPage primes 16 15 881237 32767 132444 page33Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page33 (anchor : oddCount 881237 = 132444) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page33Data i)) = rowCount (packedEvent page33Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=881237) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page33Checked.down
private theorem page33Good : GoodPage page33Data := by
  have ha : oddCount 881237 = 132444 := by exact page32Good 0 (by decide)
  exact padded_page (by decide +kernel) (page33 ha)
private def page34Data : ℕ := 0x2291c0e7253
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page34Checked : PLift (fastPage primes 16 15 914004 32767 137024 page34Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page34 (anchor : oddCount 914004 = 137024) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page34Data i)) = rowCount (packedEvent page34Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=914004) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page34Checked.down
private theorem page34Good : GoodPage page34Data := by
  have ha : oddCount 914004 = 137024 := by exact page33Good 0 (by decide)
  exact padded_page (by decide +kernel) (page34 ha)
private def page35Data : ℕ := 0x23ac90ef252
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page35Checked : PLift (fastPage primes 16 15 946771 32767 141596 page35Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page35 (anchor : oddCount 946771 = 141596) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page35Data i)) = rowCount (packedEvent page35Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=946771) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page35Checked.down
private theorem page35Good : GoodPage page35Data := by
  have ha : oddCount 946771 = 141596 := by exact page34Good 0 (by decide)
  exact padded_page (by decide +kernel) (page35 ha)
private def page36Data : ℕ := 0x24c7a0f7251
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page36Checked : PLift (fastPage primes 16 15 979538 32767 146121 page36Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page36 (anchor : oddCount 979538 = 146121) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page36Data i)) = rowCount (packedEvent page36Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=979538) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page36Checked.down
private theorem page36Good : GoodPage page36Data := by
  have ha : oddCount 979538 = 146121 := by exact page35Good 0 (by decide)
  exact padded_page (by decide +kernel) (page36 ha)
private def page37Data : ℕ := 0x25e060ff250
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page37Checked : PLift (fastPage primes 16 15 1012305 32767 150650 page37Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page37 (anchor : oddCount 1012305 = 150650) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page37Data i)) = rowCount (packedEvent page37Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1012305) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page37Checked.down
private theorem page37Good : GoodPage page37Data := by
  have ha : oddCount 1012305 = 150650 := by exact page36Good 0 (by decide)
  exact padded_page (by decide +kernel) (page37 ha)
private def page38Data : ℕ := 0x26f9c10724f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page38Checked : PLift (fastPage primes 16 15 1045072 32767 155142 page38Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page38 (anchor : oddCount 1045072 = 155142) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page38Data i)) = rowCount (packedEvent page38Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1045072) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page38Checked.down
private theorem page38Good : GoodPage page38Data := by
  have ha : oddCount 1045072 = 155142 := by exact page37Good 0 (by decide)
  exact padded_page (by decide +kernel) (page38 ha)
private def page39Data : ℕ := 0x2810110f24e
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page39Checked : PLift (fastPage primes 16 15 1077839 32767 159644 page39Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page39 (anchor : oddCount 1077839 = 159644) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page39Data i)) = rowCount (packedEvent page39Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1077839) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page39Checked.down
private theorem page39Good : GoodPage page39Data := by
  have ha : oddCount 1077839 = 159644 := by exact page38Good 0 (by decide)
  exact padded_page (by decide +kernel) (page39 ha)
private def page40Data : ℕ := 0x2929511724d
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page40Checked : PLift (fastPage primes 16 15 1110606 32767 164097 page40Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page40 (anchor : oddCount 1110606 = 164097) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page40Data i)) = rowCount (packedEvent page40Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1110606) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page40Checked.down
private theorem page40Good : GoodPage page40Data := by
  have ha : oddCount 1110606 = 164097 := by exact page39Good 0 (by decide)
  exact padded_page (by decide +kernel) (page40 ha)
private def page41Data : ℕ := 0x2a3eb11f24c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page41Checked : PLift (fastPage primes 16 15 1143373 32767 168597 page41Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page41 (anchor : oddCount 1143373 = 168597) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page41Data i)) = rowCount (packedEvent page41Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1143373) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page41Checked.down
private theorem page41Good : GoodPage page41Data := by
  have ha : oddCount 1143373 = 168597 := by exact page40Good 0 (by decide)
  exact padded_page (by decide +kernel) (page41 ha)
private def page42Data : ℕ := 0x2b55c12724b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page42Checked : PLift (fastPage primes 16 15 1176140 32767 173035 page42Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page42 (anchor : oddCount 1176140 = 173035) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page42Data i)) = rowCount (packedEvent page42Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1176140) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page42Checked.down
private theorem page42Good : GoodPage page42Data := by
  have ha : oddCount 1176140 = 173035 := by exact page41Good 0 (by decide)
  exact padded_page (by decide +kernel) (page42 ha)
private def page43Data : ℕ := 0x2c6ac12f24a
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page43Checked : PLift (fastPage primes 16 15 1208907 32767 177500 page43Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page43 (anchor : oddCount 1208907 = 177500) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page43Data i)) = rowCount (packedEvent page43Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1208907) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page43Checked.down
private theorem page43Good : GoodPage page43Data := by
  have ha : oddCount 1208907 = 177500 := by exact page42Good 0 (by decide)
  exact padded_page (by decide +kernel) (page43 ha)
private def page44Data : ℕ := 0x2d80d137249
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page44Checked : PLift (fastPage primes 16 15 1241674 32767 181932 page44Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page44 (anchor : oddCount 1241674 = 181932) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page44Data i)) = rowCount (packedEvent page44Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1241674) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page44Checked.down
private theorem page44Good : GoodPage page44Data := by
  have ha : oddCount 1241674 = 181932 := by exact page43Good 0 (by decide)
  exact padded_page (by decide +kernel) (page44 ha)
private def page45Data : ℕ := 0x2e97613f248
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page45Checked : PLift (fastPage primes 16 15 1274441 32767 186381 page45Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page45 (anchor : oddCount 1274441 = 186381) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page45Data i)) = rowCount (packedEvent page45Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1274441) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page45Checked.down
private theorem page45Good : GoodPage page45Data := by
  have ha : oddCount 1274441 = 186381 := by exact page44Good 0 (by decide)
  exact padded_page (by decide +kernel) (page45 ha)
private def page46Data : ℕ := 0x2fac8147247
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page46Checked : PLift (fastPage primes 16 15 1307208 32767 190838 page46Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page46 (anchor : oddCount 1307208 = 190838) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page46Data i)) = rowCount (packedEvent page46Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1307208) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page46Checked.down
private theorem page46Good : GoodPage page46Data := by
  have ha : oddCount 1307208 = 190838 := by exact page45Good 0 (by decide)
  exact padded_page (by decide +kernel) (page46 ha)
private def page47Data : ℕ := 0x30c1214f246
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page47Checked : PLift (fastPage primes 16 15 1339975 32767 195272 page47Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page47 (anchor : oddCount 1339975 = 195272) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page47Data i)) = rowCount (packedEvent page47Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1339975) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page47Checked.down
private theorem page47Good : GoodPage page47Data := by
  have ha : oddCount 1339975 = 195272 := by exact page46Good 0 (by decide)
  exact padded_page (by decide +kernel) (page47 ha)
private def page48Data : ℕ := 0x31d5b157245
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page48Checked : PLift (fastPage primes 16 15 1372742 32767 199698 page48Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page48 (anchor : oddCount 1372742 = 199698) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page48Data i)) = rowCount (packedEvent page48Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1372742) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page48Checked.down
private theorem page48Good : GoodPage page48Data := by
  have ha : oddCount 1372742 = 199698 := by exact page47Good 0 (by decide)
  exact padded_page (by decide +kernel) (page48 ha)
private def page49Data : ℕ := 0x32ea115f244
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page49Checked : PLift (fastPage primes 16 15 1405509 32767 204123 page49Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page49 (anchor : oddCount 1405509 = 204123) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page49Data i)) = rowCount (packedEvent page49Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1405509) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page49Checked.down
private theorem page49Good : GoodPage page49Data := by
  have ha : oddCount 1405509 = 204123 := by exact page48Good 0 (by decide)
  exact padded_page (by decide +kernel) (page49 ha)
private def page50Data : ℕ := 0x33fc3167243
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page50Checked : PLift (fastPage primes 16 15 1438276 32767 208545 page50Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page50 (anchor : oddCount 1438276 = 208545) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page50Data i)) = rowCount (packedEvent page50Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1438276) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page50Checked.down
private theorem page50Good : GoodPage page50Data := by
  have ha : oddCount 1438276 = 208545 := by exact page49Good 0 (by decide)
  exact padded_page (by decide +kernel) (page50 ha)
private def page51Data : ℕ := 0x350ef16f242
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page51Checked : PLift (fastPage primes 16 15 1471043 32767 212931 page51Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page51 (anchor : oddCount 1471043 = 212931) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page51Data i)) = rowCount (packedEvent page51Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1471043) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page51Checked.down
private theorem page51Good : GoodPage page51Data := by
  have ha : oddCount 1471043 = 212931 := by exact page50Good 0 (by decide)
  exact padded_page (by decide +kernel) (page51 ha)
private def page52Data : ℕ := 0x361ed177241
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page52Checked : PLift (fastPage primes 16 15 1503810 32767 217327 page52Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page52 (anchor : oddCount 1503810 = 217327) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page52Data i)) = rowCount (packedEvent page52Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1503810) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page52Checked.down
private theorem page52Good : GoodPage page52Data := by
  have ha : oddCount 1503810 = 217327 := by exact page51Good 0 (by decide)
  exact padded_page (by decide +kernel) (page52 ha)
private def page53Data : ℕ := 0x3732017f240
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page53Checked : PLift (fastPage primes 16 15 1536577 32767 221677 page53Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page53 (anchor : oddCount 1536577 = 221677) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page53Data i)) = rowCount (packedEvent page53Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1536577) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page53Checked.down
private theorem page53Good : GoodPage page53Data := by
  have ha : oddCount 1536577 = 221677 := by exact page52Good 0 (by decide)
  exact padded_page (by decide +kernel) (page53 ha)
private def page54Data : ℕ := 0x3846c18723f
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page54Checked : PLift (fastPage primes 16 15 1569344 32767 226080 page54Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page54 (anchor : oddCount 1569344 = 226080) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page54Data i)) = rowCount (packedEvent page54Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1569344) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page54Checked.down
private theorem page54Good : GoodPage page54Data := by
  have ha : oddCount 1569344 = 226080 := by exact page53Good 0 (by decide)
  exact padded_page (by decide +kernel) (page54 ha)
private def page55Data : ℕ := 0x3959318f23e
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page55Checked : PLift (fastPage primes 16 15 1602111 32767 230508 page55Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page55 (anchor : oddCount 1602111 = 230508) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page55Data i)) = rowCount (packedEvent page55Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1602111) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page55Checked.down
private theorem page55Good : GoodPage page55Data := by
  have ha : oddCount 1602111 = 230508 := by exact page54Good 0 (by decide)
  exact padded_page (by decide +kernel) (page55 ha)
private def page56Data : ℕ := 0x3a68919723d
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page56Checked : PLift (fastPage primes 16 15 1634878 32767 234899 page56Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page56 (anchor : oddCount 1634878 = 234899) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page56Data i)) = rowCount (packedEvent page56Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1634878) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page56Checked.down
private theorem page56Good : GoodPage page56Data := by
  have ha : oddCount 1634878 = 234899 := by exact page55Good 0 (by decide)
  exact padded_page (by decide +kernel) (page56 ha)
private def page57Data : ℕ := 0x3b78419f23c
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page57Checked : PLift (fastPage primes 16 15 1667645 32767 239241 page57Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page57 (anchor : oddCount 1667645 = 239241) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page57Data i)) = rowCount (packedEvent page57Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1667645) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page57Checked.down
private theorem page57Good : GoodPage page57Data := by
  have ha : oddCount 1667645 = 239241 := by exact page56Good 0 (by decide)
  exact padded_page (by decide +kernel) (page57 ha)
private def page58Data : ℕ := 0x3c89c1a723b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page58Checked : PLift (fastPage primes 16 15 1700412 32767 243588 page58Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page58 (anchor : oddCount 1700412 = 243588) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page58Data i)) = rowCount (packedEvent page58Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1700412) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page58Checked.down
private theorem page58Good : GoodPage page58Data := by
  have ha : oddCount 1700412 = 243588 := by exact page57Good 0 (by decide)
  exact padded_page (by decide +kernel) (page58 ha)
private def page59Data : ℕ := 0x3d9421af23a
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page59Checked : PLift (fastPage primes 16 15 1733179 32767 247964 page59Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page59 (anchor : oddCount 1733179 = 247964) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page59Data i)) = rowCount (packedEvent page59Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1733179) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page59Checked.down
private theorem page59Good : GoodPage page59Data := by
  have ha : oddCount 1733179 = 247964 := by exact page58Good 0 (by decide)
  exact padded_page (by decide +kernel) (page59 ha)
private def page60Data : ℕ := 0x3ea2b1b7239
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page60Checked : PLift (fastPage primes 16 15 1765946 32767 252226 page60Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page60 (anchor : oddCount 1765946 = 252226) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page60Data i)) = rowCount (packedEvent page60Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1765946) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page60Checked.down
private theorem page60Good : GoodPage page60Data := by
  have ha : oddCount 1765946 = 252226 := by exact page59Good 0 (by decide)
  exact padded_page (by decide +kernel) (page60 ha)
private def page61Data : ℕ := 0x3fb281bf238
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page61Checked : PLift (fastPage primes 16 15 1798713 32767 256555 page61Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page61 (anchor : oddCount 1798713 = 256555) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page61Data i)) = rowCount (packedEvent page61Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1798713) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page61Checked.down
private theorem page61Good : GoodPage page61Data := by
  have ha : oddCount 1798713 = 256555 := by exact page60Good 0 (by decide)
  exact padded_page (by decide +kernel) (page61 ha)
private def page62Data : ℕ := 0x40c541c7237
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page62Checked : PLift (fastPage primes 16 15 1831480 32767 260904 page62Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page62 (anchor : oddCount 1831480 = 260904) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page62Data i)) = rowCount (packedEvent page62Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1831480) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page62Checked.down
private theorem page62Good : GoodPage page62Data := by
  have ha : oddCount 1831480 = 260904 := by exact page61Good 0 (by decide)
  exact padded_page (by decide +kernel) (page62 ha)
private def page63Data : ℕ := 0x41d121cf236
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page63Checked : PLift (fastPage primes 16 15 1864247 32767 265300 page63Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page63 (anchor : oddCount 1864247 = 265300) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page63Data i)) = rowCount (packedEvent page63Data i) :=
  fastPage_sound (width:=32767) (bound:=2000) (base:=1864247) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page63Checked.down
private theorem page63Good : GoodPage page63Data := by
  have ha : oddCount 1864247 = 265300 := by exact page62Good 0 (by decide)
  exact padded_page (by decide +kernel) (page63 ha)
private def page64Data : ℕ := 0x42c781d65fc
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def page64Checked : PLift (fastPage primes 16 15 1897014 29638 269586 page64Data 1) :=
  ⟨by unfold fastPage; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
private theorem page64 (anchor : oddCount 1897014 = 269586) :
    ∀ i < 1, oddCount (rowSlot (packedEvent page64Data i)) = rowCount (packedEvent page64Data i) :=
  fastPage_sound (width:=29638) (bound:=2000) (base:=1897014) roster_prime roster_complete
    (by decide) (by decide) (by decide) (by decide) anchor page64Checked.down
private theorem page64Good : GoodPage page64Data := by
  have ha : oddCount 1897014 = 269586 := by exact page63Good 0 (by decide)
  exact padded_page (by decide +kernel) (page64 ha)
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
private def pages64 : List ℕ := [page64Data]
private theorem pages64Good : ∀ q ∈ pages64, GoodPage q := (cons_good_page page64Good empty_pages)
private theorem append_good_pages {a b : List ℕ} (left : ∀ q ∈ a, GoodPage q)
    (right : ∀ q ∈ b, GoodPage q) : ∀ q ∈ a++b, GoodPage q := by
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact left q h
  · exact right q h

private def allPages : List ℕ := pages0 ++ pages8 ++ pages16 ++ pages24 ++ pages32 ++ pages40 ++ pages48 ++ pages56 ++ pages64
private theorem allPagesGood : ∀ q ∈ allPages, GoodPage q := (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages (append_good_pages pages0Good pages8Good) pages16Good) pages24Good) pages32Good) pages40Good) pages48Good) pages56Good) pages64Good)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness2Checked : PLift (checkWitnesses allPages 2 0x140620010018140bb004004406026000800a04828400c00e01003800000100600d000000403006800000201803000000100c01800000080600b000000403005800000203012c00600702414200900a00a03100100140400e00040060200680020030180960040048140bb008008809050803403801803400000200c01800000100600b00000080400d800800a010010000001008008000000804003000000402001800000201802c0020040080080000010040030000008020020004006008000000001 32 = true) := ⟨by decide +kernel⟩
private theorem witness2 : ∀ n, 2 ≤ n → n < 34 → GoodWitness n := checkWitnesses_sound allPagesGood witness2Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness34Checked : PLift (checkWitnesses allPages 34 0x441f000e00e83411b013813c0e07580240260c045c04204402c1a00050058120a1001801c1107c803c04002007000000101003800000080801b00000040400d800000202006800000101003400000080c04c000800c0602580040060280c40000020140600000010160d000300381107a804c0500603700100120401e601101201a0e5005805c1207f006006404828400800a0441f001601701c0ec007007806026000400803012800200402c19a0080090180dc005805c0905080140180502ec00e010 32 = true) := ⟨by decide +kernel⟩
private theorem witness34 : ∀ n, 34 ≤ n → n < 66 → GoodWitness n := checkWitnesses_sound allPagesGood witness34Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness66Checked : PLift (checkWitnesses allPages 66 0x140600000008160d0001801c0b066800c00e0883d401201405c2200140148180dc00200240a05e000800c0803cc0100120a429204f05084c1360220224340b781e02300903f80180190982760460470120a100100140b066000c0100883e00160170401e600900a01c0ec003803c1a08d807c08003013000000201809600000100c04a00000080e076001c0200583340080090a028805905c82e11100d00d42009400e40e60482840040060301b80050060140bb00180200b067801001416855c0ee10b 32 = true) := ⟨by decide +kernel⟩
private theorem witness66 : ∀ n, 66 ≤ n → n < 98 → GoodWitness n := checkWitnesses_sound allPagesGood witness66Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness98Checked : PLift (checkWitnesses allPages 98 0x8c25602602685214a01b81c017087003803c16054808408507824801b01c030117008008817088003c03e0984040120140e02f606d07701c0ec00200280f07880140180883e400e01006022a01101204c13901981a01b08e805c0600381a40000020481fa0090098160d000100180b066800800c0e848c03a03b0281780020028200f3003803c290a5810810c098400016017024142001002010084000800c17087804804a0783c400c00e0341c800400500a03100000040501880000020280c0000001 32 = true) := ⟨by decide +kernel⟩
private theorem witness98 : ∀ n, 98 ≤ n → n < 130 → GoodWitness n := checkWitnesses_sound allPagesGood witness98Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness130Checked : PLift (checkWitnesses allPages 130 0xa429202c02c87017c02b82d017088802c0300d046c01e0200441ee00500600c04c000000406026000000203012c00000101809600000080c04a00000040602500000020703b000600809426002502605a15301d81dc15084802802a1905a40960990441f000600684612c01101141207e001c01e1184b804404605c21a00d00d8120a1000800c430ce820c26a06037000400609826c02b02c0140bb000801010079801401805833c00400502c19a00200285c15e02282302609a00b40b82286a0124162 32 = true) := ⟨by decide +kernel⟩
private theorem witness130 : ∀ n, 130 ≤ n → n < 162 → GoodWitness n := checkWitnesses_sound allPagesGood witness130Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness162Checked : PLift (checkWitnesses allPages 162 0x5421200700804a13200e80ec1708980240281084a402c02e0e430004e04f8220f50020028380bd812c1341905940760780a028802402483611d007007814082801c01e0502f00020030281760010018200f300200241207e801401816855c06206309426401f02005c15e01a01a41e092004c0501a05bc08a08c05c21800a00b0961ba04405080e075800c00e1304ec0460470942600210218160d000080100b06700040080583300020040481f80060068be1dc06188e81a08d003c03e0803cc00800a 32 = true) := ⟨by decide +kernel⟩
private theorem witness162 : ∀ n, 162 ≤ n → n < 194 → GoodWitness n := checkWitnesses_sound allPagesGood witness162Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness194Checked : PLift (checkWitnesses allPages 194 0xa028201d01e0160d0000800c0b067800400605833400200302c19800100185c15e0148150320b480c80cc21866c0be0c50c02c402e02f04612c00b00b81207f001001414852c04204311434806506c02e111004004814082001801a0482840000020441ec00400484c13900e00e80c06e00040081805840620630bc2c002f02f81e0f1001801c2e0ae00b40b606839000400505c22600900981c0ec00100180e074800800c16855c0580590f431a05605882810400300381207e0014016190590072073 32 = true) := ⟨by decide +kernel⟩
private theorem witness194 : ∀ n, 194 ≤ n → n < 226 → GoodWitness n := checkWitnesses_sound allPagesGood witness194Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness226Checked : PLift (checkWitnesses allPages 226 0x5420e00500605214a00d80e02709f00600640b843800e00f0341ca0010020981bc0340388320b500b00b20f049001a01c0f031004304383011700400447810503204f41304d403003111835205d0610261010020028290a580740761c05ec07607709426401701781c0ec00100140e075000800a0783c40040060a028c01c01c8220f900180201107a800c0100c04540100120e430604004084c13900c80d02309580540560d847401601805020c00500600e06900000040703480000021c860c084085 32 = true) := ⟨by decide +kernel⟩
private theorem witness226 : ∀ n, 226 ≤ n → n < 258 → GoodWitness n := checkWitnesses_sound allPagesGood witness226Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness258Checked : PLift (checkWitnesses allPages 258 0xd82f002d02e06616c01401442609a805005419058c04c04e0a829c01a01a84612e008808c350b980b00b40e848401601706022e00700783c1240060064320b2809c0a0598b481de54b12836605d0610180dc000800c5c0ed021827a1304d802a02c0281780000010140bb00000080a05d00000040803cc0040060441ee0030038240fb00180202d0ab80800840d04680120130a829c01c01c85c15e01101182d0ab80840861304d002c02e10032a04904a88a1a802b02c42d0a980840881b05d0066067 32 = true) := ⟨by decide +kernel⟩
private theorem witness258 : ∀ n, 258 ≤ n → n < 290 → GoodWitness n := checkWitnesses_sound allPagesGood witness258Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness290Checked : PLift (checkWitnesses allPages 290 0x1bc40a09f0cd87017c0160168320b3808808c0b844400a00c05c21600500603411b00380403e0c780e40e60883dc0040060b82b201d01d810084000000408042000000219059404604807424600a00a85c15e00e80f01207f000c00e1284bc02402504c2020030040d01e704b85e01f09280300321b05d405605806022c00600701c0ec00080100e07500040081284c002402612837205805a8c01dd044850c1d091802802c1304d402802905c21c00600686e179017817c88126035058a19059c04c04d 32 = true) := ⟨by decide +kernel⟩
private theorem witness290 : ∀ n, 290 ≤ n → n < 322 → GoodWitness n := checkWitnesses_sound allPagesGood witness290Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness322Checked : PLift (checkWitnesses allPages 322 0x13438005105308619a01e01e81808a80140180f04900120140b02a201701806816f01101181708900140160b843000a00b06c23a0070080961ba027828414082000c01016054803003110032403803910824606108e04c0de014815019058c0400420341ca0010018160d000000080b067800000405833800000202c19a0000010160cc00000080b06580000041705780360380c02c401e01f0be1dc03d8474270a0004c04e1304e00240252504b60d917e0200f30010014600ee81f82502586e80a80ac 32 = true) := ⟨by decide +kernel⟩
private theorem witness322 : ∀ n, 322 ≤ n → n < 354 → GoodWitness n := checkWitnesses_sound allPagesGood witness322Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness354Checked : PLift (checkWitnesses allPages 354 0xb82bc01701807017c012812c1808b00140160b844c00800a05c21c004005042129005805c380be80940982686fc09809b0441f00020028220f500100142709f00400441c05ec04c04d16c3a606907206416500e80f020093002802c3f883c15a1e015439c05f06303611d003803c2d0aa005c06019059803c03d0a028801201288619d01d01d88412202e442817056003203306823400600706416500f00f8420cc00e40e80903f400400603c1e200100208819e01f01f420094002c02e1284c801e020 32 = true) := ⟨by decide +kernel⟩
private theorem witness354 : ∀ n, 354 ≤ n → n < 386 → GoodWitness n := checkWitnesses_sound allPagesGood witness354Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness386Checked : PLift (checkWitnesses allPages 386 0x10c33a03303384c13900700743c0c400a00a20603700000020d02e401d01d8a81ca02a82b46f10282202821e86240540550d82ee0200208a21c802782843e0c700b00b219059c0360370401e60010020941b00210214510e481401461304dc01c01e12836204204301c0ec000800c0e07580040060703a40020030ac2a00130140a81cb02b82d06f102023029c21866c06c06d0b82b6017017828104001801c360bc00840882286a007407606823800600689a1be025025c8412182c43e60a8424006008 32 = true) := ⟨by decide +kernel⟩
private theorem witness386 : ∀ n, 386 ≤ n → n < 418 → GoodWitness n := checkWitnesses_sound allPagesGood witness386Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness418Checked : PLift (checkWitnesses allPages 418 0x1843bc06606d05214a00780802609d803403642091414a1b111033c0310320fe20f04e8640340b8806c06e1c860804204405421200300385c15e00a00a88812782ac3ac1905a403203308425200900a1002100500678340b7806c07018058802e02f21048a0a90df04612c005805c2609d00340380903f80040050481f800200288219601701788b12a02cc3f622869006a06c09c27c00e00f02e111002002417086801001214050c01e0200682320050060120a1000000409050800000220064805c05d 32 = true) := ⟨by decide +kernel⟩
private theorem witness418 : ∀ n, 418 ≤ n → n < 450 → GoodWitness n := checkWitnesses_sound allPagesGood witness418Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness450Checked : PLift (checkWitnesses allPages 450 0x2444b20b00f707017c00e80f0410cb80a40a814853001c01e05c22200300401e0f1000800c2f0b0005005227871408208308c25600a00a8220f900080101107b80040080883d40020042b45920d717483011500200242b0a780400442306a80640660c82ca01701804c13900600681d090001801c1705780260282284a60aa0e703611d00280312d2e004093e00a04180040060502060020030be1dc03103347d10702602f22586ec07807a09426200c00c8981bc01f01f8450d100c80cc14050401c01e 32 = true) := ⟨by decide +kernel⟩
private theorem witness450 : ∀ n, 450 ≤ n → n < 482 → GoodWitness n := checkWitnesses_sound allPagesGood witness450Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness482Checked : PLift (checkWitnesses allPages 482 0xb82b201101205214a0068070450cf80b00b41384f801801913c38c03c03d0d01e60340384320b180540580683940000020341c80000010981bc01c01c49714082d84082a073008c08e1703b205505703c12400300381d091001801a1e862804404608c25c00900a06416500b00b4540e5811c1203c082810c13d1283660360368be1dc02d82f83d0c5808c08e2306a406006111033c02d02d82610100100145c0ec815c1661705640240260c82c80160170ac1cf026026c3e0c780940961304cc018019 32 = true) := ⟨by decide +kernel⟩
private theorem witness482 : ∀ n, 482 ≤ n → n < 514 → GoodWitness n := checkWitnesses_sound allPagesGood witness482Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness514Checked : PLift (checkWitnesses allPages 514 0x281780000008140bb00000040a05d80000020502e80000010281740000008200f3000800c7710401ec23a0903fc0020040481fa0010020240fb0008010450d280a80ac16855c02002118c3c005c0600941b001901942709e002c03031077c0b60bd1903c205f06305c15e008808c1808b800c010540b0418e26f0f831e02202284c134005805c2309680240262e07640a40a71583a00470481602cb0698ae822095002002416854c02002211434c02c02c91e25805486f884123825c2ee0a841c004006 32 = true) := ⟨by decide +kernel⟩
private theorem witness514 : ∀ n, 514 ≤ n → n < 546 → GoodWitness n := checkWitnesses_sound allPagesGood witness514Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness546Checked : PLift (checkWitnesses allPages 546 0x5821400200307017c00c00c83e0c7807c07e1304d40140151983c405c05f864163009809c4b0dd80c00c22f87700a00a40cc2da01401488a1a40140144390c0006806a1a85cc02c02d2a05840c41221642d10650a50280a3802c0300d047000800911434402802905c15e0080084c118383686341905940260282484b40a50d89ae3840728fcc7f107821c2802506cc0600611843bc05605883611d0020028470d600b00b23307900c00c705020a00200284c136005005880108822c2940502f0000001 32 = true) := ⟨by decide +kernel⟩
private theorem witness546 : ∀ n, 546 ≤ n → n < 578 → GoodWitness n := checkWitnesses_sound allPagesGood witness546Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness578Checked : PLift (checkWitnesses allPages 578 0xd02de0130140d01e702d02f02709e802802a550b1017c22b15839e03d03e06c17500a80b02609b80240280c045800600707023e00400501c0ec00000080e07580000040703a80000020381d200000104a130004804ce31e0039c84e2a072c0760781703b00480498fe20f03f84b03d0c680740760e848c00a00b100324020021106240044850c280a1002c02e1f864003e0401703ac04904a8da202033036420093001801c4b8a181521be0a829c00c00d06816f00a00a8c71a1836c6681b05e002c02e 32 = true) := ⟨by decide +kernel⟩
private theorem witness578 : ∀ n, 578 ≤ n → n < 610 → GoodWitness n := checkWitnesses_sound allPagesGood witness578Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness610Checked : PLift (checkWitnesses allPages 610 0x10c33802102187017c00b00b4450d2008c09019059c0220230b82b800e00e82e111001001817087000800c0b842c0040060d82ee01401503411b0018020420cc808008422867c0480490441f20010018220f7000800c1107b00040061c05e802c02e12836e02a02b0901ad0140144290a4802c02e5c0c0819228308c2580070080641650088090410cb808008218058402002105421000200285c15e00700785f0ee012813014051401401611c35802702807618600d00d489129023c2ae098404002004 32 = true) := ⟨by decide +kernel⟩
private theorem witness610 : ∀ n, 610 ≤ n → n < 642 → GoodWitness n := checkWitnesses_sound allPagesGood witness610Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness642Checked : PLift (checkWitnesses allPages 642 0x3186820d315d0160d000000040b068000000205833c00000102c19e0000008160ce00000040b067000000205833400000102c19a0000008160cc00000040b066000000205832c00000102c19600000085c15e0068070400c9807407618058801e01f0c82d20100110c61e002602708812702142762a073406c06d20842407b08f23a54007918dc4d0df80b00b44a096c13217e07424600400506616c0088090b0166030046230077409009436870a0df1c10961ba0150158280a1802802a538b001641f8 32 = true) := ⟨by decide +kernel⟩
private theorem witness642 : ∀ n, 642 ≤ n → n < 674 → GoodWitness n := checkWitnesses_sound allPagesGood witness642Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness674Checked : PLift (checkWitnesses allPages 674 0xec30a01601708619a00f00f45c0ec00f40f80c045400400629051c0a80de03c1240020028390c180540561605440160180f431201801906816f008808c490d780940961d061002c02d13838202b02b8a81ca019819cbc18283144be0d847400600812836a02602728c6c007d1f881408300040080a04100020041b440205905c85c159006806c390c000540582006480380391703ae03f04010824603d0470460d4808808c2606f00520540c82d60100108641630080084280a080240282d074807a07b 32 = true) := ⟨by decide +kernel⟩
private theorem witness674 : ∀ n, 674 ≤ n → n < 706 → GoodWitness n := checkWitnesses_sound allPagesGood witness674Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness706Checked : PLift (checkWitnesses allPages 706 0x21048207508313428804a05c07710401901a21685500160180e43020140148ba1db01e01e8ac16402b03b01b85e40240260cc2d800f01008619d00e80ecb216802d04004209100ec10a1e041606506c0d61e802902a097142024c2ce0d0468006007074246004004864165007807c450d3807c08021066003803a0481fe0010018240fd000800c1207e00040060783c40000023407000d516e93028704a85c8280a300240261184b800c00e09826a00800884a1320038040330b70040042268700052053 32 = true) := ⟨by decide +kernel⟩
private theorem witness706 : ∀ n, 706 ≤ n → n < 738 → GoodWitness n := checkWitnesses_sound allPagesGood witness706Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness738Checked : PLift (checkWitnesses allPages 738 0x2c05980ac0ec0da2000288294430ce806c0701685540160171b840605305482e113001001417088800800a0b843800400505c2180020028be1dc01e81ec640f081101141c05f402402612836c02302394e2c005186b025098801c01e1304e400e0101dc40e0610660d01e702502601c08f000c0101384f80100110bc2be00c00d09e1c2014814c3c0c4005805a2d874c0700721703ac03a03a8641650070078470d5808008410049800a00b28851809e0cc8fe20f03703c02e0ae80300322a8738062063 32 = true) := ⟨by decide +kernel⟩
private theorem witness738 : ∀ n, 738 ≤ n → n < 770 → GoodWitness n := checkWitnesses_sound allPagesGood witness738Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness770Checked : PLift (checkWitnesses allPages 770 0xb42ae00a00b07017c0088090b618002b83d216054801401509c27e00700805214800400482a0a7002402615854001201411434001c01d0a81cb0160168390c1804804c3788100a40a74109800e821a94829004d862cda1c303585c01a05c401e01f1e841a06306794828f04e06344e0e0809809a1b05e0020022504d000f435b88a1a800e80ec2f0b000300322486bc04204334c7040d215b1ce40006e8d3caa16282943644709580fa12506423000200302a1090008010150838004008170578016018 32 = true) := ⟨by decide +kernel⟩
private theorem witness770 : ∀ n, 770 ≤ n → n < 802 → GoodWitness n := checkWitnesses_sound allPagesGood witness770Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness802Checked : PLift (checkWitnesses allPages 802 0x20c4800690720c61e001e81ecb1167829c3741e862802802a1683a20310320180dc00000040c06e00000022186740320342ac58c0a00ce92e28504284ec380bf00440464409340e20fb3146800c111b0be1dc01c01c8ae16502903604d8a2411a15013c3880250261e64410700e0c8612481bc1ea5b0c0415a1e004c20200100186816f00700781d091000c0100803cc00000209426200600710824203703bc450d080700724409400e61000f831e01601684c137003803c2e0ad002c02e2506c4042043 32 = true) := ⟨by decide +kernel⟩
private theorem witness802 : ∀ n, 802 ≤ n → n < 834 → GoodWitness n := checkWitnesses_sound allPagesGood witness802Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness834Checked : PLift (checkWitnesses allPages 834 0x32468a0c011886616c006806c5c0ea80c80ca1304e800c00e09826a0060071e644006f0d54320b4003003419058c01801a3206880bf11808219600b80bce41e083605d6530a4812c17612836801f01f88a1a400d00d89714182042621384f800e00f0d42e600e00f19e34a0630988380bd8040044590b4414c1b81b840604b04c85014300380401808b800800a0d04640040064049000e31ec85c15e00500582a0a680200242e075006606813437e022023108244035839c6f102013413c6b8e101a22a2 32 = true) := ⟨by decide +kernel⟩
private theorem witness834 : ∀ n, 834 ≤ n → n < 866 → GoodWitness n := checkWitnesses_sound allPagesGood witness834Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness866Checked : PLift (checkWitnesses allPages 866 0x22049606a07305214a00380409714101f02441e86300260270c82cc00c00c91e25803a0408540e5809c0a02206780300322e86080aa0e68fe20f03003204f0e1808808c1b05d801c01e11435001901a0721820080088c61a102e44281605480120130b42ac00900a05c15e00500548d12a81c81fc44093c0d80eb28c51a0900af19234705e88a81e092000c0101084a400800a4089020e21de900210031833c25098001801a1a05bc01a01c4249820e61fd88a1a300d00d44a0dc007807c4209140ce0df 32 = true) := ⟨by decide +kernel⟩
private theorem witness866 : ∀ n, 866 ≤ n → n < 898 → GoodWitness n := checkWitnesses_sound allPagesGood witness866Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness898Checked : PLift (checkWitnesses allPages 898 0xe02f800f00f84c13900300341d091800c00e0e84800060071b440204404485c15e0048050d71c183184c245094c0d60e722049406707003611d0010018480d7006c06e9697001dc4f822049c068070828106000800c1408280040060a040c00200313c3840210221a2381062090c270a0001801c4b0a000f21191dc4120530548961bb00f00f420093801001247895c0e40fe2204a20690720981bc00f80fc2309580140162286880320330ec30c011012050141003803ce9200835c5d230877806c06d 32 = true) := ⟨by decide +kernel⟩
private theorem witness898 : ∀ n, 898 ≤ n → n < 930 → GoodWitness n := checkWitnesses_sound allPagesGood witness898Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness930Checked : PLift (checkWitnesses allPages 930 0x1e441805105307017c0070078b116702682fe20865c02802a13838201f01f85214c003803c1708980040080b844400200405c21e00100202e10d00080101708580040085c0c0c1441a529052208a0a40ce1e501d01d81f092800c010648d1816a20113437e01e01f0220f900000081107c00000040883dc0000020441ec0000010220f50000008390bf803c04105c00022900c0d02e000c00d0901ad00d00d8c91a282dc40e15853c01001121049006306788c1aa00c80cc2c0a90020024190594016018 32 = true) := ⟨by decide +kernel⟩
private theorem witness930 : ∀ n, 930 ≤ n → n < 962 → GoodWitness n := checkWitnesses_sound allPagesGood witness930Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness962Checked : PLift (checkWitnesses allPages 962 0xe02f600e00e91025003183414636083c0af22a072c04604812c37401b01c21a5000708e783f0c8804804c33078c06e06f1c840c0460470be1dc017817c3b0c380400422606f403803a09c28000600697830605186b02d0ab80200249998001da4de12836401b01b88619a00a80b0ce1a482e041a508a2c10413328051408009785c159004804c21094801001219059001601720c48005e0621562c70488580500e380800842887200420440a028c0060071622cd04c85f46f10281101124889640e00f7 32 = true) := ⟨by decide +kernel⟩
private theorem witness962 : ∀ n, 962 ≤ n → n < 994 → GoodWitness n := checkWitnesses_sound allPagesGood witness962Checked.down
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def witness994Checked : PLift (checkWitnesses allPages 994 0x3c124001801cca1a402bc3d6550b0c11c15110032801301387a18a008808c660f200d80dc1184b800800a 7 = true) := ⟨by decide +kernel⟩
private theorem witness994 : ∀ n, 994 ≤ n → n < 1001 → GoodWitness n := checkWitnesses_sound allPagesGood witness994Checked.down
private theorem completed : ∀ n, 2 ≤ n → n < 1001 → GoodWitness n := (join_witness (join_witness (join_witness (join_witness (join_witness witness2 witness34) (join_witness witness66 witness98)) (join_witness (join_witness witness130 witness162) (join_witness witness194 witness226))) (join_witness (join_witness (join_witness witness258 witness290) (join_witness witness322 witness354)) (join_witness (join_witness witness386 witness418) (join_witness witness450 witness482)))) (join_witness (join_witness (join_witness (join_witness witness514 witness546) (join_witness witness578 witness610)) (join_witness (join_witness witness642 witness674) (join_witness witness706 witness738))) (join_witness (join_witness (join_witness witness770 witness802) (join_witness witness834 witness866)) (join_witness (join_witness witness898 witness930) (join_witness witness962 witness994)))))

end OMA.PrimeCountSums

theorem OMA.solution : OMA.R_oeis_a237612_R1.H1 := by
  intro n hn hi
  by_cases h : n = 1
  · subst n
    refine ⟨1, by decide, (Nat.prime_nth_prime 0).two_le, 0, ?_⟩
    simp
  · exact OMA.PrimeCountSums.completed n (by omega) (by omega)
