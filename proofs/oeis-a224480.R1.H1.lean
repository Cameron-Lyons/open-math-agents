import OMAReductions.R_oeis_a224480_R1
import Mathlib

/-! Finite certificates for the monic polynomial printed in OEIS A224480.
The Mathematica summation in the OEIS entry repeats its leading term at each
index. We use the leading coefficient 1 specified by the definition.

The Rabin criterion, Kronecker arithmetic and modular-composition verification
below are adapted from Saad-Mahmud's merged proof of
OeisA69191.conjecture_1.R1.H1 (commit 76cee9466fda0860e23945f6471ee7c0648b5d73).
Here we check each recovered coefficient against its indexed prime. The final
certificates give a prime modulus, the packed polynomial and its reduction
preconditioner, a Frobenius addition chain, and modular Bézout inverses. -/

namespace PrimeCoefficientIrreducibility

open Polynomial OMA.S_oeis_a224480

-- Layer 3: Rabin irreducibility criterion over ZMod p
-- ============================================================================

private lemma dvd_of_pow_sub_one_dvd_pow_sub_one {p d n : ℕ} (hp : 2 ≤ p) (hd : 0 < d)
    (hdvd : p ^ d - 1 ∣ p ^ n - 1) : d ∣ n := by
  have hmod : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  set r := n % d
  have hr : r < d := Nat.mod_lt n hd
  have h1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ p ^ (d * (n / d)) := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
  have hsplit : p ^ n - 1 = p ^ r * (p ^ (d * (n / d)) - 1) + (p ^ r - 1) := by
    have hpow : (p : ℤ) ^ n = (p : ℤ) ^ r * (p : ℤ) ^ (d * (n / d)) := by
      rw [← pow_add, add_comm, ← hmod]
    zify [h2, h3, Nat.one_le_pow n p (by omega)]
    rw [hpow]
    ring
  have hdvd1 : p ^ d - 1 ∣ p ^ (d * (n / d)) - 1 :=
    Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_right d (n / d))
  have hdvd_r : p ^ d - 1 ∣ p ^ r - 1 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd1 (p ^ r))).mp (hsplit ▸ hdvd)
  have hlt : p ^ r - 1 < p ^ d - 1 := by
    have : p ^ r < p ^ d := Nat.pow_lt_pow_right (by omega) hr
    omega
  have hr0 : p ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hlt
  have hr_eq : r = 0 := by
    by_contra hne
    have : 2 ≤ p ^ r := le_trans hp (Nat.le_self_pow hne p)
    omega
  exact Nat.dvd_of_mod_eq_zero hr_eq

private lemma pow_char_pow_eq_self_zmod {p : ℕ} [Fact p.Prime] (k : ℕ) (c : ZMod p) :
    c ^ (p ^ k) = c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private lemma irreducible_of_rabin {p n : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hn : 0 < n) (hg_monic : g.Monic) (hg_deg : g.natDegree = n)
    (hfrob : g ∣ Polynomial.X ^ (p ^ n) - Polynomial.X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n → IsCoprime (Polynomial.X ^ (p ^ (n / q)) - Polynomial.X) g) :
    Irreducible g := by
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  have hg_nu : ¬ IsUnit g := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hnot
  obtain ⟨h, hh_irr, hh_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg_ne
  have hh_ne : h ≠ 0 := hh_irr.ne_zero
  have hh_deg_pos : 0 < h.natDegree := by
    by_contra h0
    have hd0 : h.natDegree = 0 := by omega
    have : IsUnit h := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc
        apply hh_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero]))
    exact hh_irr.not_isUnit this
  have hh_deg_le : h.natDegree ≤ n := by
    rw [← hg_deg]
    exact Polynomial.natDegree_le_of_dvd hh_dvd hg_ne
  have hh_deg_lt : h.natDegree < n := by
    rcases lt_or_eq_of_le hh_deg_le with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨c, hc⟩ := hh_dvd
      have hc_ne : c ≠ 0 := fun h0 => hg_ne (by rw [hc, h0, mul_zero])
      have hc_deg : c.natDegree = 0 := by
        have := Polynomial.natDegree_mul hh_ne hc_ne
        rw [← hc, hg_deg, heq] at this
        omega
      have hc_unit : IsUnit c := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hc_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg, h0, map_zero])))
      exact hnot (hc ▸ (associated_mul_unit_right h c hc_unit).irreducible hh_irr)
  have : Fact (Irreducible h) := ⟨hh_irr⟩
  let K := AdjoinRoot h
  let pb := AdjoinRoot.powerBasis hh_ne
  have : Fintype K := Module.fintypeOfFintype (pb.basis)
  have hcardK : Fintype.card K = p ^ h.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim]
  let α : K := AdjoinRoot.root h
  have hα_frob : α ^ (p ^ n) = α := by
    have h0 : AdjoinRoot.mk h (Polynomial.X ^ (p ^ n) - Polynomial.X) = 0 :=
      (AdjoinRoot.mk_eq_zero).mpr (hh_dvd.trans hfrob)
    rw [← AdjoinRoot.aeval_eq, map_sub, map_pow, Polynomial.aeval_X] at h0
    exact sub_eq_zero.mp h0
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hall_frob : ∀ x : K, x ^ (p ^ n) = x := by
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add, add_pow_char_pow, ih₁, ih₂]
    | monomial m c =>
      rw [Polynomial.aeval_monomial, mul_pow, ← map_pow, pow_char_pow_eq_self_zmod,
        ← pow_mul, mul_comm m, pow_mul, hα_frob]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hζ_ord : orderOf ζ = p ^ h.natDegree - 1 := by
    have := orderOf_eq_card_of_forall_mem_zpowers hζ
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardK] at this
    exact this
  have hζ_pow : ζ ^ (p ^ n - 1) = 1 := by
    apply Units.ext
    push_cast
    have hp1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hmul : (ζ : K) ^ (p ^ n - 1) * (ζ : K) = 1 * (ζ : K) := by
      rw [← pow_succ, Nat.sub_add_cancel hp1, one_mul, hall_frob]
    exact mul_right_cancel₀ ζ.ne_zero hmul
  have hdvd_pow : p ^ h.natDegree - 1 ∣ p ^ n - 1 := by
    rw [← hζ_ord]
    exact orderOf_dvd_of_pow_eq_one hζ_pow
  have hd_dvd_n : h.natDegree ∣ n :=
    dvd_of_pow_sub_one_dvd_pow_sub_one (Fact.out : p.Prime).two_le hh_deg_pos hdvd_pow
  obtain ⟨m, hm⟩ := hd_dvd_n
  have hm_ne_one : m ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hm
    omega
  obtain ⟨q, hq_prime, hq_dvd_m⟩ := Nat.exists_prime_and_dvd hm_ne_one
  have hq_dvd_n : q ∣ n := hm ▸ dvd_mul_of_dvd_right hq_dvd_m h.natDegree
  have hd_dvd_div : h.natDegree ∣ n / q := by
    obtain ⟨t, ht⟩ := hq_dvd_m
    refine ⟨t, ?_⟩
    rw [hm, ht, ← mul_assoc, mul_comm h.natDegree q, mul_assoc,
      Nat.mul_div_right _ hq_prime.pos]
  have hα_div : α ^ (p ^ (n / q)) = α := by
    by_cases hα0 : α = 0
    · rw [hα0, zero_pow (pow_pos (Fact.out : p.Prime).pos _).ne']
    · let u : Kˣ := Units.mk0 α hα0
      have hu_ord : orderOf u ∣ p ^ h.natDegree - 1 := by
        rw [← hcardK, ← Fintype.card_units]
        exact orderOf_dvd_card
      have hu_dvd : orderOf u ∣ p ^ (n / q) - 1 :=
        hu_ord.trans (Nat.pow_sub_one_dvd_pow_sub_one p hd_dvd_div)
      have hu_pow : u ^ (p ^ (n / q) - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hu_dvd
      have hu_val : α ^ (p ^ (n / q) - 1) = 1 := by
        simpa [u] using congrArg Units.val hu_pow
      have hp1 : 1 ≤ p ^ (n / q) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      calc α ^ (p ^ (n / q)) = α ^ (p ^ (n / q) - 1) * α := by
            rw [← pow_succ, Nat.sub_add_cancel hp1]
        _ = 1 * α := by rw [hu_val]
        _ = α := one_mul α
  have hh_dvd_div : h ∣ Polynomial.X ^ (p ^ (n / q)) - Polynomial.X := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, map_pow, Polynomial.aeval_X,
      hα_div, sub_self]
  exact hh_irr.not_isUnit ((hcop q hq_prime hq_dvd_n).isUnit_of_dvd' hh_dvd_div hh_dvd)

-- ============================================================================
private def B : Nat := 4503599627370496
private def B2 : Nat := B * B
private def B3 : Nat := B2 * B
private def isPrimeLoop (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else isPrimeLoop p fuel (d + 1)

private def isPrime (p : Nat) : Bool :=
  if p < 2 then false else isPrimeLoop p p 2

private def stripFactor : Nat → Nat → Nat → Nat
  | 0, n, _ => n
  | fuel + 1, n, q => if n % q == 0 then stripFactor fuel (n / q) q else n

private def checkCoversPrimes (n : Nat) (qs : List Nat) : Bool :=
  qs.all isPrime &&
  (qs.foldl (fun acc q => stripFactor 10 acc q) n == 1)

private def mkPows4 : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | d + 1, cur, acc => mkPows4 d (cur * cur) (cur :: acc)

private def mkUnpackPows : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, acc => acc
  | d + 1, curB, curP, acc => mkUnpackPows d (curB * curB) (curP * curP) ((curB, curP) :: acc)

private def unpackDC : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (mB, mP) :: rest, x =>
    if x < mP then unpackDC rest x
    else unpackDC rest (x % mP) + unpackDC rest (x / mP) * mB

private def modLimbs4 (p : Nat) : List Nat → Nat → Nat
  | [], x =>
    if x < B then x % p
    else
      let x0 := x % B
      let r1 := x / B
      if r1 < B then (x0 % p) + (r1 % p) * B
      else
        let x1 := r1 % B
        let r2 := r1 / B
        if r2 < B then (x0 % p) + (x1 % p) * B + (r2 % p) * B2
        else (x0 % p) + (x1 % p) * B + ((r2 % B) % p) * B2 + ((r2 / B) % p) * B3
  | m :: ms, x =>
    if x < m then modLimbs4 p ms x
    else modLimbs4 p ms (x % m) + modLimbs4 p ms (x / m) * m

private def isZeroModLimbs4 (p : Nat) : List Nat → Nat → Bool
  | [], x =>
    if x < B then x % p == 0
    else
      let x0 := x % B
      if x0 % p != 0 then false
      else
        let r1 := x / B
        if r1 < B then r1 % p == 0
        else if (r1 % B) % p != 0 then false
        else
          let r2 := r1 / B
          if r2 < B then r2 % p == 0
          else (r2 % B) % p == 0 && (r2 / B) % p == 0
  | m :: ms, x =>
    if x < m then isZeroModLimbs4 p ms x
    else isZeroModLimbs4 p ms (x % m) && isZeroModLimbs4 p ms (x / m)

private def mulMod (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg a b : Nat) : Option Nat :=
  let ab := a * b
  let negQ := modLimbs4 p pows4 (((ab / mN) * gInvNeg) / mNm1)
  let s := ab + negQ * gFull
  if isZeroModLimbs4 p pows4 (s / mN) then
    some (modLimbs4 p pows4 (s % mN))
  else
    none

private def powModAux (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg : Nat) :
    Nat → Nat → Nat → Nat → Option Nat
  | 0, e, res, _ => if e == 0 then some res else none
  | fuel + 1, e, res, base =>
    if e == 0 then some res
    else
      let res' := if e % 2 == 1 then mulMod p pows4 mN mNm1 gFull gInvNeg res base else some res
      match res' with
      | none => none
      | some r =>
        let e' := e / 2
        if e' == 0 then some r
        else
          match mulMod p pows4 mN mNm1 gFull gInvNeg base base with
          | none => none
          | some b2 => powModAux p pows4 mN mNm1 gFull gInvNeg fuel e' r b2

private def buildBaby (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg b : Nat) :
    Nat → Nat → List Nat → Option (List Nat × Nat)
  | 0, cur, acc => some (acc.reverse, cur)
  | k + 1, cur, acc =>
    match mulMod p pows4 mN mNm1 gFull gInvNeg cur b with
    | none => none
    | some nxt => buildBaby p pows4 mN mNm1 gFull gInvNeg b k nxt (cur :: acc)

private def linComb (p : Nat) (pows4 : List Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => modLimbs4 p pows4 acc
  | blk, bi :: rest, acc =>
    if blk == 0 then modLimbs4 p pows4 acc
    else
      let ci := blk % B
      let acc' := if ci == 0 then acc else acc + ci * bi
      linComb p pows4 (blk / B) rest acc'

private def hornerBlocks (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg bm : Nat)
    (baby : List Nat) (bM : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, acc => some acc
  | k + 1, a, acc =>
    let mShift := bM ^ k
    let blk := a / mShift
    let aLo := a % mShift
    let cj := linComb p pows4 blk baby 0
    if acc == 0 then
      hornerBlocks p pows4 mN mNm1 gFull gInvNeg bm baby bM k aLo cj
    else
      match mulMod p pows4 mN mNm1 gFull gInvNeg acc bm with
      | none => none
      | some prod =>
        let acc' := modLimbs4 p pows4 (prod + cj)
        hornerBlocks p pows4 mN mNm1 gFull gInvNeg bm baby bM k aLo acc'

private def composeMod (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg m nBlocks bM a b : Nat) :
    Option Nat :=
  match buildBaby p pows4 mN mNm1 gFull gInvNeg b (m - 1) b [1] with
  | none => none
  | some (baby, bm) =>
    hornerBlocks p pows4 mN mNm1 gFull gInvNeg bm baby bM nBlocks a 0

private def lookupExp : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (e, f) :: rest, target => if e == target then some f else lookupExp rest target

private def runChain (p : Nat) (pows4 : List Nat) (mN mNm1 gFull gInvNeg m nBlocks bM : Nat) :
    List (Nat × Nat) → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], tbl => some tbl
  | (e1, e2) :: rest, tbl =>
    match lookupExp tbl e1, lookupExp tbl e2 with
    | some f1, some f2 =>
      match composeMod p pows4 mN mNm1 gFull gInvNeg m nBlocks bM f1 f2 with
      | none => none
      | some f3 => runChain p pows4 mN mNm1 gFull gInvNeg m nBlocks bM rest ((e1 + e2, f3) :: tbl)
    | _, _ => none

private def subX (p x : Nat) : Nat :=
  let c0 := x % B
  let hi := x / B
  let c1 := hi % B
  let rest := hi / B
  c0 + ((c1 + p - 1) % p) * B + rest * B2

private def ceilLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + ceilLog2Aux fuel ((n + 1) / 2)

private def ceilLog2 (n : Nat) : Nat := ceilLog2Aux 16 n

private def primeTable : Array ℕ := #[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private def checkCoeffs (n p gFull : ℕ) : Bool :=
  (List.range (n + 1)).all fun i =>
    ((gFull / B ^ i) % B) % p == (if i = n then 1 else primeTable[n-i-1]!) % p

private def checkAll (n p gP gInvP : Nat) (steps usP : List (Nat × Nat)) : Bool :=
  if 2 ≤ n && n ≤ 140 && isPrime p && (n + 2) * p * p ≤ B && 2 * n * p * p ≤ B then
    let pn := p ^ n
    if gP < pn && gInvP < pn then
      let d1 := ceilLog2 n
      let d4 := ceilLog2 ((n + 3) / 4)
      if n ≤ 2 ^ d1 && n ≤ 4 * 2 ^ d4 then
        let uPows := mkUnpackPows d1 B p []
        let pows4 := mkPows4 d4 (B2 * B2) []
        let mN := B ^ n
        let mNm1 := B ^ (n - 1)
        let gLo := unpackDC uPows gP
        let gFull := gLo + mN
        let gInvNeg := unpackDC uPows gInvP
        if checkCoeffs n p gFull then
          let m := Nat.sqrt n + 1
          let bM := B ^ m
          let nBlocks := (n + m - 1) / m
          if 1 ≤ m && m ≤ n && n ≤ nBlocks * m && m * p * p ≤ B then
            if checkCoversPrimes n (usP.map Prod.fst) then
              match powModAux p pows4 mN mNm1 gFull gInvNeg 16 p 1 B with
              | none => false
              | some h1 =>
                match runChain p pows4 mN mNm1 gFull gInvNeg m nBlocks bM steps [(1, h1)] with
                | none => false
                | some tbl =>
                  match lookupExp tbl n with
                  | none => false
                  | some xn =>
                    if xn == B then
                      usP.all fun (q, uP) =>
                        if uP < pn then
                          match lookupExp tbl (n / q) with
                          | none => false
                          | some xq =>
                            let u := unpackDC uPows uP
                            match mulMod p pows4 mN mNm1 gFull gInvNeg u (subX p xq) with
                            | none => false
                            | some r => r == 1
                        else false
                    else false
            else false
          else false
        else false
      else false
    else false
  else false
-- Layer 4b: Primality and prime-factor coverage soundness
-- ============================================================================

private lemma isPrimeLoop_sound {p fuel d : ℕ} (h : isPrimeLoop p fuel d = true) :
    ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero => simp [isPrimeLoop] at h
  | succ fuel ih =>
    simp only [isPrimeLoop] at h
    by_cases hgt : d * d > p
    · intro k hdk hkk
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hdvd : p % d == 0
      · simp [hdvd] at h
      · simp only [hdvd, Bool.false_eq_true, ↓reduceIte] at h
        intro k hdk hkk hk_dvd
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact hdvd (by simp [Nat.dvd_iff_mod_eq_zero.mp hk_dvd])
        · exact ih h k (by omega) hkk hk_dvd

private lemma isPrime_sound {p : ℕ} (h : isPrime p = true) : p.Prime := by
  simp only [isPrime] at h
  by_cases hlt : p < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    have hp2 : 2 ≤ p := by omega
    have hndvd := isPrimeLoop_sound h
    rw [Nat.prime_def]
    refine ⟨hp2, fun d hd => ?_⟩
    by_cases hd1 : d = 1
    · left; exact hd1
    by_cases hdp : d = p
    · right; exact hdp
    exfalso
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd_ge2 : 2 ≤ d := by omega
    have hd_lt : d < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdp
    have hq_ge2 : 2 ≤ p / d := by
      have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd
      cases hq : p / d with
      | zero => rw [hq, mul_zero] at hmul; omega
      | succ m =>
        cases m with
        | zero => rw [hq] at hmul; simp at hmul; omega
        | succ _ => omega
    by_cases hle : d * d ≤ p
    · exact hndvd d hd_ge2 hle hd
    · have hq_dvd : p / d ∣ p := Nat.div_dvd_of_dvd hd
      have hq_le : (p / d) * (p / d) ≤ p := by
        have hmul : d * (p / d) = p := Nat.mul_div_cancel' hd
        have hlt_qd : p / d < d := by nlinarith
        nlinarith
      exact hndvd (p / d) hq_ge2 hq_le hq_dvd

private lemma stripFactor_dvd {q₀ q fuel n : ℕ} (hq₀ : q₀.Prime) (hq : q.Prime) (hne : q₀ ≠ q)
    (hdvd : q₀ ∣ n) : q₀ ∣ stripFactor fuel n q := by
  induction fuel generalizing n with
  | zero => exact hdvd
  | succ fuel ih =>
    simp only [stripFactor]
    split_ifs with hmod
    · have hq_dvd : q ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
      have hmul : q₀ ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hq_dvd]
      rcases hq₀.dvd_mul.mp hmul with h1 | h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq₀ hq).mp h1) hne
      · exact ih h2
    · exact hdvd

private lemma foldl_stripFactor_dvd {q₀ : ℕ} (hq₀ : q₀.Prime) (qs : List ℕ) (acc : ℕ)
    (hprimes : ∀ q ∈ qs, q.Prime) (hnotmem : q₀ ∉ qs) (hdvd : q₀ ∣ acc) :
    q₀ ∣ qs.foldl (fun a q => stripFactor 10 a q) acc := by
  induction qs generalizing acc with
  | nil => exact hdvd
  | cons q rest ih =>
    simp only [List.foldl_cons]
    have hqp : q.Prime := hprimes q (List.mem_cons_self ..)
    have hne : q₀ ≠ q := fun heq => hnotmem (heq ▸ List.mem_cons_self ..)
    have hnotmem' : q₀ ∉ rest := fun hm => hnotmem (List.mem_cons_of_mem q hm)
    have hprimes' : ∀ r ∈ rest, r.Prime := fun r hr => hprimes r (List.mem_cons_of_mem q hr)
    exact ih _ hprimes' hnotmem' (stripFactor_dvd hq₀ hqp hne hdvd)

private lemma checkCoversPrimes_sound {n : ℕ} {qs : List ℕ}
    (h : checkCoversPrimes n qs = true) : ∀ q, q.Prime → q ∣ n → q ∈ qs := by
  simp only [checkCoversPrimes, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨hall, hfold⟩
  intro q hqp hdvd
  by_contra hnotmem
  have h1 : q ∣ qs.foldl (fun a r => stripFactor 10 a r) n :=
    foldl_stripFactor_dvd hqp qs n (fun r hr => isPrime_sound (hall r hr)) hnotmem hdvd
  rw [hfold] at h1
  exact hqp.not_dvd_one h1

-- ============================================================================
-- Layer 4c: Base-B Kronecker polynomial theory
-- ============================================================================

private lemma B_pos : 0 < B := by decide
private lemma B_gt_one : 1 < B := by decide

private noncomputable def toPolyNat : ℕ → ℕ → ℕ[X]
  | 0, _ => 0
  | k + 1, x => Polynomial.C (x % B) + Polynomial.X * toPolyNat k (x / B)

private noncomputable def toPolyZ (p k x : ℕ) : (ZMod p)[X] :=
  (toPolyNat k x).map (Nat.castRingHom (ZMod p))

private def LimbsBound (k M x : ℕ) : Prop :=
  x < B ^ k ∧ ∀ i, (toPolyNat k x).coeff i < M

private lemma coeff_toPolyNat (k x i : ℕ) :
    (toPolyNat k x).coeff i = if i < k then (x / B ^ i) % B else 0 := by
  induction k generalizing x i with
  | zero => simp [toPolyNat]
  | succ k ih =>
    cases i with
    | zero =>
      simp [toPolyNat]
    | succ i =>
      simp only [toPolyNat, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, Nat.succ_lt_succ_iff]
      split_ifs with h
      · rw [Nat.div_div_eq_div_mul, pow_succ']
      · rfl

private lemma coeff_toPolyZ (p k x i : ℕ) :
    (toPolyZ p k x).coeff i = if i < k then (((x / B ^ i) % B : ℕ) : ZMod p) else 0 := by
  rw [toPolyZ, Polynomial.coeff_map, coeff_toPolyNat]
  split_ifs <;> simp

private lemma toPolyNat_zero (k : ℕ) : toPolyNat k 0 = 0 := by
  ext i
  rw [coeff_toPolyNat]
  simp

private lemma toPolyZ_zero (p k : ℕ) : toPolyZ p k 0 = 0 := by
  simp [toPolyZ, toPolyNat_zero]

private lemma toPolyNat_eq_of_lt {k₁ k₂ x : ℕ} (hle : k₁ ≤ k₂) (hx : x < B ^ k₁) :
    toPolyNat k₂ x = toPolyNat k₁ x := by
  ext i
  rw [coeff_toPolyNat, coeff_toPolyNat]
  split_ifs with h1 h2
  · rfl
  · have hpow : B ^ k₁ ≤ B ^ i := Nat.pow_le_pow_right B_pos (by omega)
    have hdiv : x / B ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx hpow)
    simp [hdiv]
  · omega
  · rfl

private lemma toPolyZ_eq_of_lt {p k₁ k₂ x : ℕ} (hle : k₁ ≤ k₂) (hx : x < B ^ k₁) :
    toPolyZ p k₂ x = toPolyZ p k₁ x := by
  simp only [toPolyZ, toPolyNat_eq_of_lt hle hx]

private lemma limbsBound_mono_k {k₁ k₂ M x : ℕ} (hle : k₁ ≤ k₂) (h : LimbsBound k₁ M x) :
    LimbsBound k₂ M x := by
  refine ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right B_pos hle), fun i => ?_⟩
  rw [toPolyNat_eq_of_lt hle h.1]
  exact h.2 i

private lemma limbsBound_mono_M {k M₁ M₂ x : ℕ} (hle : M₁ ≤ M₂) (h : LimbsBound k M₁ x) :
    LimbsBound k M₂ x :=
  ⟨h.1, fun i => lt_of_lt_of_le (h.2 i) hle⟩

private lemma eval_B_toPolyNat (k x : ℕ) : (toPolyNat k x).eval B = x % B ^ k := by
  induction k generalizing x with
  | zero => simp [toPolyNat, Nat.mod_one]
  | succ k ih =>
    simp only [toPolyNat, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih, pow_succ']
    have h1 : x % (B * B ^ k) = x % (B * B ^ k) % B + B * (x % (B * B ^ k) / B) :=
      (Nat.mod_add_div _ B).symm
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h1
    exact h1.symm

private lemma eval_B_toPolyNat_of_lt {k x : ℕ} (hx : x < B ^ k) :
    (toPolyNat k x).eval B = x := by
  rw [eval_B_toPolyNat, Nat.mod_eq_of_lt hx]

private lemma eval_B_lt_pow {k : ℕ} {P : ℕ[X]} (hcoeff : ∀ i, P.coeff i < B)
    (hdeg : ∀ i ≥ k, P.coeff i = 0) : P.eval B < B ^ k := by
  induction k generalizing P with
  | zero =>
    have hP0 : P = 0 := by ext i; exact hdeg i (Nat.zero_le _)
    simp [hP0]
  | succ k ih =>
    have hdecomp : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
      ext i
      cases i with
      | zero => simp
      | succ i => simp [Polynomial.coeff_divX]
    have hdivX_lt : P.divX.eval B < B ^ k :=
      ih (fun i => by simpa [Polynomial.coeff_divX] using hcoeff (i + 1))
         (fun i hi => by simpa [Polynomial.coeff_divX] using hdeg (i + 1) (by omega))
    have hc0 : P.coeff 0 < B := hcoeff 0
    have heval : P.eval B = P.coeff 0 + B * P.divX.eval B := by
      conv_lhs => rw [hdecomp]
      simp
    rw [heval, pow_succ']
    have : B * P.divX.eval B + B ≤ B * B ^ k := by
      have : P.divX.eval B + 1 ≤ B ^ k := hdivX_lt
      nlinarith
    omega

private lemma toPolyNat_eval_B_eq {k : ℕ} {P : ℕ[X]} (hcoeff : ∀ i, P.coeff i < B)
    (hdeg : ∀ i ≥ k, P.coeff i = 0) : toPolyNat k (P.eval B) = P := by
  induction k generalizing P with
  | zero =>
    have hP0 : P = 0 := by ext i; exact hdeg i (Nat.zero_le _)
    simp [hP0, toPolyNat]
  | succ k ih =>
    have hdecomp : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
      ext i
      cases i with
      | zero => simp
      | succ i => simp [Polynomial.coeff_divX]
    have heval : P.eval B = P.coeff 0 + B * P.divX.eval B := by
      conv_lhs => rw [hdecomp]
      simp
    have hc0 : P.coeff 0 < B := hcoeff 0
    have hmod : P.eval B % B = P.coeff 0 := by
      rw [heval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
    have hdiv : P.eval B / B = P.divX.eval B := by
      rw [heval, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hc0, zero_add]
    rw [toPolyNat, hmod, hdiv]
    rw [ih (fun i => by simpa [Polynomial.coeff_divX] using hcoeff (i + 1))
           (fun i hi => by simpa [Polynomial.coeff_divX] using hdeg (i + 1) (by omega))]
    exact hdecomp.symm

private lemma limbsBound_of_poly {k M : ℕ} {P : ℕ[X]} (hM : M ≤ B)
    (hcoeff : ∀ i, P.coeff i < M) (hdeg : ∀ i ≥ k, P.coeff i = 0) :
    LimbsBound k M (P.eval B) ∧ toPolyNat k (P.eval B) = P := by
  have hB : ∀ i, P.coeff i < B := fun i => lt_of_lt_of_le (hcoeff i) hM
  have hto : toPolyNat k (P.eval B) = P := toPolyNat_eval_B_eq hB hdeg
  refine ⟨⟨eval_B_lt_pow hB hdeg, fun i => ?_⟩, hto⟩
  rw [hto]
  exact hcoeff i

private lemma toPolyNat_split (k₁ k₂ x : ℕ) :
    toPolyNat (k₁ + k₂) x =
      toPolyNat k₁ (x % B ^ k₁) + Polynomial.X ^ k₁ * toPolyNat k₂ (x / B ^ k₁) := by
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_toPolyNat, coeff_toPolyNat,
    coeff_toPolyNat]
  by_cases hi : i < k₁
  · have hi2 : i < k₁ + k₂ := by omega
    have hnot : ¬ k₁ ≤ i := by omega
    simp only [hi, hi2, hnot, ↓reduceIte, add_zero]
    have hdvd : B ^ (i + 1) ∣ B ^ k₁ := Nat.pow_dvd_pow B (by omega)
    obtain ⟨t, ht⟩ := hdvd
    have hmod_div : (x % B ^ k₁) / B ^ i % B = (x / B ^ i) % B := by
      have h1 : B ^ k₁ = B ^ i * (B * t) := by rw [ht, pow_succ, mul_assoc]
      rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    exact hmod_div.symm
  · have hle : k₁ ≤ i := by omega
    simp only [hi, hle, ↓reduceIte, zero_add]
    by_cases hi2 : i < k₁ + k₂
    · have hi3 : i - k₁ < k₂ := by omega
      simp only [hi2, hi3, ↓reduceIte]
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hle]
    · have hi3 : ¬ i - k₁ < k₂ := by omega
      simp only [hi2, hi3, ↓reduceIte]

private lemma toPolyZ_split (p k₁ k₂ x : ℕ) :
    toPolyZ p (k₁ + k₂) x =
      toPolyZ p k₁ (x % B ^ k₁) + Polynomial.X ^ k₁ * toPolyZ p k₂ (x / B ^ k₁) := by
  simp only [toPolyZ, toPolyNat_split, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma limbsBound_mod {k₁ k₂ M x : ℕ} (h : LimbsBound (k₁ + k₂) M x) :
    LimbsBound k₁ M (x % B ^ k₁) := by
  refine ⟨Nat.mod_lt _ (pow_pos B_pos k₁), fun i => ?_⟩
  have hsp := congrArg (fun P => P.coeff i) (toPolyNat_split k₁ k₂ x)
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hsp
  by_cases hi : i < k₁
  · have hnot : ¬ k₁ ≤ i := by omega
    simp only [hnot, ↓reduceIte, add_zero] at hsp
    rw [← hsp]
    exact h.2 i
  · rw [coeff_toPolyNat]
    simp only [hi, ↓reduceIte]
    exact lt_of_le_of_lt (Nat.zero_le _) (h.2 0)

private lemma limbsBound_div {k₁ k₂ M x : ℕ} (h : LimbsBound (k₁ + k₂) M x) :
    LimbsBound k₂ M (x / B ^ k₁) := by
  refine ⟨by rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos k₁), ← pow_add, add_comm]; exact h.1, fun i => ?_⟩
  have hsp := congrArg (fun P => P.coeff (k₁ + i)) (toPolyNat_split k₁ k₂ x)
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_toPolyNat k₁] at hsp
  have hnot : ¬ k₁ + i < k₁ := by omega
  have hle : k₁ ≤ k₁ + i := by omega
  simp only [hnot, hle, ↓reduceIte, zero_add, Nat.add_sub_cancel_left] at hsp
  rw [← hsp]
  exact h.2 (k₁ + i)

private lemma toPolyNat_add {k M₁ M₂ a b : ℕ}
    (ha : LimbsBound k M₁ a) (hb : LimbsBound k M₂ b) (hM : M₁ + M₂ ≤ B) :
    LimbsBound k (M₁ + M₂) (a + b) ∧ toPolyNat k (a + b) = toPolyNat k a + toPolyNat k b := by
  set P := toPolyNat k a + toPolyNat k b
  have heval : P.eval B = a + b := by
    simp [P, eval_B_toPolyNat_of_lt ha.1, eval_B_toPolyNat_of_lt hb.1]
  have hcoeff : ∀ i, P.coeff i < M₁ + M₂ := fun i => by
    simp only [P, Polynomial.coeff_add]
    exact Nat.add_lt_add (ha.2 i) (hb.2 i)
  have hdeg : ∀ i ≥ k, P.coeff i = 0 := fun i hi => by
    simp [P, coeff_toPolyNat, Nat.not_lt.mpr hi]
  simpa only [heval] using limbsBound_of_poly hM hcoeff hdeg

private lemma toPolyNat_mul_aux {k₁ k₂ M₁ M₂ a b : ℕ}
    (ha : LimbsBound k₁ M₁ a) (hb : LimbsBound k₂ M₂ b)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hM : k₁ * M₁ * M₂ ≤ B) :
    LimbsBound (k₁ + k₂ - 1) (k₁ * M₁ * M₂) (a * b) ∧
    toPolyNat (k₁ + k₂ - 1) (a * b) = toPolyNat k₁ a * toPolyNat k₂ b := by
  set P := toPolyNat k₁ a * toPolyNat k₂ b
  have heval : P.eval B = a * b := by
    simp [P, eval_B_toPolyNat_of_lt ha.1, eval_B_toPolyNat_of_lt hb.1]
  have hM₁_pos : 0 < M₁ := lt_of_le_of_lt (Nat.zero_le _) (ha.2 0)
  have hM₂_pos : 0 < M₂ := lt_of_le_of_lt (Nat.zero_le _) (hb.2 0)
  have hcoeff : ∀ i, P.coeff i < k₁ * M₁ * M₂ := by
    intro i
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun r s => (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff s)]
    have hsum_le : ∑ r ∈ Finset.range (i + 1),
          (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff (i - r) ≤
        ∑ _r ∈ Finset.range k₁, (M₁ - 1) * (M₂ - 1) := by
      calc ∑ r ∈ Finset.range (i + 1),
              (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff (i - r)
          = ∑ r ∈ Finset.range (min (i + 1) k₁),
              (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff (i - r) := by
            symm
            apply Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _))
            intro r hr hnot
            rw [Finset.mem_range] at hr hnot
            have hge : ¬ r < k₁ := by omega
            simp [coeff_toPolyNat, hge]
        _ ≤ ∑ _r ∈ Finset.range (min (i + 1) k₁), (M₁ - 1) * (M₂ - 1) := by
            apply Finset.sum_le_sum
            intro r _
            exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (ha.2 r)) (Nat.le_sub_one_of_lt (hb.2 (i - r)))
        _ ≤ ∑ _r ∈ Finset.range k₁, (M₁ - 1) * (M₂ - 1) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.min_le_right _ _))
    have hlt : k₁ * ((M₁ - 1) * (M₂ - 1)) < k₁ * M₁ * M₂ := by
      have h1 : (M₁ - 1) * (M₂ - 1) < M₁ * M₂ := by
        have h1a : M₁ - 1 < M₁ := by omega
        have h2a : M₂ - 1 < M₂ := by omega
        calc (M₁ - 1) * (M₂ - 1) ≤ (M₁ - 1) * M₂ := Nat.mul_le_mul_left _ (Nat.le_of_lt h2a)
          _ < M₁ * M₂ := Nat.mul_lt_mul_of_pos_right h1a hM₂_pos
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left h1 hk₁
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_le
    exact lt_of_le_of_lt hsum_le hlt
  have hdeg : ∀ i ≥ k₁ + k₂ - 1, P.coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun r s => (toPolyNat k₁ a).coeff r * (toPolyNat k₂ b).coeff s)]
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_range] at hr
    by_cases h1 : r < k₁
    · have h2 : ¬ i - r < k₂ := by omega
      simp [coeff_toPolyNat k₂, h2]
    · simp [coeff_toPolyNat k₁, h1]
  simpa only [heval] using limbsBound_of_poly hM hcoeff hdeg

private lemma toPolyNat_scalar_mul {k M₁ M₂ c b : ℕ}
    (hc : c < M₁) (hb : LimbsBound k M₂ b) (hM : M₁ * M₂ ≤ B) :
    LimbsBound k (M₁ * M₂) (c * b) ∧ toPolyNat k (c * b) = Polynomial.C c * toPolyNat k b := by
  set P := Polynomial.C c * toPolyNat k b
  have heval : P.eval B = c * b := by
    simp [P, eval_B_toPolyNat_of_lt hb.1]
  have hM₂_pos : 0 < M₂ := lt_of_le_of_lt (Nat.zero_le _) (hb.2 0)
  have hcoeff : ∀ i, P.coeff i < M₁ * M₂ := fun i => by
    rw [Polynomial.coeff_C_mul]
    have h1 : c ≤ M₁ - 1 := Nat.le_sub_one_of_lt hc
    have h2 : (toPolyNat k b).coeff i < M₂ := hb.2 i
    calc c * (toPolyNat k b).coeff i ≤ (M₁ - 1) * (toPolyNat k b).coeff i := Nat.mul_le_mul_right _ h1
      _ < (M₁ - 1) * M₂ + M₂ := by
        have : (M₁ - 1) * (toPolyNat k b).coeff i ≤ (M₁ - 1) * M₂ := Nat.mul_le_mul_left _ (Nat.le_of_lt h2)
        omega
      _ = M₁ * M₂ := by
        have hM₁_pos : 1 ≤ M₁ := by omega
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left M₂ hM₁_pos)]
  have hdeg : ∀ i ≥ k, P.coeff i = 0 := fun i hi => by
    simp [P, coeff_toPolyNat, Nat.not_lt.mpr hi]
  simpa only [heval] using limbsBound_of_poly hM hcoeff hdeg

private lemma toPolyZ_one {p k : ℕ} (hk : 0 < k) : toPolyZ p k 1 = 1 := by
  ext i
  rw [coeff_toPolyZ, Polynomial.coeff_one]
  cases i with
  | zero => simp [hk, Nat.mod_eq_of_lt B_gt_one]
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with h
    · have : 1 / B ^ (i + 1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le B_gt_one (Nat.le_self_pow (by omega) B))
      simp [this]
    · rfl

private lemma limbsBound_one {k M : ℕ} (hk : 0 < k) (hM : 1 < M) : LimbsBound k M 1 := by
  refine ⟨lt_of_lt_of_le B_gt_one (Nat.le_self_pow (by omega) B), fun i => ?_⟩
  rw [coeff_toPolyNat]
  cases i with
  | zero => simp [hk, Nat.mod_eq_of_lt B_gt_one, hM]
  | succ i =>
    split_ifs with h
    · have : 1 / B ^ (i + 1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le B_gt_one (Nat.le_self_pow (by omega) B))
      simp [this]; omega
    · omega

private lemma toPolyZ_X {p k : ℕ} (hk : 2 ≤ k) : toPolyZ p k B = Polynomial.X := by
  ext i
  rw [coeff_toPolyZ, Polynomial.coeff_X]
  match i with
  | 0 => simp [show 0 < k by omega]
  | 1 => simp [show 1 < k by omega, Nat.div_self B_pos, Nat.mod_eq_of_lt B_gt_one]
  | i + 2 =>
    have hne : (1 : ℕ) ≠ i + 2 := by omega
    simp only [hne, ↓reduceIte]
    split_ifs with h
    · have hpow : B < B ^ (i + 2) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ < B ^ (i + 2) := Nat.pow_lt_pow_right B_gt_one (by omega)
      simp [Nat.div_eq_of_lt hpow]
    · rfl

private lemma limbsBound_X {k M : ℕ} (hk : 2 ≤ k) (hM : 1 < M) : LimbsBound k M B := by
  refine ⟨by
    calc B = B ^ 1 := (pow_one B).symm
      _ < B ^ k := Nat.pow_lt_pow_right B_gt_one (by omega), fun i => ?_⟩
  rw [coeff_toPolyNat]
  match i with
  | 0 => simp [show 0 < k by omega]; omega
  | 1 => simp [show 1 < k by omega, Nat.div_self B_pos, Nat.mod_eq_of_lt B_gt_one, hM]
  | i + 2 =>
    split_ifs with h
    · have hpow : B < B ^ (i + 2) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ < B ^ (i + 2) := Nat.pow_lt_pow_right B_gt_one (by omega)
      simp [Nat.div_eq_of_lt hpow]; omega
    · omega

-- ============================================================================
-- Layer 4d: unpackDC, modLimbs4, isZeroModLimbs4, subX soundness
-- ============================================================================

private inductive UnpackPowsValid (p : ℕ) : ℕ → List (Nat × Nat) → Prop
  | nil : UnpackPowsValid p 1 []
  | cons {w : ℕ} {rest : List (Nat × Nat)} :
      UnpackPowsValid p w rest → UnpackPowsValid p (w + w) ((B ^ w, p ^ w) :: rest)

private lemma mkUnpackPows_valid (p d : ℕ) :
    ∀ k acc, UnpackPowsValid p (2 ^ k) acc →
      UnpackPowsValid p (2 ^ (d + k)) (mkUnpackPows d (B ^ (2 ^ k)) (p ^ (2 ^ k)) acc) := by
  induction d with
  | zero =>
    intro k acc h
    simpa [mkUnpackPows] using h
  | succ d ih =>
    intro k acc h
    simp only [mkUnpackPows]
    have hB : B ^ 2 ^ k * B ^ 2 ^ k = B ^ 2 ^ (k + 1) := by
      rw [← pow_add, pow_succ, mul_two]
    have hP : p ^ 2 ^ k * p ^ 2 ^ k = p ^ 2 ^ (k + 1) := by
      rw [← pow_add, pow_succ, mul_two]
    rw [hB, hP]
    have hcons : UnpackPowsValid p (2 ^ (k + 1)) ((B ^ 2 ^ k, p ^ 2 ^ k) :: acc) := by
      have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ, mul_two]
      rw [← this]
      exact UnpackPowsValid.cons h
    have hstep := ih (k + 1) ((B ^ 2 ^ k, p ^ 2 ^ k) :: acc) hcons
    have heq : d + (k + 1) = d + 1 + k := by omega
    rwa [heq] at hstep

private lemma unpackDC_spec {p w : ℕ} {ps : List (Nat × Nat)} (hp : 0 < p) (hpB : p ≤ B)
    (hvalid : UnpackPowsValid p w ps) :
    ∀ x < p ^ w, LimbsBound w p (unpackDC ps x) ∧
      ∀ i < w, (toPolyNat w (unpackDC ps x)).coeff i = (x / p ^ i) % p := by
  induction hvalid with
  | nil =>
    intro x hx
    simp only [pow_one] at hx
    simp only [unpackDC]
    refine ⟨⟨lt_of_lt_of_le hx (by simpa using hpB), fun i => ?_⟩, fun i hi => ?_⟩
    · rw [coeff_toPolyNat]
      cases i with
      | zero => simp [Nat.mod_eq_of_lt (lt_of_lt_of_le hx hpB), hx]
      | succ i => simp [hp]
    · have hi0 : i = 0 := by omega
      subst hi0
      simp [coeff_toPolyNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hx hpB), Nat.mod_eq_of_lt hx]
  | @cons w rest _ ih =>
    intro x hx
    simp only [unpackDC]
    split_ifs with hlt
    · obtain ⟨hb, hc⟩ := ih x hlt
      refine ⟨limbsBound_mono_k (by omega) hb, fun i hi => ?_⟩
      rw [toPolyNat_eq_of_lt (by omega) hb.1]
      by_cases hiw : i < w
      · exact hc i hiw
      · rw [coeff_toPolyNat]
        simp only [hiw, ↓reduceIte]
        have hdiv : x / p ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp (by omega)))
        simp [hdiv]
    · have hlo_lt : x % p ^ w < p ^ w := Nat.mod_lt x (pow_pos hp w)
      have hhi_lt : x / p ^ w < p ^ w := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp w), ← pow_add]
        exact hx
      obtain ⟨hb_lo, hc_lo⟩ := ih (x % p ^ w) hlo_lt
      obtain ⟨hb_hi, hc_hi⟩ := ih (x / p ^ w) hhi_lt
      set lo := unpackDC rest (x % p ^ w)
      set hi := unpackDC rest (x / p ^ w)
      have hval_lt : lo + hi * B ^ w < B ^ (w + w) := by
        rw [pow_add]
        have h1 : lo < B ^ w := hb_lo.1
        have h2 : hi + 1 ≤ B ^ w := hb_hi.1
        nlinarith
      have hmod : (lo + hi * B ^ w) % B ^ w = lo := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lo.1]
      have hdiv : (lo + hi * B ^ w) / B ^ w = hi := by
        rw [Nat.add_mul_div_right _ _ (pow_pos B_pos w), Nat.div_eq_of_lt hb_lo.1, zero_add]
      have hpoly : toPolyNat (w + w) (lo + hi * B ^ w) =
          toPolyNat w lo + Polynomial.X ^ w * toPolyNat w hi := by
        rw [toPolyNat_split, hmod, hdiv]
      refine ⟨⟨hval_lt, fun i => ?_⟩, fun i hi_lt => ?_⟩
      · rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        split_ifs with hge
        · rw [coeff_toPolyNat w lo i, if_neg (by omega), zero_add]
          exact hb_hi.2 (i - w)
        · rw [add_zero]
          exact hb_lo.2 i
      · rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        split_ifs with hge
        · rw [coeff_toPolyNat w lo i, if_neg (by omega), zero_add, hc_hi (i - w) (by omega),
            Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hge]
        · rw [add_zero, hc_lo i (by omega)]
          have hdvd : p ^ (i + 1) ∣ p ^ w := Nat.pow_dvd_pow p (by omega)
          obtain ⟨t, ht⟩ := hdvd
          have h1 : p ^ w = p ^ i * (p * t) := by rw [ht, pow_succ, mul_assoc]
          rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private lemma unpackDC_limbsBound_n {p n w : ℕ} {ps : List (Nat × Nat)}
    (hp : 0 < p) (hpB : p ≤ B) (hnw : n ≤ w) (hvalid : UnpackPowsValid p w ps)
    {x : ℕ} (hx : x < p ^ n) : LimbsBound n p (unpackDC ps x) := by
  have hxw : x < p ^ w := lt_of_lt_of_le hx (Nat.pow_le_pow_right hp hnw)
  obtain ⟨hbw, hcw⟩ := unpackDC_spec hp hpB hvalid x hxw
  have hzero : ∀ i ≥ n, (toPolyNat w (unpackDC ps x)).coeff i = 0 := by
    intro i hi
    by_cases hiw : i < w
    · rw [hcw i hiw]
      have hdiv : x / p ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right hp hi))
      simp [hdiv]
    · rw [coeff_toPolyNat]
      simp [hiw]
  have hltBn : unpackDC ps x < B ^ n := by
    have hev := eval_B_toPolyNat_of_lt hbw.1
    rw [← hev]
    exact eval_B_lt_pow (fun i => lt_of_lt_of_le (hbw.2 i) hpB) hzero
  refine ⟨hltBn, fun i => ?_⟩
  rw [← toPolyNat_eq_of_lt hnw hltBn]
  exact hbw.2 i

private inductive Pows4Valid : ℕ → List Nat → Prop
  | nil : Pows4Valid 4 []
  | cons {w : ℕ} {ms : List Nat} : Pows4Valid w ms → Pows4Valid (w + w) (B ^ w :: ms)

private lemma mkPows4_valid (d : ℕ) :
    ∀ k acc, Pows4Valid (4 * 2 ^ k) acc →
      Pows4Valid (4 * 2 ^ (d + k)) (mkPows4 d (B ^ (4 * 2 ^ k)) acc) := by
  induction d with
  | zero =>
    intro k acc h
    simpa [mkPows4] using h
  | succ d ih =>
    intro k acc h
    simp only [mkPows4]
    have hB : B ^ (4 * 2 ^ k) * B ^ (4 * 2 ^ k) = B ^ (4 * 2 ^ (k + 1)) := by
      rw [← pow_add, pow_succ]; ring_nf
    rw [hB]
    have hcons : Pows4Valid (4 * 2 ^ (k + 1)) (B ^ (4 * 2 ^ k) :: acc) := by
      have : 4 * 2 ^ k + 4 * 2 ^ k = 4 * 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [← this]
      exact Pows4Valid.cons h
    have hstep := ih (k + 1) _ hcons
    have heq : d + (k + 1) = d + 1 + k := by omega
    rwa [heq] at hstep

private lemma modLimbs4_nil_eq {p x : ℕ} :
    modLimbs4 p [] x =
      (x % B % p) + (x / B % B % p) * B + (x / B ^ 2 % B % p) * B2 + (x / B ^ 3 % p) * B3 := by
  simp only [modLimbs4]
  have hB2 : B ^ 2 = B * B := by ring
  have hB3 : B ^ 3 = B * B * B := by ring
  have hdiv2 : x / B / B = x / B ^ 2 := by rw [Nat.div_div_eq_div_mul, hB2]
  have hdiv3 : x / B / B / B = x / B ^ 3 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hB3, mul_assoc]
  by_cases h1 : x < B
  · have hd1 : x / B = 0 := Nat.div_eq_of_lt h1
    have hd2 : x / B ^ 2 = 0 := by rw [← hdiv2, hd1, Nat.zero_div]
    have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3, hd1, Nat.zero_div, Nat.zero_div]
    simp [h1, Nat.mod_eq_of_lt h1, hd1, hd2, hd3]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x / B < B
    · have hd2 : x / B ^ 2 = 0 := by rw [← hdiv2]; exact Nat.div_eq_of_lt h2
      have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3, Nat.div_eq_of_lt h2, Nat.zero_div]
      simp [h2, Nat.mod_eq_of_lt h2, hd2, hd3]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x / B / B < B
      · have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3]; exact Nat.div_eq_of_lt h3
        rw [hdiv2] at h3
        simp [h3, hdiv2, Nat.mod_eq_of_lt h3, hd3]
      · simp only [h3, ↓reduceIte]
        rw [hdiv3, hdiv2]

private lemma modLimbs4_spec {p w : ℕ} {ms : List Nat} (hp : 0 < p) (hpB : p ≤ B)
    (hvalid : Pows4Valid w ms) :
    ∀ x < B ^ w, LimbsBound w p (modLimbs4 p ms x) ∧
      (∀ i < w, (toPolyNat w (modLimbs4 p ms x)).coeff i = (toPolyNat w x).coeff i % p) := by
  induction hvalid with
  | nil =>
    intro x hx
    rw [modLimbs4_nil_eq]
    have hx3 : x / B ^ 3 < B := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos 3), ← pow_succ']
      exact hx
    set c0 := x % B % p
    set c1 := x / B % B % p
    set c2 := x / B ^ 2 % B % p
    set c3 := x / B ^ 3 % p
    set P : ℕ[X] := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
        Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3
    have hc0 : c0 < p := Nat.mod_lt _ hp
    have hc1 : c1 < p := Nat.mod_lt _ hp
    have hc2 : c2 < p := Nat.mod_lt _ hp
    have hc3 : c3 < p := Nat.mod_lt _ hp
    have hPcoeff : ∀ i, P.coeff i = match i with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => 0 := by
      intro i
      match i with
      | 0 => simp [P]
      | 1 => simp [P]
      | 2 => simp [P]
      | 3 => simp [P]
      | i + 4 => simp [P]
    have hP_eval : P.eval B = c0 + c1 * B + c2 * B2 + c3 * B3 := by
      simp [P, B2, B3]; ring
    have hP_lt : ∀ i, P.coeff i < p := fun i => by
      rw [hPcoeff]
      match i with
      | 0 => exact hc0
      | 1 => exact hc1
      | 2 => exact hc2
      | 3 => exact hc3
      | i + 4 => exact hp
    have hP_deg : ∀ i ≥ 4, P.coeff i = 0 := fun i hi => by
      rw [hPcoeff]
      match i with
      | 0 | 1 | 2 | 3 => omega
      | i + 4 => rfl
    obtain ⟨hb, hto⟩ := limbsBound_of_poly hpB hP_lt hP_deg
    rw [hP_eval] at hb hto
    refine ⟨hb, fun i hi => ?_⟩
    rw [hto, hPcoeff, coeff_toPolyNat]
    simp only [hi, ↓reduceIte]
    match i with
    | 0 => simp [c0]
    | 1 => simp [c1]
    | 2 => simp [c2]
    | 3 => simp [c3, Nat.mod_eq_of_lt hx3]
  | @cons w ms _ ih =>
    intro x hx
    simp only [modLimbs4]
    split_ifs with hlt
    · obtain ⟨hb, hc⟩ := ih x hlt
      refine ⟨limbsBound_mono_k (by omega) hb, fun i hi => ?_⟩
      rw [toPolyNat_eq_of_lt (by omega) hb.1, toPolyNat_eq_of_lt (by omega) hlt]
      by_cases hiw : i < w
      · exact hc i hiw
      · rw [coeff_toPolyNat, coeff_toPolyNat]
        simp [hiw]
    · have hlo_lt : x % B ^ w < B ^ w := Nat.mod_lt x (pow_pos B_pos w)
      have hhi_lt : x / B ^ w < B ^ w := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos w), ← pow_add]
        exact hx
      obtain ⟨hb_lo, hc_lo⟩ := ih (x % B ^ w) hlo_lt
      obtain ⟨hb_hi, hc_hi⟩ := ih (x / B ^ w) hhi_lt
      set lo := modLimbs4 p ms (x % B ^ w)
      set hi := modLimbs4 p ms (x / B ^ w)
      have hval_lt : lo + hi * B ^ w < B ^ (w + w) := by
        rw [pow_add]
        have h1 : lo < B ^ w := hb_lo.1
        have h2 : hi + 1 ≤ B ^ w := hb_hi.1
        nlinarith
      have hmod : (lo + hi * B ^ w) % B ^ w = lo := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lo.1]
      have hdiv : (lo + hi * B ^ w) / B ^ w = hi := by
        rw [Nat.add_mul_div_right _ _ (pow_pos B_pos w), Nat.div_eq_of_lt hb_lo.1, zero_add]
      have hpoly : toPolyNat (w + w) (lo + hi * B ^ w) =
          toPolyNat w lo + Polynomial.X ^ w * toPolyNat w hi := by
        rw [toPolyNat_split, hmod, hdiv]
      refine ⟨⟨hval_lt, fun i => ?_⟩, fun i hi_lt => ?_⟩
      · rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        split_ifs with hge
        · rw [coeff_toPolyNat w lo i, if_neg (by omega), zero_add]
          exact hb_hi.2 (i - w)
        · rw [add_zero]
          exact hb_lo.2 i
      · rw [hpoly, toPolyNat_split w w x, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
        split_ifs with hge
        · rw [coeff_toPolyNat w lo i, if_neg (by omega),
            coeff_toPolyNat w (x % B ^ w) i, if_neg (by omega), zero_add, zero_add]
          exact hc_hi (i - w) (by omega)
        · rw [add_zero, add_zero]
          exact hc_lo i (by omega)

private lemma modLimbs4_limbsBound_n {p n w : ℕ} {ms : List Nat}
    (hp : 0 < p) (hpB : p ≤ B) (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {x : ℕ} (hx : x < B ^ n) :
    LimbsBound n p (modLimbs4 p ms x) ∧ toPolyZ p n (modLimbs4 p ms x) = toPolyZ p n x := by
  have hxw : x < B ^ w := lt_of_lt_of_le hx (Nat.pow_le_pow_right B_pos hnw)
  obtain ⟨hbw, hcw⟩ := modLimbs4_spec hp hpB hvalid x hxw
  have hzero : ∀ i ≥ n, (toPolyNat w (modLimbs4 p ms x)).coeff i = 0 := by
    intro i hi
    by_cases hiw : i < w
    · rw [hcw i hiw, toPolyNat_eq_of_lt hnw hx, coeff_toPolyNat]
      simp [Nat.not_lt.mpr hi]
    · rw [coeff_toPolyNat]
      simp [hiw]
  have hltBn : modLimbs4 p ms x < B ^ n := by
    have hev := eval_B_toPolyNat_of_lt hbw.1
    rw [← hev]
    exact eval_B_lt_pow (fun i => lt_of_lt_of_le (hbw.2 i) hpB) hzero
  refine ⟨⟨hltBn, fun i => ?_⟩, ?_⟩
  · rw [← toPolyNat_eq_of_lt hnw hltBn]
    exact hbw.2 i
  · ext i
    rw [toPolyZ, toPolyZ, Polynomial.coeff_map, Polynomial.coeff_map]
    by_cases hin : i < n
    · have hiw : i < w := by omega
      rw [← toPolyNat_eq_of_lt hnw hltBn, ← toPolyNat_eq_of_lt hnw hx, hcw i hiw]
      simp [ZMod.natCast_mod]
    · rw [coeff_toPolyNat, coeff_toPolyNat]
      simp [hin]

private lemma isZeroModLimbs4_spec {p w : ℕ} {ms : List Nat} (hvalid : Pows4Valid w ms) :
    ∀ x < B ^ w, isZeroModLimbs4 p ms x = true → toPolyZ p w x = 0 := by
  induction hvalid with
  | nil =>
    intro x hx h
    have hx3 : x / B ^ 3 < B := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos 3), ← pow_succ']
      exact hx
    have hB2 : B ^ 2 = B * B := by ring
    have hB3 : B ^ 3 = B * B * B := by ring
    have hdiv2 : x / B / B = x / B ^ 2 := by rw [Nat.div_div_eq_div_mul, hB2]
    have hdiv3 : x / B / B / B = x / B ^ 3 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hB3, mul_assoc]
    simp only [isZeroModLimbs4] at h
    have h0123 : x % B % p = 0 ∧ x / B % B % p = 0 ∧ x / B ^ 2 % B % p = 0 ∧ x / B ^ 3 % p = 0 := by
      by_cases h1 : x < B
      · simp only [h1, ↓reduceIte, beq_iff_eq] at h
        have hd1 : x / B = 0 := Nat.div_eq_of_lt h1
        have hd2 : x / B ^ 2 = 0 := by rw [← hdiv2, hd1, Nat.zero_div]
        have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3, hd1, Nat.zero_div, Nat.zero_div]
        exact ⟨by rwa [Nat.mod_eq_of_lt h1], by simp [hd1], by simp [hd2], by simp [hd3]⟩
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : x % B % p != 0
        · simp [h2] at h
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          have h2' : x % B % p = 0 := by simpa [bne_iff_ne] using h2
          by_cases h3 : x / B < B
          · simp only [h3, ↓reduceIte, beq_iff_eq] at h
            have hd2 : x / B ^ 2 = 0 := by rw [← hdiv2]; exact Nat.div_eq_of_lt h3
            have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3, Nat.div_eq_of_lt h3, Nat.zero_div]
            exact ⟨h2', by rwa [Nat.mod_eq_of_lt h3], by simp [hd2], by simp [hd3]⟩
          · simp only [h3, ↓reduceIte] at h
            by_cases h4 : x / B % B % p != 0
            · simp [h4] at h
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              have h4' : x / B % B % p = 0 := by simpa [bne_iff_ne] using h4
              by_cases h5 : x / B / B < B
              · simp only [h5, ↓reduceIte, beq_iff_eq] at h
                have hd3 : x / B ^ 3 = 0 := by rw [← hdiv3]; exact Nat.div_eq_of_lt h5
                rw [hdiv2] at h5 h
                exact ⟨h2', h4', by rwa [Nat.mod_eq_of_lt h5], by simp [hd3]⟩
              · simp only [h5, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
                rw [hdiv2] at h
                have hdiv3' : x / B ^ 2 / B = x / B ^ 3 := by
                  rw [Nat.div_div_eq_div_mul, ← pow_succ]
                rw [hdiv3'] at h
                exact ⟨h2', h4', h.1, h.2⟩
    ext i
    rw [coeff_toPolyZ, Polynomial.coeff_zero]
    match i with
    | 0 => simp [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, h0123.1]
    | 1 => simp [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, h0123.2.1]
    | 2 => simp [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, h0123.2.2.1]
    | 3 =>
      simp only [show 3 < 4 by omega, ↓reduceIte, Nat.mod_eq_of_lt hx3]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0123.2.2.2)
    | i + 4 => simp
  | @cons w ms _ ih =>
    intro x hx h
    simp only [isZeroModLimbs4] at h
    split_ifs at h with hlt
    · rw [toPolyZ_eq_of_lt (by omega) hlt]
      exact ih x hlt h
    · simp only [Bool.and_eq_true] at h
      have hlo_lt : x % B ^ w < B ^ w := Nat.mod_lt x (pow_pos B_pos w)
      have hhi_lt : x / B ^ w < B ^ w := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos w), ← pow_add]
        exact hx
      rw [toPolyZ_split, ih _ hlo_lt h.1, ih _ hhi_lt h.2, mul_zero, add_zero]

private lemma isZeroModLimbs4_n {p n w : ℕ} {ms : List Nat}
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms) {x : ℕ} (hx : x < B ^ n)
    (h : isZeroModLimbs4 p ms x = true) : toPolyZ p n x = 0 := by
  have hxw : x < B ^ w := lt_of_lt_of_le hx (Nat.pow_le_pow_right B_pos hnw)
  rw [← toPolyZ_eq_of_lt hnw hx]
  exact isZeroModLimbs4_spec hvalid x hxw h

private lemma subX_spec {p n x : ℕ} (hn : 2 ≤ n) (hp : 0 < p) (hpB : p ≤ B)
    (hx : LimbsBound n p x) :
    LimbsBound n p (subX p x) ∧ toPolyZ p n (subX p x) = toPolyZ p n x - Polynomial.X := by
  set c0 := x % B
  set c1 := (x / B) % B
  set rest := x / B / B
  have hdecomp : x = c0 + c1 * B + rest * B2 := by
    have h1 : x = x % B + B * (x / B) := (Nat.mod_add_div x B).symm
    have h2 : x / B = (x / B) % B + B * (x / B / B) := (Nat.mod_add_div (x / B) B).symm
    simp only [c0, c1, rest, B2]
    nlinarith
  have hc0 : c0 < p := by
    have := hx.2 0; rw [coeff_toPolyNat] at this; simpa [show 0 < n by omega] using this
  have hc1 : c1 < p := by
    have := hx.2 1; rw [coeff_toPolyNat] at this; simpa [show 1 < n by omega] using this
  have hc1' : (c1 + p - 1) % p < p := Nat.mod_lt _ hp
  have hc0B : c0 < B := lt_of_lt_of_le hc0 hpB
  have hc1'B : (c1 + p - 1) % p < B := lt_of_lt_of_le hc1' hpB
  have hrest_lt : rest < B ^ (n - 2) := by
    rw [Nat.div_lt_iff_lt_mul B_pos, Nat.div_lt_iff_lt_mul B_pos]
    have hpow : B ^ (n - 2) * B * B = B ^ n := by
      rw [← pow_succ, ← pow_succ]; congr 1; omega
    rw [hpow]; exact hx.1
  have hsubX_lt : subX p x < B ^ n := by
    have h1 : c0 + (c1 + p - 1) % p * B < B * B := by nlinarith
    have h2 : (rest + 1) * (B * B) ≤ B ^ (n - 2) * (B * B) := Nat.mul_le_mul_right _ hrest_lt
    have hpow : B ^ (n - 2) * (B * B) = B ^ n := by
      rw [← mul_assoc, ← pow_succ, ← pow_succ]; congr 1; omega
    rw [hpow] at h2
    change c0 + (c1 + p - 1) % p * B + rest * (B * B) < B ^ n
    linarith
  have hmodB : subX p x % B = c0 := by
    simp only [subX, B2]
    have : c0 + (c1 + p - 1) % p * B + rest * (B * B) =
        c0 + B * ((c1 + p - 1) % p + rest * B) := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0B]
  have hdivB : subX p x / B = (c1 + p - 1) % p + rest * B := by
    simp only [subX, B2]
    have : c0 + (c1 + p - 1) % p * B + rest * (B * B) =
        c0 + B * ((c1 + p - 1) % p + rest * B) := by ring
    rw [this, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hc0B, zero_add]
  have hdivB_mod : subX p x / B % B = (c1 + p - 1) % p := by
    rw [hdivB, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1'B]
  have hdivB2 : subX p x / B / B = rest := by
    rw [hdivB, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hc1'B, zero_add]
  have hcoeff_eq : ∀ i ≥ 2, (toPolyNat n (subX p x)).coeff i = (toPolyNat n x).coeff i := by
    intro i hi
    rw [coeff_toPolyNat, coeff_toPolyNat]
    split_ifs with hin
    · have hpow : B ^ i = B * B * B ^ (i - 2) := by
        rw [← pow_two, ← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivB2]
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    · rfl
  refine ⟨⟨hsubX_lt, fun i => ?_⟩, ?_⟩
  · match i with
    | 0 => rw [coeff_toPolyNat]; simp [show 0 < n by omega, hmodB, hc0]
    | 1 => rw [coeff_toPolyNat]; simp [show 1 < n by omega, hdivB_mod, hc1']
    | i + 2 => rw [hcoeff_eq (i + 2) (by omega)]; exact hx.2 (i + 2)
  · ext i
    rw [Polynomial.coeff_sub, Polynomial.coeff_X]
    match i with
    | 0 =>
      simp [coeff_toPolyZ, show 0 < n by omega, hmodB, c0]
    | 1 =>
      simp only [coeff_toPolyZ, show 1 < n by omega, ↓reduceIte, pow_one, hdivB_mod]
      rw [ZMod.natCast_mod]
      have hge : 1 ≤ c1 + p := by omega
      rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    | i + 2 =>
      simp only [toPolyZ, Polynomial.coeff_map, hcoeff_eq (i + 2) (by omega)]
      simp

-- ============================================================================
-- Layer 4e: mulMod, powModAux, composeMod, runChain soundness
-- ============================================================================

private lemma mulMod_spec {p n w : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg a b r : ℕ}
    (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg)
    (ha : LimbsBound n p a) (hb : LimbsBound n p b)
    (hmul : mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg a b = some r) :
    LimbsBound n p r ∧
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n r - toPolyZ p n a * toPolyZ p n b) := by
  have hpB : p ≤ B := by
    have : 1 ≤ 2 * n * p := by nlinarith
    nlinarith
  have hnp2 : n * p * p ≤ B := by nlinarith
  simp only [mulMod] at hmul
  by_cases hzero : isZeroModLimbs4 p ms ((a * b + modLimbs4 p ms ((a * b / B ^ n) * gInvNeg / B ^ (n - 1)) * gFull) / B ^ n) = true
  · simp only [hzero, ↓reduceIte, Option.some.injEq] at hmul
    subst hmul
    obtain ⟨hab_b, hab_p⟩ := toPolyNat_mul_aux ha hb (by omega) (by omega) hnp2
    have h2n : n + n - 1 ≤ 2 * n := by omega
    have hab_lt_2nm1 : a * b < B ^ (n + n - 1) := hab_b.1
    have hab_div_lt : a * b / B ^ n < B ^ (n - 1) := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos n), ← pow_add]
      have : n - 1 + n = n + n - 1 := by omega
      rw [this]
      exact hab_lt_2nm1
    have hprod_lt : (a * b / B ^ n) * gInvNeg < B ^ (2 * n - 1) := by
      calc (a * b / B ^ n) * gInvNeg < B ^ (n - 1) * B ^ n :=
            Nat.mul_lt_mul_of_lt_of_lt hab_div_lt hgi.1
        _ = B ^ (2 * n - 1) := by rw [← pow_add]; congr 1; omega
    have hnegQ_in_lt : ((a * b / B ^ n) * gInvNeg) / B ^ (n - 1) < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos (n - 1)), ← pow_add]
      have : n + (n - 1) = 2 * n - 1 := by omega
      rw [this]
      exact hprod_lt
    set negQ := modLimbs4 p ms (((a * b / B ^ n) * gInvNeg) / B ^ (n - 1))
    obtain ⟨hnegQ_b, _⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hnegQ_in_lt
    obtain ⟨hqg_b, hqg_p⟩ := toPolyNat_mul_aux hnegQ_b hg (by omega) (by omega) hnp2
    have h2neq : n + (n + 1) - 1 = 2 * n := by omega
    rw [h2neq] at hqg_b hqg_p
    have hab_b2 : LimbsBound (2 * n) (n * p * p) (a * b) := limbsBound_mono_k h2n hab_b
    have hab_p2 : toPolyNat (2 * n) (a * b) = toPolyNat n a * toPolyNat n b := by
      rw [toPolyNat_eq_of_lt h2n hab_b.1, hab_p]
    obtain ⟨hs_b, hs_p⟩ := toPolyNat_add hab_b2 hqg_b (by linarith)
    set s := a * b + negQ * gFull
    have hs_div_lt : s / B ^ n < B ^ n := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos n), ← pow_add, ← two_mul]
      exact hs_b.1
    have hs_mod_lt : s % B ^ n < B ^ n := Nat.mod_lt s (pow_pos B_pos n)
    obtain ⟨hr_b, hr_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hs_mod_lt
    have hhi_z : toPolyZ p n (s / B ^ n) = 0 := isZeroModLimbs4_n hnw hvalid hs_div_lt hzero
    refine ⟨hr_b, ⟨toPolyZ p n negQ, ?_⟩⟩
    have hsplit : toPolyZ p (n + n) s = toPolyZ p n (s % B ^ n) + Polynomial.X ^ n * toPolyZ p n (s / B ^ n) :=
      toPolyZ_split p n n s
    rw [← two_mul, hhi_z, mul_zero, add_zero] at hsplit
    have hs_z : toPolyZ p (2 * n) s =
        toPolyZ p n a * toPolyZ p n b + toPolyZ p n negQ * toPolyZ p (n + 1) gFull := by
      rw [toPolyZ, hs_p, hab_p2, hqg_p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
      rfl
    rw [hr_z, ← hsplit, hs_z]
    ring
  · simp [hzero] at hmul

private lemma powModAux_spec {p n w : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg : ℕ} (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg) :
    ∀ fuel e res base r,
      LimbsBound n p res → LimbsBound n p base →
      powModAux p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg fuel e res base = some r →
      LimbsBound n p r ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n r - toPolyZ p n res * (toPolyZ p n base) ^ e) := by
  set G := toPolyZ p (n + 1) gFull
  intro fuel
  induction fuel with
  | zero =>
    intro e res base r hres hbase h
    simp only [powModAux] at h
    by_cases he0 : e == 0
    · simp only [he0, ↓reduceIte, Option.some.injEq] at h
      subst h
      have he : e = 0 := by simpa using he0
      subst he
      exact ⟨hres, by simp⟩
    · simp [he0] at h
  | succ fuel ih =>
    intro e res base r hres hbase h
    simp only [powModAux] at h
    by_cases he0 : e == 0
    · simp only [he0, ↓reduceIte, Option.some.injEq] at h
      subst h
      have he : e = 0 := by simpa using he0
      subst he
      exact ⟨hres, by simp⟩
    · simp only [he0, Bool.false_eq_true, ↓reduceIte] at h
      set resOpt := if e % 2 == 1 then mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg res base else some res
      cases hresOpt : resOpt with
      | none => simp [hresOpt] at h
      | some r1 =>
        simp only [hresOpt] at h
        have hr1 : LimbsBound n p r1 ∧
            G ∣ (toPolyZ p n r1 - toPolyZ p n res * (toPolyZ p n base) ^ (e % 2)) := by
          dsimp only [resOpt] at hresOpt
          by_cases hodd : e % 2 == 1
          · simp only [hodd, ↓reduceIte] at hresOpt
            have h1 : e % 2 = 1 := by simpa using hodd
            rw [h1, pow_one]
            exact mulMod_spec hn hp h2np2 hnw hvalid hg hgi hres hbase hresOpt
          · simp only [hodd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hresOpt
            have h0 : e % 2 = 0 := by
              have : e % 2 ≠ 1 := by simpa using hodd
              omega
            subst hresOpt
            rw [h0, pow_zero, mul_one, sub_self]
            exact ⟨hres, dvd_zero G⟩
        by_cases he'0 : e / 2 == 0
        · simp only [he'0, ↓reduceIte, Option.some.injEq] at h
          subst h
          have he' : e / 2 = 0 := by simpa using he'0
          have he_eq : e = e % 2 := by omega
          rw [he_eq]
          exact hr1
        · simp only [he'0, Bool.false_eq_true, ↓reduceIte] at h
          cases hb2 : mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg base base with
          | none => simp [hb2] at h
          | some b2 =>
            simp only [hb2] at h
            obtain ⟨hb2_b, hb2_d⟩ := mulMod_spec hn hp h2np2 hnw hvalid hg hgi hbase hbase hb2
            obtain ⟨hr_b, hr_d⟩ := ih (e / 2) r1 b2 r hr1.1 hb2_b h
            refine ⟨hr_b, ?_⟩
            have hpow_d : G ∣ (toPolyZ p n b2 ^ (e / 2) - (toPolyZ p n base * toPolyZ p n base) ^ (e / 2)) :=
              hb2_d.trans (sub_dvd_pow_sub_pow _ _ _)
            have he_split : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
            have halg : toPolyZ p n r - toPolyZ p n res * toPolyZ p n base ^ e =
                (toPolyZ p n r - toPolyZ p n r1 * toPolyZ p n b2 ^ (e / 2)) +
                toPolyZ p n r1 * (toPolyZ p n b2 ^ (e / 2) - (toPolyZ p n base * toPolyZ p n base) ^ (e / 2)) +
                (toPolyZ p n r1 - toPolyZ p n res * toPolyZ p n base ^ (e % 2)) *
                  (toPolyZ p n base * toPolyZ p n base) ^ (e / 2) := by
              have hbp : (toPolyZ p n base * toPolyZ p n base) ^ (e / 2) * toPolyZ p n base ^ (e % 2) =
                  toPolyZ p n base ^ e := by
                rw [← sq, ← pow_mul, ← pow_add, ← he_split]
              linear_combination toPolyZ p n res * hbp
            rw [halg]
            exact dvd_add (dvd_add hr_d (dvd_mul_of_dvd_right hpow_d _))
              (dvd_mul_of_dvd_left hr1.2 _)

private lemma buildBaby_spec {p n w : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg b : ℕ} (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg)
    (hb : LimbsBound n p b) :
    ∀ k cur acc baby bm,
      LimbsBound n p cur →
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n cur - (toPolyZ p n b) ^ acc.length) →
      (∀ (i : ℕ) (hi : i < acc.length),
        LimbsBound n p (acc.reverse[i]'(by simpa using hi)) ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n (acc.reverse[i]'(by simpa using hi)) - (toPolyZ p n b) ^ i)) →
      buildBaby p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg b k cur acc = some (baby, bm) →
      baby.length = acc.length + k ∧
      LimbsBound n p bm ∧
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n bm - (toPolyZ p n b) ^ (acc.length + k)) ∧
      (∀ (i : ℕ) (hi : i < baby.length),
        LimbsBound n p baby[i] ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n baby[i] - (toPolyZ p n b) ^ i)) := by
  set G := toPolyZ p (n + 1) gFull
  set Bp := toPolyZ p n b
  intro k
  induction k with
  | zero =>
    intro cur acc baby bm hcur hcur_d hacc h
    simp only [buildBaby] at h
    injection h with hp1
    injection hp1 with hbaby hbm
    subst hbaby; subst hbm
    refine ⟨by simp, hcur, by simpa using hcur_d, fun i hi => ?_⟩
    exact hacc i (by simpa using hi)
  | succ k ih =>
    intro cur acc baby bm hcur hcur_d hacc h
    simp only [buildBaby] at h
    cases hnxt : mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg cur b with
    | none => simp [hnxt] at h
    | some nxt =>
      simp only [hnxt] at h
      obtain ⟨hnxt_b, hnxt_d⟩ := mulMod_spec hn hp h2np2 hnw hvalid hg hgi hcur hb hnxt
      have hnxt_pow : G ∣ (toPolyZ p n nxt - Bp ^ (cur :: acc).length) := by
        simp only [List.length_cons, pow_succ]
        have halg : toPolyZ p n nxt - Bp ^ acc.length * Bp =
            (toPolyZ p n nxt - toPolyZ p n cur * Bp) +
            (toPolyZ p n cur - Bp ^ acc.length) * Bp := by ring
        rw [halg]
        exact dvd_add hnxt_d (dvd_mul_of_dvd_left hcur_d Bp)
      have hacc' : ∀ (i : ℕ) (hi : i < (cur :: acc).length),
          LimbsBound n p ((cur :: acc).reverse[i]'(by simpa using hi)) ∧
          G ∣ (toPolyZ p n ((cur :: acc).reverse[i]'(by simpa using hi)) - Bp ^ i) := by
        intro i hi
        simp only [List.reverse_cons]
        by_cases hlt : i < acc.length
        · have hlt' : i < acc.reverse.length := by simpa using hlt
          rw [List.getElem_append_left hlt']
          exact hacc i hlt
        · have heq : i = acc.length := by simp only [List.length_cons] at hi; omega
          subst heq
          have hge : acc.reverse.length ≤ acc.length := by simp
          rw [List.getElem_append_right hge]
          simp only [List.length_reverse, Nat.sub_self, List.getElem_cons_zero]
          exact ⟨hcur, hcur_d⟩
      obtain ⟨hlen, hbm_b, hbm_d, hbaby⟩ := ih nxt (cur :: acc) baby bm hnxt_b hnxt_pow hacc' h
      simp only [List.length_cons] at hlen hbm_d
      refine ⟨by omega, hbm_b, ?_, hbaby⟩
      have : acc.length + 1 + k = acc.length + (k + 1) := by omega
      rwa [this] at hbm_d

private lemma linComb_spec {p n w : ℕ} {ms : List Nat}
    (hp : 0 < p) (hpB : p ≤ B) (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    (G Bp : (ZMod p)[X]) :
    ∀ (bs : List Nat) (j M blk acc : ℕ),
      LimbsBound bs.length p blk →
      LimbsBound n M acc →
      M + bs.length * (p * p) ≤ B →
      (∀ (i : ℕ) (hi : i < bs.length),
        LimbsBound n p bs[i] ∧ G ∣ (toPolyZ p n bs[i] - Bp ^ (j + i))) →
      LimbsBound n p (linComb p ms blk bs acc) ∧
        G ∣ (toPolyZ p n (linComb p ms blk bs acc) -
          (toPolyZ p n acc + Bp ^ j * (toPolyZ p bs.length blk).comp Bp)) := by
  intro bs
  induction bs with
  | nil =>
    intro j M blk acc _ hacc hM _
    have hz : toPolyZ p 0 blk = 0 := by simp [toPolyZ, toPolyNat]
    simp only [linComb, List.length_nil, hz, Polynomial.zero_comp, mul_zero, add_zero]
    obtain ⟨hr_b, hr_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hacc.1
    exact ⟨hr_b, by rw [hr_z, sub_self]; exact dvd_zero G⟩
  | cons bi rest ih =>
    intro j M blk acc hblk hacc hM hbs
    simp only [linComb]
    by_cases hblk0 : blk == 0
    · simp only [hblk0, ↓reduceIte]
      have h0 : blk = 0 := by simpa using hblk0
      subst h0
      rw [toPolyZ_zero, Polynomial.zero_comp, mul_zero, add_zero]
      obtain ⟨hr_b, hr_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hacc.1
      exact ⟨hr_b, by rw [hr_z, sub_self]; exact dvd_zero G⟩
    · simp only [hblk0, Bool.false_eq_true, ↓reduceIte]
      have hci : blk % B < p := by
        have := hblk.2 0
        rw [coeff_toPolyNat] at this
        simpa using this
      have hbi : LimbsBound n p bi ∧ G ∣ (toPolyZ p n bi - Bp ^ j) := by
        have h0 := hbs 0 (by simp)
        simpa [List.getElem_cons_zero] using h0
      have hdiv_b : LimbsBound rest.length p (blk / B) := by
        have hsp := limbsBound_div (k₁ := 1) (k₂ := rest.length) (by simpa [add_comm] using hblk)
        simpa using hsp
      have hM_step : M + p * p ≤ B := by
        simp only [List.length_cons] at hM
        nlinarith
      have hppB : p * p ≤ B := by nlinarith
      set ci := blk % B
      set acc' := if ci == 0 then acc else acc + ci * bi
      have hacc' : LimbsBound n (M + p * p) acc' ∧
          toPolyZ p n acc' = toPolyZ p n acc + Polynomial.C (ci : ZMod p) * toPolyZ p n bi := by
        dsimp only [acc']
        by_cases hci0 : ci == 0
        · simp only [hci0, ↓reduceIte]
          have h0 : ci = 0 := by simpa using hci0
          rw [h0]; simp [limbsBound_mono_M (Nat.le_add_right M (p * p)) hacc]
        · simp only [hci0, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hcb_b, hcb_p⟩ := toPolyNat_scalar_mul hci hbi.1 hppB
          obtain ⟨hadd_b, hadd_p⟩ := toPolyNat_add hacc hcb_b hM_step
          refine ⟨hadd_b, ?_⟩
          rw [toPolyZ, hadd_p, hcb_p, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
          rfl
      have hrest : ∀ (i : ℕ) (hi : i < rest.length),
          LimbsBound n p rest[i] ∧ G ∣ (toPolyZ p n rest[i] - Bp ^ (j + 1 + i)) := by
        intro i hi
        have h := hbs (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        have heq : j + (i + 1) = j + 1 + i := by omega
        rwa [heq] at h
      have hM_next : (M + p * p) + rest.length * (p * p) ≤ B := by
        simp only [List.length_cons] at hM
        linarith
      obtain ⟨hr_b, hr_d⟩ := ih (j + 1) (M + p * p) (blk / B) acc' hdiv_b hacc'.1 hM_next hrest
      refine ⟨hr_b, ?_⟩
      have hblk_poly : toPolyZ p (rest.length + 1) blk =
          Polynomial.C (ci : ZMod p) + Polynomial.X * toPolyZ p rest.length (blk / B) := by
        rw [toPolyZ, toPolyNat, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]
        rfl
      have hcomp : (toPolyZ p (bi :: rest).length blk).comp Bp =
          Polynomial.C (ci : ZMod p) + Bp * (toPolyZ p rest.length (blk / B)).comp Bp := by
        simp only [List.length_cons, hblk_poly, Polynomial.add_comp, Polynomial.C_comp,
          Polynomial.mul_comp, Polynomial.X_comp]
      rw [hcomp]
      rw [hacc'.2] at hr_d
      have halg : toPolyZ p n (linComb p ms (blk / B) rest acc') -
          (toPolyZ p n acc + Bp ^ j * (Polynomial.C (ci : ZMod p) +
            Bp * (toPolyZ p rest.length (blk / B)).comp Bp)) =
          (toPolyZ p n (linComb p ms (blk / B) rest acc') -
            (toPolyZ p n acc + Polynomial.C (ci : ZMod p) * toPolyZ p n bi +
              Bp ^ (j + 1) * (toPolyZ p rest.length (blk / B)).comp Bp)) +
          Polynomial.C (ci : ZMod p) * (toPolyZ p n bi - Bp ^ j) := by
        rw [pow_succ]; ring
      rw [halg]
      exact dvd_add hr_d (dvd_mul_of_dvd_right hbi.2 _)

private lemma hornerBlocks_spec {p n w m : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 0 < p) (h2np2 : 2 * n * p * p ≤ B) (hmp2 : 1 + m * (p * p) ≤ B)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg bm b : ℕ} {baby : List Nat}
    (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg)
    (hbm_b : LimbsBound n p bm)
    (hbm_d : toPolyZ p (n + 1) gFull ∣ (toPolyZ p n bm - (toPolyZ p n b) ^ m))
    (hbaby_len : baby.length = m)
    (hbaby : ∀ (i : ℕ) (hi : i < baby.length),
      LimbsBound n p baby[i] ∧
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n baby[i] - (toPolyZ p n b) ^ i)) :
    ∀ k a acc r,
      LimbsBound (k * m) p a → LimbsBound n p acc →
      hornerBlocks p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg bm baby (B ^ m) k a acc = some r →
      LimbsBound n p r ∧
        toPolyZ p (n + 1) gFull ∣
          (toPolyZ p n r -
            (toPolyZ p n acc * (toPolyZ p n b) ^ (k * m) +
              (toPolyZ p (k * m) a).comp (toPolyZ p n b))) := by
  have hpB : p ≤ B := by
    have : 1 ≤ 2 * n * p := by nlinarith
    nlinarith
  have h2pB : p + p ≤ B := by
    have : 1 ≤ n * p := by nlinarith
    nlinarith
  set G := toPolyZ p (n + 1) gFull
  set Bp := toPolyZ p n b
  intro k
  induction k with
  | zero =>
    intro a acc r ha hacc h
    simp only [hornerBlocks] at h
    injection h with hr; subst hr
    simp only [Nat.zero_mul, pow_zero, mul_one, toPolyZ, toPolyNat, Polynomial.map_zero,
      Polynomial.zero_comp, add_zero, sub_self]
    exact ⟨hacc, dvd_zero G⟩
  | succ k ih =>
    intro a acc r ha hacc h
    simp only [hornerBlocks] at h
    have hmShift : (B ^ m) ^ k = B ^ (k * m) := by rw [← pow_mul, mul_comm]
    rw [hmShift] at h
    have hkm : (k + 1) * m = k * m + m := by ring
    rw [hkm] at ha
    have hblk_b : LimbsBound m p (a / B ^ (k * m)) := limbsBound_div ha
    have haLo_b : LimbsBound (k * m) p (a % B ^ (k * m)) := limbsBound_mod ha
    have h0_b : LimbsBound n 1 0 := ⟨pow_pos B_pos n, fun i => by simp [toPolyNat_zero]⟩
    have hM_lc : 1 + baby.length * (p * p) ≤ B := by rwa [hbaby_len]
    obtain ⟨hcj_b, hcj_d⟩ := linComb_spec hp hpB hnw hvalid G Bp baby 0 1 (a / B ^ (k * m)) 0
      (by rwa [hbaby_len]) h0_b hM_lc (by simpa using hbaby)
    simp only [toPolyZ_zero, pow_zero, one_mul, zero_add, hbaby_len] at hcj_d
    have hsplit : toPolyZ p (k * m + m) a =
        toPolyZ p (k * m) (a % B ^ (k * m)) +
        Polynomial.X ^ (k * m) * toPolyZ p m (a / B ^ (k * m)) :=
      toPolyZ_split p (k * m) m a
    have hcomp_split : (toPolyZ p ((k + 1) * m) a).comp Bp =
        (toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp +
        Bp ^ (k * m) * (toPolyZ p m (a / B ^ (k * m))).comp Bp := by
      rw [hkm, hsplit, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    split_ifs at h with hacc0
    · have h0 : acc = 0 := by simpa using hacc0
      subst h0
      obtain ⟨hr_b, hr_d⟩ := ih (a % B ^ (k * m)) _ r haLo_b hcj_b h
      refine ⟨hr_b, ?_⟩
      rw [toPolyZ_zero, zero_mul, zero_add, hcomp_split]
      have halg : toPolyZ p n r -
          ((toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp +
            Bp ^ (k * m) * (toPolyZ p m (a / B ^ (k * m))).comp Bp) =
          (toPolyZ p n r - (toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0) * Bp ^ (k * m) +
            (toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp)) +
          Bp ^ (k * m) * (toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0) -
            (toPolyZ p m (a / B ^ (k * m))).comp Bp) := by ring
      rw [halg]
      exact dvd_add hr_d (dvd_mul_of_dvd_right hcj_d _)
    · cases hprod : mulMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg acc bm with
      | none => simp [hprod] at h
      | some prod =>
        simp only [hprod] at h
        obtain ⟨hprod_b, hprod_d⟩ := mulMod_spec hn hp h2np2 hnw hvalid hg hgi hacc hbm_b hprod
        obtain ⟨hsum_b, hsum_p⟩ := toPolyNat_add hprod_b hcj_b h2pB
        obtain ⟨hacc'_b, hacc'_z⟩ := modLimbs4_limbsBound_n hp hpB hnw hvalid hsum_b.1
        obtain ⟨hr_b, hr_d⟩ := ih (a % B ^ (k * m)) _ r haLo_b hacc'_b h
        refine ⟨hr_b, ?_⟩
        rw [hcomp_split, hkm, pow_add]
        have hacc'_eq : toPolyZ p n (modLimbs4 p ms (prod + linComb p ms (a / B ^ (k * m)) baby 0)) =
            toPolyZ p n prod + toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0) := by
          rw [hacc'_z]
          simp only [toPolyZ, hsum_p, Polynomial.map_add]
        rw [hacc'_eq] at hr_d
        have halg : toPolyZ p n r -
            (toPolyZ p n acc * (Bp ^ (k * m) * Bp ^ m) +
              ((toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp +
                Bp ^ (k * m) * (toPolyZ p m (a / B ^ (k * m))).comp Bp)) =
            (toPolyZ p n r - ((toPolyZ p n prod +
                toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0)) * Bp ^ (k * m) +
              (toPolyZ p (k * m) (a % B ^ (k * m))).comp Bp)) +
            Bp ^ (k * m) * (toPolyZ p n prod - toPolyZ p n acc * toPolyZ p n bm) +
            Bp ^ (k * m) * toPolyZ p n acc * (toPolyZ p n bm - Bp ^ m) +
            Bp ^ (k * m) * (toPolyZ p n (linComb p ms (a / B ^ (k * m)) baby 0) -
              (toPolyZ p m (a / B ^ (k * m))).comp Bp) := by ring
        rw [halg]
        exact dvd_add (dvd_add (dvd_add hr_d (dvd_mul_of_dvd_right hprod_d _))
          (dvd_mul_of_dvd_right hbm_d _)) (dvd_mul_of_dvd_right hcj_d _)

private lemma composeMod_spec {p n w m nBlocks : ℕ} {ms : List Nat}
    (hn : 2 ≤ n) (hp : 1 < p) (h2np2 : 2 * n * p * p ≤ B)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnb : n ≤ nBlocks * m)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg a b r : ℕ}
    (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg)
    (ha : LimbsBound n p a) (hb : LimbsBound n p b)
    (h : composeMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg m nBlocks (B ^ m) a b = some r) :
    LimbsBound n p r ∧
      toPolyZ p (n + 1) gFull ∣ (toPolyZ p n r - (toPolyZ p n a).comp (toPolyZ p n b)) := by
  simp only [composeMod] at h
  cases hbb : buildBaby p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg b (m - 1) b [1] with
  | none => simp [hbb] at h
  | some pair =>
    rcases pair with ⟨baby, bm⟩
    simp only [hbb] at h
    have hacc0 : ∀ (i : ℕ) (hi : i < ([1] : List Nat).length),
        LimbsBound n p ([1] : List Nat).reverse[i] ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n ([1] : List Nat).reverse[i] - (toPolyZ p n b) ^ i) := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.reverse_singleton, List.getElem_cons_zero, pow_zero]
      exact ⟨limbsBound_one (by omega) hp, by rw [toPolyZ_one (by omega), sub_self]; exact dvd_zero _⟩
    obtain ⟨hlen, hbm_b, hbm_d, hbaby⟩ :=
      buildBaby_spec hn (by omega) h2np2 hnw hvalid hg hgi hb (m - 1) b [1] baby bm
        hb (by simp) hacc0 hbb
    simp only [List.length_singleton] at hlen hbm_d
    have h1m : 1 + (m - 1) = m := by omega
    rw [h1m] at hlen hbm_d
    have hmp2 : 1 + m * (p * p) ≤ B := by
      have hle : m * (p * p) ≤ n * (p * p) := Nat.mul_le_mul_right _ hmn
      have hpos : 1 ≤ n * (p * p) := by nlinarith
      nlinarith
    have h0_b : LimbsBound n p 0 := ⟨pow_pos B_pos n, fun i => by simp [toPolyNat_zero]; omega⟩
    have ha_big : LimbsBound (nBlocks * m) p a := limbsBound_mono_k hnb ha
    obtain ⟨hr_b, hr_d⟩ :=
      hornerBlocks_spec hn (by omega) h2np2 hmp2 hnw hvalid hg hgi hbm_b hbm_d hlen hbaby
        nBlocks a 0 r ha_big h0_b h
    simp only [toPolyZ_zero, zero_mul, zero_add] at hr_d
    rw [toPolyZ_eq_of_lt hnb ha.1] at hr_d
    exact ⟨hr_b, hr_d⟩

-- Frobenius composition over (ZMod p)[X]
private lemma comp_sub_dvd {p : ℕ} (G u h₁ h₂ : (ZMod p)[X]) (hd : G ∣ h₁ - h₂) :
    G ∣ u.comp h₁ - u.comp h₂ := by
  induction u using Polynomial.induction_on' with
  | add u₁ u₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.add_comp]
    have : u₁.comp h₁ + u₂.comp h₁ - (u₁.comp h₂ + u₂.comp h₂) =
        (u₁.comp h₁ - u₁.comp h₂) + (u₂.comp h₁ - u₂.comp h₂) := by ring
    rw [this]
    exact dvd_add ih₁ ih₂
  | monomial k c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (hd.trans (sub_dvd_pow_sub_pow h₁ h₂ k)) _

private lemma comp_X_pow_char_pow {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) (e : ℕ) :
    g.comp (Polynomial.X ^ (p ^ e)) = g ^ (p ^ e) := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, ih₁, ih₂, add_pow_char_pow]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, pow_char_pow_eq_self_zmod,
      ← pow_mul, ← pow_mul, mul_comm k]

private lemma frob_compose_dvd {p : ℕ} [Fact p.Prime] {G f₁ f₂ : (ZMod p)[X]} {e₁ e₂ : ℕ}
    (h1 : G ∣ f₁ - Polynomial.X ^ (p ^ e₁)) (h2 : G ∣ f₂ - Polynomial.X ^ (p ^ e₂)) :
    G ∣ f₁.comp f₂ - Polynomial.X ^ (p ^ (e₁ + e₂)) := by
  have hd1 : G ∣ f₁.comp f₂ - f₁.comp (Polynomial.X ^ (p ^ e₂)) := comp_sub_dvd G f₁ f₂ _ h2
  obtain ⟨q, hq⟩ := h1
  have hf1 : f₁ = Polynomial.X ^ (p ^ e₁) + G * q := by linear_combination hq
  have hd2 : G ∣ f₁.comp (Polynomial.X ^ (p ^ e₂)) - Polynomial.X ^ (p ^ (e₁ + e₂)) := by
    rw [hf1, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, ← pow_add, add_comm e₂ e₁, add_sub_cancel_left, comp_X_pow_char_pow]
    have hpos : 1 ≤ p ^ e₂ := Nat.one_le_pow e₂ p (Fact.out : p.Prime).pos
    exact dvd_mul_of_dvd_left (dvd_pow_self G (by omega)) _
  have halg : f₁.comp f₂ - Polynomial.X ^ (p ^ (e₁ + e₂)) =
      (f₁.comp f₂ - f₁.comp (Polynomial.X ^ (p ^ e₂))) +
      (f₁.comp (Polynomial.X ^ (p ^ e₂)) - Polynomial.X ^ (p ^ (e₁ + e₂))) := by ring
  rw [halg]
  exact dvd_add hd1 hd2

private lemma lookupExp_mem {tbl : List (Nat × Nat)} {e f : ℕ}
    (h : lookupExp tbl e = some f) : (e, f) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupExp] at h
  | cons hd tl ih =>
    rcases hd with ⟨e', f'⟩
    simp only [lookupExp] at h
    split_ifs at h with heq
    · injection h with hf; subst hf
      have : e' = e := by simpa using heq
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private lemma runChain_spec {p n w m nBlocks : ℕ} [Fact p.Prime] {ms : List Nat}
    (hn : 2 ≤ n) (h2np2 : 2 * n * p * p ≤ B)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hnb : n ≤ nBlocks * m)
    (hnw : n ≤ w) (hvalid : Pows4Valid w ms)
    {gFull gInvNeg : ℕ} (hg : LimbsBound (n + 1) p gFull) (hgi : LimbsBound n p gInvNeg) :
    ∀ steps tbl tbl',
      (∀ ef ∈ tbl, LimbsBound n p ef.2 ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n ef.2 - Polynomial.X ^ (p ^ ef.1))) →
      runChain p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg m nBlocks (B ^ m) steps tbl = some tbl' →
      ∀ ef ∈ tbl', LimbsBound n p ef.2 ∧
        toPolyZ p (n + 1) gFull ∣ (toPolyZ p n ef.2 - Polynomial.X ^ (p ^ ef.1)) := by
  intro steps
  induction steps with
  | nil =>
    intro tbl tbl' htbl h
    simp only [runChain] at h
    injection h with heq; subst heq
    exact htbl
  | cons step rest ih =>
    rcases step with ⟨e1, e2⟩
    intro tbl tbl' htbl h
    simp only [runChain] at h
    cases hl1 : lookupExp tbl e1 with
    | none => simp [hl1] at h
    | some f1 =>
      cases hl2 : lookupExp tbl e2 with
      | none => simp [hl1, hl2] at h
      | some f2 =>
        simp only [hl1, hl2] at h
        cases hc : composeMod p ms (B ^ n) (B ^ (n - 1)) gFull gInvNeg m nBlocks (B ^ m) f1 f2 with
        | none => simp [hc] at h
        | some f3 =>
          simp only [hc] at h
          have hf1 := htbl (e1, f1) (lookupExp_mem hl1)
          have hf2 := htbl (e2, f2) (lookupExp_mem hl2)
          obtain ⟨hf3_b, hf3_comp⟩ :=
            composeMod_spec hn (Fact.out : p.Prime).one_lt h2np2 hm1 hmn hnb hnw hvalid
              hg hgi hf1.1 hf2.1 hc
          have hf3_frob : toPolyZ p (n + 1) gFull ∣
              (toPolyZ p n f3 - Polynomial.X ^ (p ^ (e1 + e2))) := by
            have hfc := frob_compose_dvd hf1.2 hf2.2
            have halg : toPolyZ p n f3 - Polynomial.X ^ (p ^ (e1 + e2)) =
                (toPolyZ p n f3 - (toPolyZ p n f1).comp (toPolyZ p n f2)) +
                ((toPolyZ p n f1).comp (toPolyZ p n f2) - Polynomial.X ^ (p ^ (e1 + e2))) := by ring
            rw [halg]
            exact dvd_add hf3_comp hfc
          refine ih ((e1 + e2, f3) :: tbl) tbl' ?_ h
          intro ef hef
          rcases List.mem_cons.mp hef with rfl | hmem
          · exact ⟨hf3_b, hf3_frob⟩
          · exact htbl ef hmem

-- ============================================================================


set_option maxRecDepth 8192 in
private theorem primeTable_ok : ∀ i : Fin 100,
    (primeTable[i.val]!).Prime ∧ Nat.count Nat.Prime (primeTable[i.val]!) = i.val := by
  decide +kernel

private theorem nth_table (i : ℕ) (hi : i < 100) : Nat.nth Nat.Prime i = primeTable[i]! := by
  obtain ⟨hp, hc⟩ := primeTable_ok ⟨i,hi⟩
  exact (congrArg (Nat.nth Nat.Prime) hc.symm).trans (Nat.nth_count hp)

private theorem coeff_lower {n i : ℕ} (hi : i < n) :
    (P n).coeff i = (Nat.nth Nat.Prime (n-i-1) : ℕ) := by
  unfold P
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single (n-i)]
  · rw [coeff_C_mul_X_pow, if_pos (by omega)]
  · intro k hk hne
    obtain ⟨hk0,hkn⟩ := Finset.mem_Icc.mp hk
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  · intro h
    exact False.elim (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private theorem coeff_upper {n i : ℕ} (hi : n ≤ i) :
    (P n).coeff i = if i = n then 1 else 0 := by
  unfold P
  rw [coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff]
  have hz : (∑ k ∈ Finset.Icc 1 n, (C (Nat.nth Nat.Prime (k-1) : ℤ) * X ^ (n-k)).coeff i) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨hk0, hkn⟩ := Finset.mem_Icc.mp hk
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  rw [hz, add_zero]

private theorem checkCoeffs_sound {n p gFull : ℕ} (hn : n ≤ 100)
    (h : checkCoeffs n p gFull = true) :
    toPolyZ p (n+1) gFull = (P n).map (Int.castRingHom (ZMod p)) := by
  ext i
  rw [coeff_toPolyZ, Polynomial.coeff_map]
  by_cases hi : i < n+1
  · rw [if_pos hi]
    have hm := (List.all_eq_true.mp h) i (List.mem_range.mpr hi)
    have hmod : ((gFull / B ^ i) % B) % p =
        (if i = n then 1 else primeTable[n-i-1]!) % p := by simpa using hm
    have hcast := congrArg (fun z : ℕ => (z : ZMod p)) hmod
    simp only [ZMod.natCast_mod] at hcast
    by_cases he : i = n
    · subst i
      simpa [coeff_upper (n:=n) (i:=n) le_rfl] using hcast
    · have hlt : i < n := by omega
      rw [coeff_lower hlt, nth_table _ (by omega)]
      simpa [he] using hcast
  · rw [if_neg hi, coeff_upper (by omega), if_neg (by omega)]
    simp

private theorem irreducible_of_cert (n p gP gInvP : ℕ) (steps usP : List (ℕ × ℕ))
    (hn100 : n ≤ 100) (hchk : checkAll n p gP gInvP steps usP = true) :
    p.Prime ∧ Irreducible ((P n).map (Int.castRingHom (ZMod p))) := by
  simp only [checkAll] at hchk
  split_ifs at hchk with h1 h2 h3 h4 h5 h6
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3 h5
  obtain ⟨⟨⟨⟨hn2, hn140⟩, hp_bool⟩, hn2p2⟩, h2np2⟩ := h1
  obtain ⟨hgP_lt, hgiP_lt⟩ := h2
  obtain ⟨hd1_ge, hd4_ge⟩ := h3
  obtain ⟨⟨⟨hm1, hmn⟩, hnb⟩, _⟩ := h5
  have hcovers := h6
  have hp_prime : p.Prime := isPrime_sound hp_bool
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have hp_gt1 : 1 < p := hp_prime.one_lt
  have hpB : p ≤ B := by
    have : 1 ≤ 2 * n * p := by nlinarith
    nlinarith
  set d1 := ceilLog2 n
  set d4 := ceilLog2 ((n + 3) / 4)
  set uPows := mkUnpackPows d1 B p []
  set pows4 := mkPows4 d4 (B2 * B2) []
  set gLo := unpackDC uPows gP
  set gFull := gLo + B ^ n
  set gInvNeg := unpackDC uPows gInvP
  have huValid : UnpackPowsValid p (2 ^ d1) uPows := by
    simpa [uPows] using mkUnpackPows_valid p d1 0 [] UnpackPowsValid.nil
  have hp4Valid : Pows4Valid (4 * 2 ^ d4) pows4 := by
    have hB4 : B2 * B2 = B ^ (4 * 2 ^ 0) := by simp [B2]; ring
    simpa [pows4, hB4] using mkPows4_valid d4 0 [] Pows4Valid.nil
  have hgLo_b : LimbsBound n p gLo := unpackDC_limbsBound_n hp_pos hpB hd1_ge huValid hgP_lt
  have hgi_b : LimbsBound n p gInvNeg := unpackDC_limbsBound_n hp_pos hpB hd1_ge huValid hgiP_lt
  have hgFull_b : LimbsBound (n + 1) p gFull ∧
      toPolyZ p (n + 1) gFull = toPolyZ p n gLo + Polynomial.X ^ n := by
    have hlt : gLo + B ^ n < B ^ (n + 1) := by
      rw [pow_succ]
      have : 2 ≤ B := B_gt_one
      have : gLo < B ^ n := hgLo_b.1
      nlinarith
    have hsp : toPolyNat (n + 1) gFull = toPolyNat n gLo + Polynomial.X ^ n := by
      rw [toPolyNat_split n 1 gFull]
      have hmod : gFull % B ^ n = gLo := by
        simp only [gFull]
        have : gLo + B ^ n = gLo + 1 * B ^ n := by ring
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgLo_b.1]
      have hdiv : gFull / B ^ n = 1 := by
        simp only [gFull]
        have : gLo + B ^ n = gLo + 1 * B ^ n := by ring
        rw [this, Nat.add_mul_div_right _ _ (pow_pos B_pos n), Nat.div_eq_of_lt hgLo_b.1, zero_add]
      rw [hmod, hdiv]
      simp [toPolyNat, Nat.mod_eq_of_lt B_gt_one]
    refine ⟨⟨hlt, fun i => ?_⟩, ?_⟩
    · rw [hsp, Polynomial.coeff_add, Polynomial.coeff_X_pow]
      split_ifs with hin
      · subst i
        rw [coeff_toPolyNat n gLo n, if_neg (by omega), zero_add]
        exact hp_gt1
      · rw [add_zero]; exact hgLo_b.2 i
    · simp only [toPolyZ, hsp, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
  set g := toPolyZ p (n + 1) gFull
  have hgLo_deg : ∀ i ≥ n, (toPolyZ p n gLo).coeff i = 0 := fun i hi => by
    rw [coeff_toPolyZ]; simp [show ¬ i < n by omega]
  have hg_deg : g.natDegree = n := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [hgFull_b.2, Polynomial.coeff_add, Polynomial.coeff_X_pow, hgLo_deg i (by omega)]
      simp [show i ≠ n by omega]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgFull_b.2, Polynomial.coeff_add, Polynomial.coeff_X_pow, hgLo_deg n le_rfl]
      simp
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hgFull_b.2,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, hgLo_deg n le_rfl]
    simp
  cases hpow1 : powModAux p pows4 (B ^ n) (B ^ (n - 1)) gFull gInvNeg 16 p 1 B with
  | none => simp [hpow1] at hchk
  | some h1 =>
    simp only [hpow1] at hchk
    cases hchain : runChain p pows4 (B ^ n) (B ^ (n - 1)) gFull gInvNeg
        (Nat.sqrt n + 1) ((n + (Nat.sqrt n + 1) - 1) / (Nat.sqrt n + 1))
        (B ^ (Nat.sqrt n + 1)) steps [(1, h1)] with
    | none => simp only [hchain, Bool.false_eq_true] at hchk
    | some tbl =>
      simp only [hchain] at hchk
      cases hlookn : lookupExp tbl n with
      | none => simp [hlookn] at hchk
      | some xn =>
        simp only [hlookn] at hchk
        by_cases hxn : xn == B
        · simp only [hxn, ↓reduceIte] at hchk
          have hxn_eq : xn = B := by simpa using hxn
          subst hxn_eq
          obtain ⟨hh1_b, hh1_d⟩ := powModAux_spec hn2 hp_pos h2np2 hd4_ge hp4Valid
            hgFull_b.1 hgi_b 16 p 1 B h1 (limbsBound_one (by omega) hp_gt1)
            (limbsBound_X hn2 hp_gt1) hpow1
          rw [toPolyZ_one (by omega), one_mul, toPolyZ_X hn2] at hh1_d
          have htbl0 : ∀ ef ∈ ([(1, h1)] : List (Nat × Nat)), LimbsBound n p ef.2 ∧
              g ∣ (toPolyZ p n ef.2 - Polynomial.X ^ (p ^ ef.1)) := by
            intro ef hef
            simp only [List.mem_singleton] at hef
            subst hef
            simpa [pow_one] using ⟨hh1_b, hh1_d⟩
          have htbl := runChain_spec hn2 h2np2 hm1 hmn hnb hd4_ge hp4Valid
            hgFull_b.1 hgi_b steps [(1, h1)] tbl htbl0 hchain
          have hfrob : g ∣ Polynomial.X ^ (p ^ n) - Polynomial.X := by
            have hmem := htbl (n, B) (lookupExp_mem hlookn)
            rw [toPolyZ_X hn2] at hmem
            have hneg : (Polynomial.X : (ZMod p)[X]) ^ (p ^ n) - Polynomial.X =
                -(Polynomial.X - Polynomial.X ^ (p ^ n)) := by ring
            rw [hneg]
            exact dvd_neg.mpr hmem.2
          have hcop : ∀ q : ℕ, q.Prime → q ∣ n →
              IsCoprime (Polynomial.X ^ (p ^ (n / q)) - Polynomial.X) g := by
            intro q hqp hqdvd
            have hqmem : q ∈ usP.map Prod.fst := checkCoversPrimes_sound hcovers q hqp hqdvd
            obtain ⟨⟨q', uP⟩, hmem_us, hqq'⟩ := List.mem_map.mp hqmem
            simp only at hqq'
            subst q'
            simp only [List.all_eq_true] at hchk
            have hqchk := hchk (q, uP) hmem_us
            simp only at hqchk
            by_cases huP : uP < p ^ n
            · simp only [huP, ↓reduceIte] at hqchk
              cases hlookq : lookupExp tbl (n / q) with
              | none => simp [hlookq] at hqchk
              | some xq =>
                simp only [hlookq] at hqchk
                cases hbez : mulMod p pows4 (B ^ n) (B ^ (n - 1)) gFull gInvNeg
                    (unpackDC uPows uP) (subX p xq) with
                | none => simp [hbez] at hqchk
                | some r =>
                  simp only [hbez, beq_iff_eq] at hqchk
                  subst hqchk
                  have hxq := htbl (n / q, xq) (lookupExp_mem hlookq)
                  have hu_b : LimbsBound n p (unpackDC uPows uP) :=
                    unpackDC_limbsBound_n hp_pos hpB hd1_ge huValid huP
                  obtain ⟨hsub_b, hsub_z⟩ := subX_spec hn2 hp_pos hpB hxq.1
                  obtain ⟨_, hbez_d⟩ := mulMod_spec hn2 hp_pos h2np2 hd4_ge hp4Valid
                    hgFull_b.1 hgi_b hu_b hsub_b hbez
                  rw [toPolyZ_one (by omega), hsub_z] at hbez_d
                  obtain ⟨k₁, hk₁⟩ := hbez_d
                  obtain ⟨k₂, hk₂⟩ := hxq.2
                  refine ⟨toPolyZ p n (unpackDC uPows uP), k₁ + toPolyZ p n (unpackDC uPows uP) * k₂, ?_⟩
                  linear_combination -hk₁ - toPolyZ p n (unpackDC uPows uP) * hk₂
            · simp [huP] at hqchk
          have hg_irr : Irreducible g := irreducible_of_rabin (by omega) hg_monic hg_deg hfrob hcop

          refine ⟨hp_prime, ?_⟩
          rw [← checkCoeffs_sound hn100 h4]
          exact hg_irr
        · simp [hxn] at hchk

private def Target (n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
    Irreducible ((P n).map (Int.castRingHom (ZMod q)))

private theorem case_1 : Target 1 := by
  refine ⟨2, by decide, by decide, ?_⟩
  have hx : (P 1).map (Int.castRingHom (ZMod 2)) = X := by
    simp [P, Nat.nth_prime_zero_eq_two]
    exact CharP.cast_eq_zero ((ZMod 2)[X]) 2
  rw [hx]
  exact Polynomial.irreducible_X

private theorem case_2 : Target 2 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 2 5 0xd 0x16 [(1, 1)] [(2, 0x18)] (by decide) (by decide +kernel)
  exact ⟨5, hp, by decide, hir⟩

private theorem case_3 : Target 3 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 3 2 0x3 0x5 [(1, 1), (1, 2)] [(3, 0x3)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_4 : Target 4 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 4 5 0x147 0x23b [(1, 1), (2, 2)] [(2, 0x182)] (by decide) (by decide +kernel)
  exact ⟨5, hp, by decide, hir⟩

private theorem case_5 : Target 5 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 5 2 0xf 0x16 [(1, 1), (1, 2), (2, 3)] [(5, 0xd)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_6 : Target 6 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 6 59 0x57747f7d 0x9a9b2a54d [(1, 1), (1, 2), (3, 3)] [(2, 0x910615f7c), (3, 0x96a6dafef)] (by decide) (by decide +kernel)
  exact ⟨59, hp, by decide, hir⟩

private theorem case_7 : Target 7 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 7 2 0x3f 0x5b [(1, 1), (1, 2), (2, 2), (3, 4)] [(7, 0x35)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_8 : Target 8 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 8 43 0x832af17b23 0xa66775b963b [(1, 1), (2, 2), (4, 4)] [(2, 0x5c6916bff66)] (by decide) (by decide +kernel)
  exact ⟨43, hp, by decide, hir⟩

private theorem case_9 : Target 9 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 9 13 0x6e133ed0 0x2526e14d1 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5)] [(3, 0x252938b3e)] (by decide) (by decide +kernel)
  exact ⟨13, hp, by decide, hir⟩

private theorem case_10 : Target 10 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 10 3 0xb033 0xe22f [(1, 1), (1, 2), (2, 3), (5, 5)] [(2, 0xb29a), (5, 0x19e8)] (by decide) (by decide +kernel)
  exact ⟨3, hp, by decide, hir⟩

private theorem case_11 : Target 11 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 11 5 0x1863959 0x2a992a7 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6)] [(11, 0x1e12983)] (by decide) (by decide +kernel)
  exact ⟨5, hp, by decide, hir⟩

private theorem case_12 : Target 12 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 12 67 0xd8b9c7984a33d4e9f 0x1b542aa3cc36e0992ae [(1, 1), (1, 2), (3, 3), (6, 6), (2, 2)] [(2, 0x132ca6e2d17a5f5cc14), (3, 0x1791301b32ea25bf20b)] (by decide) (by decide +kernel)
  exact ⟨67, hp, by decide, hir⟩

private theorem case_13 : Target 13 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 13 2 0xfff 0x16db [(1, 1), (1, 2), (3, 3), (2, 2), (3, 4), (6, 7)] [(13, 0xd55)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_14 : Target 14 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 14 5 0xbe8a00af 0x14ccc9be0 [(1, 1), (1, 2), (2, 2), (3, 4), (7, 7)] [(2, 0x24451ac0), (7, 0x14fdbbbb3)] (by decide) (by decide +kernel)
  exact ⟨5, hp, by decide, hir⟩

private theorem case_15 : Target 15 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 15 2 0x3fff 0x5b6d [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (7, 8), (2, 3)] [(3, 0x413d), (5, 0x705f)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_16 : Target 16 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 16 109 0x5d3bf09bf653451545557db781 0x1366847b9151cd152c4726d55095 [(1, 1), (2, 2), (4, 4), (8, 8)] [(2, 0x9dc34286a8c2004a80555ea9e89)] (by decide) (by decide +kernel)
  exact ⟨109, hp, by decide, hir⟩

private theorem case_17 : Target 17 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 17 43 0xea357989e441fec6087f28 0x1292037a22b6389f67bb7327 [(1, 1), (2, 2), (4, 4), (1, 2), (2, 3), (4, 5), (8, 9)] [(17, 0x19407d995a6b38b6adccf35)] (by decide) (by decide +kernel)
  exact ⟨43, hp, by decide, hir⟩

private theorem case_18 : Target 18 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 18 157 0x208048fca174d7e90ed30a02108f7a85 0x9cf25dc5b0442226bb9bca111cbb7bb11 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (9, 9), (3, 3)] [(2, 0x3aea46132715b1ea80cdbc8b6620e151d), (3, 0x4bc65d4522302a90d000e882fdf254af2)] (by decide) (by decide +kernel)
  exact ⟨157, hp, by decide, hir⟩

private theorem case_19 : Target 19 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 19 17 0x689a3e84b745263569f 0x3029f8c9f023cdf3c933 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (5, 5), (9, 10)] [(19, 0x16f4c499b5101cb3ecd)] (by decide) (by decide +kernel)
  exact ⟨17, hp, by decide, hir⟩

private theorem case_20 : Target 20 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 20 3 0x9ec2a0ea 0xcbcbe887 [(1, 1), (1, 2), (2, 3), (5, 5), (10, 10), (2, 2)] [(2, 0x8e4c6cf8), (5, 0xc6e43395)] (by decide) (by decide +kernel)
  exact ⟨3, hp, by decide, hir⟩

private theorem case_21 : Target 21 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 21 131 0x33732adb594d70d17b3a94e1cfb1c641aa98 0xcea7b63e471634e2eaa1b81193657856ae542 [(1, 1), (1, 2), (2, 3), (5, 5), (3, 3), (5, 6), (10, 11), (2, 2), (3, 4)] [(3, 0x69ea6e731f0fcffb548db1de331dfc51e6796), (7, 0x53bd950b4a90997b07af4f158b44940efc0e8)] (by decide) (by decide +kernel)
  exact ⟨131, hp, by decide, hir⟩

private theorem case_22 : Target 22 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 22 71 0x4848365d6b7af46cd98d852804a6511f8 0x9adcaa5fa0ee887aef606c43cb2eb660b0 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (11, 11)] [(2, 0x103b332dc9a00ce7d764fcaa03bdb937b9), (11, 0x266e86219d227d938025a312cd112e1686)] (by decide) (by decide +kernel)
  exact ⟨71, hp, by decide, hir⟩

private theorem case_23 : Target 23 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 23 2 0x3fffff 0x5b6db6 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (6, 6), (11, 12)] [(23, 0x355555)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_24 : Target 24 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 24 5 0x6ee888ce69a32a 0xc1b6f40608073a [(1, 1), (1, 2), (3, 3), (6, 6), (12, 12), (2, 2), (4, 4)] [(2, 0x5eb32bbdb4c69f), (3, 0x4f290f6aee8377)] (by decide) (by decide +kernel)
  exact ⟨5, hp, by decide, hir⟩

private theorem case_25 : Target 25 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 25 137 0xa544db894f9d6803b91e2c120eb9e23ab9cd2ddc744 0x2b6ce1b8c2ea57fd9cc39e08bf73317591cace213b05c [(1, 1), (1, 2), (3, 3), (6, 6), (2, 2), (3, 4), (6, 7), (12, 13), (2, 3)] [(5, 0xa25b6f5672c014026e6184346c19c0a16f7bff684365)] (by decide) (by decide +kernel)
  exact ⟨137, hp, by decide, hir⟩

private theorem case_26 : Target 26 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 26 293 0x3abe0dfd5ec47bd18eac56b1003d269a2c7534f9eac516e9a309 0x2154c218e9458987050ca5c7ec46ebf25b47ffd884fd75e9c1c7b8 [(1, 1), (1, 2), (3, 3), (2, 2), (3, 4), (6, 7), (13, 13)] [(2, 0x9e3c08fb9f7b3dee53775bb320c5c1143e516fe646a7566de812a), (13, 0x21057b1827b966f3c54634bd7b14a6919d79fbc95f17d3c36727a8)] (by decide) (by decide +kernel)
  exact ⟨293, hp, by decide, hir⟩

private theorem case_27 : Target 27 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 27 13 0x29f0adfd128a4879e7a1af42f 0xe27c6a6cfabb826a5cdb3f747 [(1, 1), (1, 2), (3, 3), (2, 2), (3, 4), (6, 7), (7, 7), (13, 14), (2, 3), (4, 5)] [(3, 0x967d87b28c18fff0918453409)] (by decide) (by decide +kernel)
  exact ⟨13, hp, by decide, hir⟩

private theorem case_28 : Target 28 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 28 47 0x81dd137ded5838f337e22a4a195d3f0362fa55 0xb4f337dfa3a3330001daeb8b031eaa094f988ee [(1, 1), (1, 2), (2, 2), (3, 4), (7, 7), (14, 14)] [(2, 0x6fcaec344bdb05ca18626c33a72e976173a3cfa), (7, 0x116b6962f649fa287ba07dd12ebebe1127770db)] (by decide) (by decide +kernel)
  exact ⟨47, hp, by decide, hir⟩

private theorem case_29 : Target 29 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 29 509 0x1b39a6eb509ffa4f5d3123ee026e9fee91bafbf9cb507e47befaa8eb40812b18 0x1aeee56945f326ed34bcc6fc1ee6bb65709a46e3b88fd205d6e16667ddc47fc153 [(1, 1), (1, 2), (2, 2), (3, 4), (7, 7), (4, 4), (7, 8), (14, 15)] [(29, 0x16f902015b12bffc36339e18c09aa4c97f46fe28c9aa895277f9cb90958c5365d6)] (by decide) (by decide +kernel)
  exact ⟨509, hp, by decide, hir⟩

private theorem case_30 : Target 30 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 30 97 0x15682141d85669f38124d41f2ee67ca99bca75acd70a965d3 0x3f3eed9b94bf52789c61d9ff998e2f10fa4d28969a3948be75 [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (7, 8), (15, 15), (2, 3), (5, 5), (3, 3)] [(2, 0xd6608895bd4f701b70ba9c7bd49187ff3501ba6c6f581898b), (3, 0x167163704cb6b694eeddc9bfdb883f360ac28690df8d96aa92), (5, 0x484b6cd3c776defebb36502b0cc02db50dde2a6652717b021)] (by decide) (by decide +kernel)
  exact ⟨97, hp, by decide, hir⟩

private theorem case_31 : Target 31 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 31 137 0x3e1d61fe48afc6e4c9b667f3383f85caa620a8e7ae277f119f57a0 0x10522caefd4f0d399ffa98c849f9d40550cb14e1a3c54659c69966bc [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (7, 8), (8, 8), (15, 16)] [(31, 0x343de6284e2a718d43dfbf49337cc708a16edc2fa5754dae8a8201d)] (by decide) (by decide +kernel)
  exact ⟨137, hp, by decide, hir⟩

private theorem case_32 : Target 32 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 32 79 0x15c79ecc60e5f525d0c4522c20aadde5bec9374e74a5f6b46e 0x341a7658d592eb13f29698cd964ee60c00c19155adf409dd723 [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16)] [(2, 0x25ef019614e8b8d6e4e53aea232f4c39ee53fc9d26327846769)] (by decide) (by decide +kernel)
  exact ⟨79, hp, by decide, hir⟩

private theorem case_33 : Target 33 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 33 877 0x399cf9d95f79dbf5d26c6a74717516e3a4cb11f6b3a396788787398aa96e174d6bedd295593bf24 0x6267816fea178ffe1b1d7d5bfca38caf0c724d6b9f056470b5771df5a94f7f3f1ad8a921c98b15fbf [(1, 1), (2, 2), (4, 4), (8, 8), (1, 2), (2, 3), (4, 5), (8, 9), (16, 17), (3, 3), (5, 6)] [(3, 0x208bcf872105f5713722fdd92d78e8506828891bdeeedf13cb099650a6a9dc619630a36a199b9e8ed), (11, 0x3cd04f92238368d4cf7b0ea5d10013489828f8a3dc68f5d50ff45303b427305d3e2fdacdd56462199)] (by decide) (by decide +kernel)
  exact ⟨877, hp, by decide, hir⟩

private theorem case_34 : Target 34 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 34 313 0x5f822835697d86709b45208c0e3e09ac3abf14c014b85fa0bb46de6f6aa6d511bd5af 0x39ec544da5991a133964fad1c2248dc9f78ad810621a21c2fb2126bf43742ce6366c975 [(1, 1), (2, 2), (4, 4), (1, 2), (2, 3), (4, 5), (8, 9), (17, 17)] [(2, 0x32452df60c5f6faf16c9583f5611d6fad9abead03aa95a47a384f1da45c7dd894a3f04a), (17, 0x3642e799801e9313d809942cee3c05604e4a05dbe7661d7ab5bc624d24cfad6e4778ccf)] (by decide) (by decide +kernel)
  exact ⟨313, hp, by decide, hir⟩

private theorem case_35 : Target 35 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 35 13 0x7f72fbff68eb041e78024795f2cd7879 0x2b040d7f81636aa1fbcb3d95eb55372a3 [(1, 1), (2, 2), (4, 4), (1, 2), (2, 3), (4, 5), (8, 9), (9, 9), (17, 18), (3, 4)] [(5, 0x23eedc2cd91ff17ba37e6aa4c2ca76cbe), (7, 0x2b8a39f5a74087373c2f85dc3e536c562)] (by decide) (by decide +kernel)
  exact ⟨13, hp, by decide, hir⟩

private theorem case_36 : Target 36 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 36 41 0x17b973813b5d68afb897d85f2a1f6077e2d7b3eb92b0d817 0x1c9e46e6bb9d0ffe684eb684e94b932067cc9eb397671b927 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (9, 9), (18, 18), (3, 3), (6, 6)] [(2, 0xf24ed651c5304822409546b64b90ecfc295167604c204bc8), (3, 0xa0b7cfa46f20d26cd854449473fde157f07b18cc2d212809)] (by decide) (by decide +kernel)
  exact ⟨41, hp, by decide, hir⟩

private theorem case_37 : Target 37 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 37 2 0xfffffffff 0x16db6db6db [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (9, 9), (5, 5), (9, 10), (18, 19)] [(37, 0xd55555555)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_38 : Target 38 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 38 151 0x1c8cacc22b29fcb728f014f7d3476b42a292a4f15bad6b082368cb2cb7aa79c6eb68 0x848333891d730af33f89f9eeb65fc092c26d7462da676ef8a47148040d61b9350c92f [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (5, 5), (9, 10), (19, 19)] [(2, 0x8379466312cd8e4796f07ec91ec6cd261f7faadd2d4c1437dce790ac00ae862594a20), (19, 0x20ad41178a2e87c9e8107245222e38217044ab15e62e305969f8d8892640f337ca242)] (by decide) (by decide +kernel)
  exact ⟨151, hp, by decide, hir⟩

private theorem case_39 : Target 39 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 39 389 0xf625accfe73a44aaa170f78181d7469280a77b98b2c08615127874b7e98d2f4799cb0dc84dfd426436 0xb9d147f795d942ffce290745e8104ce33218b7e90845c408ec6e8bc7dbee0650510ad696573ad5b9dc1d [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (5, 5), (9, 10), (10, 10), (19, 20), (3, 3), (3, 4), (6, 7)] [(3, 0x450a06aaeaa7d289288d0c8cfefa096564ca207b266346fa8b0e97c4e5af72c1ce58ca7ef607a3b4b537), (13, 0xb49fdacf89a36ee6078e261d88c39ad783e9f25c762c836f7f520825d7730477ac854eafc8033c17b499)] (by decide) (by decide +kernel)
  exact ⟨389, hp, by decide, hir⟩

private theorem case_40 : Target 40 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 40 397 0x33b4e324551d040256f0fcf8a064332e78507bfbc69045b9a8389e5a9b23450a078f7f0b9a5006cb3b2f3 0x27d766ac453dd816b367ddf541fa37c6e0395f5adbfdb89d0fbf41296e10ce77f801f73fc3e5684a7d0b1ce [(1, 1), (1, 2), (2, 3), (5, 5), (10, 10), (20, 20), (2, 2), (4, 4)] [(2, 0x1288e2dc737c7c9ca2fb70dcee93b094413668aee93583c76edd62af2d78523c6b956c9db813bb83521a8e), (5, 0x5640c967f5012f569124b6c6d38328088257f61f4db0b56bfbf3c1a66dcd55e29fe11eb46cdb9381006f3a)] (by decide) (by decide +kernel)
  exact ⟨397, hp, by decide, hir⟩

private theorem case_41 : Target 41 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 41 277 0x2f188319fb1ffe5478f763e2f53bc7365fbe3f3051fa2a0667009e465c2c3afbc32a7c97b631c8f73a 0x1940406a8ac4c45496a2ed147b9cfb981e88f16f44d6608a77af74fc16c7ecdc8db30d8e587f6e87a5d1 [(1, 1), (1, 2), (2, 3), (5, 5), (10, 10), (3, 3), (5, 6), (10, 11), (20, 21)] [(41, 0xf2768b2168961aa68fee0131f6c6b8d1437196773b601bd85b39091bd1cd75e70204932c45fc05f88cf)] (by decide) (by decide +kernel)
  exact ⟨277, hp, by decide, hir⟩

private theorem case_42 : Target 42 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 42 7 0x15bd2ac950484a519046b680aba9ec 0x370c63570ee5e971224cd11937244c [(1, 1), (1, 2), (2, 3), (5, 5), (3, 3), (5, 6), (10, 11), (21, 21), (2, 2), (3, 4), (7, 7)] [(2, 0x684c2b4b2c6f7de17e9bf6b42ad7a), (3, 0x1d23c79beccee6e04bb78eaa7fb54a), (7, 0xd67601ba1d59d7a08fc23856356fe)] (by decide) (by decide +kernel)
  exact ⟨7, hp, by decide, hir⟩

private theorem case_43 : Target 43 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 43 433 0x1cd90191ca991e0fa26989d10b537d11d8694012772921874c6ddf88bc12780dfdbf28b699a40a337118543349d86 0x18419ab8b1c34275c1af876fb8ee5b3ed99f9b130b2a88a614a3a27521d8360f310c5bf05c9082ba51de9f2360926ca [(1, 1), (1, 2), (2, 3), (5, 5), (3, 3), (5, 6), (10, 11), (11, 11), (21, 22)] [(43, 0x4292303f1e555d6df3aa41725cdbfb5063adb7a5b6cf79c7205f338ae4b8d5e6965cd7678f885d7d13c9ef486a95b7)] (by decide) (by decide +kernel)
  exact ⟨433, hp, by decide, hir⟩

private theorem case_44 : Target 44 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 44 83 0x8e5388f7a30bfd3ae78408ac5b96a92597b9815c38cd46f5b49327d37fd1b92ef3eed 0x16643af0fc07d30885c365994ed21c348f11239808ae7c0b1e02c27192bf0bcd71d7077 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (11, 11), (22, 22), (2, 2)] [(2, 0x11a74808696e463fad486e860914a335811f7350e6602db51a8918a1e1ea07469e65700), (11, 0xce02f6f2a13499c157719bd67a5901c642ef8017a3764c4e4f0a009e3c47adf1f58785)] (by decide) (by decide +kernel)
  exact ⟨83, hp, by decide, hir⟩

private theorem case_45 : Target 45 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 45 107 0x3209ad285f9a6bc213e8204c0e4399439e3a3fbd08258f45798582bd8196c0c6efe34cdc3f0 0xa3775690cffcc789081561a4df3eba2f2d1f3192b82ae8a316f542ec1aa112d54203fbaa17da [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (11, 11), (6, 6), (11, 12), (22, 23), (2, 2), (3, 4), (4, 4), (7, 8), (4, 5)] [(3, 0x8f75bbb6a30c3e8ff9500791b53ada91f2b2d0024a33840a7dc80fd103c55c06b204b1b2da76), (5, 0x85bff367e7a3d868a66ae5989fb0909c823525a28b49d92765e107474b30b519c08f295d18d4)] (by decide) (by decide +kernel)
  exact ⟨107, hp, by decide, hir⟩

private theorem case_46 : Target 46 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 46 179 0x3718708f2264070a8e8f92941da982152f17a2c9a013f7bee8e570d274087ad7c895ec2f0fd78eccd826f 0x12fed33a1fda64d63e67bd4de93baacb9b35634ea8a2e1b98a14c10d1a915084d7a01d55fdc058cf34fc791 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (6, 6), (11, 12), (23, 23)] [(2, 0x10efa914f62aa35265d137c41b93334d9f4de9e3e156ac26306a564187e2594ef72d117cb895423c7f4d20a), (23, 0x5d73606b8da98acc55ed9f2b14efae20c1cc0fb234a789e55eeb4131adfe0a82f78f33fe0a75741169ea46)] (by decide) (by decide +kernel)
  exact ⟨179, hp, by decide, hir⟩

private theorem case_47 : Target 47 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 47 2 0x3fffffffffff 0x5b6db6db6db6 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (6, 6), (11, 12), (12, 12), (23, 24)] [(47, 0x355555555555)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_48 : Target 48 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 48 283 0xdfe25c3139d8459c889b25fd7699d1d34aa4da65c6cd7784b9b96acc01343096c454df24c82fca5627c4c0b14ebe4a6b 0x7aa96fb8017cf3e586fa5b43e34f509b2278fa419d826c03ba68462dfa298572af91148de422aabaaa946ec03a3f4b5524 [(1, 1), (1, 2), (3, 3), (6, 6), (12, 12), (24, 24), (2, 2), (4, 4), (8, 8)] [(2, 0x55a0ce51da79fb459e29193c0476286ee1dce5f9a0905231ce72cf4c38e144c3991b74bd274be186a1945e05600caa20bb), (3, 0x2c9279eb3544e19c6f1a9de62b6c52ff9b4221d2acf4fa77da17b3e6a0257a564d4b2785705f1c55e2ec0ee5b3580f882f)] (by decide) (by decide +kernel)
  exact ⟨283, hp, by decide, hir⟩

private theorem case_49 : Target 49 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 49 79 0xc3405de00193cd2c4ae13b389a9014bd9173eec52ec7eeed8e77477cf5d6058226f1985dee24 0x1d318c19bae96c8a24eb97693668ba01c7a8588fae19a45d906890cddd1bca062754166236a4e5 [(1, 1), (1, 2), (3, 3), (6, 6), (12, 12), (2, 2), (3, 4), (6, 7), (12, 13), (24, 25)] [(7, 0x190f3372f4962f53bd00084e496aec26a720d1cb96e56a4a2cbd753a0c2624fa6fff3d4c156e1d)] (by decide) (by decide +kernel)
  exact ⟨79, hp, by decide, hir⟩

private theorem case_50 : Target 50 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 50 67 0x4d3b3d40b69d001c325935601f94d839e7aa6f36002d037696f12c419f4208475aed6298415 0x9bd1f67c528cdad7ea5600eccbe023db14bcd218277ddccb59c720096b15694bc77f862d2ada [(1, 1), (1, 2), (3, 3), (6, 6), (2, 2), (3, 4), (6, 7), (12, 13), (25, 25), (2, 3), (5, 5)] [(2, 0xe38a413a77921061009ca2c7acb444bfb66334f2d96d4d1d770610913feefcd3913d936a53), (5, 0x48b1ee63d2c32fe381c2a3124c24054bf1d9f93908c4a387ab189a9467446a9f1a2f44b2cd95)] (by decide) (by decide +kernel)
  exact ⟨67, hp, by decide, hir⟩

private theorem case_51 : Target 51 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 51 571 0x7510285f05c45b9b9cb531e52e2ead27a8447514665d34546f79fa850f067608856ac15470368ad3b398c28e84523a363c45cf9dd4445a618bc 0x81fba02439e75ccb65777d506d3d11bb46c913045ddf1e844c4d072847d402e2ad80b7436c8e197ed1e1a2d6e86add991281d20eb4fc8bf3a01da [(1, 1), (1, 2), (3, 3), (6, 6), (2, 2), (3, 4), (6, 7), (12, 13), (13, 13), (25, 26), (4, 4), (2, 3), (4, 5), (8, 9)] [(3, 0x4607b53a04b0f3b0cc3fafb95cd488f905d2dd46a7b819fb9f935e986dddfc089e7ebad4170ac035bbece03435a5d2fc00dcca13d5e35610ac359), (17, 0x723e40b796fa7b912fad400f56e733005e13d1b9e3403a82fb6ada1657fe3ad3b42b764285bf94927093c14ba0d3e57367903dd3999a22a3b6b87)] (by decide) (by decide +kernel)
  exact ⟨571, hp, by decide, hir⟩

private theorem case_52 : Target 52 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 52 11 0x3207a5013264df26d47d7fc3fbd6d42b1481b2b7e86be 0xdd717e74f5160ac8c26e45b322da7f77a292d77ee6df9 [(1, 1), (1, 2), (3, 3), (2, 2), (3, 4), (6, 7), (13, 13), (26, 26)] [(2, 0x7c4623a2675ab10176dd4f212c4d800d66e8933ec5e18), (13, 0x5771c0c280ee54420bfc92639aa10b86833fcb358ac34)] (by decide) (by decide +kernel)
  exact ⟨11, hp, by decide, hir⟩

private theorem case_53 : Target 53 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 53 463 0x2bf392d202df563a647dfce1434e78591d9b158fdfb829caea9433f2a36668c9d13a579c1775c81674a9bae26bedb6ae96b2f79877bf41e6fbaa 0x27880652542af636cdd7885ef2046dad8b547a4d4ab499d01213aac59f915eb18b67adbe3b49d59afe3630fc1a5e9dc8fc60392203f43c73675c92 [(1, 1), (1, 2), (3, 3), (2, 2), (3, 4), (6, 7), (13, 13), (7, 7), (13, 14), (26, 27)] [(53, 0x23bdbe030009f231b48560a1bf1ec7015993bd151b0703bbb19b47d54b6105dbf8c2d279d89dc411352b62c4c4e008c76dd5164a9df1a65eef9a1a)] (by decide) (by decide +kernel)
  exact ⟨463, hp, by decide, hir⟩

private theorem case_54 : Target 54 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 54 43 0x18fe306b723c6d5920dae2d25c723d5cfdaa3265c0c3d30778b0f037c23c8a34df991c55a 0x1fb4f9481f440cfba2cd861f811850c49ee106710398d820003fe44c446e3f2939f7a48eda [(1, 1), (1, 2), (3, 3), (2, 2), (3, 4), (6, 7), (7, 7), (13, 14), (27, 27), (2, 3), (4, 5), (9, 9)] [(2, 0xd4d67216c232ffd3675ba3bd0a8ff33e2fdc95ab15e5dcd15862101a6cc87090e8c094846), (3, 0x154762db0e552bfcc88753d595d36eae7e02caf720cb45160071d302ce65840f3449321037)] (by decide) (by decide +kernel)
  exact ⟨43, hp, by decide, hir⟩

private theorem case_55 : Target 55 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 55 53 0x51878e22aef72a27f697e93ef69c7b4f6b1421b7377c919d2c5afa8650d4907ebb731d820e6d44 0x80dd286eb1f7b93a19391da22bd2ee4db5ebe2a306937cbf2af29297ba9c14e35cad8a3549867a0 [(1, 1), (1, 2), (3, 3), (2, 2), (3, 4), (6, 7), (7, 7), (13, 14), (14, 14), (27, 28), (2, 3), (5, 6)] [(5, 0x777ae61bfd8c42a3195e93944b2f12b8bd878cd5d4c14883da1498daa08293dc59d2f491c0dcae8), (11, 0x19a5e8d51a31a1a6d74744c8ebebe724f5454846cc9aabed9e1c8be2e0fef7d8a7df874bfd749ee)] (by decide) (by decide +kernel)
  exact ⟨53, hp, by decide, hir⟩

private theorem case_56 : Target 56 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 56 557 0x671fb86cbb743456abe57576651d182401b5d251e106fb400dadb32a854923af4e289cf863c249595a29e3688332d6b679d73ddb753fc7a19ad5c7411ceaad 0x6faf7f00fb9d012b0e3bcf0f706e4632fb4967fa7b436c03fc538b7cbace60a6a78449627c2d32254b0fd9d2a68bb65a24f4b533f4a9cb85177aaa8ef8c160a6 [(1, 1), (1, 2), (2, 2), (3, 4), (7, 7), (14, 14), (28, 28), (4, 4)] [(2, 0x1c040e48be95ede422a87349a8f2b120f24a04113a568a9b9182a4697839e5ac4c87c8fbb452ef69c86679d081ba6c3aa7a701ede96eeef04eda6519c171e1bc), (7, 0x3f79edd59f95cf54c9532358831f036891654102a44b27c1766e96f0adc67de5251de20355a604e7e2abd8b6fce9b537a670070803408e6e18ffee2bde481ffd)] (by decide) (by decide +kernel)
  exact ⟨557, hp, by decide, hir⟩

private theorem case_57 : Target 57 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 57 547 0x515b6a0ad3f8fd6775e5e58a402f13d5bb0fabee3d40d6745b41e71aa3e6c3701fed34e28b7d09dd5137955c0ccb9c66cf12af4291da3e1b462ec40462dab176 0x5685c8460511206055538f3468df48a97e3d2946b46c297f53fb6204d86dcb6d714f4a580a9ceb2e59f4273d5df4e5433e5a45bd29e2a97ca4af4ca3aaf6bf3c58 [(1, 1), (1, 2), (2, 2), (3, 4), (7, 7), (14, 14), (4, 4), (7, 8), (14, 15), (28, 29), (2, 3), (4, 5), (5, 5), (9, 10)] [(3, 0x14a21ba1573a30ce223971aa668ad171cddf2a6b7f0852401eea88faad786d778e41fa8182a652c284eb2daf012db84ea25cf588b71f62f69a6d39a276361289ee), (19, 0x25753c5deb98a78f7be94cf1b27139b963f5ec675ea5b9f2300488c9b45d96121ba491bf4422ac101ec7a0d335b9de93abdd49c1e0a884764c84e5fd5a88af856d)] (by decide) (by decide +kernel)
  exact ⟨547, hp, by decide, hir⟩

private theorem case_58 : Target 58 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 58 73 0x39ae4a694681f7edb91aff81df177099d6cd00f9f6adee83818034e7baf6b89042cc6538f0aa7ace73a5ff1f4 0x7f2e73560b0261e1d623e5cf5edb5ba38229b89ed9ed3017518b0a753a57827966f76765993d397745946bf956 [(1, 1), (1, 2), (2, 2), (3, 4), (7, 7), (4, 4), (7, 8), (14, 15), (29, 29)] [(2, 0x4fcaad498590ed572a9c3c8678f421bf1d7cb5742947602cedd382edced0cfd1b57b9e815d25d9b77f0ceb9526), (29, 0x3a7e2859d242c14db1384ae5131e0d4d3a5ff0a9cda99b5fb0b5406bc046365318f3f284ab0872a92a1ace79f7)] (by decide) (by decide +kernel)
  exact ⟨73, hp, by decide, hir⟩

private theorem case_59 : Target 59 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 59 97 0xe193564f7c11f61ee39336c738db970f3910f342893550d41935163c5c677bddca8080812dfd53cafc7084abbdbb70a8 0x29a7549ec5a9fa1956152c517c6c5916fc6762443f532d957460c79d5cc47866a31139708dfc030b3eec058ddef22bd2dc [(1, 1), (1, 2), (2, 2), (3, 4), (7, 7), (4, 4), (7, 8), (14, 15), (15, 15), (29, 30)] [(59, 0x13d5aeaa69ed3dc36eb1d9ace32c980e9f409d0db42760e251d9f189034de8dc1c70eb57116ce03428e980a1db5c94f5f9)] (by decide) (by decide +kernel)
  exact ⟨97, hp, by decide, hir⟩

private theorem case_60 : Target 60 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 60 127 0x28c603fcb0c0de3e4d7aebe15f33c485fcdc9eb130d0715a8a7e9e77996d23e2207e51eb413840d12ee81109f714fa6d14ded1fd 0x9ead3a0f6eaa0a8ba10a983e402fd3b7c6abce39a8433144cc418de50714e0acea0f76a8559fb9d3da1b3ca9e2cb9e7ee7ed526e5 [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (7, 8), (15, 15), (30, 30), (2, 3), (5, 5), (10, 10), (3, 3), (6, 6)] [(2, 0x91540a849dde107d8910bd2f582d370156c62d4d25200e84e8caeabe834d0e8ed721fb6072338ad59d457f685dd845c39dc83c7b0), (3, 0x7336b97a363897a313671913abfd86d90518d410b8f11e639211361bcd54956e95c457a7a5e22f7433e1c3ae96d081e716bd0380b), (5, 0x5fe71abb32ed68026888b1ea1a732c6ab856890852643bc1e1a35990f52296b4b7e0a5d1960f709808b2b0d4650f0f3fcf954e95d)] (by decide) (by decide +kernel)
  exact ⟨127, hp, by decide, hir⟩

private theorem case_61 : Target 61 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 61 97 0x2062c8373f5f1026e54a45b05030becb068067fcc074f08fc37278264080376f92afbcf30bdb4bc4b788237c2c286627aff8 0x5faef0d1f7eec511d34e031deee0a3665d2d3c2ae5b701e620a59089eae910d344f5c1021d27b6be053a0b8234f22bcb0fafb [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (7, 8), (15, 15), (8, 8), (15, 16), (30, 31)] [(61, 0x3da29ab163c1b4b1c26753e51ff22194d7c6c2c17121d224cbd6f5df4c32a0a47d9a7ec27ccf64a639ab93d63304d2edb95e5)] (by decide) (by decide +kernel)
  exact ⟨97, hp, by decide, hir⟩

private theorem case_62 : Target 62 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 62 61 0x704862782ba4787d2fb7241182ec78794419b5ee6a0ea62decf6986a45ec6fe6c2d087974a2495b4ddf68954c59 0xcd81cd3ac9528a977657cabadbd974ab60a12217b3948906add27094f1f6a28b8c3e938b6176cc34f675a9b81ac9 [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (7, 8), (8, 8), (15, 16), (31, 31)] [(2, 0x3b51ed67777e7df93d0cb882d1740616ea25b4b4bff99bc90f3bfcbcc38f31432a6bfc10fd263797dfd0ab046b0b), (31, 0xbda94941b1abbd32b534fa3d32402afb2bfe0c7594455bccedde410b0a912bfe50027660bb76f907f5e0389b0f1d)] (by decide) (by decide +kernel)
  exact ⟨61, hp, by decide, hir⟩

private theorem case_63 : Target 63 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 63 2 0x3fffffffffffffff 0x5b6db6db6db6db6d [(1, 1), (1, 2), (2, 2), (3, 4), (4, 4), (7, 8), (8, 8), (15, 16), (16, 16), (31, 32), (2, 3), (5, 5), (3, 3), (5, 6), (10, 11), (4, 5)] [(3, 0x2ab454bf7a3bab40), (7, 0x6ed7c4b7087f0f0a)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_64 : Target 64 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 64 43 0x77ef12e032ee0186adfe0b72059adc51f58c041e49f28dd7e5e9b40fd4e2a0a1c287910adef7b838290d4d 0x982707251ca20ae56faa624630c1f3f6863e3c4a629692acc1d2f3076f68307b8e9efa2fb6d865960af8c68 [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (32, 32)] [(2, 0x985b7788c50fbe675f1a5e7e8366a127945df722f6da3eef9c7724d08941ac2d6abec81fd88f32618f250f8)] (by decide) (by decide +kernel)
  exact ⟨43, hp, by decide, hir⟩

private theorem case_65 : Target 65 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 65 983 0x2582df64faa11bf1093d605f1ca7c7d3c872e90613f7f11ffc722a3664842a50429ef1ffe15b780620ad40fd65d538a6350eb28603ff7d432ca5e4007ff32d312874f208e8341478580c66032383568e 0x47d5f50b8db07f03abd409a36cce2ac54bbc7a040f4567245ecbabb0bf95637bdb34b28241e224ba2d7dff77454d0cb85fed83cc14398c4232e15ed64b38677ff4927883ea496ed3d1922ec06679a9c28f [(1, 1), (2, 2), (4, 4), (8, 8), (16, 16), (1, 2), (2, 3), (4, 5), (8, 9), (16, 17), (32, 33), (3, 3), (3, 4), (6, 7)] [(5, 0xba3736c4b2faba38e79188910bee5535b6fb5fc9219d9e009e25c7f206c06bf0a5169b0136e9e10cb15c8a10acc886426328a9f1e554243b91267bf5b27ae72028899e1cfe4b8ecb802ef6f0617868841), (13, 0x27ee3aabc4f832850ba05409c11a83f631d1a4cdd221a10459e8e97072d0547679dd475e466f305beb9b0041aa9e2936f479076d1099082a1e2e2af6fd05b6f08727ebb39fea9bc01875ebbab965e7de7a)] (by decide) (by decide +kernel)
  exact ⟨983, hp, by decide, hir⟩

private theorem case_66 : Target 66 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 66 1783 0x80a24faf764a89a52d075f0bef7c62308f0030eda6548febb4526416393f767a99dd08b7ec09aaa10c70947e03fce6221a5650a0604812c50172b2c15ca6ccd3f30c4ef888d9a96cbf905d947060cbb5e4392ca2084271bf 0x1bf5498d4f4f8400e52ca19d93a0d18ad46a9ed518a6dc766e3df127077a1184261d62b0334a4f80d827c918046898de17e163d98fd360a9eb52c6e3c73282e4f8704d9a283c35a57ff9a293a93f07960ba5bd2413f17bbcb8e [(1, 1), (2, 2), (4, 4), (8, 8), (1, 2), (2, 3), (4, 5), (8, 9), (16, 17), (33, 33), (3, 3), (5, 6), (11, 11)] [(2, 0x4b4c6cb12b97472861256dd9bfa5d4f04ea6df8429a1b923d09cd4d54cbb355f9aecbfc565a1b348e53f73a8de13810525b03db48c6949eae5a25d8e5f332e23c2b42dff6d7f8f09c8e217f05e68bda15a545b30c1138c269d), (3, 0x30573865dfe594bcc0917deb9b46fb9d069d2f07aa2d53033ed62c4825a38696ca94b953174217a9afe24f63b220f84db5f14e7c0c00c1d2005f6ccae504dae7b54f4e41c5d02d513562fd33704c725e11f36a25466161bb2f), (11, 0x3c78aea0700682b049ee0725be8cc68d6581280bf3b8a377262c17bb65c988eb686f101320791306da9cd1c08601e3b48cec9592047b0187e8120a58f27560ef20695318c5b04ed98498f6fcafa22b35ad43592b5e10c72b71)] (by decide) (by decide +kernel)
  exact ⟨1783, hp, by decide, hir⟩

private theorem case_67 : Target 67 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 67 157 0x57f6ab4c415ba6e9d9981a9798cb2eb38aed787d651c8e16b09df81ddc9e44eaf7ac87af1353016911f59e0d17f58d8b1452b369060354e9a6edcbf45 0x1a8c5ddf8efa3fec39aabced11012f5bd07ee6cf0c4d3ff0bbbacc331d7d25a128c32dc303682ab8e04a1989e3bebfa513d703e4f1627bc40103e2c3fbe [(1, 1), (2, 2), (4, 4), (8, 8), (1, 2), (2, 3), (4, 5), (8, 9), (16, 17), (17, 17), (33, 34)] [(67, 0x18c06f25f0749164cd216e408966b9a49d8f53b35f718c5503bfe0f85a5c5d6f3fcf61ca9968118c8e2c53bc55d5b7e573d0d7bb66eb694a43bebbe0620)] (by decide) (by decide +kernel)
  exact ⟨157, hp, by decide, hir⟩

private theorem case_68 : Target 68 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 68 23 0x12155f89235ef2e53017f789df08b9c516cbfd6c59beb21b16857fbebc3c4dc7a62acfff5e480 0xbaf2d8a013d15a8f61d19d6131752bf5b533d92025fb39d9b6c520e1b52ce638258e7384ba3d5 [(1, 1), (2, 2), (4, 4), (1, 2), (2, 3), (4, 5), (8, 9), (17, 17), (34, 34)] [(2, 0xaf8f090a027fce82dffaef27d32b6c85a2dde130d5f6a92e4966768664e17da353296a0146056), (17, 0x1978162b68b72e20ccf24a13763ae652d27dceece857c4b87146db10cf016377cf539583212f7)] (by decide) (by decide +kernel)
  exact ⟨23, hp, by decide, hir⟩

private theorem case_69 : Target 69 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 69 103 0xd0673cecaf1da2ac13227c2b1604204a84e0c6c24a0a7773f5eeadc46c96a134f7cedb6561c9efc35df3e9293f90fafddd79a26a8a971f2720 0x28ec84cf85e5d119d2100be15ef26771bce8c88d1f8de9644ac8e8d42928c902a55115df953348fa2c767d8f8eeedc53277d97b459351e83a8d8 [(1, 1), (2, 2), (4, 4), (1, 2), (2, 3), (4, 5), (8, 9), (17, 17), (9, 9), (17, 18), (34, 35), (3, 3), (5, 6), (6, 6), (11, 12)] [(3, 0x24c63e0bd993434195043695040a36b3b9330c4db8eef6372a9177951ead7b50e7c05efc5de398b649c79f26c713384cf7f16335c36408135f37), (23, 0xabf7d585a55f30d4e0ddee253e3b14a40b3346a78e72c188ffc3dfcb11dc0675e90911611426506ddb418def0e3b2d4bfcf0fb9c75b4b60367b)] (by decide) (by decide +kernel)
  exact ⟨103, hp, by decide, hir⟩

private theorem case_70 : Target 70 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 70 83 0x1df112a0124f5cb639f79b6716be4bc735e00740c99c1996fa3e28f28bfacbedd1929d026f1f1b91ffd199dda5ff85404609729446edefd 0x4b5e8dc32d277a09d87ed4e9efc28a2b28bc13986726b0f8480502aa0b0ae3acdc040a757f91b3959783313a0e51fba91fcf0a0f6a6d9557 [(1, 1), (2, 2), (4, 4), (1, 2), (2, 3), (4, 5), (8, 9), (9, 9), (17, 18), (35, 35), (3, 4), (7, 7), (5, 5)] [(2, 0x36dc55114090db78e99d84bc1867868a6ee027418f16e32988d47ea7a1e78a1e3cc827c59ac870749a010394fccbfc7e59ab992df92e9ed8), (5, 0x4a3a9431e3b576c26133f7fd1fdc7aefdadf457947971ac4009262c4c9707cbf01ae730abd05567ee56e58207b94997e7ef94b390d98ddc4), (7, 0x166a56a503aa4f3b662f30d6f761b2e440761455590435fc9ac088b20a3d507d325cc8d2ff8f89deba63a4df9c822e8e94f6692e78e9e343)] (by decide) (by decide +kernel)
  exact ⟨83, hp, by decide, hir⟩

private theorem case_71 : Target 71 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 71 293 0x63c28bd0953829863144580dfbb41d204bf25210f0b032208b719935e05a3395668f2a3f58bc1fb1ceff8db56b2a6e0e5f3fda05e4fbb57cc49d64fce80ee438aa0ffc8e4c95b39e 0x389ada5c777321e9026bbcaf2a862694e8cc02054221e819fb0b51c5f0281c48b4131820db4f10b5d27c9862c39653365b886248ed9beaf460cb1db26d4df59db3b0c1669cf71eb088 [(1, 1), (2, 2), (4, 4), (1, 2), (2, 3), (4, 5), (8, 9), (9, 9), (17, 18), (18, 18), (35, 36)] [(71, 0x34c474e8b658106a4e8a6bf7d9491f41b8218a9d039473223515a538cdd5234b6ac6133ca4dbc2811dd148cef541806a8bd82cc65cac4bb8cf1b530e2e1d9c48c67331d55a235f4981)] (by decide) (by decide +kernel)
  exact ⟨293, hp, by decide, hir⟩

private theorem case_72 : Target 72 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 72 103 0xd92da0bb749877ad36cffd3260b14064561f7362b8eb6ea5ecf0e8af988adc1a4030be2e636731e2b962f1f9d11f1a4e51469d352be15e79fcb3b6e 0x2aa5a3c2588cab7eead242b86e0b4774a4f57bfc603ab9a0b8c6c4d1558d3192d8c5eb15cb6615f81c9922069c0b1b242c10938944417106c322ae27c [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (9, 9), (18, 18), (36, 36), (3, 3), (6, 6), (12, 12)] [(2, 0x11c97e6434d19d1f18a00a83f3feaac81a3826f0ff83157327a138ec0196217de791353ea91d18661ac639a69e2218aa29c31ac89c0bd824b1df77828), (3, 0x21e2a4ddaffb33bd77d58c57ad898230d4709ab728e88539a9fe64940621109d1591de77c68b21c572a8a85c3b2d02ff51bf320c79e263c2ae679d305)] (by decide) (by decide +kernel)
  exact ⟨103, hp, by decide, hir⟩

private theorem case_73 : Target 73 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 73 547 0xea5abe50ec4840a3c8a4b76b8c2751798c965624dd074f16b8d600e3115b86ea0963c4c4a67c405fa43265fac2900c3fc88228bb0b22216c154c76b05f0a9156dd384180ab4729954c15970f8fdfebebef3a 0xf93be980a28d8982de9bdd6296fe20385b6117fa091e85ea01e6d23bf012921ac905f17f03c2d4441bd401cac9119de3e6b3ce8d60073624e78ad85302142d5a6ed50caaf7ed90aa6b5c4f863ead64a4b468d8 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (9, 9), (18, 18), (5, 5), (9, 10), (18, 19), (36, 37)] [(73, 0xa061eb1f685cc1e5e0c8fec8da9f09a85ee57e2376959862b8066e8ad3687009da4a09b4a359ea04321eb5e4d7d4ac3a1979c07495bd2f3b8b1f3d616fd6864831143b946dfb1440b5c41212d3a894228e255)] (by decide) (by decide +kernel)
  exact ⟨547, hp, by decide, hir⟩

private theorem case_74 : Target 74 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 74 19 0x94e91111d8b478c02c35f7aea327cdbcd9a85ad6ba790874fc1d7f5593d3c66dd71c2fb157d251 0x4dc3a70301fa729a27068e112d4d13c471516a0ef0a907114c4379fb105c51724d92528e4182289 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (9, 9), (5, 5), (9, 10), (18, 19), (37, 37)] [(2, 0x34ad85fe07f09b85508be3a9b79fb9112a9fdde5e14fbd2c141528b06c476c55d2437be7b0d5160), (37, 0xf1df640d6ee709bfe2342e0ba113540d34e9997e84dd33a7ae166fe2b81483d58029065473efb8)] (by decide) (by decide +kernel)
  exact ⟨19, hp, by decide, hir⟩

private theorem case_75 : Target 75 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 75 3 0x597d4428a777e8685b1cc716a12732 0x72e00ad053b7ba2b3b44e56efca51c [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (9, 9), (5, 5), (9, 10), (18, 19), (19, 19), (37, 38), (3, 3), (6, 6), (3, 4), (6, 7), (12, 13), (4, 4), (7, 8)] [(3, 0x231a9013d08143f68ff0ad2459015a), (5, 0x1c42507d656dfabee400a7cc433d2c)] (by decide) (by decide +kernel)
  exact ⟨3, hp, by decide, hir⟩

private theorem case_76 : Target 76 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 76 23 0x149b846174f7c2a6579b0774d1227f237d856723f6d266845e7266dad28ef2acb19066f10bf988f8ce0893 0xd50abc6a7ca91361c6301c2f8d114a75ac760168cc7a7600c0db3b4dda75c7b52c95db37b2ba5c9823b9f5 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (5, 5), (9, 10), (19, 19), (38, 38)] [(2, 0x7faf05274d04985764fc66a1afb71193bffe0e98fe6204d3b0f89d600b11b008906aa28f82f2a9f0d431a0), (19, 0x4db6e4f857c5b786cbd6ae4ca1fa98b57dc1514d965707a186a918d3ec5f7348c6c723d4df962482a8d3c2)] (by decide) (by decide +kernel)
  exact ⟨23, hp, by decide, hir⟩

private theorem case_77 : Target 77 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 77 137 0x161b090a01738df4858b8ebca77a78c67eac12e2d1321f1e14e57e9451b2e196d55d7a5d49299c6540d6ab288b094dac4c77005885a0da17f477db77ea386f008a3b059a 0x5cef134bcec2ce5bb947d66813a897fb650c62ce374f5a86025a1234d5a7d54a01dfee2d14cd1a0eac75110250257cb42c3604169749ccb5130761901719fa62db11cc407 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (5, 5), (9, 10), (19, 19), (10, 10), (19, 20), (38, 39), (3, 3), (5, 6), (3, 4)] [(7, 0x4a71b0ef896cfc668170aab88fa15c7773a7c7d4cabcc4f73d724f89ccb613795329ec379b4608ca44e9ff2bbb7f8225f0eeabb1d9b504348724c786d67fe4071d2532e36), (11, 0x5a3413e762c647e9d67f5c7e2216d26981c0d7c7ad365eb756b7472a16db1658fc18f3a6276f96b0b8ce8287223cb6a3f81d0e6fd8414d3821313354e539cd16d02601aa8)] (by decide) (by decide +kernel)
  exact ⟨137, hp, by decide, hir⟩

private theorem case_78 : Target 78 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 78 3 0x970363049a9a583019c08ff62ff225f 0xc1da123f8d460a28f404432b4a56a06 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (5, 5), (9, 10), (10, 10), (19, 20), (39, 39), (3, 3), (3, 4), (6, 7), (13, 13)] [(2, 0x6d6513c05e48c22e221c2e13502be0e), (3, 0xaeca9720541af2ba32aacf8ee9ad868), (13, 0x8a71271c2251d493ad5a9fecced6586)] (by decide) (by decide +kernel)
  exact ⟨3, hp, by decide, hir⟩

private theorem case_79 : Target 79 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 79 211 0x98db5b81d9dddac9407c8a99e46f9e23354f7a12815acce99ae4266e1cc3bba4751bf3bf7e2763f30d4aaab14e743cb5a8ab3a7c250c322d430fe153287d5b135006f10ef8f1b85fa918e8b 0x3e40dc148e61e42b50c2ae341ae1dab54c5632a43611185b5f558022ec271ec2621b37f6a698451f24dc941ed05cd630a359563c3ee050639673b0ede2814f63babb5baa29b2a13e88312a421 [(1, 1), (2, 2), (1, 2), (2, 3), (4, 5), (5, 5), (9, 10), (10, 10), (19, 20), (20, 20), (39, 40)] [(79, 0x2c65186ee0c14cfce616e6f7a7c025f27dac3e3003072e2027d926fd3c3865f961f2762e13f1896de51750dbcf6c7e86a6c80268a76e1930c5e728e95939f834513aab38771191a7cd258d942)] (by decide) (by decide +kernel)
  exact ⟨211, hp, by decide, hir⟩

private theorem case_80 : Target 80 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 80 1567 0xb3dcc3c580cccabf51c57e9894b4aa27f8b4c133656c65456fa8f8bd10c458a5068ec0ba92700abf11c93a84b25509ff0b7012981800edc342c9fa73232bc0928dda3cc010d8a32bd3db560ced203fc0d71b51b31b922c403f7e636aad9d60e941bfe48ba06adac297 0x22599939c10344df343b9e0631235c774899bc637205ba591dc0640258d0e0ca1673a61813fea8c762b7730df2f3a1dfa6bff51f4b2635482c18eb7f868d4834df5294fb921b23658a3ee3f233d846e2f8db8e0a0622f380bfd4a84022779e4df17f3de20550af6a639bf [(1, 1), (1, 2), (2, 3), (5, 5), (10, 10), (20, 20), (40, 40), (2, 2), (4, 4), (8, 8)] [(2, 0xe02d9c851d1dadb60f36e8b8f9a54ca69dddd77a6350e930c43eb0dc7ec160c375c04378eb2b821c4232fee7635c874bcf08feb22a4689a7e2679edb0292cfc6bde81fc0d989f9791ec9470f402610803d7fb8b698b2ed079b7cf1460a461bcc1401d3d330f814fc4055), (5, 0x14405f98046f2777c2be55aa41812b0d269f78cf5b6079595ecd814210052061b6c5b34a65350351d5d90c80554034a1bca8e7803a1cf618580d8c82a2c0971a06eee8890ecf289faa973e5c3fbf7553b46c953518e5e673a79c39d09e9b451b29757018f8216723d575d)] (by decide) (by decide +kernel)
  exact ⟨1567, hp, by decide, hir⟩

private theorem case_81 : Target 81 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 81 773 0x1767ca0eb78c54d542fc858238440d91205551ec31dac98f2940c3726e2953ec31f8a8924163b405ef9b79003054434ad8e101bec520e86370ac9d9ea60e30a68288d9c3bc59cd8e514e789949af6eb05c6e532aceb954964a3284ff34cd0c7ec 0x2339014571ea858591188be4dd6352808aaa8f74cc39757b045a06a0ff3defd9231ae01df354e15c5391302a8c4b3e535a6ba28dc1f2ed725c1c3d6ec10735ea715cd2dfee355a9d61030c716a2a1d6b8d3cd9e8692e81ed8abcfb207a269511f25 [(1, 1), (1, 2), (2, 3), (5, 5), (10, 10), (20, 20), (3, 3), (5, 6), (10, 11), (20, 21), (40, 41), (2, 2), (3, 4), (6, 7), (7, 7), (13, 14)] [(3, 0x151eb59c7505b975464308a21e3908795b10394975b1b4acf229011e7ccf5bc3473690df69cc326ec9f7c3546cc2585758605499644dca68fd729d208634159ee6bc82f8bd6774ee281d8e4a6f158e05b4f4056a66460a8aed89d7ee8c356cd0ef1)] (by decide) (by decide +kernel)
  exact ⟨773, hp, by decide, hir⟩

private theorem case_82 : Target 82 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 82 67 0x14e865fa4db5ef9e3a31df120e09bb5f87019369eeb063fffb5efe3ce5c510f0c38a107a67d003fdef832c55b8dfe649d02779d4783e3dee58f1e132d743 0x2a2eddcbe8e745a0c82d45b59159f25d36f660895f79fb92ef660cc10669e9adad5a5eaa9167832e3384aa97c2adcf932bb14a8dfbdd3e7539a448878ef21 [(1, 1), (1, 2), (2, 3), (5, 5), (10, 10), (3, 3), (5, 6), (10, 11), (20, 21), (41, 41)] [(2, 0x14dec0f0fdd7a3bcf9f9301e32ad9d266304f0cec36babc579111126cf6854c9ea57d89d2710ff3cfce353f68e7a63c950de9f8bc7cedc733c0a19305be01), (41, 0x22cf9734f66bfa9730c2672d717d7133de2df39362ce6e7b130612d399091293bfa69a171132eea5c6244bf2ffbd374ad512f381d3961bb2895f71f0aa974)] (by decide) (by decide +kernel)
  exact ⟨67, hp, by decide, hir⟩

private theorem case_83 : Target 83 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 83 457 0x2f34881f094b1f2d195d08d7b41e625ce024f831052b35bc49b6c8313f159b8622f4fd72d6d4565765bc0c7293e867e98b8dbb0814d4add4a6b571b214fad5243225f403f8c0d7d86a6f4ddc9de54521a55146e7b4271e652f9f48 0x29e799e468d905a3a86c24c877f61f2eb84d48a22b89495ea4aef561eb5041e749554614a81f427aceb8cb75dedfbc3ab4a0cae5fe84fad1a45433618fbb04b156306b4d9c5bd595df9c1efd245ea3a0bb037134f7453e7ace2cda88 [(1, 1), (1, 2), (2, 3), (5, 5), (10, 10), (3, 3), (5, 6), (10, 11), (20, 21), (21, 21), (41, 42)] [(83, 0x15a87c588d5a37e17e7921bd5fea6bcef5fd08d5a9760e6fc231843289b292ed5021a0467ca228d50a6bc6a91ef6abd61ebf1a45261e8ded2f4b099101ef4c6f248ef8bec14bdc18cc02fd2e4ff72bc122e79c807a93e6ec3fbe29ef)] (by decide) (by decide +kernel)
  exact ⟨457, hp, by decide, hir⟩

private theorem case_84 : Target 84 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 84 229 0xcaba65378d4f198150cad0cc6a5fc74ec4d463af6672996611baeed7b524f95ccc914dd0321f09a9cd2bee7d7b87e4facbdf55ba462aec1ffeaadf3624fe04ca36b648c89236819cbc84a77555093e33d1a 0x59b0d494d4f3a349bbff9306c9c8b63d3fdc858c057f059f53117d7ea58596221fa4eff791c3bc8ee378a8b34cc07c24dc225dd209ebd6e3a464989611ca22066eb88fdb0108e3b5b3c46c9707286daf3c660 [(1, 1), (1, 2), (2, 3), (5, 5), (3, 3), (5, 6), (10, 11), (21, 21), (42, 42), (2, 2), (3, 4), (7, 7), (14, 14), (6, 6)] [(2, 0x2c1c3a0706a7f66779b0e0744f82c51c35e12557497725d89078d13ed741caafd2596f6f494429f11f4e37a58e89ab50c038ea503b307e1b52f1a5c25b6e718f961aeb5356bd2f25c2ac330101a31294089a0), (3, 0x32ce96b2a70e498c99090e0dce2faa72c5d4d3483b72d619a8027c3e73224a43051b9ee8b508913c43fa38402738c8fbdaf33eef1c55cd364fd37c2ae67ba040816265a22a17822eacae514ba6682632e6eb1), (7, 0x33ec926b0551537da0097c85777ed0709b2e613039dc485ded6c9eb064bfcce48495a265313fbdda0df1c8eb073deaccb8fa3c45d837cdec17d0e72dc8d5019ba1968e78b73082bf8e075fc895ee1a9c0de83)] (by decide) (by decide +kernel)
  exact ⟨229, hp, by decide, hir⟩

private theorem case_85 : Target 85 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 85 2 0xfffffffffffffffffffff 0x16db6db6db6db6db6db6db [(1, 1), (1, 2), (2, 3), (5, 5), (3, 3), (5, 6), (10, 11), (21, 21), (11, 11), (21, 22), (42, 43), (2, 2), (4, 4), (4, 5), (8, 9)] [(5, 0x673f86a5667b58b3108fc), (17, 0x11b1f51a2c9c15cba6c7d4)] (by decide) (by decide +kernel)
  exact ⟨2, hp, by decide, hir⟩

private theorem case_86 : Target 86 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 86 457 0x10c8bc1ad914da0380a81a73413ce9af28bcde2c39b4066a76b29737ae20a5f77e7360af227dd165ad6749f4f7f9e26f753ca0d4e04a4e320b18da4216b6c8a6ef50a6a5ffd0a943744336d3b9beb42ff9815f5a03bcfdb863d2eedcb5ff3 0xee644e96006f4c4e06449383f1ea8183f60d58dffdfc4ce10ed080922f7f97a5f6a2ef63ff7639c1695b4dc78dd319b961cd2768b60c402d76746b89918bd8ef8d63ad1ab3a9140a217fef3120da0d3233617b5d4370dc62abdb31281c6861 [(1, 1), (1, 2), (2, 3), (5, 5), (3, 3), (5, 6), (10, 11), (11, 11), (21, 22), (43, 43)] [(2, 0x55b9cfefe15916b232c5f3f2f8529e139e8d302f5b69202a28231992cb5c6a192b4fdb51259318e55196a2bc79beb5e4953412f71ac326d41ca8f8c7db13178a4bccf3e525cac840b7cf8faa03015b710a2ef836a5c80810c3f95c582b9f2a), (43, 0x79fa13db284d34a14df6f9dc68d3df3317a9b419d23b90a983e3f40c6c3cda3a05da715c90d8cac7a35b75802414d4aa742e54200f69e9232108305ef5497ea567620b5dccaaa8ed9c4954f1324618d211a7c53e296bad3e5c100b7373abf4)] (by decide) (by decide +kernel)
  exact ⟨457, hp, by decide, hir⟩

private theorem case_87 : Target 87 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 87 691 0x1266be927707004d4385d1523334a3f6dd1dcdad2b0450ff097f2178ea9b04869c5f04190bd3c2215e03415baae7c1c3deb4b1c95a277a14be10cebf066ea4d1e58aec3b11ccd2315276e50a93231d0a060984d4d7faa8844a2f95d06cd4a4a9a828ea545426 0x18beb83b3894aeea418a6ed5143e2fbf205bb0a21a861fa5c1676dbef4d2c5e8bbf3d65429e04248f2ea470516080dd4e23dc9802b2ee78eaf4bb1ba8826eaa041611d84194205dd83165b902899cf23ad182b9aec3d4e1552bf26380c09327793346a3dd9c34d [(1, 1), (1, 2), (2, 3), (5, 5), (3, 3), (5, 6), (10, 11), (11, 11), (21, 22), (22, 22), (43, 44), (2, 2), (3, 4), (7, 7), (4, 4), (7, 8), (14, 15)] [(3, 0xd34408f91c5273d7a326c489e398c443830df5693a0ac046a3bdc0e6275229c83059ad717e7eab31058cfc438f8ff41466296934de67b462cd1a2f95a989f0313aab7c65cf9889035bb76fdfa3f4a87febddb6250304579181a8b3cf24150014a5dd4f0fef2c5), (29, 0x113569eaa11124fe497be58398ae59189ebe7f2f68a3f0461edc7f820332539bb38b64f37fdcfcb5d3052dbba8ebac2bb36095fe5789ebd257c02c294b5b5a7b6ece4de2eb3687462d15816ab5e71b7d61086c7956caec82bca936d7e69e384b73615c6d44653d)] (by decide) (by decide +kernel)
  exact ⟨691, hp, by decide, hir⟩

private theorem case_88 : Target 88 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 88 2087 0x14a8d400d60667fc163634d7a58c5ca5232b559e352ec65b4bfd07cd8e95c06b5f4218247904b09a3c0b93be17d16a0340b4eac53baa4ad7832fcbec5a2a079a011a71acc96e0b409de9f0713a6394ee0802e0453a32768d994afa3b6099512fd69b0fec8d499928b0fbc1d66269a6fa9ab704f4fa5f9324f 0x541c5e824709ad823b178c5b7855ab1d2e910cffa7cb40c16c3dfc19aaa574647a800e56ce0e70d3bd7c50a42cbe123181d6496c81da04aa958d8c030356bbacade02ec3fbc567cf39270386282939d34f981875b759d1d61017e452f31f1c58d0f4112472d545ae0ff618eb5fbfd2bc47009c6af66c720a86e [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (11, 11), (22, 22), (44, 44), (2, 2), (4, 4)] [(2, 0x44132782cfbbc44041164f99cdb1b5ace5d3a2b69549e3118e632ea2fb051410369cf7ba1412a0878316b99ad7544f47c664777570a5c79109bf76612007cf3163ebc324d3960b3282a4b12f4d7eb7c8f06a8da7f3a9a800670eeff5d10b884e2147b5862031eec1e19543da7376d179648782383e89ec0b18b), (11, 0x6131dd5660fcfb4a07ae8a60bb4577946bb0ba632d6ad47c9df2bc8842c09da221962aae257b3eef67c0d8ace342467a33b5a6312c9cecc2e96079b5b40d0d7a990e823edd0b1ec15d1d2e54359940857ab8d009606d76a1df3f361370be2d4934f63635dd3f5062760b3d5079a3ffd13955ccf3df18d7a27a)] (by decide) (by decide +kernel)
  exact ⟨2087, hp, by decide, hir⟩

private theorem case_89 : Target 89 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 89 1361 0x22ce9ea00181aa49622fc4c2d14d90f1e2e2ebf9bea2817841e53af6c2c8f9685d3f70cea1fd4084f91e18ec240edaccd26ad8457e0821b24fba31472aaf6adbae2e6af2ae936efd5fe1bf349517aded9e731c1992ffc03cd65a0da810fa721a11c7081509cbff8c66a7e508e644a43f46b07a 0x5c5ac848d4291c9d69c8dbfec36bcf62e1440c8c9698f7fa4f50743da895ae41265674a35486d99f64d490b1d59d0f4e1ace49c57d17b8220b7d2d518b2918347620bfd86721747ebed66039f83527e7b3291a81a54fa3c233f4a7e35f915805b40867b7036fe9b328acf1d0e6b391b108bb2304 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (11, 11), (22, 22), (6, 6), (11, 12), (22, 23), (44, 45)] [(89, 0x3e42896162b8dfe567e39911d351f699c741080bed0c9fc05932c892bf54de7de369834436fa39b9cf8cd3673c9501cce4510441122006b07ee3ebef5d9cc175d087c8087e073ea5658ce150da683d3de6fbcabd3418e4f5d8934b231bd513ad67bd7b948bf368960d58204a9f925e715053e329)] (by decide) (by decide +kernel)
  exact ⟨1361, hp, by decide, hir⟩

private theorem case_90 : Target 90 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 90 337 0x13c1b217d065fa784afc55bd071787fa924ba33da8eee297461a004c3cc05e65f7469f56cf5113cb10cf39a263f8cba33314c811d70a711e9828b7944e0b3945ee37e5f02ece0f858aa1d2916297aa048031037a63b0f14567a45818d812 0xce86b64126790c2afe6ef25000003a1bd901260d933ad23b5ad5475c352514416b0340fbc479d0fa1b6befdb660e02eaad2a06ac651638b64f180b90890f4b3740a13ef07fe37778afc0f0f5f59a274c1599cb7374e88e08636424e6d9f8e [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (11, 11), (6, 6), (11, 12), (22, 23), (45, 45), (2, 2), (3, 4), (4, 4), (7, 8), (15, 15), (4, 5), (9, 9)] [(2, 0x13c7d5c8125fb403e1b6cc2613a68fd526f946978d8f63f72f938cf4d73df5720f2103f009d87fdd757ccd0737022eb11256f4d5e79cfc592eca45f9000f7bd805139daacf671338f6fd62e7b4b8a8e41f822297fc0563247df97b7db5c34), (3, 0x88b89f22076ecbfe0563fb86a009fb91ee57ac6e9835b3e82469a24a16fc2c9a49f316097d9cbcd706b3de85638ee53c0902413ecf42a5fc56c2a60a2e56108c99927e6934f97573e7276fafb6ac253be8372f665e1849d78279c33195913), (5, 0xe81f9be919e751503c94aad6d91e735fa8231fa3e98657cee0ec52fe376977d1ed6fa9f3f39c45a4b5ca054e0996ac923f2897cece80da6b9e71cd192a5c5fd69559fa79877f6aadb1da64132c8488953f221d73871e9e15a45bce75b183)] (by decide) (by decide +kernel)
  exact ⟨337, hp, by decide, hir⟩

private theorem case_91 : Target 91 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 91 1787 0x276815103b28af3d439a5a4a80aa43bce2a3b14210a23857f70957d423d6a55e4719e23aeddc69c672abad10c413df6d712fa9c8e04a1be12d36e9c79dadf131e4389129607e49aea94a44de6fab297e9e1dcd2d7a05eca297e2e25cb9348d324f28b709ac41f1b64f0f6401518eed11df63f54a7734823d8116 0x89588f66f9365ba2d1c8d1b4f704d1c772b6bd5f1a2c85f8bf122058ca560b8f239030c6bf22184c846d6e8bed0dc4abeca83c3499f43deb1b609d2761103581086793b2bce01be85f9b285a783868e84310757871f0f38c2f66d7296566dae4cee92561d566fd179ec42592acc71a89362d6f6c1971628445c2e5 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (11, 11), (6, 6), (11, 12), (22, 23), (23, 23), (45, 46), (2, 2), (3, 4), (6, 7)] [(7, 0x5921846a2da82c7a0ac43e20f5a09cd3a33bf7297a691401846496d71a11d137ff3927de717293dcd905252ed46cc9e0fe106b0a5e7de6d6c0558d5fdea1dcf68a16685f0bb9638f084da3ab0061005aab5a7c1c16e75c1992df1f595e0d163b3ce63cd77d54e163250a89c90adfa167c800c22a0146f8020a6967), (13, 0x54cb71370b91642d6f036b90e1266038f23a657393c2463a2969405df44460faf8c72d26450dd88859a0b0253357ec83fccbec368da6054e3e034f77382f610c94d6136fc5657ef81955435643e55a8af65bb4a28f71e93a8492ce9da14572eccff7c0847bc041c81fd97a4535346926628af6ca8390df271da730)] (by decide) (by decide +kernel)
  exact ⟨1787, hp, by decide, hir⟩

private theorem case_92 : Target 92 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 92 521 0x4e5998b360a947b0674c7725f5f5a5a49a0f89783c9bab0f3a0127a513f2dd527c5537a2d877d1ae4f1a595808cbc38940e556f0a121e68bf9001416e5c384ebf1c531bd21ee3c323948ba79f84844c5ff45926390c482f29a0ed298e067de4d6d0167e64486a3 0x4f588d86fec0255f8267a1c93d1d0ac280ce5061109a4d5ba15db857ac319ec77a4addc8e928423cb2737168f4eacc89829aac0b64a3f3cb177aa7298d1d4e946943a797b97643db3203d7e7305da3511696d0b003506a5826ade94a945ca9db8ccd24a01f021b63 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (6, 6), (11, 12), (23, 23), (46, 46), (2, 2)] [(2, 0x2ea7d2d17277bbbc84169707189daf463ea9933d171eded171be950dc8edc9e3028b6ccf6ed2e91167de244d830211971f16820a77d511634c3b6936ce7eee5e99c16d2c9b540122d1bfc7d34510823cd07ef78b90d606d19ade417cfa6c850e90af14f209f26f52), (23, 0x31753e70636a0209205ae76b5c2c9313876d9c47751069c1f5da7902f45494eb665b881529e47fb094bb1d8effb6c7c96997b5dee065afb7f673982ab38fce2aada1b5804490e1e1695fe76b90e9187fe28a9610960c917b31550a9b3ffa7630c0df1baef31ee32a)] (by decide) (by decide +kernel)
  exact ⟨521, hp, by decide, hir⟩

private theorem case_93 : Target 93 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 93 3433 0x2f4ed7a4bd40c5b51260490f1815f847071555acbc161073df2a177082704652730596b1df37e5442b56fa4c0cff4206abb2ea85f05777fb5699215658465f34c3d9b2d899a2b619705b684ad90e9b47d7b00fca485818a7cb24b259d5c6d9795b34a87c4a1d501d8512203e802318711e1b9cdc7b8f6812c23a1f7eb2155cd719148628d3f1022 0x13cf909d908fed23130f044145b73b54fab8800a501f6f21ce8a084c85453a8216d07d1555d8d081928e8df611611d36f5fff4b6821dfee11372445575734d412b1c1d9998ceb2a1f2cf5c63cbada4716cd4727899e7655e8d61ca11ab6a711b3766fac82af05cb5578cb69d742b53db14790f2d71d9db00c92e1e15acbd06c7450060d384800e032a [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (6, 6), (11, 12), (23, 23), (12, 12), (23, 24), (46, 47), (2, 2), (3, 4), (4, 4), (7, 8), (8, 8), (15, 16)] [(3, 0x131a1533ce5203da9ce06aff2ea4b55c96bdd33b711bbaffec36977f05697cd4df44e11cb9375e486b2665f9b6711b4431c19979e2403b71ac502f4fda59640bbc7c2884e69d3f95098566b81fc0f6be4c2ed2c0d7d169bfa29074b42befe1aac89c8f1cc4da4473391aba27e02a87d28b8c54bdbf89dc134a0b7951e9e917740236e6d21d2a683d9), (31, 0xa1947f07b64afa559f2374eec0d1559fb8dcd380aa4c50507982ddcc37a8356e8c105d4362988ab8cb70655a87e3a9a2b15041f03a4856d4140444033ce237eacd26f27fb9ad0eea27df781816a611c2172201ffd28bbaeae919adaeebdfb9b1c95e7edc3b1df7eae01eb3edada2edf05fa83014eeadb5fe85878af9f484ced9a45da69cfb2d96107)] (by decide) (by decide +kernel)
  exact ⟨3433, hp, by decide, hir⟩

private theorem case_94 : Target 94 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 94 419 0x8a286d451ad4c77c6f4d822a792f15ad58ff594f7bdd001a2d07c88cd2cc517b30552395a9dc9486e8c1da69747c47cd79c1845d5ce201265b0aab1fa138ead05c0052fcaecdfcc73eb5e0813986e1018440ab3a8cb786120f40b35240029531a871a3a26ed 0x706415cc29ffc4c668471398f18e6f4e2804f154c89aba275c029080d442f0fc412dbce09078fe75ba0c301c46fc4a7e351cb72bbb5d35c0568c34a36695287deb93ff27790477966fc6656ab5f3dcf8b18919eb0be7a1ce3623a81f76d1fd84630a69a4e61c6 [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (6, 6), (11, 12), (12, 12), (23, 24), (47, 47)] [(2, 0x20acbdd91c1d581eab7e19431c65db202c1be748bcc6d0d5c2c2c96605aa4e45a6e26f724ef44de53f7d12a66f0a35ee6857195d034b7bb46230a5e6aa330a5151657e8075982b88f0e54ce04d7e1d03de912018bc40cf18c30e794b6ecf8aad6f5ae9570f71f), (47, 0x6716e8d7b40565821e2d7b5713dbdc657767eb0a2fc85791ac588cad784126e043cd11a75b822f331eff735b5533bf0694bcc3ba01671151d4cb2af0db65cf378ec1f9a0ad68ca5e7316b51cbe91f3731a1a5edc68cf2da82755e4ebe63d9faba7f2b552f14f9)] (by decide) (by decide +kernel)
  exact ⟨419, hp, by decide, hir⟩

private theorem case_95 : Target 95 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 95 383 0xc742eb6a26721c3cbfd03d939d8475f37de28381af9a177f5c7420187fd93fb1154087f2a3a9c0790cfe9bf3c6aebdf28007a3b6eac85146f27b4399bc5d6304295f9facf43cc486d59b84387bebbed129b715615dc7fa6c9013cf2e771f1f6de2cdf1fa9a 0x941695ac1a71d8b072c7d90fee114ec8ae73c544e167943c8640434298e3a33f323dc25154e5837e4ea8712eaf5ea088142c5766b91a6eb76d32ba74bf0e46013c18f11bb587ae33f61c14f4586745d3e4c11b64b05d0996173b839e9ace48926098876bbb9c [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (6, 6), (11, 12), (12, 12), (23, 24), (24, 24), (47, 48), (2, 2), (4, 5), (5, 5), (9, 10)] [(5, 0x63a5b6f989bac61fb1696bdb66911aa348916e559f2a55d293f40f2a1c6cfc8a30b21bc90e74d1f049d248c667810a50b022c20bba9416126ebab4b03ee838f78a07d06330a5c8c83c06183c85155da024acfc61393f549030b4584d51b924cd518110afdd26), (19, 0x77c2f4c3eac6e97ff6f927531baf8eb3dee95f7ec3d4645d7fd8cede4d272a29a5d2bac35cfc1f25bdef64058a8ba37ecf413de02b67542f2091b7e7e4d85418384f7fbf4ddd69245e2aee66bcf3188ab9de0f9a0a41a5d6b7e5ff326d378acbf0d56bdc723e)] (by decide) (by decide +kernel)
  exact ⟨383, hp, by decide, hir⟩

private theorem case_96 : Target 96 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 96 2579 0x306af354179f5b19d5480f6daed161748aa50cbe023e0500c7fe91eda2bda36554787dfbdc25d73d881d3132fa09ba589677eb192738bf8466781d83189182bd450e1b538a8fc6678b1862d027f30676a37474ccf75679426ba2a514c83cf6c8a57314fd04ef32c710d0da3128624d5329e83389827ef568e86b0f4ea318bdf0eb09515d574b09 0xf3a63d3157333d1175a20f5dc306ff3bb79d355c79120354ca07ae4e59b36acccd3a367c6bfd0c3e98e5cf945274b52aec17e2950ae67f0ddba84b8337058de59494b2f8c28b3b23cb6c7f653ab60773fd1f27630db11a16189ecc77b68b3ef39fe48ed29309742b4fcb380f2a517cd512979a3b5ac012223cbfdb2717f4b8755ead5a581bcc3353 [(1, 1), (1, 2), (3, 3), (6, 6), (12, 12), (24, 24), (48, 48), (2, 2), (4, 4), (8, 8), (16, 16)] [(2, 0xe02a5d9e612d50d97bd99dbacdd181e80fc3902f51ce473041600f3cad7d6646a7adc64c4b0bbe2bd6c1bdd7ee56364cf7a68c1da45a92ae3cfcd8e58fc60c9fe60b77f0bdc323b90e0743d59445ccb74bd56313385f977a379b5cad58e9d86cb0a63081e9bd384ee3d17105b89ded35629625ffabab0e791f90d72012ece30b19990b9c538cf929), (3, 0x581e76fc9ed40dfebc222787c50b171432d51b530bcca33d76d2402beb0d9075d32b834efd9f655ad3438587d2e1367208135f13f3d4fa36b74b4344477dc108ccea18f30314cb50e4333ab6e0ba6b54600672c568a6e7ca5dfcac90a3621d0b2824e652466c4260944726593b90562584e8973c869e5585f1890f29267721c3bcfaa6cd935d1e6e)] (by decide) (by decide +kernel)
  exact ⟨2579, hp, by decide, hir⟩

private theorem case_97 : Target 97 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 97 43 0x3ece5b6b1280e3ddcc81f0f10d5001be1c4812e6fc874962dbf31597e4ba50fc71626f262e5c208c23fe5c82b3fa51ac28ce1d056c99678fc8508653b26ebea0714 0x4fad9597e32721c1f226bd976fb294d16bd4e97411ed28fa9e054a9e1aeffd00df908686382f4eb971fc5e60f009d72742125fa9646bfcb666d82e374a3e5233a9dd [(1, 1), (1, 2), (3, 3), (6, 6), (12, 12), (24, 24), (2, 2), (3, 4), (6, 7), (12, 13), (24, 25), (48, 49)] [(97, 0x1c08b48f3cbe5b211ed78ad61b055c84dd8152ade3bc7f81be7ba10532c728eb962dedc22467060ac2575e42669c77cae76aad95170a406c7ceb7de3849daef8cbeb)] (by decide) (by decide +kernel)
  exact ⟨43, hp, by decide, hir⟩

private theorem case_98 : Target 98 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 98 97 0x251e57f0e2b4172ca0d9b92d699a41dda9a770d8523b88c5e84f44a11d3a0acf7de09950773a4b468e370782aeaec372e8548ef7437644ad55494030ace1a8ba067ed3911e0365d642fbb3f48e5a463bc 0x6daa792e86204d772aa77b88056e515bca9462d5a884ee5c7cb54fb47ea22da83d72f954a2ea0e7bbc6fa54ecd8ecb9c4eb7c0fd29632f34c62e7ba449c3079edcef8d4edad0fac84b91de42b3a09a8ff6 [(1, 1), (1, 2), (3, 3), (6, 6), (12, 12), (2, 2), (3, 4), (6, 7), (12, 13), (24, 25), (49, 49), (7, 7)] [(2, 0x3d3c7b337980c39ac7d9c7a920fd7827a38f20781d5a49428d2fc5ec682882c77a61c411919854be96bcb87cb6f8e37c5d28f8d40166c9db8de8395a18df60e6b97cc0653adbb292865be149c462aa2cab), (7, 0x6d0e6a5d500fb4cb5021f116a8e5b50b3a37e3787235546264c0985350048d003041a832f6114a3f8acdc09a01a2269d301fedfd0e149e904717fefb086a94952d9c064a6f7d3739376772bcd146247435)] (by decide) (by decide +kernel)
  exact ⟨97, hp, by decide, hir⟩

private theorem case_99 : Target 99 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 99 2111 0x9bec4b672047d4d7dddde413d0aeeea1d00853b318d8876301af982538293eda28b277307c8b765fbcc3360c2a30ca19dd396439f234c8742d69c95b437288af12947978f59f95a6f38b8ee7050e6bc209d7eb02a24a3886628990ace5f132e66464b22dfdc2e84d5465055c85e2ddb2346b8855f86b461075c2830064d22afee18e8a6d0314de2 0x2821e01ae7a8470365f1a4a02e2c8b744e45adb387f0117f88367291d57dfd60762e8f3058d1495067b9aa49fd570a243b8422250c9a53388ceaa1ed0e03bed0202ff652adfd485e0be974d00f67a14418138931214a62471762ae59b098b51e1b3f985004ea1e4b2a2b8fe86ce5aac459734d997fde3e4013add34f5bbaec06ae3687edfc8e88afbb [(1, 1), (1, 2), (3, 3), (6, 6), (12, 12), (2, 2), (3, 4), (6, 7), (12, 13), (24, 25), (25, 25), (49, 50), (4, 4), (8, 8), (2, 3), (4, 5), (8, 9), (16, 17)] [(3, 0xbd4222d3fb81bdd861498b85f9dae6bd27278a37a0a0023b46bbec7f629db40d4195fd741f2533fc9522cab5754cea10a110b1b61f9c64aa277adae06ea85c98415c8fd0e847d3165921bf0322436301c26fd8493e17617196a6ae1c3ed131647d17f01db4d36ff3cafbae7fd41e8d23867c7de0c9a3668aa70fd9e8c0a94c5fd1db199992ec95333), (11, 0x1001747984b62a188589897f9ecddf8d9b7f614efd27db2ece00f22deb1364bd984f8b7d1bdcc8b39b53eb760de4a1025d401d8d4faa9c84b108301f675ee49b6c156523f3aeb1ac7b156e73d4801edd24f05f1f7d3e8383188e8c0d4f78d715a6330d4b96092a1430c283bc06f81bd513e3e5809c1b7ed432e86ad165b8f2e0de60c94e9b05b9e809)] (by decide) (by decide +kernel)
  exact ⟨2111, hp, by decide, hir⟩

private theorem case_100 : Target 100 := by
  obtain ⟨hp, hir⟩ := irreducible_of_cert 100 263 0x1d10c625bd97b4f356ebb56502fdda27c53112e610807e8064cfa8a28755d5e9da1843aea612f410e7c32e6e64cdb45531a0c6ce7dc43a6be2b4d921b6abbc4fdc20c011a8607b4c392ba24eb0f46f049de629ca2d1bfa104392b2db5450f593f551e2f5 0xeca04afe70d261e5df7614c861f7a159dbafc292526d1143ac4175310ae4335578a0db1107e29c122ea7f53d7d42de7aa3553c03e044668e3001875e7abcfd4c3a9bb5eda77d0d1ca1e7ca17c77a9ec2db349a9be3ee72187634f3e7c52df82f8ec4c8419 [(1, 1), (1, 2), (3, 3), (6, 6), (2, 2), (3, 4), (6, 7), (12, 13), (25, 25), (50, 50), (2, 3), (5, 5), (10, 10)] [(2, 0x54661cf41ce66cab0a600894f2f9c2c85f9d142d6db7bda5d0d57abce43aa52a73aa666a42fba6f9067dd7e64f1ccdeb6d3928b688e50e0a33d8f2c384511a309a392bc1c833e1f820d5f0685f821754885680e64fd8c96d9952c5a7031036f7576e67231), (5, 0x750b9a8a3e545b5959170d84e939ae83b1f93cd6409d4e2cefc0f63ff3e4ebc4477ebc08367916693a1818576b034d23a3de4e893c2e68beab322d6a2eeaa93bd589e0e312831e9a0dabfb5f9606007d02d0c6eb07fee2e91169aa807e4e0a3d38c72a434)] (by decide) (by decide +kernel)
  exact ⟨263, hp, by decide, hir⟩

end PrimeCoefficientIrreducibility

open PrimeCoefficientIrreducibility

theorem OMA.solution : OMA.R_oeis_a224480_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48
  · exact case_49
  · exact case_50
  · exact case_51
  · exact case_52
  · exact case_53
  · exact case_54
  · exact case_55
  · exact case_56
  · exact case_57
  · exact case_58
  · exact case_59
  · exact case_60
  · exact case_61
  · exact case_62
  · exact case_63
  · exact case_64
  · exact case_65
  · exact case_66
  · exact case_67
  · exact case_68
  · exact case_69
  · exact case_70
  · exact case_71
  · exact case_72
  · exact case_73
  · exact case_74
  · exact case_75
  · exact case_76
  · exact case_77
  · exact case_78
  · exact case_79
  · exact case_80
  · exact case_81
  · exact case_82
  · exact case_83
  · exact case_84
  · exact case_85
  · exact case_86
  · exact case_87
  · exact case_88
  · exact case_89
  · exact case_90
  · exact case_91
  · exact case_92
  · exact case_93
  · exact case_94
  · exact case_95
  · exact case_96
  · exact case_97
  · exact case_98
  · exact case_99
  · exact case_100
