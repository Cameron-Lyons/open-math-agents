import OMAReductions.R_oeis_a238506_R1

-- Credit: @Cameron-Lyons
/-! For every n from 2 through 100 select an index i and a prime in the four
primorial expressions defining A238506. The OEIS entry and Lei Zhou's b-file
record numerical data through 500. Here each rank in the prime table, each signed
primorial expression and each primality certificate are checked in the kernel.
The elliptic curve verifier follows @KoaOkano's merged A231577 formalization.
The elliptic certificates were generated with PARI/GP.
Source: https://oeis.org/A238506. -/

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP



namespace PartialOrderPrime

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega


def test (N b : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) &&
  (pmf (Nat.size F + 1) b F N == 1) &&
  L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)

theorem sound {N b : ℕ} {L : List (ℕ × ℕ)} (h : test N b L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : N.Prime := by
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  change (decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) && (pmf (Nat.size F+1) b F N == 1) &&
    L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,pmf_eq] at h
  obtain ⟨⟨⟨hN,hF,hsize⟩,hpow⟩,hfac⟩ := h
  by_contra hcomp
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ N := Nat.minFac_dvd _
  have hn0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have reduce (v : ℕ) : ((v % N : ℕ) : ZMod r) = (v : ZMod r) := by
    have he := Nat.mod_add_div v N
    have he' := congrArg (fun x : ℕ => (x : ZMod r)) he
    simpa only [Nat.cast_add,Nat.cast_mul,hn0,zero_mul,add_zero] using he'
  have hpw : (b : ZMod r)^F = 1 := by
    rw [← Nat.cast_pow,← reduce,hpow,Nat.cast_one]
  have hne : (b : ZMod r) ≠ 0 := by
    intro he;rw [he,zero_pow hF.ne'] at hpw;exact zero_ne_one hpw
  have hor : orderOf (b : ZMod r) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hpw
    intro q hq hqd he
    obtain ⟨v,hv,hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have hqx : q=x.1 := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    let z := b^(F/x.1)%N
    have hz : (z : ZMod r) = 1 := by dsimp [z];rw [reduce,Nat.cast_pow];exact he
    have hd' : r ∣ z+N-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,hz,hn0];ring
    have hh := Nat.dvd_gcd hd' hd
    change r ∣ Nat.gcd (b^(F/x.1)%N+N-1) N at hh
    rw [hfac x hx] at hh
    exact hr.not_dvd_one hh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hor] at hdiv
  have hlt := Nat.le_of_dvd (by have := hr.two_le;omega : 0 < r-1) hdiv
  have hsq : r^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have hh : F < r := by omega
  have hh' : F^2 < r^2 := Nat.pow_lt_pow_left hh (by decide)
  omega

end PartialOrderPrime

namespace OMA.SequencePrimeData

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock0 : Nat.Prime 0x3bedf ∧ Nat.Prime 0xfe255 ∧ Nat.Prime 0x1bf7f0d ∧ Nat.Prime 0x272a0cb ∧ Nat.Prime 0x579197 ∧ Nat.Prime 0xcc2447d5 ∧ Nat.Prime 0x176c89ebb3 ∧ Nat.Prime 0x12e25112db := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert29c85a0994d47 : Nat.Prime 0x5fe3 := by norm_num
  have certf7f412fa62ccf : Nat.Prime 0x3bedf := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (5,1), (24547,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert29c85a0994d47
  have cert535fa30d7e25d : Nat.Prime 0x17 := by norm_num
  have certeb1e33e8a81b6 : Nat.Prime 0x1f := by norm_num
  have cert96061e92f58e4 : Nat.Prime 0x49 := by norm_num
  have certa0777662ea91c : Nat.Prime 0xfe255 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (5,1), (23,1), (31,1), (73,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert535fa30d7e25d | exact certeb1e33e8a81b6 | exact cert96061e92f58e4
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have cert6c658ee83fb7e : Nat.Prime 0x71 := by norm_num
  have cert446f05a450007 : Nat.Prime 0x1bf7f0d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (7,1), (13,1), (23,1), (31,1), (113,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert3fdba35f04dc8 | exact cert535fa30d7e25d | exact certeb1e33e8a81b6 | exact cert6c658ee83fb7e
  have cert92c5fd0421c1d : Nat.Prime 0x2c5 := by norm_num
  have certc0d47654a459b : Nat.Prime 0x7121 := by norm_num
  have certf0acd26a23f53 : Nat.Prime 0x272a0cb := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (709,1), (28961,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert92c5fd0421c1d | exact certc0d47654a459b
  have certb1a4664c661be : Nat.Prime 0x4253 := by norm_num
  have cert41d1a8407af2a : Nat.Prime 0x579197 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (13,2), (16979,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert3fdba35f04dc8 | exact certb1a4664c661be
  have cert2858dcd1057d3 : Nat.Prime 0x35 := by norm_num
  have cert589e079a30fc0 : Nat.Prime 0x8cdd := by norm_num
  have cert817acd3852b62 : Nat.Prime 0xf682c1 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,6), (7,1), (36061,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert589e079a30fc0
  have cert3f73a97b91ebf : Nat.Prime 0xcc2447d5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (53,1), (16155329,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert2858dcd1057d3 | exact cert817acd3852b62
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have cert16dc368a89b42 : Nat.Prime 0x65 := by norm_num
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have cert7dca45c32eb83 : Nat.Prime 0xd2b := by norm_num
  have cert695a553ae18a3 : Nat.Prime 0xbba4d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (19,1), (3371,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert9400f1b21cb52 | exact cert7dca45c32eb83
  have certa555a1fee9787 : Nat.Prime 0x25040309 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,3), (101,1), (768589,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert16dc368a89b42 | exact cert695a553ae18a3
  have cert975173e10a242 : Nat.Prime 0x176c89ebb3 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,4), (621019913,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certa555a1fee9787
  have cert4523540f1504c : Nat.Prime 0x11 := by norm_num
  have cert9df82ff1547bd : Nat.Prime 0x12cd := by norm_num
  have certa33b9df1b504c : Nat.Prime 0x1583 := by norm_num
  have certae61626ac7598 : Nat.Prime 0x2855b := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (5,1), (5507,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact certa33b9df1b504c
  have cert66ce726509d53 : Nat.Prime 0x12e25112db := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (3,1), (17,1), (4813,1), (165211,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4523540f1504c | exact cert9df82ff1547bd | exact certae61626ac7598
  exact ⟨certf7f412fa62ccf, certa0777662ea91c, cert446f05a450007, certf0acd26a23f53, cert41d1a8407af2a, cert3f73a97b91ebf, cert975173e10a242, cert66ce726509d53⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock8 : Nat.Prime 0x5976a3ca89 ∧ Nat.Prime 0x172c4734093 ∧ Nat.Prime 0x4b218b26edc5 ∧ Nat.Prime 0x18e77977a4035 ∧ Nat.Prime 0x157dfaa05c7ea9 ∧ Nat.Prime 0x886fbfabc7854bf ∧ Nat.Prime 0x33199f08eebfe93 ∧ Nat.Prime 0x6c5682d2cd960c3f := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have cert535fa30d7e25d : Nat.Prime 0x17 := by norm_num
  have cert0fd42b3f73c44 : Nat.Prime 0x6d := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have cert3d914f9348c9c : Nat.Prime 0x29 := by norm_num
  have cert3e1e967e9b793 : Nat.Prime 0x3b := by norm_num
  have cert34ab97737d20a : Nat.Prime 0x6171f1 := by
    apply PartialOrderPrime.sound (b:=21) (L:=[(2,4), (3,1), (5,1), (11,1), (41,1), (59,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert3d914f9348c9c | exact cert3e1e967e9b793
  have certb20e84745fbf5 : Nat.Prime 0x5976a3ca89 := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,3), (3,1), (23,1), (109,1), (6386161,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert535fa30d7e25d | exact cert0fd42b3f73c44 | exact cert34ab97737d20a
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have cert8d27ba37c5d81 : Nat.Prime 0x8b := by norm_num
  have cert7182dd431b5c8 : Nat.Prime 0x1f7 := by norm_num
  have certf59699ce35cb8 : Nat.Prime 0x4e0b := by norm_num
  have certbc6f74215745e : Nat.Prime 0x3dcb688ac3 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,1), (5,1), (19,1), (139,1), (503,1), (19979,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert9400f1b21cb52 | exact cert8d27ba37c5d81 | exact cert7182dd431b5c8 | exact certf59699ce35cb8
  have cert8c21710df160e : Nat.Prime 0x172c4734093 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (265405631171,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certbc6f74215745e
  have cert4523540f1504c : Nat.Prime 0x11 := by norm_num
  have certccb2a502fb9fe : Nat.Prime 0x30cb := by norm_num
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have certab16ce326c754 : Nat.Prime 0x33b := by norm_num
  have cert53f60c00e16d3 : Nat.Prime 0x1eeaa7 := by
    apply PartialOrderPrime.sound (b:=17) (L:=[(2,1), (5,2), (7,2), (827,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact certab16ce326c754
  have certf6b2b5fdd77a5 : Nat.Prime 0x12c862c9bb71 := by
    apply PartialOrderPrime.sound (b:=10) (L:=[(2,4), (3,1), (17,1), (12491,1), (2026151,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4523540f1504c | exact certccb2a502fb9fe | exact cert53f60c00e16d3
  have cert2b22cc2825f35 : Nat.Prime 0x4b218b26edc5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (20651860147057,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact certf6b2b5fdd77a5
  have cert7a61b53701bef : Nat.Prime 0x25 := by norm_num
  have cert8012472a35fd4 : Nat.Prime 0x611 := by norm_num
  have cert28055f3df1074 : Nat.Prime 0x3f85f := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,1), (3,2), (5,1), (7,2), (59,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert3e1e967e9b793
  have cert2c47faf21920a : Nat.Prime 0x2134a1f4daaf := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (11,1), (37,2), (1553,1), (260191,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4fc82b26aecb4 | exact cert7a61b53701bef | exact cert8012472a35fd4 | exact cert28055f3df1074
  have certd96d28900387d : Nat.Prime 0x18e77977a4035 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,1), (36509939194543,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert2c47faf21920a
  have cert05ada863a4cf9 : Nat.Prime 0x95 := by norm_num
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have certcd70bea023f75 : Nat.Prime 0x59 := by norm_num
  have cert864995ea35b82 : Nat.Prime 0x3e5 := by norm_num
  have certc1b4f8de804cb : Nat.Prime 0x1993 := by norm_num
  have certeab61d2f0f0ff : Nat.Prime 0x2cc15 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (7,1), (6547,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact certc1b4f8de804cb
  have cert31074d74429c4 : Nat.Prime 0xc4f05835b5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (13,1), (89,1), (997,1), (183317,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert3fdba35f04dc8 | exact certcd70bea023f75 | exact cert864995ea35b82 | exact certeab61d2f0f0ff
  have cert5dd9708fe803d : Nat.Prime 0x189e0b06b6b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (845845902773,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert31074d74429c4
  have certa6b831c2aa62d : Nat.Prime 0x157dfaa05c7ea9 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,3), (3,1), (149,1), (1691691805547,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert05ada863a4cf9 | exact cert5dd9708fe803d
  have cert27d719c754aac : Nat.Prime 0x115 := by norm_num
  have cert23ed5d9b3c1e3 : Nat.Prime 0x137b := by norm_num
  have certa20c25627ed7b : Nat.Prime 0xbb9 := by norm_num
  have certb03b48ed1ff36 : Nat.Prime 0x1a605 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,2), (3001,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certa20c25627ed7b
  have certa4bc744b64ccf : Nat.Prime 0x69815 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (108037,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact certb03b48ed1ff36
  have certb50d427a71ef5 : Nat.Prime 0x397 := by norm_num
  have cert9084669755f37 : Nat.Prime 0x19211 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,4), (7,1), (919,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact certb50d427a71ef5
  have cert1c6b09cc81873 : Nat.Prime 0x886fbfabc7854bf := by
    apply PartialOrderPrime.sound (b:=19) (L:=[(2,1), (5,1), (277,1), (4987,1), (432149,1), (102929,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert27d719c754aac | exact cert23ed5d9b3c1e3 | exact certa4bc744b64ccf | exact cert9084669755f37
  have cert922c7954216cc : Nat.Prime 0x7f := by norm_num
  have cert48af26beb80f0 : Nat.Prime 0x653 := by norm_num
  have cert3730dc7fb03c7 : Nat.Prime 0x2d0f7 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (19,1), (1619,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert9400f1b21cb52 | exact cert48af26beb80f0
  have certe922a9e73b665 : Nat.Prime 0x2285 := by norm_num
  have certc478758ab8bcf : Nat.Prime 0x9aff := by norm_num
  have cert042f7c6a73921 : Nat.Prime 0x29ccc8f7 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (8837,1), (39679,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certe922a9e73b665 | exact certc478758ab8bcf
  have certa354c4474c31b : Nat.Prime 0x33199f08eebfe93 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (7,1), (127,1), (184567,1), (701286647,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert922c7954216cc | exact cert3730dc7fb03c7 | exact cert042f7c6a73921
  have cert62d76ee39cffd : Nat.Prime 0x448f := by norm_num
  have certf553f129ca8e9 : Nat.Prime 0x2b627f := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,4), (17551,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert62d76ee39cffd
  have cert44cb730c42048 : Nat.Prime 0x2b := by norm_num
  have cert749fc650cacb0 : Nat.Prime 0xf1 := by norm_num
  have cert7f2253d7e228b : Nat.Prime 0x47 := by norm_num
  have cert85ea151b8c5b5 : Nat.Prime 0x269 := by norm_num
  have cert5c19bd1cc08ac : Nat.Prime 0x2ac7d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (71,1), (617,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7f2253d7e228b | exact cert85ea151b8c5b5
  have cert0119c744a800a : Nat.Prime 0xf387ea21d := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,2), (43,1), (241,1), (175229,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert44cb730c42048 | exact cert749fc650cacb0 | exact cert5c19bd1cc08ac
  have certb391d1d086ae3 : Nat.Prime 0x6c5682d2cd960c3f := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (7,1), (2843263,1), (65372332573,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact certf553f129ca8e9 | exact cert0119c744a800a
  exact ⟨certb20e84745fbf5, cert8c21710df160e, cert2b22cc2825f35, certd96d28900387d, certa6b831c2aa62d, cert1c6b09cc81873, certa354c4474c31b, certb391d1d086ae3⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock16 : Nat.Prime 0x1bcee63edd046b87 ∧ Nat.Prime 0x29a9fa51cec25e3167 ∧ Nat.Prime 0x373d1b37765f48f49de6d ∧ Nat.Prime 0xd6db134605e1164110d ∧ Nat.Prime 0x203bcb724916c9f9bbf7 ∧ Nat.Prime 0x613e2dcd986dd7f55ec11 ∧ Nat.Prime 0x1ce4c29a7447e828fff0063 ∧ Nat.Prime 0x41d053d82bba3cf23aca02f1 := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have certd4e33e2934280 : Nat.Prime 0x251 := by norm_num
  have certe8557282e35cc : Nat.Prime 0x1b91 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have cert35135aaa6cc23 : Nat.Prime 0x1d := by norm_num
  have certc8852d24a1532 : Nat.Prime 0x118a3 := by norm_num
  have cert931d3f9cc0eb3 : Nat.Prime 0x38a0a3f9 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,3), (3,1), (19,1), (29,1), (71843,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert9400f1b21cb52 | exact cert35135aaa6cc23 | exact certc8852d24a1532
  have certe21f1c6e25f86 : Nat.Prime 0x7f6970f05 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,2), (950051833,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert931d3f9cc0eb3
  have cert2d440caaad26d : Nat.Prime 0x1bcee63edd046b87 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (7,1), (593,1), (7057,1), (34201865989,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact certd4e33e2934280 | exact certe8557282e35cc | exact certe21f1c6e25f86
  have cert20e9c64c05a54 : Nat.Prime 0x137 := by norm_num
  have cert7f3ee9fe1fbf4 : Nat.Prime 0x347 := by norm_num
  have certe53b046a46e54 : Nat.Prime 0x4be5 := by norm_num
  have cert7ee9b7e39cc9d : Nat.Prime 0xe2a0d91bd := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (311,1), (839,1), (19429,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert20e9c64c05a54 | exact cert7f3ee9fe1fbf4 | exact certe53b046a46e54
  have cert14778bfa969b3 : Nat.Prime 0x5353f4a391be74ced := Hex.ECPP.compact_sound _ 0x0 0x41de8d092bbf6498b 0x4b2c00fc06b1a58be _ cert7ee9b7e39cc9d (by decide +kernel)
  have certe6aa4f23eeaea : Nat.Prime 0x29a9fa51cec25e3167 := Hex.ECPP.compact_sound _ 0x29a9fa51cebf49cdc4 0x13987344752baa5650 0xdf1fea145f89682e6 _ cert14778bfa969b3 (by decide +kernel)
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have certe0850a775c17a : Nat.Prime 0x11b := by norm_num
  have certced6f3c05e1df : Nat.Prime 0x6fd := by norm_num
  have certeb1e33e8a81b6 : Nat.Prime 0x1f := by norm_num
  have cert05ada863a4cf9 : Nat.Prime 0x95 := by norm_num
  have certaaf01d71b55e5 : Nat.Prime 0x1b1 := by norm_num
  have certa3e418b2b3d87 : Nat.Prime 0x22552e7 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,2), (31,1), (149,1), (433,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certeb1e33e8a81b6 | exact cert05ada863a4cf9 | exact certaaf01d71b55e5
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert31489056e0916 : Nat.Prime 0x2f := by norm_num
  have cert895ea7bfb9e6d : Nat.Prime 0xd8d := by norm_num
  have certf299fe3788668 : Nat.Prime 0x1ddaa5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (47,1), (3469,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert31489056e0916 | exact cert895ea7bfb9e6d
  have cert74b349fd075d4 : Nat.Prime 0x16284677 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (5,1), (19,1), (1956517,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert9400f1b21cb52 | exact certf299fe3788668
  have cert4950be47056d9 : Nat.Prime 0x2c508cef := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (371738231,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert74b349fd075d4
  have cert7710fa412795d : Nat.Prime 0x373d1b37765f48f49de6d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (7,1), (11,1), (283,1), (1789,1), (36000487,1), (743476463,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert4fc82b26aecb4 | exact certe0850a775c17a | exact certced6f3c05e1df | exact certa3e418b2b3d87 | exact cert4950be47056d9
  have cert56f4da26ed956 : Nat.Prime 0xdf := by norm_num
  have cert1b5a245cf5790 : Nat.Prime 0xd1f := by norm_num
  have certdab15bfaaf1e9 : Nat.Prime 0x89c59 := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,3), (3,1), (7,1), (3359,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert1b5a245cf5790
  have cert1a055cb7bab1b : Nat.Prime 0x19902839 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,3), (5,1), (19,1), (564313,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert9400f1b21cb52 | exact certdab15bfaaf1e9
  have cert42153b1a5616a : Nat.Prime 0x4cb078ab1 := by
    apply PartialOrderPrime.sound (b:=13) (L:=[(2,4), (3,1), (428877881,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert1a055cb7bab1b
  have cert036bff533698d : Nat.Prime 0xc8692b5708d1 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,4), (3,1), (223,1), (20586138289,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert56f4da26ed956 | exact cert42153b1a5616a
  have certdb791e081b56e : Nat.Prime 0xd6db134605e1164110d := Hex.ECPP.compact_sound _ 0x0 0xa8926a581dfd2f9e711 0x85dfce99fb961ddef1d _ cert036bff533698d (by decide +kernel)
  have cert4523540f1504c : Nat.Prime 0x11 := by norm_num
  have cert2858dcd1057d3 : Nat.Prime 0x35 := by norm_num
  have cert922c7954216cc : Nat.Prime 0x7f := by norm_num
  have certa09a0c73497ea : Nat.Prime 0x30e375 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (7,1), (17,1), (53,1), (127,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert4523540f1504c | exact cert2858dcd1057d3 | exact cert922c7954216cc
  have cert9eeb2db4e9d2c : Nat.Prime 0x16459f2d3 := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,1), (3,1), (311,1), (3203957,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert20e9c64c05a54 | exact certa09a0c73497ea
  have certb712e6a554cdd : Nat.Prime 0xc65c11aa739 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,3), (3,1), (5,1), (19,1), (5978583763,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert9400f1b21cb52 | exact cert9eeb2db4e9d2c
  have cert5c66754c5987a : Nat.Prime 0x203bcb724916c9f9bbf7 := Hex.ECPP.compact_sound _ 0x0 0xbb3d4994ad31883281 0x83bfc4347b173a7dc78 _ certb712e6a554cdd (by decide +kernel)
  have cert82a93b152b275 : Nat.Prime 0x24b := by norm_num
  have cert3d914f9348c9c : Nat.Prime 0x29 := by norm_num
  have cert8fab5b1e7ef4a : Nat.Prime 0x28d5 := by norm_num
  have cert30b79f377dfd0 : Nat.Prime 0x5b8d97 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (7,1), (41,1), (10453,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert3d914f9348c9c | exact cert8fab5b1e7ef4a
  have cert3dff1db683f04 : Nat.Prime 0x32116e95 := by
    apply PartialOrderPrime.sound (b:=13) (L:=[(2,2), (5,1), (7,1), (6000023,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert30b79f377dfd0
  have cert4f0aa5d9a21dc : Nat.Prime 0x2b0d3d35dea1 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,5), (3,1), (587,1), (840003221,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert82a93b152b275 | exact cert3dff1db683f04
  have cert8d8ce9496415a : Nat.Prime 0x613e2dcd986dd7f55ec11 := Hex.ECPP.compact_sound _ 0x1 0x51bab737e07b562450bdd 0x3f4c2dd4843055f569bf _ cert4f0aa5d9a21dc (by decide +kernel)
  have cert1b24dda766f3b : Nat.Prime 0x975b := by norm_num
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have cert44cb730c42048 : Nat.Prime 0x2b := by norm_num
  have cert22cdd352056c4 : Nat.Prime 0x359 := by norm_num
  have cert431f8094af179 : Nat.Prime 0xf769a9 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,3), (5,1), (11,1), (43,1), (857,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert44cb730c42048 | exact cert22cdd352056c4
  have cert895f9ff13752f : Nat.Prime 0x2031efcdd1 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,4), (13,1), (41,1), (16214441,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert3fdba35f04dc8 | exact cert3d914f9348c9c | exact cert431f8094af179
  have cert8bbb6969a243e : Nat.Prime 0x23b0af9ef4528cb := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (5,1), (38747,1), (138276752849,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert1b24dda766f3b | exact cert895f9ff13752f
  have cert7ac1dcdfb87dd : Nat.Prime 0x1ce4c29a7447e828fff0063 := Hex.ECPP.compact_sound _ 0x0 0x157d4b0ae52333507952ae2 0x19fe195257de2939fd9dc80 _ cert8bbb6969a243e (by decide +kernel)
  have cert352a4f7504464 : Nat.Prime 0xa67 := by norm_num
  have cert72ba187b05e70 : Nat.Prime 0x15d := by norm_num
  have certda3e36c726f11 : Nat.Prime 0x79b7 := by norm_num
  have certb15f930a97023 : Nat.Prime 0xbaac4a61 := by
    apply PartialOrderPrime.sound (b:=14) (L:=[(2,5), (3,2), (349,1), (31159,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert72ba187b05e70 | exact certda3e36c726f11
  have cert667fd30e8e83c : Nat.Prime 0x2d83055a4a2b := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (3,1), (2663,1), (3131853409,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert352a4f7504464 | exact certb15f930a97023
  have certfdbd8bfde5948 : Nat.Prime 0x7777ee0d02b0f := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (7,1), (50040753769003,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert667fd30e8e83c
  have certb4cbdcb362c97 : Nat.Prime 0x41d053d82bba3cf23aca02f1 := Hex.ECPP.compact_sound _ 0x0 0x1116220c20fb32e5c61a294d 0x34b1bb4f6f90327da6ba82ba _ certfdbd8bfde5948 (by decide +kernel)
  exact ⟨cert2d440caaad26d, certe6aa4f23eeaea, cert7710fa412795d, certdb791e081b56e, cert5c66754c5987a, cert8d8ce9496415a, cert7ac1dcdfb87dd, certb4cbdcb362c97⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock24 : Nat.Prime 0x43642d3f0c190ec40aa06155 ∧ Nat.Prime 0xaaf42c783df3358a3ab76a1f ∧ Nat.Prime 0x1289da00ff7d7307f16839a1f3 ∧ Nat.Prime 0x10139703805d1b066ab97710c75 ∧ Nat.Prime 0x249f7f952b02bca7aa6ba05f7cb81 ∧ Nat.Prime 0x245f32747869030a6e4f650ebbe51 ∧ Nat.Prime 0x4fd105a76d0f1961dd870acbdf06d ∧ Nat.Prime 0xf6330dc0d7507f514c23ba9dd6710d := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have cert7182dd431b5c8 : Nat.Prime 0x1f7 := by norm_num
  have cert70260742c2952 : Nat.Prime 0xbf := by norm_num
  have certe0850a775c17a : Nat.Prime 0x11b := by norm_num
  have cert85ea151b8c5b5 : Nat.Prime 0x269 := by norm_num
  have cert1353bc0bb6c9f : Nat.Prime 0xbed590f := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (191,1), (283,1), (617,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert70260742c2952 | exact certe0850a775c17a | exact cert85ea151b8c5b5
  have cert2898c61b3f4b7 : Nat.Prime 0x2fb5643d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (200104207,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert1353bc0bb6c9f
  have certc6ad071baf7e4 : Nat.Prime 0x13c5f3ed7033 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,3), (503,1), (800416829,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7182dd431b5c8 | exact cert2898c61b3f4b7
  have cert5f213a496b645 : Nat.Prime 0x33b4a5f634230aae9 := Hex.ECPP.compact_sound _ 0x0 0x9bc9cf7ffe42625f 0x24ddb18aaa993d9bb _ certc6ad071baf7e4 (by decide +kernel)
  have cert661796cffc563 : Nat.Prime 0x43642d3f0c190ec40aa06155 := Hex.ECPP.compact_sound _ 0x0 0xb73d43c97866a2502b2a296 0x31088dce264aa11aedf6b3e5 _ cert5f213a496b645 (by decide +kernel)
  have cert4523540f1504c : Nat.Prime 0x11 := by norm_num
  have cert3e1e967e9b793 : Nat.Prime 0x3b := by norm_num
  have cert16dc368a89b42 : Nat.Prime 0x65 := by norm_num
  have cert1299981a055da : Nat.Prime 0x78d3 := by norm_num
  have certc40860a9ab2ec : Nat.Prime 0x3a115b592179 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,3), (3,2), (17,1), (59,1), (101,1), (283,1), (30931,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4523540f1504c | exact cert3e1e967e9b793 | exact cert16dc368a89b42 | exact certe0850a775c17a | exact cert1299981a055da
  have cert9225ccd3cad0d : Nat.Prime 0x31a956575d4e86864816d := Hex.ECPP.compact_sound _ 0x0 0x2d7a4396294b15a33152f 0x13624bed7a7b87d9aac68 _ certc40860a9ab2ec (by decide +kernel)
  have cert19818e9c176b9 : Nat.Prime 0xaaf42c783df3358a3ab76a1f := Hex.ECPP.compact_sound _ 0xaaf42c783df3358970976a1f 0x15ba2ee666134150133118c1 0xa66d995e23b127e061c87881 _ cert9225ccd3cad0d (by decide +kernel)
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have cert580811fa95269 : Nat.Prime 0xb5 := by norm_num
  have cert0ecddab3bf18a : Nat.Prime 0x2027 := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert31489056e0916 : Nat.Prime 0x2f := by norm_num
  have cert528b0f3da89fa : Nat.Prime 0xed1 := by norm_num
  have cert47ccd10f1416b : Nat.Prime 0x88028f := by
    apply PartialOrderPrime.sound (b:=22) (L:=[(2,1), (5,2), (47,1), (3793,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert31489056e0916 | exact cert528b0f3da89fa
  have cert7c910b8afd151 : Nat.Prime 0x14eb64beb := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,2), (5,1), (7,1), (8913551,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert47ccd10f1416b
  have cert6efd3a3b19e17 : Nat.Prime 0xb94cd21f0544de7d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (7,1), (19,1), (181,1), (8231,1), (5615537131,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert9400f1b21cb52 | exact cert580811fa95269 | exact cert0ecddab3bf18a | exact cert7c910b8afd151
  have cert690845b9838cb : Nat.Prime 0x1289da00ff7d7307f16839a1f3 := Hex.ECPP.compact_sound _ 0x0 0x86616bb59ce0f205d90783de2 0x9d3fd6690f633dfeab34bf431 _ cert6efd3a3b19e17 (by decide +kernel)
  have cert14ba490ddfef0 : Nat.Prime 0xb939 := by norm_num
  have certfe94789a48da5 : Nat.Prime 0x2069 := by norm_num
  have cert30de682fc01b9 : Nat.Prime 0x28835 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,2), (5,1), (8297,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact certfe94789a48da5
  have cert97d8528c5a147 : Nat.Prime 0x17bcf0f := by
    apply PartialOrderPrime.sound (b:=17) (L:=[(2,1), (3,1), (5,2), (165941,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert30de682fc01b9
  have cert5fea4640379f2 : Nat.Prime 0x670cf31a80b := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,1), (3,1), (47417,1), (24891151,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert14ba490ddfef0 | exact cert97d8528c5a147
  have cert92f11ac70a350 : Nat.Prime 0xee069a46dfc5cb2c621 := Hex.ECPP.compact_sound _ 0x0 0x4100a27ab6b7945e0f3 0x60384ca7afb4e534ff _ cert5fea4640379f2 (by decide +kernel)
  have certfd699e7cef965 : Nat.Prime 0x10139703805d1b066ab97710c75 := Hex.ECPP.compact_sound _ 0xf8423d716c1fbbcc456f74e9d6 0x77d7285b32d111eb95318bbc6e 0xd5038e02983d5904f9f2f5c83a _ cert92f11ac70a350 (by decide +kernel)
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have cert6bc6b0f5d2fdf : Nat.Prime 0x22f7 := by norm_num
  have cert7cb676d571148 : Nat.Prime 0x125 := by norm_num
  have cert0fe39b99b3799 : Nat.Prime 0x427 := by norm_num
  have certc308cfe544bae : Nat.Prime 0x981461 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,5), (293,1), (1063,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7cb676d571148 | exact cert0fe39b99b3799
  have cert7e9abf0b487aa : Nat.Prime 0x13028c3 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (9966689,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact certc308cfe544bae
  have cert1667ab9bbf4e5 : Nat.Prime 0x4bf1e3be4ba5 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,2), (13,1), (8951,1), (19933379,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert3fdba35f04dc8 | exact cert6bc6b0f5d2fdf | exact cert7e9abf0b487aa
  have certe2b09773f260a : Nat.Prime 0x913323c3462513a4ed45 := Hex.ECPP.compact_sound _ 0x913323c3462513a4ed44 0x90db039df827819f1291 0x71487869bbf0ea459f04 _ cert1667ab9bbf4e5 (by decide +kernel)
  have cert2dc76a876d168 : Nat.Prime 0x249f7f952b02bca7aa6ba05f7cb81 := Hex.ECPP.compact_sound _ 0x20c23708fee9f72ee9139d99dfff1 0x13203d6943764b619d9758c9917b5 0x22a032da60fd15472451551b7db46 _ certe2b09773f260a (by decide +kernel)
  have cert1086d35563c49 : Nat.Prime 0x241 := by norm_num
  have cert28096b238fafb : Nat.Prime 0x371 := by norm_num
  have certa20c25627ed7b : Nat.Prime 0xbb9 := by norm_num
  have certbaa46ded4d441 : Nat.Prime 0x9748b9d := by
    apply PartialOrderPrime.sound (b:=14) (L:=[(2,2), (3,1), (5,1), (881,1), (3001,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert28096b238fafb | exact certa20c25627ed7b
  have certb7a57ebfb79cb : Nat.Prime 0x154faeacdd1 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,4), (577,1), (158632861,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert1086d35563c49 | exact certbaa46ded4d441
  have cert4d9284962cb84 : Nat.Prime 0x153be2da065b8c9981 := Hex.ECPP.compact_sound _ 0xef543cbf592237ac5 0x6bc881409d544d3da 0x365b9159d4fede29c _ certb7a57ebfb79cb (by decide +kernel)
  have cert756d48467edca : Nat.Prime 0x7e0721d799f49720589aa1 := Hex.ECPP.compact_sound _ 0x6be271fb368e9028603298 0x54f3e6f78bfcda553f2330 0x3701aa3113e1a8ef1f43ff _ cert4d9284962cb84 (by decide +kernel)
  have cert874e76e383ada : Nat.Prime 0x245f32747869030a6e4f650ebbe51 := Hex.ECPP.compact_sound _ 0x1e0cb9c14d85dc13c16563f7ceafd 0x6eeb96506538b6966df4f76878af 0x21e982030e7db588a9af00d705e26 _ cert756d48467edca (by decide +kernel)
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have cert52a6eb687cd22 : Nat.Prime 0x4cf := by norm_num
  have cert684fe39f03758 : Nat.Prime 0xc1 := by norm_num
  have certaf5422f824076 : Nat.Prime 0x335 := by norm_num
  have cert33296662f0ea2 : Nat.Prime 0x4d5eb := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (193,1), (821,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert684fe39f03758 | exact certaf5422f824076
  have cert20261a9b88b39 : Nat.Prime 0x715b24787 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (3,1), (13,1), (1231,1), (316907,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert3fdba35f04dc8 | exact cert52a6eb687cd22 | exact cert33296662f0ea2
  have cert0f1ec4c40f896 : Nat.Prime 0x1d397f670cf := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (3,1), (11,1), (30428776327,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4fc82b26aecb4 | exact cert20261a9b88b39
  have certca2c8fd614541 : Nat.Prime 0x226ddce946b8182c67f := Hex.ECPP.compact_sound _ 0x0 0x7ec783e69631f23c8d 0x126142a709307991608 _ cert0f1ec4c40f896 (by decide +kernel)
  have cert5761f0556d6e7 : Nat.Prime 0x1044b1411b1ecc29097386cfa71 := Hex.ECPP.compact_sound _ 0x0 0xd66a45fb123cd80ca008211222 0x3df73322230abb169c0fcd80b8 _ certca2c8fd614541 (by decide +kernel)
  have cert7b368e44b936f : Nat.Prime 0x4fd105a76d0f1961dd870acbdf06d := Hex.ECPP.compact_sound _ 0x4fd105a76d0f1961dd870acbdf06c 0x48eb3f4911293af0ee197ef45248b 0x122e6959991cfa93425f3c78b7151 _ cert5761f0556d6e7 (by decide +kernel)
  have certfbe10beedf9d2 : Nat.Prime 0x3d7 := by norm_num
  have cert75abf1771c0d9 : Nat.Prime 0x60d := by norm_num
  have cert8bcbb4c131df5 : Nat.Prime 0xc5 := by norm_num
  have cert56f4da26ed956 : Nat.Prime 0xdf := by norm_num
  have cert376fcaefe1e6c : Nat.Prime 0x1a75b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,5), (223,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert56f4da26ed956
  have cert9dab3cd9b06c7 : Nat.Prime 0x21166ab7 := by
    apply PartialOrderPrime.sound (b:=23) (L:=[(2,1), (13,1), (197,1), (108379,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert3fdba35f04dc8 | exact cert8bcbb4c131df5 | exact cert376fcaefe1e6c
  have certcc0ec568b830d : Nat.Prime 0xa228f2e125615f := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,3), (983,1), (1549,1), (555117239,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certfbe10beedf9d2 | exact cert75abf1771c0d9 | exact cert9dab3cd9b06c7
  have certc203c92834fdc : Nat.Prime 0x323b5099cba2a9de1ccc6f := Hex.ECPP.compact_sound _ 0x0 0x72dba5599bd37d1144ded 0x182fc214b3cec17b526dbc _ certcc0ec568b830d (by decide +kernel)
  have certf370794ab0c2a : Nat.Prime 0x73592cc9ea1908eddfbe55a679 := Hex.ECPP.compact_sound _ 0x0 0x5166b106720397cbaa777c031e 0x656bb7637bbc9fa5187273a8a _ certc203c92834fdc (by decide +kernel)
  have certc5bf69580ecc7 : Nat.Prime 0xf6330dc0d7507f514c23ba9dd6710d := Hex.ECPP.compact_sound _ 0xf6330dc0d7507f514c23ba9dd6710c 0xb9f57850e94a7b5558a1c1cf646f0e 0x1732113143ca891f13f8aaaff8f326 _ certf370794ab0c2a (by decide +kernel)
  exact ⟨cert661796cffc563, cert19818e9c176b9, cert690845b9838cb, certfd699e7cef965, cert2dc76a876d168, cert874e76e383ada, cert7b368e44b936f, certc5bf69580ecc7⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock32 : Nat.Prime 0xaf2b3231c39db376ebb4229243fa9407 ∧ Nat.Prime 0x50ee97bb441a585f4c251a4a3113d2ed ∧ Nat.Prime 0xebaf38488b2c3544f60f742e675dfb7244d ∧ Nat.Prime 0x4b499928fd107c4a1bf29fa805a61db0bd ∧ Nat.Prime 0x2bf2f5f313b1724ff4d7007350ceb16562f4a54c5 ∧ Nat.Prime 0x2f6080a33c5cf257e8293e163c1042fcd7babbca4b ∧ Nat.Prime 0x6277a726be6fc3459c10c2b0a7e594db9dbe9 ∧ Nat.Prime 0x5af8ec4796ffaf36745fdaede66e7494db6a62b := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have cert3d914f9348c9c : Nat.Prime 0x29 := by norm_num
  have cert49d180ecf5613 : Nat.Prime 0x43 := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert8d6906944de86 : Nat.Prime 0xeed := by norm_num
  have certc61cf5ab68060 : Nat.Prime 0x22fb79 := by
    apply PartialOrderPrime.sound (b:=14) (L:=[(2,3), (3,1), (5,2), (3821,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert8d6906944de86
  have certb2c8d5daf6509 : Nat.Prime 0x5bd41db := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (7,1), (2292601,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact certc61cf5ab68060
  have cert8dd4a30a4e2db : Nat.Prime 0x5aef37937faa1 := by
    apply PartialOrderPrime.sound (b:=17) (L:=[(2,5), (3,3), (7,1), (41,1), (67,1), (96289243,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert3d914f9348c9c | exact cert49d180ecf5613 | exact certb2c8d5daf6509
  have certd7fd165c07266 : Nat.Prime 0xcb7617645a01558fa4787 := Hex.ECPP.compact_sound _ 0x0 0xa258940b55130ef9fd1eb 0x1f06a637ef8a804edefb9 _ cert8dd4a30a4e2db (by decide +kernel)
  have cert067987c507d1d : Nat.Prime 0x2c26f0d080069aa5bb166d5bbecf := Hex.ECPP.compact_sound _ 0x0 0x10a02b4a0a842b8805d9320fbc2a 0x1bed2dcbba3f9fcf8ee0f5e2cfc2 _ certd7fd165c07266 (by decide +kernel)
  have certb3be630fa0cac : Nat.Prime 0xaf2b3231c39db376ebb4229243fa9407 := Hex.ECPP.compact_sound _ 0xaf2b3231c39db376ebb4229179da9407 0x9540ed6426eee9df7f7a7ed4bdf22485 0x90d3812ae0826a6dd09e4fe91e8092c5 _ cert067987c507d1d (by decide +kernel)
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have certeb1e33e8a81b6 : Nat.Prime 0x1f := by norm_num
  have certbe4b2f45069c1 : Nat.Prime 0x377 := by norm_num
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have cert0fd42b3f73c44 : Nat.Prime 0x6d := by norm_num
  have cert44b1a48ec8394 : Nat.Prime 0x5063b7 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (11,1), (13,3), (109,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4fc82b26aecb4 | exact cert3fdba35f04dc8 | exact cert0fd42b3f73c44
  have certb3d2b52db87cc : Nat.Prime 0x2a1431cb := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (67,1), (5268407,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert49d180ecf5613 | exact cert44b1a48ec8394
  have certb63ff94c95cf6 : Nat.Prime 0xd3dc65233f25 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (31,1), (887,1), (705966539,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certeb1e33e8a81b6 | exact certbe4b2f45069c1 | exact certb3d2b52db87cc
  have certd7cd1fdf0d032 : Nat.Prime 0x6c593a89228f001d := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,2), (3,2), (7,2), (19,1), (232943543074597,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert9400f1b21cb52 | exact certb63ff94c95cf6
  have cert31a601837e696 : Nat.Prime 0x216258d1bde2ffa1453fb33a6f9 := Hex.ECPP.compact_sound _ 0x1 0x14e12a245deee54de0d95635454 0x1362463ee35325e010f7a586e50 _ certd7cd1fdf0d032 (by decide +kernel)
  have cert6e833dae4ba49 : Nat.Prime 0x50ee97bb441a585f4c251a4a3113d2ed := Hex.ECPP.compact_sound _ 0x50ee97bb441a585f4c251a4a3113d2ec 0x1a83fe3bafcf1a1f857074868f6ea8f1 0x30aac5e5b2b7ff6fc786d62010d0aa09 _ cert31a601837e696 (by decide +kernel)
  have certd464f7141af4a : Nat.Prime 0x6a1 := by norm_num
  have certb45febca2754c : Nat.Prime 0x18e5 := by norm_num
  have certb8d4d60e7f9c0 : Nat.Prime 0x2335 := by norm_num
  have certecfd8d38d9b89 : Nat.Prime 0x13dbbd5047f := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (7,1), (1697,1), (6373,1), (9013,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact certd464f7141af4a | exact certb45febca2754c | exact certb8d4d60e7f9c0
  have cert7a6bae91e6ad3 : Nat.Prime 0xee4cdfc35f5 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,2), (3,1), (1364655932543,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certecfd8d38d9b89
  have cert6f4b5327a6d3c : Nat.Prime 0x35adaaa8036f6fbd6d := Hex.ECPP.compact_sound _ 0x0 0x2dbd924eada9c04ae 0x1ba19f697ac835519e _ cert7a6bae91e6ad3 (by decide +kernel)
  have certb50810a0a20da : Nat.Prime 0x5aaf0a70de2df090b236fef7 := Hex.ECPP.compact_sound _ 0x0 0x855a79c68c38ba65e1a3c1f 0x27b2477c66db935e3865e9c6 _ cert6f4b5327a6d3c (by decide +kernel)
  have certa04c920e0b80e : Nat.Prime 0x1445194ba2a4892a67aa669276c8b5 := Hex.ECPP.compact_sound _ 0x0 0x4cf1737e6b961ceb4eeafc9e3c7ce 0xc2f45749c6f925167cdc9f5ad874b _ certb50810a0a20da (by decide +kernel)
  have cert3f08202bc66f6 : Nat.Prime 0x43cad989a604a97f6bb5d2573a7d028f9 := Hex.ECPP.compact_sound _ 0x0 0x3540a071cf087d5ba79b3d683938131d4 0x1eaf0429fafc4bd08bd51e2bfad0a45dc _ certa04c920e0b80e (by decide +kernel)
  have cert3612c15c533fc : Nat.Prime 0xebaf38488b2c3544f60f742e675dfb7244d := Hex.ECPP.compact_sound _ 0x1800984b93ed8965d30333f5caa61d1a111 0x9c965b430c3e45abb1ee6bce9a97c09ba9e 0xa909389f16ded334bbf0390527b08b85a03 _ cert3f08202bc66f6 (by decide +kernel)
  have cert8efbbe9bc19ad : Nat.Prime 0x139 := by norm_num
  have cert922c7954216cc : Nat.Prime 0x7f := by norm_num
  have cert56f4da26ed956 : Nat.Prime 0xdf := by norm_num
  have certe078af3026edb : Nat.Prime 0x1d3 := by norm_num
  have certb22c6fc158dd5 : Nat.Prime 0x1c61352d := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,2), (3,2), (127,1), (223,1), (467,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert922c7954216cc | exact cert56f4da26ed956 | exact certe078af3026edb
  have cert22071151b7634 : Nat.Prime 0x7184d4b5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (476132653,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact certb22c6fc158dd5
  have cert36191b6c54273 : Nat.Prime 0xe309a96b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (1904530613,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert22071151b7634
  have certac5d7f6d3750d : Nat.Prime 0xbacb0fe75b480d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,2), (5,2), (7,2), (313,1), (3809061227,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert8efbbe9bc19ad | exact cert36191b6c54273
  have cert8e73b70f4105d : Nat.Prime 0xcfaa8e64ab183341ca97301ca9 := Hex.ECPP.compact_sound _ 0x0 0x6eae54b92f21593081e9c3c83e 0xc1863b9b375ec61b09f33359a7 _ certac5d7f6d3750d (by decide +kernel)
  have cert23312e8be99a2 : Nat.Prime 0x19188862ff057ec35d6054be2161f7aa6b := Hex.ECPP.compact_sound _ 0x0 0x10be96ec0f74e6a867e0756315c32374e 0x88b8fb0b9131ae3ecced9c376684d5b58 _ cert8e73b70f4105d (by decide +kernel)
  have cert2bfde90b65f1f : Nat.Prime 0x4b499928fd107c4a1bf29fa805a61db0bd := Hex.ECPP.compact_sound _ 0x0 0x33e1e1db2370b4d5d04b731ca7cf49caf8 0x7cc7eb37a7bb1d529f6cc979551a42147 _ cert23312e8be99a2 (by decide +kernel)
  have cert535fa30d7e25d : Nat.Prime 0x17 := by norm_num
  have cert44cb730c42048 : Nat.Prime 0x2b := by norm_num
  have cert6989c356365e7 : Nat.Prime 0x16af := by norm_num
  have certf1d304e32efcd : Nat.Prime 0x79ecb := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (43,1), (5807,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert44cb730c42048 | exact cert6989c356365e7
  have cert35135aaa6cc23 : Nat.Prime 0x1d := by norm_num
  have cert454f63ac30c83 : Nat.Prime 0x67 := by norm_num
  have cert1f023880f785d : Nat.Prime 0xc41 := by norm_num
  have cert7bdf093d1ab8e : Nat.Prime 0x277139 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,3), (103,1), (3137,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert454f63ac30c83 | exact cert1f023880f785d
  have certd045f5d03fc7a : Nat.Prime 0x1acef4bf := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (29,1), (2584889,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert35135aaa6cc23 | exact cert7bdf093d1ab8e
  have cert2fadc2543796a : Nat.Prime 0x1134f4c035ccaad1 := by
    apply PartialOrderPrime.sound (b:=19) (L:=[(2,4), (3,1), (5,1), (23,1), (499403,1), (449770687,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert535fa30d7e25d | exact certf1d304e32efcd | exact certd045f5d03fc7a
  have cert9eaa566660d13 : Nat.Prime 0x10b4b5b8f124e842f0aa975 := Hex.ECPP.compact_sound _ 0x0 0x5ce206cfb7d678be0e2864 0x34007da73c5df4123c020e _ cert2fadc2543796a (by decide +kernel)
  have cert044d492d5e8bc : Nat.Prime 0xa258d523c899e4dd661b66e1aa2bf := Hex.ECPP.compact_sound _ 0x0 0x11902d40555011a31d4585e503398 0x84dd1b575a5147575b7c119f51bc0 _ cert9eaa566660d13 (by decide +kernel)
  have cert629371f234ed7 : Nat.Prime 0x348f2458cab49a913e62daccb823c830d := Hex.ECPP.compact_sound _ 0x0 0x13e3128b1d55efd08b2b6c5c222b892ff 0x1e226821a6eb41702835e6c3f72899d0e _ cert044d492d5e8bc (by decide +kernel)
  have cert3bd8b228455aa : Nat.Prime 0x6499fb91f3fdafda060c29e24f8a0db8c81 := Hex.ECPP.compact_sound _ 0x4c70d99d23a219c6e7196d30462992e57 0x373b812875ff7e0e4a5bf2a11be5b004b62 0x1795d2786424b8a745c09412ab369b7d9a8 _ cert629371f234ed7 (by decide +kernel)
  have certead452fb4f5cc : Nat.Prime 0x2bf2f5f313b1724ff4d7007350ceb16562f4a54c5 := Hex.ECPP.compact_sound _ 0x2bf2f5f313b1724ff4d7007350ceb16562c35f122 0x1bae6566a648d77f1efb949f3b95a2a2ae6536f6f 0xe47331747de13bcc9b2bdd033b527a2529c303e _ cert3bd8b228455aa (by decide +kernel)
  have cert3e1e967e9b793 : Nat.Prime 0x3b := by norm_num
  have cert462f8af5c8335 : Nat.Prime 0x98a7 := by norm_num
  have cert85987aa650606 : Nat.Prime 0x89b := by norm_num
  have certc448b032a871d : Nat.Prime 0x25a63 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (5,1), (7,1), (2203,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert85987aa650606
  have certda35ce7f594e8 : Nat.Prime 0x3e16b1b1415 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (59,1), (39079,1), (154211,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert3e1e967e9b793 | exact cert462f8af5c8335 | exact certc448b032a871d
  have cert09de3fabb6b3e : Nat.Prime 0xb363e7d5a15b85cb21b := Hex.ECPP.compact_sound _ 0x0 0x975789bfae2de5756e8 0x502a97b5429248d25d5 _ certda35ce7f594e8 (by decide +kernel)
  have certa9255d2119710 : Nat.Prime 0x6b792ee6d608bfc0e2a58ba211d9aad := Hex.ECPP.compact_sound _ 0x0 0x88e017b61b1e61d3cc8d6afcfa1146 0x17b1458f9a457b6918120e3c66846e9 _ cert09de3fabb6b3e (by decide +kernel)
  have cert691ce4194e94f : Nat.Prime 0x533a98924340467f0dbc9b5a4f60d6a2a9 := Hex.ECPP.compact_sound _ 0x0 0x809663f975748a8d500b5bd23f50dcf8b 0x46bfd2761e91c04cb4f51da8cdcdc849cd _ certa9255d2119710 (by decide +kernel)
  have certa4967e5cdcb40 : Nat.Prime 0x356df5710a8f2a1d3771022ec716da314054b18b := Hex.ECPP.compact_sound _ 0x0 0xca640e0112bec7a49c7c53e0a0022c746eabe2a 0x4f0af8699af399a1378a75f556ad5aaa2f39ed9 _ cert691ce4194e94f (by decide +kernel)
  have cert30681963ba8e6 : Nat.Prime 0x2f6080a33c5cf257e8293e163c1042fcd7babbca4b := Hex.ECPP.compact_sound _ 0x10d508e9df2f3ae0ba02f7e5b54f0daea2e2e79705 0x1b8a7493fc15321e84dbf0fac935a3b3f00146925f 0x1085c8efd8ea2e1ab9b3719b7de4ac6711921da208 _ certa4967e5cdcb40 (by decide +kernel)
  have certaaf01d71b55e5 : Nat.Prime 0x1b1 := by norm_num
  have certfbfa6f4622e6a : Nat.Prime 0xbb6d := by norm_num
  have cert8058d4b45aba2 : Nat.Prime 0x4789 := by norm_num
  have cert7ac4be305727c : Nat.Prime 0xbbc7b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (7,1), (18313,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert8058d4b45aba2
  have cert9210f784b9c5a : Nat.Prime 0x10599d40e6e4f := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,1), (3,2), (433,1), (47981,1), (769147,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certaaf01d71b55e5 | exact certfbfa6f4622e6a | exact cert7ac4be305727c
  have certd82dd081d1362 : Nat.Prime 0x1191bf7954dd4a3985503 := Hex.ECPP.compact_sound _ 0x0 0x4af5f31aead0cfaa3d7b 0xcb379dc45ce6d0bee8d9 _ cert9210f784b9c5a (by decide +kernel)
  have cert2524979807007 : Nat.Prime 0xb2b687a62b40acffb04958b := Hex.ECPP.compact_sound _ 0x0 0x8d78a82ab78da4f331077da 0x94b1f90d487f21699073dca _ certd82dd081d1362 (by decide +kernel)
  have cert71b4c735153db : Nat.Prime 0x2ece64304e44b94697030e9256579 := Hex.ECPP.compact_sound _ 0x0 0x2a0ce0aeb93876668635090d16dde 0xae67514a96ccd9de2237354b7bd2 _ cert2524979807007 (by decide +kernel)
  have cert134a375242f21 : Nat.Prime 0x6277a726be6fc3459c10c2b0a7e594db9dbe9 := Hex.ECPP.compact_sound _ 0x1 0x568b4ec5df6534b8b1410c15b2451c0902e43 0x1f7a89d4cf216b372753a7c4bfdf690922395 _ cert71b4c735153db (by decide +kernel)
  have cert4523540f1504c : Nat.Prime 0x11 := by norm_num
  have cert2b8297bc9de9c : Nat.Prime 0x3a5b := by norm_num
  have cert580811fa95269 : Nat.Prime 0xb5 := by norm_num
  have certc8c9cad7b920b : Nat.Prime 0x38b := by norm_num
  have certdc728f54da1a9 : Nat.Prime 0x552b6f := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,1), (17,1), (181,1), (907,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4523540f1504c | exact cert580811fa95269 | exact certc8c9cad7b920b
  have cert548a101599eb1 : Nat.Prime 0x26ad66f1bd17 := by
    apply PartialOrderPrime.sound (b:=21) (L:=[(2,1), (3,1), (5,1), (17,1), (14939,1), (5581679,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4523540f1504c | exact cert2b8297bc9de9c | exact certdc728f54da1a9
  have cert14d1dda4272f0 : Nat.Prime 0x2e8dce375d32033d9f := Hex.ECPP.compact_sound _ 0x0 0x2d539042628714bac1 0x1f615449d0b4a41723 _ cert548a101599eb1 (by decide +kernel)
  have cert1c4e344b5a22c : Nat.Prime 0x43b704cfd11557ae1cb4887 := Hex.ECPP.compact_sound _ 0x0 0x2c473568deeb8b007ad7258 0x3469d0e75b285e4243ec5dc _ cert14d1dda4272f0 (by decide +kernel)
  have certc26ccdc175623 : Nat.Prime 0x5c425f85faa19c5994400597b92cf3 := Hex.ECPP.compact_sound _ 0x0 0x1a4339899c2153e8a5a5b415a58d9b 0x57e4cd0cda3131edc714c602fee981 _ cert1c4e344b5a22c (by decide +kernel)
  have cert00b8d3551d767 : Nat.Prime 0x5af8ec4796ffaf36745fdaede66e7494db6a62b := Hex.ECPP.compact_sound _ 0x0 0x2194368f6723f71049f6ea99fcd35b999de6872 0x260303e2ba19251f258f12e3f828cfcd6873309 _ certc26ccdc175623 (by decide +kernel)
  exact ⟨certb3be630fa0cac, cert6e833dae4ba49, cert3612c15c533fc, cert2bfde90b65f1f, certead452fb4f5cc, cert30681963ba8e6, cert134a375242f21, cert00b8d3551d767⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock40 : Nat.Prime 0x5a4820d65d376ee03a179ca5fa9ff9dd0868107 ∧ Nat.Prime 0x1e2b63b375ed8a899dadbcb9b72fad2a7173f2af ∧ Nat.Prime 0x1bc4ddff3d967344ea97b2da68c651f991dfbbcdb ∧ Nat.Prime 0x1b35d944b149a7a7eff42b198aeb6cde739ae811e5a2953b3 ∧ Nat.Prime 0xc091ba44f6cd636379fb743a63f8945ce6941f2c7447 ∧ Nat.Prime 0x6182446d14877a25fe6f1df40253ec138ab1cb2d2245 ∧ Nat.Prime 0xac79f824b5dd1955a47ee637a497f8fb037db8e20337e9 ∧ Nat.Prime 0x1e6d9259aa0eb634cf94cf0a8a3c664679082d397598744f := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have certe41fbda961c9b : Nat.Prime 0x6ad := by norm_num
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have cert98a3ab7c340e8 : Nat.Prime 0x4f := by norm_num
  have certa6d7a04748645 : Nat.Prime 0x1147 := by norm_num
  have cert1d12a73b73cab : Nat.Prime 0x494f83d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (5,1), (11,1), (79,1), (4423,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert98a3ab7c340e8 | exact certa6d7a04748645
  have certcde0958c376fa : Nat.Prime 0x4c7838f60e9 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,3), (5,1), (1709,1), (76871741,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact certe41fbda961c9b | exact cert1d12a73b73cab
  have cert2aa2b0b166af6 : Nat.Prime 0x29d1bf268ff6c1 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,6), (5,1), (7,1), (5254952214761,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact certcde0958c376fa
  have cert6ab3ddfedff51 : Nat.Prime 0xd6038741294d50b4bf23e29 := Hex.ECPP.compact_sound _ 0x4d210674a268c36367aa4a 0xc57e6d3e6b81c75d545f010 0xcb685f9929b5a9c5738489b _ cert2aa2b0b166af6 (by decide +kernel)
  have cert4b87b5af75858 : Nat.Prime 0xd8125add18ab059d461d654153228f2fd := Hex.ECPP.compact_sound _ 0x1 0x561396060469271cb2d784946d9b7d20e 0x418085dc9ef6f9131d3bed73c4ee9b99f _ cert6ab3ddfedff51 (by decide +kernel)
  have cert07a7b1d0e3ee1 : Nat.Prime 0x16920835974ddbb80e8616ab870c1eb3e420d01 := Hex.ECPP.compact_sound _ 0x8ae27a825deec11841b6e8e0875970aa9172a 0x10e57751d2e7109785b3e50d59db8fd667acba9 0x945c1bc64c46f0c86259941bfe1eda3bffddc6 _ cert4b87b5af75858 (by decide +kernel)
  have certfb8194fa47c9f : Nat.Prime 0x5a4820d65d376ee03a179ca5fa9ff9dd0868107 := Hex.ECPP.compact_sound _ 0x5a4820d65d376ee03a179ca5fa9fd79ff268107 0x3edc1061ecb396a25545715cf8f3b3f314f8e 0x28baa5f81bc78458dd9489dd7c5c327fd7f3c64 _ cert07a7b1d0e3ee1 (by decide +kernel)
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have cert4523540f1504c : Nat.Prime 0x11 := by norm_num
  have cert2c7881a5e706e : Nat.Prime 0xc2f := by norm_num
  have certe8920b73d43dd : Nat.Prime 0x44887 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,2), (5,1), (3119,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert2c7881a5e706e
  have certcd70bea023f75 : Nat.Prime 0x59 := by norm_num
  have certa05198938c6ca : Nat.Prime 0x1fd := by norm_num
  have certa26183b70722c : Nat.Prime 0x3062ff := by
    apply PartialOrderPrime.sound (b:=17) (L:=[(2,1), (5,1), (7,1), (89,1), (509,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact certcd70bea023f75 | exact certa05198938c6ca
  have cert15ab0a3084b81 : Nat.Prime 0x529409083837 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (17,1), (280711,1), (3171071,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4523540f1504c | exact certe8920b73d43dd | exact certa26183b70722c
  have cert0690dc918b042 : Nat.Prime 0x6cf40a16b5a8f31030b := Hex.ECPP.compact_sound _ 0x0 0x58b05e5a458050b783a 0x6815b386d7124d6622a _ cert15ab0a3084b81 (by decide +kernel)
  have cert5aeda52780c72 : Nat.Prime 0x40bc8e6c2b2c5f57c1944a3c281824fb97b := Hex.ECPP.compact_sound _ 0x0 0x8c2476039c9db48516de6ce910b0590e93 0x39cfeae7e041775aa40e56b6d484c7b2fd8 _ cert0690dc918b042 (by decide +kernel)
  have cert35c1a95ae9e26 : Nat.Prime 0x1e2b63b375ed8a899dadbcb9b72fad2a7173f2af := Hex.ECPP.compact_sound _ 0x0 0x1083af833da3364affa392aee456e0805b8f9952 0x328402f7680d12db7f4578805f76a123a589046 _ cert5aeda52780c72 (by decide +kernel)
  have cert31489056e0916 : Nat.Prime 0x2f := by norm_num
  have cert922c7954216cc : Nat.Prime 0x7f := by norm_num
  have certa9307a6697ff1 : Nat.Prime 0x14bd3 := by norm_num
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have cert2858dcd1057d3 : Nat.Prime 0x35 := by norm_num
  have cert3fc72ed9a7233 : Nat.Prime 0x8840b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,4), (5,1), (13,1), (53,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert3fdba35f04dc8 | exact cert2858dcd1057d3
  have cert3615096662ddc : Nat.Prime 0x608357e49de47 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (47,1), (127,1), (84947,1), (558091,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert31489056e0916 | exact cert922c7954216cc | exact certa9307a6697ff1 | exact cert3fc72ed9a7233
  have cert1ddfe22bb6e7b : Nat.Prime 0x842959643182a22de2ef := Hex.ECPP.compact_sound _ 0x0 0x7e0d7a3f7ada7a4b3c99 0x214245ceb1f72369173e _ cert3615096662ddc (by decide +kernel)
  have cert4950ce3746c59 : Nat.Prime 0x5b50218dc78be960d7fc91a90db23 := Hex.ECPP.compact_sound _ 0x0 0x3213274aa5cbc0fa256c8dafa39c1 0x388695bf6eca657553df1e3656eea _ cert1ddfe22bb6e7b (by decide +kernel)
  have cert27a4365d62745 : Nat.Prime 0x29a0295ec3f8e0801eea6e0d09b67ee92ccd := Hex.ECPP.compact_sound _ 0x0 0x19f50a08ac758a8228cf7b3e3e246e79ca10 0x3104e6c56d28ec92b280b928a8102bc426d _ cert4950ce3746c59 (by decide +kernel)
  have certe2f6deede3fb2 : Nat.Prime 0x1bc4ddff3d967344ea97b2da68c651f991dfbbcdb := Hex.ECPP.compact_sound _ 0x0 0xe44a82ea51f6fd63644e747ff104fe72892ec735 0x15ba6f9a4ac07e7fb800f950cf13ea2a1c2841f68 _ cert27a4365d62745 (by decide +kernel)
  have cert44cb730c42048 : Nat.Prime 0x2b := by norm_num
  have cert96061e92f58e4 : Nat.Prime 0x49 := by norm_num
  have cert09a8bd6852e12 : Nat.Prime 0x8867 := by norm_num
  have cert1e0832972f48a : Nat.Prime 0xb74a69 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,3), (43,1), (34919,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert44cb730c42048 | exact cert09a8bd6852e12
  have cert40dc11882e17a : Nat.Prime 0x19b859ef4e5b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (5,3), (43,1), (73,1), (12012137,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert44cb730c42048 | exact cert96061e92f58e4 | exact cert1e0832972f48a
  have cert3ec0064ffadc7 : Nat.Prime 0x63fd3f323b1a5f9553 := Hex.ECPP.compact_sound _ 0x0 0x172c7d0a9c57993955 0x40f7c0167a5d7256c8 _ cert40dc11882e17a (by decide +kernel)
  have cert560d5ecf80a03 : Nat.Prime 0x366fd0bd260722d2820ea3ce0167 := Hex.ECPP.compact_sound _ 0x0 0x1b2bcab44fe171c520fd82aecf95 0xb39dca68b4caedba83a0a070af5 _ cert3ec0064ffadc7 (by decide +kernel)
  have cert579a56ac12737 : Nat.Prime 0x18eb4f5d95d86440029e69dbdaab0df := Hex.ECPP.compact_sound _ 0x0 0x36dd7c3768d6b555238cbcb990de16 0xa5418d244c95001b85c087dbf4f3ba _ cert560d5ecf80a03 (by decide +kernel)
  have cert01c30b7940747 : Nat.Prime 0x272cc91eeae7eefd8c4f2d381e8c9627c4db339bb := Hex.ECPP.compact_sound _ 0x0 0x8773ae2735c15d5d95ad64b8fc626eed7058d7ef 0x588bb1d62dd7ecd9585209c431e6be02bacb8a43 _ cert579a56ac12737 (by decide +kernel)
  have cert157128c421fd8 : Nat.Prime 0x1b35d944b149a7a7eff42b198aeb6cde739ae811e5a2953b3 := Hex.ECPP.compact_sound _ 0x1b35d944b149a7a7eff42b198aeb6cde739ae811e513073b3 0x42cf4fca635d91f4c99bc1ec07f1a27bf6c439f8fe4a056a 0x1635a86151107afdd69fb4912eae7902f2574121b98b1990b _ cert01c30b7940747 (by decide +kernel)
  have cert52b67fec538f6 : Nat.Prime 0x279b := by norm_num
  have certd5b189facbfdb : Nat.Prime 0x993d := by norm_num
  have certe182a418f5eb2 : Nat.Prime 0x26863ec47 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (13,1), (10139,1), (39229,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert3fdba35f04dc8 | exact cert52b67fec538f6 | exact certd5b189facbfdb
  have cert7ed9be40bcf91 : Nat.Prime 0x2b57069cff := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,2), (10341313607,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certe182a418f5eb2
  have certc3085b3cb2a55 : Nat.Prime 0xa02f24582a7699c5f := Hex.ECPP.compact_sound _ 0x0 0x5e25d2d0cb902e877 0x68972fd079321ca07 _ cert7ed9be40bcf91 (by decide +kernel)
  have cert0cd2a166bcb5a : Nat.Prime 0x33d2a92411f12528321e6c2f := Hex.ECPP.compact_sound _ 0x0 0x2d3d6fefd77f87b4c85f006 0x11ce443f3b8c51b852fcfd35 _ certc3085b3cb2a55 (by decide +kernel)
  have cert162be214d5140 : Nat.Prime 0x1c4c290a5bcfd36b37e9db804dfbfc57d3 := Hex.ECPP.compact_sound _ 0x0 0xae53c2e24eda6f7c63e89e069c4470ed6 0x15078b111f30788b4141c3a7245b76409b _ cert0cd2a166bcb5a (by decide +kernel)
  have cert2041548bdb9e4 : Nat.Prime 0xc091ba44f6cd636379fb743a63f8945ce6941f2c7447 := Hex.ECPP.compact_sound _ 0x0 0x5dfe7d85cfd3e3919df4886a88c609d4ed463171ba9a 0x2fd7382a66d4210066a1aadbf90b5b6a794daf5b7f4a _ cert162be214d5140 (by decide +kernel)
  have certfe94789a48da5 : Nat.Prime 0x2069 := by norm_num
  have cert095213e32b7be : Nat.Prime 0x5920d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (11,1), (8297,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4fc82b26aecb4 | exact certfe94789a48da5
  have cert2118816cf29e6 : Nat.Prime 0x18cbc56de9 := by
    apply PartialOrderPrime.sound (b:=38) (L:=[(2,3), (3,1), (5,1), (11,1), (13,1), (17,1), (365069,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert3fdba35f04dc8 | exact cert4523540f1504c | exact cert095213e32b7be
  have cert4cb35db4e6776 : Nat.Prime 0xf22e9c549c6a3a995 := Hex.ECPP.compact_sound _ 0x0 0xf1975f93a61094245 0xa30c045cb12d8b1c6 _ cert2118816cf29e6 (by decide +kernel)
  have cert1bed47b58d4d2 : Nat.Prime 0x218667bbdc5e9b77c5cd347a15 := Hex.ECPP.compact_sound _ 0x0 0xf58d9ffeca88b9ff677627e6 0x12a042331009069d0f1329c157 _ cert4cb35db4e6776 (by decide +kernel)
  have cert344ea0ff664b5 : Nat.Prime 0xe77fb279c62844ea988be6f5eca7444b := Hex.ECPP.compact_sound _ 0x0 0x9a79df9fbf411021cd11a77cf672c577 0xbd80414b5cfc1681c4013702674d7ebb _ cert1bed47b58d4d2 (by decide +kernel)
  have certbb1bb4aafe073 : Nat.Prime 0x76b67af12e22d301f0567162b8de7464c8f2e59 := Hex.ECPP.compact_sound _ 0x0 0x150c1e05eb1764b98dfe1323e72f531d02c6182 0x5b42fb0fa2fe3703b6fc22933d3c686ee9068af _ cert344ea0ff664b5 (by decide +kernel)
  have certdd49b8d61c3f2 : Nat.Prime 0x6182446d14877a25fe6f1df40253ec138ab1cb2d2245 := Hex.ECPP.compact_sound _ 0x1 0x1ec6b1d1648b00c9be4232617022773453058ef19100 0x5fe42cd043d9efe4545bb3b0f0d0675ec1e33bf89a98 _ certbb1bb4aafe073 (by decide +kernel)
  have certd029fa3a95e17 : Nat.Prime 0x3d := by norm_num
  have cert511425f1125b9 : Nat.Prime 0xa3d := by norm_num
  have cert951afdc1e676a : Nat.Prime 0x1047b := by norm_num
  have cert8f8512be9e9b2 : Nat.Prime 0x2830fa9 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,3), (79,1), (66683,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert98a3ab7c340e8 | exact cert951afdc1e676a
  have certeb29ce95574f3 : Nat.Prime 0xa5ca0993 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (3,1), (11,1), (42143657,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4fc82b26aecb4 | exact cert8f8512be9e9b2
  have cert0cc9967de04f0 : Nat.Prime 0x31c46b76733d8a9 := by
    apply PartialOrderPrime.sound (b:=31) (L:=[(2,3), (3,2), (7,1), (61,1), (2621,1), (2781481363,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact certd029fa3a95e17 | exact cert511425f1125b9 | exact certeb29ce95574f3
  have certf16aec645ef43 : Nat.Prime 0x26150ec4b967c6dee61ed3650d5 := Hex.ECPP.compact_sound _ 0x0 0x1b8c5e0c57dcb962260fcb9c1ea 0x248c090f1eb9eef3a1d97e8b1a6 _ cert0cc9967de04f0 (by decide +kernel)
  have certdd9bc79b0e120 : Nat.Prime 0x2a3f5c623daf207701ec4961a6295 := Hex.ECPP.compact_sound _ 0x31463a3 0xf35fb1fbb6ba0f185944c339ad11 0x1ffe0ba2204399fd28a0902ba78b7 _ certf16aec645ef43 (by decide +kernel)
  have cert1f12e0cbc56fc : Nat.Prime 0xc7ef073f3a8430a407492855488fa949371 := Hex.ECPP.compact_sound _ 0x48d3804136d73d09671a2f559a0389646b9 0x29e55a6101f30312d79e3d14b91bf40ed88 0x8b82eb1c5b47d1fafb5d24ad01d1761b4e7 _ certdd9bc79b0e120 (by decide +kernel)
  have cert9e450db96bebd : Nat.Prime 0x2a2c6b875657e24299bd3a9ce1fd367e4c4fb := Hex.ECPP.compact_sound _ 0x2a2c6b875657e24299bd3a9ce1fd35eebe4fb 0x1208a63d58facb4caaa3245597cc7a4c6e4c1 0x14bdc257259c20041c16a0cf1a6c12a117406 _ cert1f12e0cbc56fc (by decide +kernel)
  have cert9c4cd27413589 : Nat.Prime 0x1c2a722906ee21f4d9e20427fb03d2925c2fe7a149 := Hex.ECPP.compact_sound _ 0x0 0x6dc7f7e895fbf3e66c9c0b9f5e569572704513aef 0x78bc5a7fe9d50577a446e136731bab40fe5e5763 _ cert9e450db96bebd (by decide +kernel)
  have cert46f58c7c2f908 : Nat.Prime 0xac79f824b5dd1955a47ee637a497f8fb037db8e20337e9 := Hex.ECPP.compact_sound _ 0x0 0x3aa04a284d1f014256b9e13f3ff027ce4773bd7f1d528d 0xa0d76c3beff8b4b482e6a6b2f8410444179ef717e80163 _ cert9c4cd27413589 (by decide +kernel)
  have cert7a61b53701bef : Nat.Prime 0x25 := by norm_num
  have certa39ff608d7c5b : Nat.Prime 0x565 := by norm_num
  have cert1a5de96b83081 : Nat.Prime 0x949 := by norm_num
  have certd81e7d093ee6a : Nat.Prime 0x368cf := by
    apply PartialOrderPrime.sound (b:=13) (L:=[(2,1), (47,1), (2377,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert31489056e0916 | exact cert1a5de96b83081
  have cert8346e8b90d723 : Nat.Prime 0x1d401 := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,10), (3,2), (13,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert3fdba35f04dc8
  have cert847ec710139fc : Nat.Prime 0xe9433f5434a251 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,4), (3,1), (37,1), (1381,1), (223439,1), (119809,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7a61b53701bef | exact certa39ff608d7c5b | exact certd81e7d093ee6a | exact cert8346e8b90d723
  have cert36f3fc55ab6a4 : Nat.Prime 0x4b4d9c116f86d1e1b28fb8af := Hex.ECPP.compact_sound _ 0x0 0x3d8f0efd0de38e0cf0c7f9cf 0x1fd38ac0a18b261898da2d4 _ cert847ec710139fc (by decide +kernel)
  have cert3aa62bae28760 : Nat.Prime 0x84ea455686457271948a07f06d01ba9ff := Hex.ECPP.compact_sound _ 0x0 0x17f305db6c2419fdf340ba31ddebcda77 0x3f4d027fe02b9df941adb608c53ed0288 _ cert36f3fc55ab6a4 (by decide +kernel)
  have certda32976ab928a : Nat.Prime 0x2a0806e0bdd1abc6c9caa5bf1cd2d445d42f6dc71 := Hex.ECPP.compact_sound _ 0x0 0x51c9858c254fc3db667c6d2cccce5b9e9ad5fdeb 0x18e166549c518c21804dfc95ae76fdec721e64088 _ cert3aa62bae28760 (by decide +kernel)
  have cert0d8a1a8a513a2 : Nat.Prime 0xf36c92cd5075b1a67ca67854a6f645c7f5a0077272832d := Hex.ECPP.compact_sound _ 0x0 0x3ed6f61fbca8e0ec9c532f3e13aa82e2d33c39ad26dbde 0xcb8b72f8739c0119b47f568c91c87dd7ddf72118159b6 _ certda32976ab928a (by decide +kernel)
  have cert8c89b8e4213eb : Nat.Prime 0x1e6d9259aa0eb634cf94cf0a8a3c664679082d397598744f := Hex.ECPP.compact_sound _ 0x1e6d9259aa0eb634cf94cf0a8a3c664679082d39728410ac 0x187c575dce6bf476b62b9783c0d733b9df431067fb53063 0xc5c78fb8b4286e5a0ab4ea582aab6e12f7abfbf1104cad8 _ cert0d8a1a8a513a2 (by decide +kernel)
  exact ⟨certfb8194fa47c9f, cert35c1a95ae9e26, certe2f6deede3fb2, cert157128c421fd8, cert2041548bdb9e4, certdd49b8d61c3f2, cert46f58c7c2f908, cert8c89b8e4213eb⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock48 : Nat.Prime 0x1e691fc5f726c990cd3632c8a98dba768688e4f735c5b4af ∧ Nat.Prime 0x23390078efaf13b0ec96f38f5289c81717bb821d472a66b3 ∧ Nat.Prime 0x2de83589de5412d683b1a99768e49ec71b1c97d55a40dc031 ∧ Nat.Prime 0x16038ecdb47a26c2623b7f21861d71ec201858ffcc85ec7743e7 ∧ Nat.Prime 0x924cba6aeb0085bd8a6085eb63aadc6b748c5272c0c9f51c54bd37d ∧ Nat.Prime 0x6c4c383911fc9204dca56158a1e25697459c360a5b1b8ce7c160f ∧ Nat.Prime 0x4d9be56115ab4a4d8e3f5d2cc76e5ab352c0ceadcc7fb351e4aa6652f ∧ Nat.Prime 0x20c9f81ba135ce5fe95b203bc2ae96a04c08848822ff8c5b955f7377 := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert535fa30d7e25d : Nat.Prime 0x17 := by norm_num
  have cert0978243e4aa32 : Nat.Prime 0x1a05 := by norm_num
  have cert4bcd0d66d5ccc : Nat.Prime 0x4ace7 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (23,1), (6661,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert535fa30d7e25d | exact cert0978243e4aa32
  have certf333689aaf401 : Nat.Prime 0x3835 := by norm_num
  have cert484b491b4b026 : Nat.Prime 0x69637 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (3,1), (5,1), (14389,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact certf333689aaf401
  have cert0636f65124b8b : Nat.Prime 0x39bdfdaf4df := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,1), (3,1), (5,1), (306407,1), (431671,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4bcd0d66d5ccc | exact cert484b491b4b026
  have cert674ff3ce92453 : Nat.Prime 0x6c443ba8b223 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (5,1), (3968010482911,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert0636f65124b8b
  have certcd1e9880740cb : Nat.Prime 0x983ff3e53a8139 := by
    apply PartialOrderPrime.sound (b:=21) (L:=[(2,3), (3,2), (5,1), (119040314487331,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert674ff3ce92453
  have certce1417a20c734 : Nat.Prime 0xaa81a1c5d77ce9b5a1144c29 := Hex.ECPP.compact_sound _ 0x0 0x9dad872c22f14606808048f3 0x14f73a46c3cbf3c9f573033a _ certcd1e9880740cb (by decide +kernel)
  have certf514e1c51eb8d : Nat.Prime 0xb9d3474e9dd908f7ef5b4b2781 := Hex.ECPP.compact_sound _ 0x0 0xac4db94575a1d9cdb34359910d 0xb0bd58598ba324f37916615560 _ certce1417a20c734 (by decide +kernel)
  have cert37439a0c9124b : Nat.Prime 0x30b3ef5ccf213f2cdd386e778f272cb3 := Hex.ECPP.compact_sound _ 0x0 0x10dadfd752b043e2c7516dab454d815c 0x2949f80fabdc911617b70eae685a690 _ certf514e1c51eb8d (by decide +kernel)
  have certab9299e204b46 : Nat.Prime 0x1e691fc5f726c990cd3632c8a98dba768688e4f735c5b4af := Hex.ECPP.compact_sound _ 0x0 0x2ce698bf0ac84ef23f26a01ceba8bd9c0597161fc3674da 0xf662d41033c8ce90c1a468a7ba8913bab0069f775f18946 _ cert37439a0c9124b (by decide +kernel)
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have cert4a8596a7790b5 : Nat.Prime 0xad := by norm_num
  have certee14860f6bd05 : Nat.Prime 0x5cf := by norm_num
  have cert29fc12524b9c4 : Nat.Prime 0x7f103 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (5,2), (7,1), (1487,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact certee14860f6bd05
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have cert6953c2a883537 : Nat.Prime 0x3b9 := by norm_num
  have cert0dc011f07092c : Nat.Prime 0xd6fbd := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (7,1), (11,1), (953,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert4fc82b26aecb4 | exact cert6953c2a883537
  have certa25ae632358ba : Nat.Prime 0x27ed7f8a13198f5 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,2), (3,4), (7,1), (173,1), (520451,1), (880573,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert4a8596a7790b5 | exact cert29fc12524b9c4 | exact cert0dc011f07092c
  have cert09b28ed99f7fe : Nat.Prime 0x1c768acbbb5d94011fa25 := Hex.ECPP.compact_sound _ 0x1c768acbbb5d94011fa24 0x13179ecdf1a64c0005a8f 0x160d3d117b6b63ebd6d2f _ certa25ae632358ba (by decide +kernel)
  have certa22a199b9a96f : Nat.Prime 0x255b962b65de9c797c404d := Hex.ECPP.compact_sound _ 0x0 0x14b9ae094e7605da294bec 0x2376ff604b5db2cbf14213 _ cert09b28ed99f7fe (by decide +kernel)
  have certe7c68c5f1417f : Nat.Prime 0x49ab74f013a624236a1c9066046ea171 := Hex.ECPP.compact_sound _ 0x0 0x3176660fbeb6ab3a959e7313b52abbe 0x349bcd7f8b32fe93874860a18a680cc8 _ certa22a199b9a96f (by decide +kernel)
  have cert86f6685f99bce : Nat.Prime 0xd7340689eb35fd631e20ae5d9ada8f2f08ad := Hex.ECPP.compact_sound _ 0x0 0x88be2d6ba4b9e149c1d7b5f771a8cd61d346 0xa2bf32c80a329eda067e8c0d30be8ec1b551 _ certe7c68c5f1417f (by decide +kernel)
  have cert76685cd0408e9 : Nat.Prime 0x2903904704edb81c85dca99e9db5e20de4607f09 := Hex.ECPP.compact_sound _ 0xb3f8b1164b19ecffe8a2792631630b14dfe5af2 0x249b14d3732839246d9dfd421f761d4f932e3fb1 0xf1a780989994b185d8eb6bc95d5e3762676518 _ cert86f6685f99bce (by decide +kernel)
  have cert01bec2d782901 : Nat.Prime 0x23390078efaf13b0ec96f38f5289c81717bb821d472a66b3 := Hex.ECPP.compact_sound _ 0x23390078efaf13b0ec96f38f5289c81717bb821d3e3186b3 0x1b2ff5af7d47512f7a942271b7885e0d474619d10f088b76 0x176e5d3252e92032f89961fc9c127e259a34858ac7b380c2 _ cert76685cd0408e9 (by decide +kernel)
  have certfc091d39524c9 : Nat.Prime 0x313 := by norm_num
  have cert27d719c754aac : Nat.Prime 0x115 := by norm_num
  have cert2bddb01483b1a : Nat.Prime 0xd28b := by norm_num
  have cert4c86afa5c8b15 : Nat.Prime 0x8e62407 := by
    apply PartialOrderPrime.sound (b:=13) (L:=[(2,1), (5,1), (277,1), (53899,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert27d719c754aac | exact cert2bddb01483b1a
  have certc4dbcaf749ace : Nat.Prime 0xcd2e45ab65801 := by
    apply PartialOrderPrime.sound (b:=13) (L:=[(2,11), (3,1), (5,1), (787,1), (149300231,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact certfc091d39524c9 | exact cert4c86afa5c8b15
  have certf1e79ff09c3ac : Nat.Prime 0x949192f0c073649b2181 := Hex.ECPP.compact_sound _ 0x45ea019dd6576936587e 0xd8a37d9b844b677b23 0x4b8ffde45221b4e0be34 _ certc4dbcaf749ace (by decide +kernel)
  have certc33962ae90625 : Nat.Prime 0x694c392f9129ff32c56dd37a45 := Hex.ECPP.compact_sound _ 0x1 0x55986bfd3889dcb87e0971180b 0x4567727fb0a7a5246eb9be6b20 _ certf1e79ff09c3ac (by decide +kernel)
  have certb1b80064302ae : Nat.Prime 0x8d516adc8d6e164ba08ca2381f003a902f2280f := Hex.ECPP.compact_sound _ 0x8d516adc8d6e164ba08ca2381f003a8ffddc46c 0x426705a00aad2e405052f128907805567b9c14f 0x57ff58657609d77b5fbe1584f2f2e9cf0d54e8d _ certc33962ae90625 (by decide +kernel)
  have certa4af2c16366d8 : Nat.Prime 0xa339a1ea32f20a17299422199ee72020cf7a7e4430aca9b := Hex.ECPP.compact_sound _ 0xa339a1ea32f20a17299422199ee7201ec60e588640aca9b 0x4f3294e8f726a27e200a19c3eabd332138c953911122005 0x9eb360fca34de64ae2d1922d38d1cbd740612d7ce603354 _ certb1b80064302ae (by decide +kernel)
  have cert23a7e3fc196b0 : Nat.Prime 0x2de83589de5412d683b1a99768e49ec71b1c97d55a40dc031 := Hex.ECPP.compact_sound _ 0x2de83589de5412d683b1a99768e49ec71b1c97d559b14e031 0xf8d0b535a4eae645c7532de7c79f7f8f5fe3f3be918f97c9 0x14769b7ede36aad15f37679e6e845e1187da9622610e22e75 _ certa4af2c16366d8 (by decide +kernel)
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have cert3346f2bbf6c34 : Nat.Prime 0x6b := by norm_num
  have cert5499d97bf22e1 : Nat.Prime 0x6a4b := by norm_num
  have certf352252f1a3ca : Nat.Prime 0x1744036b91 := by
    apply PartialOrderPrime.sound (b:=17) (L:=[(2,4), (3,1), (5,1), (11,1), (13,1), (107,1), (27211,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert3fdba35f04dc8 | exact cert3346f2bbf6c34 | exact cert5499d97bf22e1
  have cert123325ee0bcef : Nat.Prime 0x394ef40e2714b28581 := Hex.ECPP.compact_sound _ 0x0 0x11339482103614a537 0x1f656e2407644f5abb _ certf352252f1a3ca (by decide +kernel)
  have cert91013a685cde4 : Nat.Prime 0xe9bea9a1145a775bb2fbd298003 := Hex.ECPP.compact_sound _ 0x0 0x41dd60c395a18d39aeb6e036730 0x1eb829382176d8c44fb00c6abe3 _ cert123325ee0bcef (by decide +kernel)
  have cert9f988e36ffa1e : Nat.Prime 0x66436a3678e794386b6af244c31f := Hex.ECPP.compact_sound _ 0x0 0x2030ce782910540bf1b98da820e1 0x13b59522422fff155ded8dcbbbd0 _ cert91013a685cde4 (by decide +kernel)
  have certff604d71d403d : Nat.Prime 0x16afd6b123a4880f4a52710737d9974d := Hex.ECPP.compact_sound _ 0x0 0x4dfdcbb3d161a2919ff1a3578f0d9dd 0x11711fa7d569bafba0ff705e2d38bbd2 _ cert9f988e36ffa1e (by decide +kernel)
  have certeec9dd232ba8f : Nat.Prime 0xcae7018ea356311d39477ec1764ba4e43f1 := Hex.ECPP.compact_sound _ 0x0 0x9eceeec74c90455b376d9c6abe34f63e030 0xc7d4815c034cc9707a07670bdbd08c23942 _ certff604d71d403d (by decide +kernel)
  have certfd38782a20f04 : Nat.Prime 0x18a9c98b9f6b926b6aeb4821498b6ba4eaab48f697bd := Hex.ECPP.compact_sound _ 0x1 0x6d9cfa24c0abf053874677a18235ffb47ec1d480103 0xec260670faab6ee89c5b299c4da73d6bf0d2176b7e3 _ certeec9dd232ba8f (by decide +kernel)
  have cert0f1b12c907f4b : Nat.Prime 0xc54e4c5cfb5c935b575a3f50da49a3bcb4c72f108233 := Hex.ECPP.compact_sound _ 0xc54e4c5cfb5c935b575a3f50da49a3bcb4c72bfc1e90 0x1528e0508a81b5f32c1b52290c122080389c0cac2b77 0x84303b391fdafb7d6ec3c12f3471d1eb1da87f9f9b7b _ certfd38782a20f04 (by decide +kernel)
  have cert02b12593e608c : Nat.Prime 0x2d7e70bd8479357e14a1300f8b525f71fc220973a7375e17 := Hex.ECPP.compact_sound _ 0x2d7e70bd8479357e14a1300f8b525f71fc22074fd5d75e17 0x100bfe132a46c38644a905eb1e15fdd7e95119c977d89190 0x2009abbe43c50a18ab69fd25480cb82e6f715a0bc1401292 _ cert0f1b12c907f4b (by decide +kernel)
  have cert2bf841b0614c0 : Nat.Prime 0x16038ecdb47a26c2623b7f21861d71ec201858ffcc85ec7743e7 := Hex.ECPP.compact_sound _ 0x16038ecdb47a26c2623b7f21861d71ec201858ffcc85e962e044 0x3f7b95f7e522ad6292fa46fdf2e154e730ee6d53c93fa55211c 0x891b2846af038f33c29e6f1c8556a2479c972cadd677f197ef _ cert02b12593e608c (by decide +kernel)
  have cert684fe39f03758 : Nat.Prime 0xc1 := by norm_num
  have cert44f01ac3f1558 : Nat.Prime 0x1ad7 := by norm_num
  have cert654776e970200 : Nat.Prime 0x50f05d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (193,1), (6871,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert684fe39f03758 | exact cert44f01ac3f1558
  have cert307faca131557 : Nat.Prime 0x1615 := by norm_num
  have certaa31e894c02e1 : Nat.Prime 0x53533f := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (7,1), (23,1), (5653,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert535fa30d7e25d | exact cert307faca131557
  have certde1087a0ad657 : Nat.Prime 0x1da34800579f7 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,2), (5304413,1), (5460799,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert654776e970200 | exact certaa31e894c02e1
  have cert0842491ba5cd5 : Nat.Prime 0x86d4a1c7b80c3a9109 := Hex.ECPP.compact_sound _ 0x0 0x306ce214718bf34ad4 0x34069ae0f8e38a4762 _ certde1087a0ad657 (by decide +kernel)
  have certec3decaff73a5 : Nat.Prime 0x1bdd1c905f989ff724b6a3b3 := Hex.ECPP.compact_sound _ 0x0 0x68196de50c0b170f28db769 0x3c43c3b20a88a15caa25eea _ cert0842491ba5cd5 (by decide +kernel)
  have cert20aa4ca421bce : Nat.Prime 0xa4d7a9287d9da450599353ebaddcd := Hex.ECPP.compact_sound _ 0x0 0x4dfece8acb1feb88da090fec3b5ee 0x3a94869fd689ff1fe91e94a64e209 _ certec3decaff73a5 (by decide +kernel)
  have cert171d13177151f : Nat.Prime 0x770e326023c7dc69824449b733656366065dfd29 := Hex.ECPP.compact_sound _ 0x0 0x56f9267cc009962101048426ef724beb4a9312e 0x6c354c312d953668b77ee9b602c6230e06a6ccf _ cert20aa4ca421bce (by decide +kernel)
  have cert0e02c5691202a : Nat.Prime 0x8dc4f252860e0a4757a829e8b8985ea518ecb479d3331b := Hex.ECPP.compact_sound _ 0x0 0x3610f01eae48c3c3295b00920faed93355f9982e64e119 0xe908bcf84d656cc2abfdfed61f44e399206bc1fc312d9 _ cert171d13177151f (by decide +kernel)
  have cert3e3b5f21dab80 : Nat.Prime 0x12f42ce148f085685c8d05f2f72656039df05b19c6be45293d439 := Hex.ECPP.compact_sound _ 0x0 0x2f8535fd34fd4e5c85bea095c0cbca2012826bdfb62108db7cd3 0x9fa090e1622010975de66ce29b0d557070f010a76b3f3c96924f _ cert0e02c5691202a (by decide +kernel)
  have cert46f319b3e79e8 : Nat.Prime 0x924cba6aeb0085bd8a6085eb63aadc6b748c5272c0c9f51c54bd37d := Hex.ECPP.compact_sound _ 0x7fdab27ccf627dc7f21a9d72f01bf713dae8f0e2bf1ad080cc78410 0x48646d603cf6824596a47e8b962adc31f4875b47eee503a5f343a66 0x38697091cc95345c4e2c00255402a2479b680b94379e5d1f3ef01d4 _ cert3e3b5f21dab80 (by decide +kernel)
  have certc75de23d89df3 : Nat.Prime 0x9d := by norm_num
  have cert79bf08685d313 : Nat.Prime 0xef := by norm_num
  have cert11382b8de6b4b : Nat.Prime 0x41b := by norm_num
  have certcb5665176c7b8 : Nat.Prime 0x8c197 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (7,1), (13,1), (1051,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert3fdba35f04dc8 | exact cert11382b8de6b4b
  have certbfbedcfada190 : Nat.Prime 0x23065d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (573847,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact certcb5665176c7b8
  have certf149407842aef : Nat.Prime 0x1a44c5d := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,1), (2295389,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certbfbedcfada190
  have cert5b6ca1c6eb478 : Nat.Prime 0x2061318ca97 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (13,2), (239,1), (27544669,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert3fdba35f04dc8 | exact cert79bf08685d313 | exact certf149407842aef
  have certdc9ca4ffea8cd : Nat.Prime 0x2cae1d9f58cdcd := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,2), (157,1), (2225113451159,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certc75de23d89df3 | exact cert5b6ca1c6eb478
  have cert4da219078d891 : Nat.Prime 0x67c30778ba52d3042bf3157 := Hex.ECPP.compact_sound _ 0x0 0x2088860d8dc6d57ce77b689 0x30aed1f6eda98c2ed449c9d _ certdc9ca4ffea8cd (by decide +kernel)
  have cert11ab0f2c83da7 : Nat.Prime 0x41f0590c816fcacc9ad7a84b4cd := Hex.ECPP.compact_sound _ 0x0 0x3bef555e8b0b5862960a184552e 0x1a0f0012ed93e83955d70be8293 _ cert4da219078d891 (by decide +kernel)
  have cert6a88268ca2e6b : Nat.Prime 0x501f9f14741fe93ab74a5a232d66815 := Hex.ECPP.compact_sound _ 0x4e1ca21fb792881f7b79dc6f9c4f2ab 0x3512fb752a4e3aeb0fb523252b55cd3 0x4bd0d366a295d4fb41707e84ddd8bad _ cert11ab0f2c83da7 (by decide +kernel)
  have cert7e8ecec1b4c89 : Nat.Prime 0xc3932f6d0cf3646b39204a41ee2c0bf2d8f := Hex.ECPP.compact_sound _ 0xc3932f6d0cf3646b39204a41ee2bdaac9ec 0x8ee8113f5eaaf8fe6ee699995014407b72a 0x2089ea37204c16f46f1ef701c1b57dffdb1 _ cert6a88268ca2e6b (by decide +kernel)
  have cert3d3e4ba07b43c : Nat.Prime 0x4178f62eec761ba27c90d7f9eb42a5a4fa06bf292f := Hex.ECPP.compact_sound _ 0x0 0x36b1fb63b3b5b67b59e7e0649eefe9e52ceaa6a828 0x240045102a5ef3a4fe12a14ea54e58c67b2d20b02 _ cert7e8ecec1b4c89 (by decide +kernel)
  have cert015f3ff750ff2 : Nat.Prime 0x3c1b0fe0ebcc1d3696e2e8885acf0a028eafd0ddf2ce8f1 := Hex.ECPP.compact_sound _ 0x14e9b3d6140d262beeeb926f8740f7ddedddfb435f53cbc 0x95955374daee323c41ff31fcd58f44abb3c9e2e418c698 0x6905d29567e33de88508fdeea0a51ac3b0443b4e2d3955 _ cert3d3e4ba07b43c (by decide +kernel)
  have certcd6c7095ad3cd : Nat.Prime 0x6c4c383911fc9204dca56158a1e25697459c360a5b1b8ce7c160f := Hex.ECPP.compact_sound _ 0x63662ffff01d6d4d3221720ee6bd81923f735be9525264fb0dd1 0x4bc8ebd49152f2475fa227f3eed27a64e9448746023ac72cb66d4 0xc024aa575e45226f011142e734b7583329c59e042c118fd02823 _ cert015f3ff750ff2 (by decide +kernel)
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have certbbb965ab0c80d : Nat.Prime 0x53 := by norm_num
  have cert3e1e967e9b793 : Nat.Prime 0x3b := by norm_num
  have certc819831cc4fd3 : Nat.Prime 0x326a5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (5,3), (7,1), (59,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert3e1e967e9b793
  have cert894d9cf64e662 : Nat.Prime 0x15113 := by norm_num
  have certba73a8337e6aa : Nat.Prime 0x99586cb95a8b := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (3,1), (19,1), (83,1), (206501,1), (86291,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert9400f1b21cb52 | exact certbbb965ab0c80d | exact certc819831cc4fd3 | exact cert894d9cf64e662
  have certdf71deb2aba43 : Nat.Prime 0x1f22c7700d8ff7c71 := Hex.ECPP.compact_sound _ 0x0 0x1bdf8c6b4db4a90e2 0x10e66829eac8ec946 _ certba73a8337e6aa (by decide +kernel)
  have cert7b242fabe9d2d : Nat.Prime 0x27549bfad3312ba22ddd5b24dc8caff := Hex.ECPP.compact_sound _ 0x0 0x195d813d66cac0bfbb8a2357e5379cd 0x234f5f432f1bafb8a9259d161f687a3 _ certdf71deb2aba43 (by decide +kernel)
  have certaac09216ea979 : Nat.Prime 0x12f040440f6ec197dcc2d801aefe0b8761f1354d057d := Hex.ECPP.compact_sound _ 0x0 0x8e6cf95ac73946497d4984d5ac2b0c931ff77e9b1b0 0x1098aa40bf09063512cfbf96bfb2500fe45bc38314d1 _ cert7b242fabe9d2d (by decide +kernel)
  have cert036701364959f : Nat.Prime 0x8a7cd5f1b0d9e7a67e50cb4bff132a7294a3e67e5aadb := Hex.ECPP.compact_sound _ 0x0 0x4475fa9320af55a4907ed25200f0c85423cca8ed50a5f 0x1bc4674d425b990666f3f847d85005b46730d0b2c86c _ certaac09216ea979 (by decide +kernel)
  have cert9496e7fd9836e : Nat.Prime 0x92f729c97b0dafdb2dcc606f4ecf72dbdb63154dd9b8d3e76415ed := Hex.ECPP.compact_sound _ 0x0 0x20db0e8689a226d7860d294d5c49c3be3a2b322ba331ca4387bffd 0x79c9747ac385a63cb5153595825d6d7f27aca2cbe9e0431b17d919 _ cert036701364959f (by decide +kernel)
  have cert81ef339896874 : Nat.Prime 0x4d9be56115ab4a4d8e3f5d2cc76e5ab352c0ceadcc7fb351e4aa6652f := Hex.ECPP.compact_sound _ 0x1e093378f1c19d32c1c342e2b44681136338939e93893f3175c7cd65e 0x7cfb9ff43d3376306e6acdadb6a8170b1070aa183afb62422c117394 0x10c748c6188c31e6aa59de92dc201ace1e8dd20be4974571f643c75d9 _ cert9496e7fd9836e (by decide +kernel)
  have cert455ae2dfc77dd : Nat.Prime 0x281 := by norm_num
  have cert4a971434dbac1 : Nat.Prime 0x3c65 := by norm_num
  have cert92c291955960a : Nat.Prime 0x2d4bc1 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,6), (3,1), (15461,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4a971434dbac1
  have cert2ff26cb0a9c8a : Nat.Prime 0xbf64060db1 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,4), (3,3), (641,1), (2968513,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert455ae2dfc77dd | exact cert92c291955960a
  have cert4ff60cc5d8df5 : Nat.Prime 0x16ee52d6007d9e588b := Hex.ECPP.compact_sound _ 0x0 0x6e9c0a2f97b5c3e11 0x690e5139d6f2d6bfc _ cert2ff26cb0a9c8a (by decide +kernel)
  have cert8c0b746b7ef42 : Nat.Prime 0x1c70f129651a2979995b6933 := Hex.ECPP.compact_sound _ 0x0 0x17fb35ec5b5901c6dcb04004 0x11eb2a6c17aca39bec635bc6 _ cert4ff60cc5d8df5 (by decide +kernel)
  have cert0355b92e08747 : Nat.Prime 0x235666c2e929243b88c774594c6f17ffa3 := Hex.ECPP.compact_sound _ 0x235666c2e929243b88c774594ba4f7ffa3 0xe8c6ffdf2bc96306564e0bf3620bbc352 0xb433c7e655a0883a8462d7914d7f07566 _ cert8c0b746b7ef42 (by decide +kernel)
  have cert0ebee4dd0d2ca : Nat.Prime 0x437531ac62fa9fca0e52e97c184e6996a030dd33 := Hex.ECPP.compact_sound _ 0x0 0x3aeb3d685beac8f71a165ae90ae71d577e954562 0x1f61b98ec864c4b141ff95c5c7a45be426a29788 _ cert0355b92e08747 (by decide +kernel)
  have cert1150ddcf6086b : Nat.Prime 0x29c6d1558a325601791933f4f120add6c8c11c5ea7f70c259 := Hex.ECPP.compact_sound _ 0x0 0x18ee98f0364befefaf03fd175120aa674912971290efe0a69 0xf2299f7f5694f88338c69d8e500498ef57254f7d3cd61b7a _ cert0ebee4dd0d2ca (by decide +kernel)
  have certa944b21169dca : Nat.Prime 0x11c9a7216bd76e9ea08fbb1f48dbb88eb51d85b5f1950a59223 := Hex.ECPP.compact_sound _ 0x0 0x2f3a97775f2f602ea808de24d0152293864a46295093b0adf 0x11ba75af938ec97b66c2bde3c309e6f5232109f2ee7d7ff4ce3 _ cert1150ddcf6086b (by decide +kernel)
  have cert1e77df1a6f7ec : Nat.Prime 0x20c9f81ba135ce5fe95b203bc2ae96a04c08848822ff8c5b955f7377 := Hex.ECPP.compact_sound _ 0x13721a0bb45bdaa6ccb12988d6e3b67cc67fa677c92a2c7dbe0cd6d0 0x1a0005de74210c2f5f5833f4993d342fc8df1665ece780ae5528c5ea 0x7ddd9758483be76a6fe763b66933566f8a8bf1ecb83f2393326580a _ certa944b21169dca (by decide +kernel)
  exact ⟨certab9299e204b46, cert01bec2d782901, cert23a7e3fc196b0, cert2bf841b0614c0, cert46f319b3e79e8, certcd6c7095ad3cd, cert81ef339896874, cert1e77df1a6f7ec⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock56 : Nat.Prime 0x22908fb50a42b5908d5d4c42cb48dcffaea5dc838f7f1d80042a7373bb7 ∧ Nat.Prime 0x52731b765afd2b84a87954eb02e9a9da7c05ffc20d1ec37b9dc8913b81 ∧ Nat.Prime 0xdbf05b6f5654b3bd7fc09735b35fd60df7e3b0cff6b5fa48877f6c931a77f325 ∧ Nat.Prime 0xe1861809ec3c7069c6905e3406fc6337e000369586381ec785d6726fc1b1 ∧ Nat.Prime 0x30cbca38abbd2754cb8cafa83234ee019a83c423dcedda70b27073d545d ∧ Nat.Prime 0x30b8c35fb16b8ea03b5c80a764562a960d64795fc58b35fab7ad49590d299 ∧ Nat.Prime 0x12942a4769b8be969a2b9e5e31b2c0fe7350fbfebfe1b76e843171abfffad3488a7 ∧ Nat.Prime 0x2769ab13cbf36473b988166e60325344fe1827ab350ba8e792ff399cabe210b4f7d := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have cert36c1cc2f9d702 : Nat.Prime 0x259 := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have certcec3835c0d1c8 : Nat.Prime 0x11fd1 := by norm_num
  have cert39bab3941b522 : Nat.Prime 0x760cb91 := by
    apply PartialOrderPrime.sound (b:=26) (L:=[(2,4), (3,1), (5,1), (7,1), (73681,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7902699be42c8 | exact certcec3835c0d1c8
  have cert98533958c35d4 : Nat.Prime 0x137c85a4563 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,2), (601,1), (123784081,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert36c1cc2f9d702 | exact cert39bab3941b522
  have certdb48296234d67 : Nat.Prime 0x2ebf540e16f405ec89 := Hex.ECPP.compact_sound _ 0x0 0x2e9c56557583ed0f2e 0x129104d1b3da8c1816 _ cert98533958c35d4 (by decide +kernel)
  have certa446fe91d5bc0 : Nat.Prime 0xf46b1a5da40b0879ae579f71b := Hex.ECPP.compact_sound _ 0x0 0x1588a7d82dae3018dbffd7750 0x2dd965da70ae4a132c6872742 _ certdb48296234d67 (by decide +kernel)
  have certa46864669da44 : Nat.Prime 0x56e4fef2e821ec367828254017c5f7a90c7 := Hex.ECPP.compact_sound _ 0x0 0x3df46bbe417873e794943bd839793e37225 0x3133dab5b7c063eb5dd45793f6be5190950 _ certa446fe91d5bc0 (by decide +kernel)
  have cert928e55c41141a : Nat.Prime 0x936f8daafc80d72fd516bffa5d12423fae0d76a1 := Hex.ECPP.compact_sound _ 0x0 0x35c65dc439e0091a23367d292a227bc8bdb2b73e 0x2811782be964bb666dd5e71436dbf70babec0c73 _ certa46864669da44 (by decide +kernel)
  have certe1fdbaa83feaf : Nat.Prime 0x5e2b4b3680ffd0094ee894753e687d016ae7f29de4f25 := Hex.ECPP.compact_sound _ 0x0 0x338886634ee54b6d6f8f1ef005d1199bb58f63cd2ede6 0x1de8976f823ed90473ea926bbbf3eb28b86bf4689c3c6 _ cert928e55c41141a (by decide +kernel)
  have certa2ceaf09fe0ef : Nat.Prime 0x73349713bdf0f5526339291ee8097911e7506d73a2f07aab := Hex.ECPP.compact_sound _ 0x0 0x550bee9b92e262f7034640a1dbedbb0d899701999a023ee9 0x15ca0b4cfec0278f2cc2e2833b78bd519c07cc4aa78e4da7 _ certe1fdbaa83feaf (by decide +kernel)
  have cert66c3c60665067 : Nat.Prime 0x22908fb50a42b5908d5d4c42cb48dcffaea5dc838f7f1d80042a7373bb7 := Hex.ECPP.compact_sound _ 0x0 0x110bbccdc6f63667c3ef70804156b9c744d901761654ceace6d4252d24a 0x92103b65fefccede225d3e195673872e7bd559b31a9af4c4f3058edccd _ certa2ceaf09fe0ef (by decide +kernel)
  have cert4523540f1504c : Nat.Prime 0x11 := by norm_num
  have certc26e75b81c1d9 : Nat.Prime 0x46d5 := by norm_num
  have certdc5674353705d : Nat.Prime 0x9684b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (17,1), (18133,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4523540f1504c | exact certc26e75b81c1d9
  have cert2858dcd1057d3 : Nat.Prime 0x35 := by norm_num
  have certb20e1c516480b : Nat.Prime 0x69f7 := by norm_num
  have cert57a2a7c793c93 : Nat.Prime 0xaf8119 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,3), (53,1), (27127,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert2858dcd1057d3 | exact certb20e1c516480b
  have certddbe42fbe492c : Nat.Prime 0x250891f0e3689b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (5,1), (7,2), (616523,1), (11501849,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7902699be42c8 | exact certdc5674353705d | exact cert57a2a7c793c93
  have cert0edde4205520b : Nat.Prime 0x24e5be21a70e9f9d27f := Hex.ECPP.compact_sound _ 0x0 0x1ff49af61167dff61a9 0x21bd1862bc591167fc _ certddbe42fbe492c (by decide +kernel)
  have cert4e7f4004e51f6 : Nat.Prime 0x159ce2a2ce4f6ea68bd5383 := Hex.ECPP.compact_sound _ 0x0 0xe6aca8373d1c326466ab0 0x105f2b36740c2b8381f73d2 _ cert0edde4205520b (by decide +kernel)
  have certc884538ecb080 : Nat.Prime 0x4333d0b2397eec9d769f854e59 := Hex.ECPP.compact_sound _ 0x0 0x75e96d34bf3ff5114409b5654 0x21385d5095adad227ec28ba7c _ cert4e7f4004e51f6 (by decide +kernel)
  have cert97580790cbc70 : Nat.Prime 0x38d81cdb782eb2173c7fb81e920b2a573 := Hex.ECPP.compact_sound _ 0x0 0x3776712e5776ad05a7169fca244609291 0x4a013d6e72d85dc2f9cff6a573c0bd6d _ certc884538ecb080 (by decide +kernel)
  have cert1b37f1fa244a6 : Nat.Prime 0x8c8e5f5aac2b765b746173f3790d541d13fd := Hex.ECPP.compact_sound _ 0x0 0x393b276a2acc35eb2c3b7ef556455ad0222b 0x700a5f714924dbdff68b233b3abb363a06dc _ cert97580790cbc70 (by decide +kernel)
  have certef501cf6afd3d : Nat.Prime 0x1bf9c652980c968aabe5d32a8ab72dcdaabe6e11 := Hex.ECPP.compact_sound _ 0x0 0xaae081edf94a9ad04b2af4fd393d339d757c941 0x10cd09711799269e4b0f155b0ed08911f53788cd _ cert1b37f1fa244a6 (by decide +kernel)
  have cert8086fe1f15ddd : Nat.Prime 0x348524b8ebc3116d0b7f895427d741c044804bcf9fb225 := Hex.ECPP.compact_sound _ 0x0 0x9cfb4ffdb2b300b8771de0d8e4376105946c3b14138c3 0x58a518a0cb53daccc7d7d7dee6a6fd410e10cdc1d08b1 _ certef501cf6afd3d (by decide +kernel)
  have cert641c8e59ebc2b : Nat.Prime 0x3a6d9001ab4ef534bab601013f8a29d8813f4739243530ba5a2531d := Hex.ECPP.compact_sound _ 0x0 0x330e4a3237a3684fd1936db001fe62b118e95782984f1e5cc1086ac 0x9305bf4bdf7bcf86d2314147bd7a09e5c49cf61573cc6f221ae810 _ cert8086fe1f15ddd (by decide +kernel)
  have cert28e0d976138d9 : Nat.Prime 0x52731b765afd2b84a87954eb02e9a9da7c05ffc20d1ec37b9dc8913b81 := Hex.ECPP.compact_sound _ 0x2b707d1d1848e3f756fda65aeced83a12d017141896f199534e0909236 0x4f2a09757a367dfbc51364c0ce064f78962bd21b1efb82e870f147ac83 0x2c45e9d1197c5d7aba6393b218642f036e820f0ad6c8fc121299c7a4ae _ cert641c8e59ebc2b (by decide +kernel)
  have cert96061e92f58e4 : Nat.Prime 0x49 := by norm_num
  have certb90e46b268d2b : Nat.Prime 0x10968d := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,1), (17,1), (73,2)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4523540f1504c | exact cert96061e92f58e4
  have cert5a39cadd1b007 : Nat.Prime 0xc7 := by norm_num
  have certe0e3fcdfb0803 : Nat.Prime 0x3a1 := by norm_num
  have cert670d1430eca8c : Nat.Prime 0x1597 := by norm_num
  have cert7eb2deae7bf0f : Nat.Prime 0x72316b01f := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (5,1), (199,1), (929,1), (5527,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert5a39cadd1b007 | exact certe0e3fcdfb0803 | exact cert670d1430eca8c
  have cert9f88c08d11c51 : Nat.Prime 0x2c65773c3c70273 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (1087117,1), (30653460511,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certb90e46b268d2b | exact cert7eb2deae7bf0f
  have cert405f5392311c7 : Nat.Prime 0xd5ea69bffaba96f606a771 := Hex.ECPP.compact_sound _ 0x0 0xb0e443f6d03dcf4b576eae 0xa7c8aa702af934eed1b914 _ cert9f88c08d11c51 (by decide +kernel)
  have certd6ba8dbb75210 : Nat.Prime 0x618e8577c2a8d8e3c40f18b7b768d := Hex.ECPP.compact_sound _ 0x0 0x41b13f508a0305f11adb224003534 0x149e3a1fe5fd1e37ad174deadec58 _ cert405f5392311c7 (by decide +kernel)
  have certbf9ccd0ec69fe : Nat.Prime 0x8a2c3c3e6896486a69a601cf8a49c9c0d5e19 := Hex.ECPP.compact_sound _ 0x0 0x5b03a510c4bc78dd8c651e2eefd6255b0fc42 0x649fdb232c9da6e4c4632a58d04fc8d179509 _ certd6ba8dbb75210 (by decide +kernel)
  have cert367a2763a9866 : Nat.Prime 0x5e75dd1e1258191621f5cfe0e995dbd95ae1b2ad5195 := Hex.ECPP.compact_sound _ 0x445c42cd5c0e015b3144423a8d13630a520eb0e59da6 0x22f6a723ee625727e0ad94566cd305efd7f3e2177705 0x4887bab469dfe89002bf7471811fd36b48dad058c71d _ certbf9ccd0ec69fe (by decide +kernel)
  have cert8fb03e0f41d0e : Nat.Prime 0x2f9381da5197c6110f00de1ccd1e89c99de735e72d971bf881 := Hex.ECPP.compact_sound _ 0x5a10b3ebba2db4ccb3db4982646fb63c57c342dd51f3adcab 0x144e0388d8395ea1134dda466535eb85abe1f00f0f1d36d681 0x18ed4cc6db78b137d8751d014daf89b17ac593486158e9683e _ cert367a2763a9866 (by decide +kernel)
  have certaf08550cc8d44 : Nat.Prime 0x27ce3a34d9242c0765bd89d5b8fc16ab4367a1ff457de87bdc2a7 := Hex.ECPP.compact_sound _ 0x27ce3a34d9242c0765bd89d5b8fc16ab4367a1ff455bab65dc2a7 0x10918e4245c2a33de9f259f81d266a103b04ef24d649938c93b4b 0x9c4ebf9cc98d21a68d65672fa77fd879e3bf99dad56f5ad2f579 _ cert8fb03e0f41d0e (by decide +kernel)
  have cert88cabfdd2d9b9 : Nat.Prime 0x40de637aff9ca2804e1cd10efa6486902f4ccc644e0b04130afb91bd := Hex.ECPP.compact_sound _ 0xca200000 0x1553359ca9fe8cb05909622b4b47dc7f75cdd75cf8a354f43afe856e 0x191cd7abc793e66e6cb4cd989e67774413c760dca5ae58bc2cff7743 _ certaf08550cc8d44 (by decide +kernel)
  have cert8254b8af1ed63 : Nat.Prime 0x103798debfe728a013873443be99416f920a6ba8b28116347bc3a2021 := Hex.ECPP.compact_sound _ 0x98f8762db72f6d532800239f3fd09d50f532344e62f915e234aa6493 0x891f184f89c4a989d69db361bc89a81e9637d618fe3834e50f2e96f4 0x93aa627e041244cfeb6d8662473faea9ef36bdbe8f66bf6b7db788fb _ cert88cabfdd2d9b9 (by decide +kernel)
  have cert2e249d0e9d08c : Nat.Prime 0xdbf05b6f5654b3bd7fc09735b35fd60df7e3b0cff6b5fa48877f6c931a77f325 := Hex.ECPP.compact_sound _ 0x1 0x7f6d58c584bc1e903519f88c560cec969984c359a1dabc4b2038587056ba6e42 0x3b17dc5cf1a5bffeb5e484b166af1ba8d73cfaf576d21d6fdeedb30db0eed353 _ cert8254b8af1ed63 (by decide +kernel)
  have cert7a61b53701bef : Nat.Prime 0x25 := by norm_num
  have cert0890a49cb8461 : Nat.Prime 0xd9a9 := by norm_num
  have cert3d3286f7cd190 : Nat.Prime 0xa3 := by norm_num
  have certb26ac45aca5d0 : Nat.Prime 0xcbb := by norm_num
  have certb421137a30520 : Nat.Prime 0x206c45 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (163,1), (3259,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert3d3286f7cd190 | exact certb26ac45aca5d0
  have cert29b2735d14e9d : Nat.Prime 0xef0efa960ebd := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,2), (3,1), (5,1), (37,1), (55721,1), (2124869,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7a61b53701bef | exact cert0890a49cb8461 | exact certb421137a30520
  have cert81eefa7dd110f : Nat.Prime 0x279a7a72c76b5966bec9487 := Hex.ECPP.compact_sound _ 0x0 0x14ed3b90be4a97ff735b5ac 0x1e58be5996202ef9b91e771 _ cert29b2735d14e9d (by decide +kernel)
  have cert29fbc9f1aa840 : Nat.Prime 0x15626915bf9b0009d211a51b78ad := Hex.ECPP.compact_sound _ 0x0 0x149bcc46ec4c47f9504b4e7c6e81 0x3c685100a987af910c5f12c60b5 _ cert81eefa7dd110f (by decide +kernel)
  have cert13306d14b9aee : Nat.Prime 0x317393024b16701a4ec4753eb9729 := Hex.ECPP.compact_sound _ 0x0 0xa8910f38ba166b23c1d2fbd6b9b0 0x2060f88a664b57f291b65b819e837 _ cert29fbc9f1aa840 (by decide +kernel)
  have certdc45ad448fd91 : Nat.Prime 0x1249da56ff4feb74e9837528ff36ed2cb515ac09b2dd1 := Hex.ECPP.compact_sound _ 0x0 0x5c45d4807f8c113c7d66d30ebf9f75f1fae190e66b14 0xd6f2c6849d4647cff73398da9ae05c075ef40c45d72e _ cert13306d14b9aee (by decide +kernel)
  have cert01003fbebb5ce : Nat.Prime 0x524cfe8e02e6ed3c5e11b0a052d412aa0cae8aab0ccbb6c8b9 := Hex.ECPP.compact_sound _ 0x0 0x3322b223dc3e9b0ac4969deb94247d1a4ee27a26424b5966ca 0x4151994eacca214f9a496dce8ba3a71f588126b5362519858c _ certdc45ad448fd91 (by decide +kernel)
  have cert4b86abe4d3c8b : Nat.Prime 0xbe626d5ae5657652f68e8e6ad0149752cc14e1bef4f752c8d78830a59 := Hex.ECPP.compact_sound _ 0x0 0xad310b8933eaee9968da1b1b17a0e8b1fdb4386894d6863723603d420 0xa014d873bce272cc13be5b07b3ec496e0cdbcbf597612095dda0dfce9 _ cert01003fbebb5ce (by decide +kernel)
  have cert408f5fa77a919 : Nat.Prime 0xe1861809ec3c7069c6905e3406fc6337e000369586381ec785d6726fc1b1 := Hex.ECPP.compact_sound _ 0x50645d5fe8b5a41cec411a3d7277244fce08d5a0e04ef571797064415cd9 0x356b715c136c279420d93711afe34a422947a99318796c731bfb036abd2f 0xacad7f34fe9240832476e641ea26934db1b0fbc185e81dc75a3542e775ec _ cert4b86abe4d3c8b (by decide +kernel)
  have cert31489056e0916 : Nat.Prime 0x2f := by norm_num
  have certd029fa3a95e17 : Nat.Prime 0x3d := by norm_num
  have cert8d1ede4f889e0 : Nat.Prime 0x13d := by norm_num
  have cert2bcb8a5934e1e : Nat.Prime 0x8641 := by norm_num
  have certe6692af9a1eea : Nat.Prime 0x21905 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (34369,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert2bcb8a5934e1e
  have certb869e57310ee2 : Nat.Prime 0x121c5cac62463 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (5,2), (17,1), (47,1), (61,1), (317,1), (137477,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4523540f1504c | exact cert31489056e0916 | exact certd029fa3a95e17 | exact cert8d1ede4f889e0 | exact certe6692af9a1eea
  have cert9b19746f6bdfe : Nat.Prime 0xc819baa03784eb9b807dd99 := Hex.ECPP.compact_sound _ 0x0 0x99a9ffd6ae3369598801aa6 0xa40f3644890d1150b385d2b _ certb869e57310ee2 (by decide +kernel)
  have cert5a5dec2bdbd91 : Nat.Prime 0x7ee905f3cb004a753ff9c56678e7 := Hex.ECPP.compact_sound _ 0x0 0x220d5389fb83b9cd3754ea30936f 0x7dc91d1fc7a8a8f993e855580af5 _ cert9b19746f6bdfe (by decide +kernel)
  have cert7e14a6743e271 : Nat.Prime 0x91fd87d6f0c7e90dec95a0bb63abf0981422bcb := Hex.ECPP.compact_sound _ 0x0 0x23dd3a24a616ef7bf58f7d01cb71eca997448df 0x30766a456c61dcf09fdbad44313cd7c5bbe96f1 _ cert5a5dec2bdbd91 (by decide +kernel)
  have cert6e3fa24230cd9 : Nat.Prime 0x574e14f05563855abb56872b6c3e3951e323ab5868d8e9c789 := Hex.ECPP.compact_sound _ 0x0 0x332a81142baf7980d138ba08dc68db4a387b4736ed349b55bf 0xdf75e7e01c0ad58fb33e476f54f3694a61a774760f87b94d0 _ cert7e14a6743e271 (by decide +kernel)
  have cert34de4194ad00f : Nat.Prime 0x11bbdc40d15837166e0d9374d22a5c9d1282b47b4bebc0b43f8d := Hex.ECPP.compact_sound _ 0x1 0x6d12248e2eea662ae345245626e87ae81696952f79b799ddd1f 0x4d79979e13c75c409c0eeda5900138d35eee9f8b0e23be3eb6d _ cert6e3fa24230cd9 (by decide +kernel)
  have cert40350bf2df98f : Nat.Prime 0x46ef71034560dc59b8364dd348cc4eeb1adec51893dcde7d5151 := Hex.ECPP.compact_sound _ 0x3926934a2f927024963a9f416b1a30f18c20dbb99af8c38c2619 0x95e94c946b68252d2d316a6aef32ea008cb2671519aa241e45d 0x2271355ac6c3dc09c4a5934398381cd096c99063e805012089aa _ cert34de4194ad00f (by decide +kernel)
  have cert29ff0a1c7972a : Nat.Prime 0x246b51849b0c0e6d8fb5e065a6977792151715167925317d4b8fe84bd := Hex.ECPP.compact_sound _ 0x5207465833ad8b2a7ceb0d532fcfa799f39a00f2a24016d64b697ef6 0x58bc64015c0f502de910bfbb8ab6a702bded40a28f16962eb7d0b3e1 0x2202095752b9e05230e3d79ad67bdfaf639a648fb1151dbc7408c1202 _ cert40350bf2df98f (by decide +kernel)
  have certe3fab374cc705 : Nat.Prime 0x30cbca38abbd2754cb8cafa83234ee019a83c423dcedda70b27073d545d := Hex.ECPP.compact_sound _ 0x1e61f332e394b024637d3f2851c36495c5b4f88d30699971a8fd326cee9 0xe7fa68fd00cc3ebbd480e1ed71a612e2c6610528e8f0cfea341973129f 0x5276c088fa7ce523fe6a3d01e255c5bf7708b9d22ec958343d2e972a1c _ cert29ff0a1c7972a (by decide +kernel)
  have cert44cb730c42048 : Nat.Prime 0x2b := by norm_num
  have cert454f63ac30c83 : Nat.Prime 0x67 := by norm_num
  have certd80eae6e96d14 : Nat.Prime 0x89 := by norm_num
  have cert9e0b891bbe815 : Nat.Prime 0x12846b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (43,1), (103,1), (137,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert44cb730c42048 | exact cert454f63ac30c83 | exact certd80eae6e96d14
  have certeeca91fd439b6 : Nat.Prime 0x83 := by norm_num
  have certd91d7697ff49c : Nat.Prime 0x107479 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,3), (3,1), (7,3), (131,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact certeeca91fd439b6
  have cert4bb550e32fd67 : Nat.Prime 0x26166e22527 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (1213547,1), (1078393,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert9e0b891bbe815 | exact certd91d7697ff49c
  have cert6e0ab8a9acf61 : Nat.Prime 0x2022ececf58e9 := by
    apply PartialOrderPrime.sound (b:=19) (L:=[(2,3), (3,3), (2617361179943,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4bb550e32fd67
  have cert0c9ffa973edef : Nat.Prime 0x19662ebca7197fa4089b23 := Hex.ECPP.compact_sound _ 0x0 0x13d7350f63f5588ebf8db2 0x21e8d7815daff8fa455d3 _ cert6e0ab8a9acf61 (by decide +kernel)
  have cert5310c0921ef59 : Nat.Prime 0x779277aeae99174d5ef8dbd0b03e4d1fd := Hex.ECPP.compact_sound _ 0x0 0x1db5faf89abfbbe148fc4daae04e83981 0x2774ed7c8a7b427e68bac9df7928d54b9 _ cert0c9ffa973edef (by decide +kernel)
  have certb1d51db5ac25b : Nat.Prime 0x4342635242361d1b92ee4c22614a89054b := Hex.ECPP.compact_sound _ 0x0 0xb9193f438f6bbafbc69cfae1c0441b3f 0x3e9b9a5b78a583a5856f6a59af882640f9 _ cert5310c0921ef59 (by decide +kernel)
  have cert87b09a82781de : Nat.Prime 0x1872cbb6508d47889be26da7b930eab4cbc9d33 := Hex.ECPP.compact_sound _ 0x1872cbb6508d47889be26da7b930eab49a83990 0xf05a35b5f41861a75e047c16d7395f34d61f69 0x18626c62234da5b460331989bdc36a3335dfd6e _ certb1d51db5ac25b (by decide +kernel)
  have cert578afe5f3039b : Nat.Prime 0x56a6d5dc92ed4b59c0a6fc85e036d4a281fd46fe2ef := Hex.ECPP.compact_sound _ 0x1a63ff563c9ca41a5d790a55e234ae43ec60f064558 0x4aa31a6d58769663d1baeb042a9f4f2836526cbebf8 0x275e9d6290e4a60b4934939bb918c9a724c8215e2a _ cert87b09a82781de (by decide +kernel)
  have cert3e7011826be3b : Nat.Prime 0x4f7aa0a1d3c1104c75cc3df6ec15c4caefa546b11d097e23 := Hex.ECPP.compact_sound _ 0x0 0x310aa93f85ff8bf3ac4eff3da4fd978c4d5b31d37d05215c 0x3c71344f921ab63063e92fbf523ac42f02b5247cb939c608 _ cert578afe5f3039b (by decide +kernel)
  have cert1e13e5ffe752e : Nat.Prime 0x18d65232922c5517e4cfd35d04a8ee54f5fe39c89271467ef := Hex.ECPP.compact_sound _ 0x18d65232922c5517e4cfd35d04a8ee54f5fe39a6555b467ef 0x3d3ff1afb63064f30d755a293836853d39a16e611cc01c27 0xba5d7a33eef6703f77ed4232a4cfeeae486d09c68f0f2a8d _ cert3e7011826be3b (by decide +kernel)
  have certd4e50642596f1 : Nat.Prime 0x7926603ea659782ca559ed55e727108fea8576196c29d5e733a75 := Hex.ECPP.compact_sound _ 0x0 0x4b57ce04b028ea6ab87b8348572a5002b633a587005cf2a78185d 0x5e3ac9d071148fa63fec282b6f3a25e457989c6b1538a6d298ce2 _ cert1e13e5ffe752e (by decide +kernel)
  have cert6f938c6734de4 : Nat.Prime 0x30b8c35fb16b8ea03b5c80a764562a960d64795fc58b35fab7ad49590d299 := Hex.ECPP.compact_sound _ 0x0 0x2a11bd7e94c7a28b6f2884da6da4c29b672b985f168a0ffec76eb832b4197 0x2372cb274f795539711ee297532de3e66d92cca811bf1eec88ca1070b66f9 _ certd4e50642596f1 (by decide +kernel)
  have cert3d914f9348c9c : Nat.Prime 0x29 := by norm_num
  have cert3e1e967e9b793 : Nat.Prime 0x3b := by norm_num
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have certbcaf44f4041e6 : Nat.Prime 0x32b := by norm_num
  have cert8bf78b009e2a5 : Nat.Prime 0x86f5df := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (7,1), (19,1), (41,1), (811,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert9400f1b21cb52 | exact cert3d914f9348c9c | exact certbcaf44f4041e6
  have cert89f9529606775 : Nat.Prime 0x7617233 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,1), (7,1), (8844767,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert8bf78b009e2a5
  have cert0719adf83fc0e : Nat.Prime 0xc920bdf9c46b89 := by
    apply PartialOrderPrime.sound (b:=22) (L:=[(2,3), (3,3), (5,3), (7,1), (41,1), (59,1), (123826739,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert3d914f9348c9c | exact cert3e1e967e9b793 | exact cert89f9529606775
  have cert2b3d9a3ec2016 : Nat.Prime 0x6f3c70af75801ab3803 := Hex.ECPP.compact_sound _ 0x0 0x15a0a5f6c9607712b02 0x6b1b1e8bc6727c7a2c _ cert0719adf83fc0e (by decide +kernel)
  have cert5f6f6ebc86dab : Nat.Prime 0xc298ef3c3b82415a932a8b4cf := Hex.ECPP.compact_sound _ 0x0 0x828a371d60d102a5352b6fdb8 0xbce702b037f687da97583a855 _ cert2b3d9a3ec2016 (by decide +kernel)
  have certe253f1f30bd91 : Nat.Prime 0x452c5d0a69274e3e784c77dde5dd := Hex.ECPP.compact_sound _ 0x0 0x3a60fea00987764aa5500e24a722 0xedc4bc23122ecf7083a9c16f00b _ cert5f6f6ebc86dab (by decide +kernel)
  have certff2d01ec1558e : Nat.Prime 0x65f877ff1238f49ebe3b29c69381d2613f5 := Hex.ECPP.compact_sound _ 0x0 0x60691b07e09c7a4f1683d6dae749b59bd18 0x3424e9d46de7dcff781596018170eb263b9 _ certe253f1f30bd91 (by decide +kernel)
  have cert3eddf19d0b882 : Nat.Prime 0x90416589473034d4f11b4eff4e52eb3032fea745395e7 := Hex.ECPP.compact_sound _ 0x0 0x717d76a0e1a55b41546caad509bd4b48537011f348e27 0x568b2fbb0366dddffb708b513eca5f088e04729d4c23e _ certff2d01ec1558e (by decide +kernel)
  have cert4c14d2aaac012 : Nat.Prime 0x6c310c26f564279fb4d47b53cf8a42d160d488df5830f3 := Hex.ECPP.compact_sound _ 0x6c310c26f564279fb4d47b53cf8a42d160d488153830f3 0x4c6c0bad66b388d23cb8b8ac1fad6617753240d8aa2198 0x156b9b474d546960f17e33f73dc0bd3d1541ab43a01261 _ cert3eddf19d0b882 (by decide +kernel)
  have certb15f390fa8349 : Nat.Prime 0x6518b7bd325a01777f6a712a652d8bc530e463f7a2fda8244ab := Hex.ECPP.compact_sound _ 0x6518b7bd325a01777f6a712a652d8bc530e463f780c092244ab 0x1336e4751e86b270215e88197a89a568917354e9c58e6a2d818 0x394c7fc0ae252af14d44586030ec3056c4ec285e547e9c1dc45 _ cert4c14d2aaac012 (by decide +kernel)
  have cert9cf13d84763a1 : Nat.Prime 0x7cca82cd8a2719cf814763b0553c92e30b620e9d6a5f0b3589883 := Hex.ECPP.compact_sound _ 0x0 0x7e9ed5cc3656fcb35bb8c314de267e3b2f3eb3f8fa03c80fc1bb 0x228c5e422f907b53fa38ba55d575bf80d86dad9c76400eb2ed629 _ certb15f390fa8349 (by decide +kernel)
  have cert6c8abe4dd36ac : Nat.Prime 0x46ae374be8729b776e69ee2f7c9714d038a036d021e41b33827a7d90b := Hex.ECPP.compact_sound _ 0x0 0x107a8a2b869ffc50cbfb00e68270724fe6f53f610a069741f8448a414 0x3a99e43fa76ce7aa30cf1478f82bfbc9d5aef4679d87a946298a78fbd _ cert9cf13d84763a1 (by decide +kernel)
  have cert3950d9677a9cd : Nat.Prime 0x3d5abaa7b2326bb25ec21fa21c2eeac85d973e428c4df7c969c92e09c60ad7 := Hex.ECPP.compact_sound _ 0x3d5abaa7b2326bb25ec21fa21c2eeac85d973e428c403409727b543c260ad7 0x3c036eec08102d5d48a49388ade24a02d70c0b1073a38294ee95d6e731363d 0xf69325dd21daf77a52776781ea80f3691986f0485f43266f015d4ce0fd589 _ cert6c8abe4dd36ac (by decide +kernel)
  have cert4ae22f1871c4a : Nat.Prime 0xac8f2cf7a52dcee5aa81f8f7ef43f4551ed41a86c9b036f7d2403e4dbd6f4fbd := Hex.ECPP.compact_sound _ 0xa1749aa9fc51cdb603a2891853f2d7790cc0ad9d01043a1f2bec42c6ae68012d 0x7102187e8d66450d231e44fc628680ce185058c049cd83bb7bf2088eeed7a2db 0x6238ef7b9db73c90d36cbe3d34d9be458807c3074dca7fd3b7f0e4c2b081d3c4 _ cert3950d9677a9cd (by decide +kernel)
  have cert9246e4e7b7726 : Nat.Prime 0x4b7ea3ac58440a847a98dcec78adbae5733e2ce8edc46eba5fec36ce08331a60b := Hex.ECPP.compact_sound _ 0x0 0x63f1b5ca21f0184d9c07bd3913eec3bc63a610703b5f23366ae8c341c166c409 0x386e06a5d505f5772c5fd3e1e47769a4d4a07c73a9b613d15ccf1ba5b37fc85f6 _ cert4ae22f1871c4a (by decide +kernel)
  have cert841dde65398af : Nat.Prime 0x631636d233d94dcde0e8a1f65e64054d13a2d4e862165e87a98d15f42caf1dae03 := Hex.ECPP.compact_sound _ 0x0 0x19ae3ea3ce9c34fee78957baa04c53027634db195e83a3c5baa2ae21fae80a22d8 0x4cc3c8e8e5fdbfb2bf03a674df87f8274917da62b295c512f6bb714719b8728af1 _ cert9246e4e7b7726 (by decide +kernel)
  have certe05176f2600a1 : Nat.Prime 0x12942a4769b8be969a2b9e5e31b2c0fe7350fbfebfe1b76e843171abfffad3488a7 := Hex.ECPP.compact_sound _ 0x0 0x376b3e192a7e0ce2a0544b9ed769eaa5a770588e5d12df0d34f791ecb11b1cbaa5 0x5dfb2789e1b86359cbdf4ff4bc2870e24ab9eb3595d7a6f4bdc6431c98cce8cfe4 _ cert841dde65398af (by decide +kernel)
  have cert6f2b06db05b7a : Nat.Prime 0x1411f := by norm_num
  have certeb79d7629db2f : Nat.Prime 0x2fab := by norm_num
  have cert08770ee334aa6 : Nat.Prime 0x1ad031 := by
    apply PartialOrderPrime.sound (b:=10) (L:=[(2,4), (3,2), (12203,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certeb79d7629db2f
  have certb1c23c3a57c95 : Nat.Prime 0x1c60f0acd9a81 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,7), (3,3), (82207,1), (1757233,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert6f2b06db05b7a | exact cert08770ee334aa6
  have certbec580c744ff3 : Nat.Prime 0xcbf983e023a6955e638b := Hex.ECPP.compact_sound _ 0x0 0xb5a38abd2d8c968333db 0x5aa188addf642e87e11a _ certb1c23c3a57c95 (by decide +kernel)
  have cert9dc3bc47e2bf8 : Nat.Prime 0x1b3ca3129320ce302c94b41f7 := Hex.ECPP.compact_sound _ 0x0 0x53a4fceeda24ed9cff5f499f 0xf5b8989e94f2619c5a4a7837 _ certbec580c744ff3 (by decide +kernel)
  have cert66f86b456c7e5 : Nat.Prime 0x22acd80eecee9ebaf979dbd950551fd7f377 := Hex.ECPP.compact_sound _ 0x0 0x1e83b5d0d591fa209f5310459906fc9e1763 0x21218e2219b376cc548b33c89c1dcad83a8 _ cert9dc3bc47e2bf8 (by decide +kernel)
  have cert91bf5d899f279 : Nat.Prime 0x360035f8550d8f8f9f236445acedf036105c9172a494b671 := Hex.ECPP.compact_sound _ 0x0 0xe3551394bf0ee84947703a5b12b82cca4948dc4deece152 0x1401595abe04a68cae6c822dd5094b1e8ccad85c1a56e4c1 _ cert66f86b456c7e5 (by decide +kernel)
  have certb1ca49b879289 : Nat.Prime 0x25fc0c931a5c55094a8f5d6e0aba1231c72080a7100d39e1d91196b93 := Hex.ECPP.compact_sound _ 0x0 0x16a10fb4a7996fde536de23ffd0565633358c0fb4493e5bdbd0203e0c 0x1f342c5ff47c70c550b08b7ea3805a5a567d3d8b299db392326593286 _ cert91bf5d899f279 (by decide +kernel)
  have certa249691360c7e : Nat.Prime 0x2a5a13531c793e6cbd5c3036f035cf3a8d70e34406ca23e3aa23a4717cffef1 := Hex.ECPP.compact_sound _ 0x0 0x2dacc609c5ac98727b8040200b66e87152d0094f23169933ccb04b3f2ef37 0xfed49705ae8878f1b154e864258ef29c1504d13374d1b03ae7b44e67ab71c3 _ certb1ca49b879289 (by decide +kernel)
  have certdbca1e46d4ec7 : Nat.Prime 0x2769ab13cbf36473b988166e60325344fe1827ab350ba8e792ff399cabe210b4f7d := Hex.ECPP.compact_sound _ 0x2769ab13cbf36473b988166e60325344fe1827ab350ba8e792ff399cabe1df6ebda 0x21d4b30bac973e8ae1d2223ead16efffc99160fdc0bb413a30a2e0def41a9d103dd 0x175afea0df5c90c11f99bff981c1a836c77a7d9ce784302c047c7d620f8f2270e3d _ certa249691360c7e (by decide +kernel)
  exact ⟨cert66c3c60665067, cert28e0d976138d9, cert2e249d0e9d08c, cert408f5fa77a919, certe3fab374cc705, cert6f938c6734de4, certe05176f2600a1, certdbca1e46d4ec7⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock64 : Nat.Prime 0xe8517bcc7fce52e2794bf8d8c9bf7a9151f371c43342babe032b682a4be84f021 ∧ Nat.Prime 0xe65a0ae1b00c39daeb959c4295c6b1fa697dc31231c64995c0198b8c8e84a44fb ∧ Nat.Prime 0x2b1ae9c2c1c7ef166b395c3937c759ba507fde67656b13aafec6d170ca02744ed965 ∧ Nat.Prime 0x1146a0b9f5ffcd03806005cdd057acc288065d4ef913eb0dd8c0e2471d649635a792f3f37b ∧ Nat.Prime 0x82af7cd4bb53c82909991b38daed3a0e83a51fc9c968d7ffd3d9fe20ed02c9984f4b ∧ Nat.Prime 0x4aecf3e045f9fd0f153677acd43b7a9f8385581e0cf0e6e90f0f10bc33b73e6360554f85acf1 ∧ Nat.Prime 0xa784ecb7f0cdabf68ca9107a767d9fce9bf19cb5084bfcfbbbeaeb1b2cac5c0c6578087173 ∧ Nat.Prime 0x3ac3b5459636981cd8668351d560f9962e1bd87000c2c487b3ef5fe375b1971e17c3723ed5f7c55c7d75 := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have certf37ca4317c3ef : Nat.Prime 0x854b := by norm_num
  have cert0788979fc9366 : Nat.Prime 0x16f := by norm_num
  have cert022284656edac : Nat.Prime 0x1f97 := by norm_num
  have cert9ece343aa4a84 : Nat.Prime 0x5a92f3 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (367,1), (8087,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert0788979fc9366 | exact cert022284656edac
  have cert1d43f70a0bbc3 : Nat.Prime 0x11af547c927 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (34123,1), (5935859,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certf37ca4317c3ef | exact cert9ece343aa4a84
  have certa5d6902012053 : Nat.Prime 0xf7f8e21b1bd39fb21 := Hex.ECPP.compact_sound _ 0x0 0xd2e79241c69940895 0x2105c1126e7b348a0 _ cert1d43f70a0bbc3 (by decide +kernel)
  have certcfd5aa58e4187 : Nat.Prime 0x78468a657bb7e02480820a01d965 := Hex.ECPP.compact_sound _ 0x0 0x4fd2e25bf86e1a4c146113fdbae2 0x316078bf1507fe1a648296910980 _ certa5d6902012053 (by decide +kernel)
  have certb88dc68af8aba : Nat.Prime 0xa04d3f815911b15a51ff48a7a664463cd := Hex.ECPP.compact_sound _ 0x0 0x16c399d3ad39120152ba6ffcd3ac4eb4b 0x5b2b9ade5cfe60096ecd99cc1ff716c2f _ certcfd5aa58e4187 (by decide +kernel)
  have cert0daec0b35afdc : Nat.Prime 0x145f7147275ae0a3338e36b20f03cbf7e2cb9 := Hex.ECPP.compact_sound _ 0x0 0x56d3bf32897d9c4462e6b8043f678d53d501 0xc183de2e97f0241167820f71e6f59a85040b _ certb88dc68af8aba (by decide +kernel)
  have cert634cee4bd3102 : Nat.Prime 0x5037ce082af5d4829aee0eb4044f55485496f3 := Hex.ECPP.compact_sound _ 0x0 0x4fbb91c1641edd40a853a0d46a370129fde46 0x345162211eb926667e3c8af239b459457fd3fa _ cert0daec0b35afdc (by decide +kernel)
  have certbe0070186d81e : Nat.Prime 0x3610f8ac67ca7384ade16ba0d8c5ba2a312d890b021 := Hex.ECPP.compact_sound _ 0x0 0x2e1f9d5b9f83dfb3bd49d49dbd8d9cc3e18777db3e3 0x12e524993df0caa0a8cb5718c88771c1e83306ccae3 _ cert634cee4bd3102 (by decide +kernel)
  have cert640fd0fb68470 : Nat.Prime 0x135c1fa65ffbdc3d8a1baa1210cff4e17070212dca1193465c4deced762aecbb9 := Hex.ECPP.compact_sound _ 0x0 0x19e2c7f40354880ea375da8d37d34f963fec89a1e0ed6664af295d74cd810b03 0x6bc9a54d033aafde700d3fdfd37667850e93c124d025d1e1f11db9957f18a6c4 _ certbe0070186d81e (by decide +kernel)
  have certad468a8b53641 : Nat.Prime 0xe8517bcc7fce52e2794bf8d8c9bf7a9151f371c43342babe032b682a4be84f021 := Hex.ECPP.compact_sound _ 0xe8517bcc7fce52e2794bf8d8c9bf7a9151f371c43342babe032b682a4b58c1021 0xca23ffd3b8eff260ef2356698d787d09a11a09ec50fc9340e785ec156809c7e96 0x84020027b7fd96eb4abd27c8c8afc1cc404d6c70fbce5dced524d187ac358ad45 _ cert640fd0fb68470 (by decide +kernel)
  have cert454f63ac30c83 : Nat.Prime 0x67 := by norm_num
  have certb26ac45aca5d0 : Nat.Prime 0xcbb := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert27d719c754aac : Nat.Prime 0x115 := by norm_num
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have cert4c970004b0678 : Nat.Prime 0x101 := by norm_num
  have cert7ba3e8fe9bf5b : Nat.Prime 0x5817c1 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,6), (3,3), (13,1), (257,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert3fdba35f04dc8 | exact cert4c970004b0678
  have cert5b0a3803ace7e : Nat.Prime 0x3b9310653 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (5,1), (277,1), (5773249,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert27d719c754aac | exact cert7ba3e8fe9bf5b
  have cert040123e77a764 : Nat.Prime 0x30463f21ac7167b9 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,3), (3,4), (103,1), (3259,1), (15991899731,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert454f63ac30c83 | exact certb26ac45aca5d0 | exact cert5b0a3803ace7e
  have cert648ae0b636ddd : Nat.Prime 0x3de9ca6af0d428f3b31d3d5eb := Hex.ECPP.compact_sound _ 0x0 0x124efd29984878302c1e81c2a 0x2a80445626cb64cb9b27038ac _ cert040123e77a764 (by decide +kernel)
  have cert3a8a7902ee4ec : Nat.Prime 0xb2b9e352b53470a3c4f4301bfa15 := Hex.ECPP.compact_sound _ 0x0 0x2266d4698f73838cadb5f2bbac20 0x43b43d5a0c618c7a0deb9d074f58 _ cert648ae0b636ddd (by decide +kernel)
  have certdedf0e03d8df6 : Nat.Prime 0x5c0a22372ab5716cf545d0d77ae03a0cc595 := Hex.ECPP.compact_sound _ 0x0 0x4088b6cbdaf17367b22e5d0eba0b0d39acf7 0xf696ea4a85b928f4eecf4bcf61168fd6aea _ cert3a8a7902ee4ec (by decide +kernel)
  have certc25d999735306 : Nat.Prime 0x82d9885d00adca0a1a697a9399d5c966d2df04537 := Hex.ECPP.compact_sound _ 0x0 0x351c0a7904a4ef110d669f72b1f6991d925b5c49c 0x5c4abf31933172a26d9be278c676503f336fb4039 _ certdedf0e03d8df6 (by decide +kernel)
  have cert54ef34cc765e5 : Nat.Prime 0x330df56d9835d7bab7f5e98052c6d33424574d67a9c62303 := Hex.ECPP.compact_sound _ 0x0 0x6700f386f813c7450a5b3a93ce4b48708ab913cd1b543f1 0x17a9392e85bebbe2a14a4bc5cd2c5d0ce740b5d69cc213a4 _ certc25d999735306 (by decide +kernel)
  have cert41e25d50e53e2 : Nat.Prime 0xac4f1c51e1b5b8162cddf411331226866bb2e34d5e5082afb := Hex.ECPP.compact_sound _ 0xac4f1c51e1b5b8162cddf411331226866bb2e34d5dc0f4afb 0x1f2f07929f6655f106dc950ffdc5bb34557f48ebc98c13749 0x514155c366140c49ad9d28cd42d9b5a86897c45d6489b9586 _ cert54ef34cc765e5 (by decide +kernel)
  have cert2f8882856103d : Nat.Prime 0x1edfd5d048ec1639d32e8e0723ec84a512b5ea62dd5312c501cd89 := Hex.ECPP.compact_sound _ 0x1edfd5d048ec1639d32e8e0723ec84a512b5ea62dd5312bc08ed89 0x1051c2b02688f96161e9eaf7f4e15c37a7728c92027525efeabe3d 0x1e82fa79b8ed8209861c0e41da77916dd1b974338c4090a43650be _ cert41e25d50e53e2 (by decide +kernel)
  have certc988d0190e5ea : Nat.Prime 0xe65a0ae1b00c39daeb959c4295c6b1fa697dc31231c64995c0198b8c8e84a44fb := Hex.ECPP.compact_sound _ 0xe65a0ae1b00c39daeb959c4295c6b1fa697dc31231c64995c0198b8c8df5164fb 0x41581a8cd32dc9c8fe1ec5406be3be3b21576ed91f8024de6407286dce9a68f87 0x2c65ea5c4dc3fa200c50388d280f687eab71aa0daf0b2ab52d3c241ada153051f _ cert2f8882856103d (by decide +kernel)
  have cert535fa30d7e25d : Nat.Prime 0x17 := by norm_num
  have cert8ec5f9f249924 : Nat.Prime 0x65b := by norm_num
  have certec56909220cd2 : Nat.Prime 0x2faa9 := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,3), (3,1), (5,1), (1627,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert8ec5f9f249924
  have certeb8f0622c5558 : Nat.Prime 0x6b3fc5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,2), (195241,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certec56909220cd2
  have certc2c926a1483c1 : Nat.Prime 0xc641 := by norm_num
  have certbb13cf754731a : Nat.Prime 0x8b65b5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,2), (5,1), (50753,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact certc2c926a1483c1
  have certa7d6b838e5821 : Nat.Prime 0x15e6567b6dbb7 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (7028677,1), (9135541,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certeb8f0622c5558 | exact certbb13cf754731a
  have cert20e6c1e793622 : Nat.Prime 0x236a7fdb9b751f3 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,2), (23,1), (385264601455543,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert535fa30d7e25d | exact certa7d6b838e5821
  have cert696a792c7ef09 : Nat.Prime 0x48e70b7800ef441d09598d7b := Hex.ECPP.compact_sound _ 0x0 0x257b6e72acb8211b8a331dd1 0x3904eda64312db125c94c9da _ cert20e6c1e793622 (by decide +kernel)
  have certbe87a3660c32e : Nat.Prime 0x3de937f6ccf55242a5b3dbdec7ac9a6a9 := Hex.ECPP.compact_sound _ 0x0 0x6098250b493cab884fb4db0a6c80c769 0x7065cab1abc8ee175a26bf37d1c8da66 _ cert696a792c7ef09 (by decide +kernel)
  have cert9a5902b07f21a : Nat.Prime 0x3a9165de1e7b019159b6b4dcfd5a11df0942ced5 := Hex.ECPP.compact_sound _ 0x39c5c9299db32f582b11d92705e367c3c5bdd057 0x382207a354d66c92582128017bfdcc8ffea3d8ba 0x365d8efa938c1da867a5f09c300d3e02250f582e _ certbe87a3660c32e (by decide +kernel)
  have cert7e62484dc34b3 : Nat.Prime 0x503011f89cbb69a58154a4b108365e243658dffd78b := Hex.ECPP.compact_sound _ 0x503011f89cbb69a58154a4b108365e243658aeb73e8 0x32cfaacf7f807ca8ad1787da9391026007ff054f525 0x1a91edfd37cc1cfd1eca3c6ba3654735bf4e6fee1aa _ cert9a5902b07f21a (by decide +kernel)
  have cert328a650010903 : Nat.Prime 0x10740fd2eb52bdaf5e30dd38cf0988ac95a654bf8b2edea3983 := Hex.ECPP.compact_sound _ 0x10740fd2eb52bdaf5e30dd38cf0988ac95a44b536570eea3983 0xfa70b0c3918014a238a32b7aa07110653010f03b110eef7b96 0xb02dce246b5ff7bca76a996952eeb18fa469dd0a123aee8ea7 _ cert7e62484dc34b3 (by decide +kernel)
  have cert2fdaea9e92c76 : Nat.Prime 0x2deb53827e9d6c207514e21fd83286d7bc159262d8dad2885330cffae85 := Hex.ECPP.compact_sound _ 0x223d1600000 0x1b66cf6c83a941def3645c5730a2d111153f2d8f4588248c663a81aea54 0x29c0b27b2a06947e211f754bef5fc8be1f9821b7ac4a2034b8f42e3961b _ cert328a650010903 (by decide +kernel)
  have cert95e34ab16a68a : Nat.Prime 0x2b1ae9c2c1c7ef166b395c3937c759ba507fde67656b13aafec6d170ca02744ed965 := Hex.ECPP.compact_sound _ 0x94710a683388a4c6c81fdecadbbb7d40375ab5e813d6fc0d676523defa077b8eee7 0x116bea749021068764c7c7c73dd6ad12ce84a636533c2449ab457a303e0835df671f 0x261af24b79a0f23bc35543597e2845c66202db8bc7e52479e352bc694d6f4946f07 _ cert2fdaea9e92c76 (by decide +kernel)
  have cert4523540f1504c : Nat.Prime 0x11 := by norm_num
  have cert73d3f1ba06258 : Nat.Prime 0xa7 := by norm_num
  have cert49d180ecf5613 : Nat.Prime 0x43 := by norm_num
  have cert3380f3fe3a564 : Nat.Prime 0xd13 := by norm_num
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have cert7ccce4881ea5d : Nat.Prime 0x1bce3 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (5,1), (7,1), (1627,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert8ec5f9f249924
  have certd89caff2378e0 : Nat.Prime 0x17c932672d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (67,1), (3347,1), (113891,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert49d180ecf5613 | exact cert3380f3fe3a564 | exact cert7ccce4881ea5d
  have cert456d5d90e789d : Nat.Prime 0x2e5e32e44725ef1 := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,4), (3,2), (5,1), (17,1), (167,1), (102159771437,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4523540f1504c | exact cert73d3f1ba06258 | exact certd89caff2378e0
  have cert58ee74f39aa0f : Nat.Prime 0x88ee2e49c975aa5d7 := Hex.ECPP.compact_sound _ 0x0 0xecc20566f0a1ec62 0x1adad7360ab0ae3dc _ cert456d5d90e789d (by decide +kernel)
  have cert0af35d4289b59 : Nat.Prime 0x10b90eba436e96927f047240136f := Hex.ECPP.compact_sound _ 0x10b90eba436e96927f046f2bafcc 0xce3e372f4f402310c33d709263a 0x21d1f1818dabf535b823bf5f0f7 _ cert58ee74f39aa0f (by decide +kernel)
  have cert68a930b56a54e : Nat.Prime 0x2c76200bd14ddb14e10c48865d4a2ace1 := Hex.ECPP.compact_sound _ 0x17a0e90aceb312120209f7f7a246a848d 0xd15ba8b5797698cc6e1ea0fca0a04fc8 0x68bba99405ff81f1c7ef934e86117e0a _ cert0af35d4289b59 (by decide +kernel)
  have cert64136d8543478 : Nat.Prime 0x525ecc87e3004eff1c3edaa8b77dfb8637ecd01 := Hex.ECPP.compact_sound _ 0x2af55025bc5b3afbde120be150425dc3946f04e 0x15e59e5cb37088b1cf82b6cec77814bcde566f7 0x46b96e58a177df3d57e9f42f0ac82bbafbe9e2e _ cert68a930b56a54e (by decide +kernel)
  have cert108b3e37f6a5e : Nat.Prime 0x41d786f03d6671d5256259cfff9fd1233b95f1e669e49 := Hex.ECPP.compact_sound _ 0x41d786f03d6671d5256259cfff9fd1233b95f156dbe49 0xb580599a8b3d1f319a5dd103a9841497380cbd9edcdf 0x17066fc7a74bd773b71b04e0e6bb54417e7eeb22c3bc1 _ cert64136d8543478 (by decide +kernel)
  have certbd0dd74e10569 : Nat.Prime 0x318516815c0f0f2a1df35621d9e7fd601e7b61ea4733770bc6f36d := Hex.ECPP.compact_sound _ 0x0 0x1e448329bb80c11d64745998e37e2a0ab6d389db7d88c958f868b7 0x377078feb1c44b0c3a54798e4f5c36fd00ed34e3f2cc2b115c26d _ cert108b3e37f6a5e (by decide +kernel)
  have cert7838f3d937ad6 : Nat.Prime 0x948f4384142d2d7e59da02658db345c16aa5ea2c27a95a727713c0d := Hex.ECPP.compact_sound _ 0x0 0xe9897bd18f713ae4288e01308fb6896d042744b0dafd13b0a4271 0x7fe81aa11ed17f633f059b5eba6fb5d1163c5b7df1b1084033957d6 _ certbd0dd74e10569 (by decide +kernel)
  have certc10b7760f5a53 : Nat.Prime 0x7e43530dfd75f5ae6735be1177d2e6729c8c50ecc9c5d6ce0fbee372241 := Hex.ECPP.compact_sound _ 0x3821b19097ffda23ddacbb23aae6188309e243459f1581d725a3c376209 0x4e8c85b707f0d75b4aa23f61c0104d912e4b38ee7e10041eb32ca115644 0x60749a70eec07fdff40dfd27a21d800af2079acf484cffcefae19defb3d _ cert7838f3d937ad6 (by decide +kernel)
  have certa6bfe1dbcc868 : Nat.Prime 0x844e0bc768d6daafffa61069cdcebdeb5004c3dff8c63e07e571a57197f449 := Hex.ECPP.compact_sound _ 0x4159f03539b3decde71dd9d3df088e6ea84b98159e859cb953f239de1f819e 0x254623702f88344a55e9ec3fc7a477e17c66376966bed9aeeabd1b4ff6de21 0x52d64a9bd064f184b23d4124ebbb04fe7d08a6baf961d166f8fe89dfda0f00 _ certc10b7760f5a53 (by decide +kernel)
  have certd4907f220594f : Nat.Prime 0xff92d2f8df20a8c86212454ca1b31115e1ca4fa8965d4c0437309c669635f5a007 := Hex.ECPP.compact_sound _ 0xff92d2f8df20a8c86212454ca1b31115e1ca4fa8965d4bf67370a518bc6855a007 0x801ff35ccc9d921e5b1366682e30bf763f03c1a6948fb26d191a2112dbf84e8386 0x4daef6f9e98d3792b0dd56555d83747ad8de1b8223e7b0c148778aff6c859c7481 _ certa6bfe1dbcc868 (by decide +kernel)
  have cert10c887d18a643 : Nat.Prime 0xac665ab0410357daaba7b31f21537a9673077850d0a13acc13b0f9197effd09039443 := Hex.ECPP.compact_sound _ 0xac665ab0410357daaba7b31f21537a9673077850d0a13acc12d4bd1a0a2233b639443 0xa28600457696ea5b2487ed547837c244334f7804430ba4b4e8752876837d564a133d 0x7a452fc2b74bee326c174075cdeaa7865beb6dab72f9d8547df1f1e2afb74a8811357 _ certd4907f220594f (by decide +kernel)
  have cert673d4f9319773 : Nat.Prime 0x1146a0b9f5ffcd03806005cdd057acc288065d4ef913eb0dd8c0e2471d649635a792f3f37b := Hex.ECPP.compact_sound _ 0x0 0x6a94d557edadbfe411dc5bd79281d5792a5c3460ac8555ff3177016fa28f3adbdf6526db2 0x2573ea05568b09195c80e0395389562f82683588ce9f3a2845645db0d5f5c9de49d6d525c _ cert10c887d18a643 (by decide +kernel)
  have certf292c8c5c2fe9 : Nat.Prime 0x23b := by norm_num
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have cert16c6411a67ff8 : Nat.Prime 0x55d := by norm_num
  have certac2a41af69b83 : Nat.Prime 0x1981 := by norm_num
  have cert59b5b4d8452ed : Nat.Prime 0x3037e5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (11,2), (6529,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4fc82b26aecb4 | exact certac2a41af69b83
  have cert9e1c34505eca1 : Nat.Prime 0x74ad485e9b9 := by
    apply PartialOrderPrime.sound (b:=26) (L:=[(2,3), (3,1), (7,1), (11,1), (1373,1), (3160037,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert4fc82b26aecb4 | exact cert16c6411a67ff8 | exact cert59b5b4d8452ed
  have cert691149299a218 : Nat.Prime 0x330bcfa9640f1 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,4), (7,1), (8017974520249,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert9e1c34505eca1
  have cert5f35225fd45c7 : Nat.Prime 0x66179f52c81e3 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (898013146267889,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert691149299a218
  have certec963418f50e1 : Nat.Prime 0xaac904463b447fcd := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,1), (571,1), (1796026292535779,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certf292c8c5c2fe9 | exact cert5f35225fd45c7
  have cert776e95349157e : Nat.Prime 0x13815a9ce7473ce5c187132d1 := Hex.ECPP.compact_sound _ 0x0 0x49833444489c9d7085cba36f 0x323a924ae40332e13e99c0bb _ certec963418f50e1 (by decide +kernel)
  have cert542813d5c50df : Nat.Prime 0x4c1b93ecba760cb670a47f3607c1bb2a969 := Hex.ECPP.compact_sound _ 0x0 0x3e6e6e5754c757cbf5bc019f8ccda98c676 0x49df54b3b771530a5ce9b1e6583f9d435b7 _ cert776e95349157e (by decide +kernel)
  have cert2d8c4dc0eb24d : Nat.Prime 0x4e31e2613439a5b3589a9507edc29c46b34b55a81d := Hex.ECPP.compact_sound _ 0x0 0x2d27bd80f2e3fc3f788eacc678a4ef4255f14c412e 0x4ab24bfc4c9cb839c493fd62b8aa27eb886f73afd1 _ cert542813d5c50df (by decide +kernel)
  have certb0861aeaeb012 : Nat.Prime 0x3e6a293d7fa21f267f56eac01147574f03972da3b03edc74d9 := Hex.ECPP.compact_sound _ 0x2246163a20561f1fe9c6d993e6e5299c6c21709ac2d144d8f9 0x1b1ef1c59b7ac3fc3be0a3d4d533a0927400f04cfad378a3d6 0x5741a342d39f30cf9fbf481b38d150c626b4bfa893b00bb5c _ cert2d8c4dc0eb24d (by decide +kernel)
  have cert5815d650c0f33 : Nat.Prime 0x8c8973024f2c826c1db2aa832b7b6da7a1d9167bdd3e29a686fd6d641ad65 := Hex.ECPP.compact_sound _ 0x0 0x85013179c43c18748fdd0bc7b76dc527a7b4ed21d3eecf5f11b1c7df0969a 0x278e88ad21e0d18ee7c789a2405fa20a3ce4cdc5a804261964fc8a5bc5f23 _ certb0861aeaeb012 (by decide +kernel)
  have cert87719dcaebe48 : Nat.Prime 0x906135275f56b9fd12828d2cc1abcda81c30ca811079fff33327ded6350f2c5b := Hex.ECPP.compact_sound _ 0x906135275f56b9fd12828d2cc1abcda81c30ca811079fff33327ded631fac8b8 0x13ff3c7b06b2f1be6b69f683558d1820c207982e8c5cc849b305af93aae1908b 0x263d1e7c6a23733d819e4bbee17af6f9872e5caa85b14f757d60ae4b8e7a0ba1 _ cert5815d650c0f33 (by decide +kernel)
  have cert90359a58746bf : Nat.Prime 0x82af7cd4bb53c82909991b38daed3a0e83a51fc9c968d7ffd3d9fe20ed02c9984f4b := Hex.ECPP.compact_sound _ 0xe2a678b0feaecae8df3d05986938604a521776c9acb73ea0c18e5f181bdc4ba30a7 0x5fcf560b94c92bf16f9801714399a6aba6aa4272486c52732db6ac293626c3a2cc27 0x34869711b6a47d768f995ea4db6d8e95d062ff069a1b2590e2a39286a0fed6cbc03 _ cert87719dcaebe48 (by decide +kernel)
  have cert31489056e0916 : Nat.Prime 0x2f := by norm_num
  have cert0337d6fcd298b : Nat.Prime 0x8ad := by norm_num
  have certf3697829779e8 : Nat.Prime 0x98e93 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (47,1), (2221,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert31489056e0916 | exact cert0337d6fcd298b
  have cert4c9de6a555893 : Nat.Prime 0x1855 := by norm_num
  have certd012e669e4823 : Nat.Prime 0x13f5bb := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (3,1), (5,1), (7,1), (6229,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert4c9de6a555893
  have certf6c4c4c732b6d : Nat.Prime 0x10d755c81 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,7), (3,3), (1308091,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certd012e669e4823
  have cert3f93d85bb81cd : Nat.Prime 0x3c5b2c796c0873 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (3,1), (626323,1), (4520762497,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certf3697829779e8 | exact certf6c4c4c732b6d
  have cert2b33ec393d3a0 : Nat.Prime 0x9d720869d3c35d6e6f09409 := Hex.ECPP.compact_sound _ 0x0 0x841fa5ee840bd80bcb86903 0x54a1d36c8a10669bbb36db0 _ cert3f93d85bb81cd (by decide +kernel)
  have cert48c44df44d0b7 : Nat.Prime 0xa0f2154263f286fd0840ce9b23318ba351 := Hex.ECPP.compact_sound _ 0x939556a9f174cf6630c98829c335bf837b 0x6cf2e54cc9f30b52a338ce7049c32251c6 0x47ca4319a50803bfc0a71078bbb42a1aad _ cert2b33ec393d3a0 (by decide +kernel)
  have cert6a3d6f049b916 : Nat.Prime 0x238350f2b1c0f90eaac913aae6ebf7bf5e7adcd4d25 := Hex.ECPP.compact_sound _ 0x19ee18a659299edfb0e380e39557ea7ef3ded44e604 0xc57a9b751e73080b3a330b70b261d488f653c0bba1 0x15c5d5b71c554c3160b206df7a4db29a10542103ece _ cert48c44df44d0b7 (by decide +kernel)
  have cert4ac5eba33c0bb : Nat.Prime 0x359ff9eb7888f41435c340bcdb34364d1f6fb0a23f0e8f := Hex.ECPP.compact_sound _ 0x359ff9eb7888f41435c340bcdb34364d1f6fafd81f0e8f 0x2baf52810fd3870f888dadaf4c8596cd8a9ec7c59419f3 0x27ac6416e343f9860e6fecad7a0f7aff2fa6cdb58cb902 _ cert6a3d6f049b916 (by decide +kernel)
  have cert626c9a3eb1914 : Nat.Prime 0x968c348f92f14e4299aac2ddcbcf1d36b4de963e3554404732ebf := Hex.ECPP.compact_sound _ 0x0 0x5f684fcc85dd5dce61a742c3a812c96029603253dfd5a2e9987ad 0x698dbd58163c49c0d5972ca148571f197941eae8971e48bac232e _ cert4ac5eba33c0bb (by decide +kernel)
  have certfbc4d4d31b579 : Nat.Prime 0x1522a54275af9e2af4cb1bc8160ea42e6062ff4fdf6f805d61c8f42aa449 := Hex.ECPP.compact_sound _ 0x0 0x11912159277a2c7f83d5a6ca24ffe02b7041ceba3085a91b68a59da5b434 0x128a14f25854ddce50fb76818a80db11e7e82e363a9458c7468bd7756b51 _ cert626c9a3eb1914 (by decide +kernel)
  have certca908a12c0706 : Nat.Prime 0x4aecf3e045f9fd0f153677acd43b7a9f8385581e0cf0e6e90f0f10bc33b73e6360554f85acf1 := Hex.ECPP.compact_sound _ 0x3b9a0f17645e4966176710443c5a3728fdaf6842d411bb155b3e5f46a98177bc1c57726bf3e0 0x9731be8977aca5289d7b13d343ad2bbe2e3eff47d3227e4e181cb9888585e03edb7f78f7e52 0x4069b2c694e43ac4c23b6a745b67e6c7033d84ce3b24b7b0adc5e14906dd7c354a22a5c60316 _ certfbc4d4d31b579 (by decide +kernel)
  have certd80eae6e96d14 : Nat.Prime 0x89 := by norm_num
  have certe9ab39f01d431 : Nat.Prime 0x469 := by norm_num
  have cert2a51eb8629d9c : Nat.Prime 0x35bd := by norm_num
  have cert3b4984f9f0218 : Nat.Prime 0x3d0d := by norm_num
  have certfb0dd3e447161 : Nat.Prime 0xc9eb := by norm_num
  have cert3635a91e3da85 : Nat.Prime 0x10f := by norm_num
  have cert2594fcb40fdfd : Nat.Prime 0xe17 := by norm_num
  have certe74e2069f0088 : Nat.Prime 0x4141457 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (5,1), (7,1), (271,1), (3607,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert3635a91e3da85 | exact cert2594fcb40fdfd
  have cert6b87e1bb5916e : Nat.Prime 0x27c3c6505 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (13,1), (68424791,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert3fdba35f04dc8 | exact certe74e2069f0088
  have certfca9d82020eb6 : Nat.Prime 0x2e8d53f06be1eb0e0b00624ac701 := by
    apply PartialOrderPrime.sound (b:=17) (L:=[(2,8), (3,1), (67,1), (137,1), (1129,1), (13757,1), (15629,1), (51691,1), (10674267397,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert49d180ecf5613 | exact certd80eae6e96d14 | exact certe9ab39f01d431 | exact cert2a51eb8629d9c | exact cert3b4984f9f0218 | exact certfb0dd3e447161 | exact cert6b87e1bb5916e
  have cert3637d05b4e4db : Nat.Prime 0x8c02827e4096e186351c4de394fdc103f79 := Hex.ECPP.compact_sound _ 0x3812248a72142571469a8e4a5c551ff639e 0x7735568a5cc5cc47d3dd3b627910e81b12a 0x4d5ffe29b9c163f28d6de7d8ebda39ea760 _ certfca9d82020eb6 (by decide +kernel)
  have certb5eca88f5c4f6 : Nat.Prime 0xdb9d30fa4d5f73858403cfe21d8e8025bd5a0e311 := Hex.ECPP.compact_sound _ 0x0 0xb6a55b2c6c6fdb6695c8234408bcb4a40c49cb549 0x6f5202c4a189edcbadad590d72efe5beec7e3e68e _ cert3637d05b4e4db (by decide +kernel)
  have certfb5b9693ea3ef : Nat.Prime 0x398053e7110e302f39fe8c7daf1e06e0f8e2afe51dd86abb79cb := Hex.ECPP.compact_sound _ 0x398053e7110e302f39fe8c7daf1e06e0f8e2afe51dd861c299cb 0x11938d07fd001b8c9ad6320ff2e46bc4763ae170359e2ffdc41 0x2338a02b37f9b1e8f0194163665475c5402974a595b040b76537 _ certb5eca88f5c4f6 (by decide +kernel)
  have cert5efe0dbf24374 : Nat.Prime 0x10048f5f4df043cc27d7b882c2d6f5eda285c91a75c73ff1ed5bcc1 := Hex.ECPP.compact_sound _ 0x0 0xbe6e655e66b159048d447839989801a97616a0f6890c8509219ad2 0xec5b6b6c9513ebbed84a73b6d463171fcfc9d7dc17fdeaff70815d _ certfb5b9693ea3ef (by decide +kernel)
  have cert0cfee052b8fd5 : Nat.Prime 0x1774a65f8fa73304df8233527f69c44ddf94065d1811f8b22be4b2a3551ca5c3 := Hex.ECPP.compact_sound _ 0x0 0x79bdeb2977fa06d8aec720c42551e1ee17dc5f2e741c26ef0e67ab45f2f2fb1 0x82e90bf3c8bc9b662daf642fc0a4c2a986dc4b21f077e4a2f536ece2ec53cde _ cert5efe0dbf24374 (by decide +kernel)
  have certee05bcbed5488 : Nat.Prime 0x2242f3c535e54a15ee3a3ed750fc8e2d7f55eed5dd384a9ad9e6cd729391965e4c3 := Hex.ECPP.compact_sound _ 0x0 0x1493dc0736434e0942e9bda205086b1e34a32d92db3490f7cf91a1712f4cf1ff9df 0x1e124ff45188910c2de9d5d424ca1265c0fc215e5f30aa0569fac8a9aea0aa4b18c _ cert0cfee052b8fd5 (by decide +kernel)
  have cert8a9c6129b5742 : Nat.Prime 0x23b9b00f72e2c5f03e17dbe6a40258809101697dcbb94838c2431d668decfc49522037 := Hex.ECPP.compact_sound _ 0x14c34fe004dff4dd2da39387d5571469c4d49496068eabeba6741691a41eae2a2afecb 0xb63859ce961bc6e55aa0c94cfc6e85a409e8613357043e488074d5ec169bfb7f544f0 0x87bf3306de06b0057801f5469db67795f90fe382d69b8bf8966522b215cd94e9a6f5b _ certee05bcbed5488 (by decide +kernel)
  have certf97e7f8a5c699 : Nat.Prime 0xa784ecb7f0cdabf68ca9107a767d9fce9bf19cb5084bfcfbbbeaeb1b2cac5c0c6578087173 := Hex.ECPP.compact_sound _ 0xa784ecb7f0cdabf68ca9107a767d9fce9bf19cb5084bfcfbbbeaeb1b2cac5c0c6574f40dd0 0x8914b1baecc2901f434c3c090fa0d838dc51569dd7865d3ebeba6297216ec52b6b80acd12b 0x84fe3051ebc1cea168e2bd593b05eef9f6fe8cbbc8fe084e08ff36bd5809c3320c47eeb08e _ cert8a9c6129b5742 (by decide +kernel)
  have cert3e1e967e9b793 : Nat.Prime 0x3b := by norm_num
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have cert03e80fd99f0ed : Nat.Prime 0x177132d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,5), (11,3), (19,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4fc82b26aecb4 | exact cert9400f1b21cb52
  have cert9e6836fcac719 : Nat.Prime 0x1442952a45 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (5,1), (59,1), (24580909,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert3e1e967e9b793 | exact cert03e80fd99f0ed
  have certa92f0f6ef9c1b : Nat.Prime 0x1cdcd05cd2a88b4a5 := Hex.ECPP.compact_sound _ 0x0 0x3888b60453ae2490 0xdd6edeff385e141f _ cert9e6836fcac719 (by decide +kernel)
  have certaa223fd656503 : Nat.Prime 0x60fcd991a28832eb2ec0a05 := Hex.ECPP.compact_sound _ 0x0 0x1b0d3129514f528da5aaee2 0x6a7f715fdfaff93904dd8b _ certa92f0f6ef9c1b (by decide +kernel)
  have cert2aae8c352fa30 : Nat.Prime 0x39895f6c8a8d11b62bc97796fec9f := Hex.ECPP.compact_sound _ 0x0 0x231458848bc48535e67dd9b71f5fe 0x2e089d873d2661594d2ad96a7b594 _ certaa223fd656503 (by decide +kernel)
  have certd46e064f85bd0 : Nat.Prime 0x14bf7d19473a35de021272d04be9d8a47de13ad5 := Hex.ECPP.compact_sound _ 0x0 0x38cc6844574d3eeaee29d5a1040b161b36fbd93 0x9bf3827cf28738b427234f9c570f9b23e4741f6 _ cert2aae8c352fa30 (by decide +kernel)
  have cert13a7774460c94 : Nat.Prime 0x462a476d6805374a074b7e108b6e2c68feb88b08dd2b35 := Hex.ECPP.compact_sound _ 0x0 0x1da5e03aa676ff47fb0c494b4a7fe548e5940c0a9ff0f4 0x41bb3370ad71721d60ba2bb45cac970359cfc112c07829 _ certd46e064f85bd0 (by decide +kernel)
  have cert27442fc621c16 : Nat.Prime 0x39e4ff13a874894dab8d762a20f1d95ba5aee1ae2f15acd58cc7252e1f := Hex.ECPP.compact_sound _ 0x0 0x5d5cfb3ba414e81bce52dd69e9d3bb09f1472c89217973b0e352518cc 0x1cd02d5260391d3416da24a50d9e29609c11db1a0daa78a2f7b81192f8 _ cert13a7774460c94 (by decide +kernel)
  have cert6198d5fc853b7 : Nat.Prime 0x16b0d0ed965073c16808ab9eb6eaaaf683aeb3ee335c4825aa094e2d9a9ed53c1 := Hex.ECPP.compact_sound _ 0x16b0d0ed965073c16808ab9eb6eaaaf683aeb3ee335c4825a7ffe207dcaed53c1 0x3dd71641d0bb364e92c9a681648b46b4152549cccf0242db88a772eecb6c259d 0xfb6c5926bd9ce2cb39f2e22f6d46fb8614614c255cd7d98ceb46cc9c8f90ce36 _ cert27442fc621c16 (by decide +kernel)
  have cert4c9f7d7c8feac : Nat.Prime 0x331ff1e85a3e3f35507e92d702ded951d37c4c8e9167a6f6749c58f3bcbc493bc46b1de7 := Hex.ECPP.compact_sound _ 0x16767b409578f078436892834e96cb208052d9e92765de49c8aee1c1bfe79792f0fd82c6 0x20dc44d8b2072c59e5113920a9ea1ab3cb179163c1add411b26e5ff9dbe357adb17cc775 0x1ad9e62ffa3f6d87ee23b3309aacdf3967e7a837002ed307a0a2748b257bf7a9cc8ae355 _ cert6198d5fc853b7 (by decide +kernel)
  have certf078bbd17592e : Nat.Prime 0x1c58fb377ca697772abbf56bc3c353b4f44394c20ae99e207e00d94414c162727172112687b12b9f := Hex.ECPP.compact_sound _ 0x1c58fb377ca697772abbf56bc3c353b4f44394c20ae99e207e00d94414c1627271720f02b6512b9f 0x168987aa1a9dd3c0f5efa2c9ef57b244aa1d90870c1640b75fdaccaa15ba45b62cf7e7d10f8cb87c 0x136f9a39c8b03fc0763b5886089b2ff1a28ba4c2d3b244b87500cc6c2c86feeaf5b3e945624ad42a _ cert4c9f7d7c8feac (by decide +kernel)
  have certbf580193e9f7c : Nat.Prime 0x3ac3b5459636981cd8668351d560f9962e1bd87000c2c487b3ef5fe375b1971e17c3723ed5f7c55c7d75 := Hex.ECPP.compact_sound _ 0x3ac3b5459636981cd8668351d560f9962e1bd87000c2c487b3ef5fe375b1971e17c3723ed3d3f3fc7d75 0x20aa077d546639f4dce7165a49c2389f64a7c334273c93d78dad97ea79228e5c76c2acb6ba1aa973b376 0xedc17070a3c4938f425b577ae8ac1866d6badbff0948c2262365f413853ff300674ebbfdef208a264a9 _ certf078bbd17592e (by decide +kernel)
  exact ⟨certad468a8b53641, certc988d0190e5ea, cert95e34ab16a68a, cert673d4f9319773, cert90359a58746bf, certca908a12c0706, certf97e7f8a5c699, certbf580193e9f7c⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock72 : Nat.Prime 0x4aecf3e03b91e866b0db30047ffe292cb88cc6fbea057212c9b2c90848c702c1c32dd3c15b9d ∧ Nat.Prime 0x4431a9f71fc3c74f363563d81150eddd3d025d73ebab7a1c2eadc9f79f6b943de96e3c67617565 ∧ Nat.Prime 0xb4c6094715ab03b39d0519bb4c64def7f8dbfaef65137c2c2ff31b69d87956b45472b43de9 ∧ Nat.Prime 0x95c07f0db5ebded3c22ccb3229554c4200cd62991ff724e8a9dfb5468f2b48cc612402135d7d ∧ Nat.Prime 0xd0367107a14873377cc1e4c49ddcb092a90f954c1c395115f4f93f46d369f48ca81d0a1d667 ∧ Nat.Prime 0x4c886dd85fe0c70458ef2af411807cd075b313b491532cb295839a33444416ac12cb9a7c751ebd ∧ Nat.Prime 0x3ac3b5459635390e006a1c29c645f78d40e80f809d2194589f5db795c2d176c2d21e38e1dde7501bc905 ∧ Nat.Prime 0x1efd2110612ec313e29037a215c96050e560c174559c225f8599ca71acfa502ca758be3dbf45fe1c5fd := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have cert2858dcd1057d3 : Nat.Prime 0x35 := by norm_num
  have cert31489056e0916 : Nat.Prime 0x2f := by norm_num
  have certa20c25627ed7b : Nat.Prime 0xbb9 := by norm_num
  have certc90c7024309cc : Nat.Prime 0x6b9c3f := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,1), (5,2), (47,1), (3001,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert31489056e0916 | exact certa20c25627ed7b
  have cert3affad224c84b : Nat.Prime 0xd7387f := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (7052351,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact certc90c7024309cc
  have cert3633227242ebe : Nat.Prime 0x1ae70ff := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (14104703,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert3affad224c84b
  have cert8161121d47bfc : Nat.Prime 0x14ceb653b := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,2), (11,1), (28209407,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4fc82b26aecb4 | exact cert3633227242ebe
  have cert198718e990aeb : Nat.Prime 0xb1b2549431cd := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,1), (5,1), (11,1), (53,1), (5585462587,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert2858dcd1057d3 | exact cert8161121d47bfc
  have certb89a286246ac9 : Nat.Prime 0x14d2e5e95dd607 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,1), (3,1), (5,1), (195379481293261,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert198718e990aeb
  have cert0d70ca321e29b : Nat.Prime 0x10e50b0e0861d8afaeeb91d := Hex.ECPP.compact_sound _ 0x0 0xf577c6eb92fe250b664201 0x6fcf60f8f457b7d8b8be5e _ certb89a286246ac9 (by decide +kernel)
  have cert3bb4b5f96e413 : Nat.Prime 0x469752c9b90c00ce53270c7bf37 := Hex.ECPP.compact_sound _ 0x0 0x31eb64991d4347d2a9770d4ccb0 0x235e4d27e51536105d182a54f70 _ cert0d70ca321e29b (by decide +kernel)
  have cert39f6e88567566 : Nat.Prime 0xfdd2aee1e48477c274530b2cd098bab1 := Hex.ECPP.compact_sound _ 0x0 0xca4606b01b225e171772618c692b2efc 0x37776bcf05811b6d312b734be69d210f _ cert3bb4b5f96e413 (by decide +kernel)
  have certe7c0fe7afa44a : Nat.Prime 0x207c4901a7e22904c526a03950da4caa20add9 := Hex.ECPP.compact_sound _ 0x0 0xbc6bcfa5583a120aad003107646511876dc62 0x1bce335bb8ac494854c0080b30eb640660e038 _ cert39f6e88567566 (by decide +kernel)
  have cert91ff1f8babc89 : Nat.Prime 0x151faea060f6b3d72456f4ed49a985493e3475fbe73b19d := Hex.ECPP.compact_sound _ 0x0 0x6cf1475464e47fe01e147ea9ee648290c31ee36329df15 0x14e7320e268a2ddadee9ccb8c316c6c9e8844591493c4fb _ certe7c0fe7afa44a (by decide +kernel)
  have certf9d2ba4ba9896 : Nat.Prime 0x61fadf6852215265aaecd6bebe4e5d7eb6e902f56dfc93c89a091 := Hex.ECPP.compact_sound _ 0x1cd6bad3a2264b1ff7274df230bd83795b0e28187079605e383e5 0x55b1d5d55938b5bb40c88c1bfba8c6368eac38a4a2ee42b96f13a 0x5cc4a40108f8bb317bbc2943eff822362b173a8be4387c100a4c1 _ cert91ff1f8babc89 (by decide +kernel)
  have certc78d33c5c2f22 : Nat.Prime 0x20ea470d0b9731ae276b902413ef2d1244300567c11a9885e0969ef := Hex.ECPP.compact_sound _ 0x18a329286d29ac94d37521cdb216f66ff3501671bd74b2f62780fc7 0x1cdd1e3911ba7ed5f94348b35ea4662555cada546c5dc89d79e1ac5 0x10a66adfc531adb46fe5fb7b6b5cf61bb922468f68b8821468ad093 _ certf9d2ba4ba9896 (by decide +kernel)
  have cert756711d51a5d1 : Nat.Prime 0x5cfe9fd48335e52931c527ff81876759d21b75bb70c2ff7243ef64b5d2898b2c59 := Hex.ECPP.compact_sound _ 0x5cfe9fd48335e52931c527ff81876759d21b75bb70c2ff7243ef64b5d1bf6b2c59 0x2bd710fad93520c73c5bd836c42da421c2723db2847c925d2651350c9a7ed2db84 0x43153921fd2dcde32f13d665d38bd4b5749934aab1d544c1ae65eacee472575a23 _ certc78d33c5c2f22 (by decide +kernel)
  have certab1b4e0e332f1 : Nat.Prime 0x173fa7f520cd794a4c7149ffe061d9d672207f17afc27a53ecd70f96223f0df2fbd := Hex.ECPP.compact_sound _ 0xedfcac632853d848f22c5e4d001537c31899d770bf7449d247b248fb7dca4c3c3 0x8e4023a90ea61ff0dc7e3cb99c7fbab766f7cbd728e753083b448ee1be30db0b1f 0xdd2b36b3277bcceabe741e90335c79195f4148333354a0eedd9aa49a339e6eea65 _ cert756711d51a5d1 (by decide +kernel)
  have cert0fa3113ddcf2a : Nat.Prime 0x4aecf3e03b91e866b0db30047ffe292cb88cc6fbea057212c9b2c90848c702c1c32dd3c15b9d := Hex.ECPP.compact_sound _ 0x2c43eda652fc96a1171d7b5deeb0844c7d08b7e4c9386119748cbcab5cc9fe405df4bbb978f6 0x49fa9d5760f225ce4cf80b752ea2ad1b8bdb79880a08cfb6204d1291897f8ef769f7da574971 0x176f06b3b2e26fa6b01ffc254ecc288673648a7850297d7067ad8c34ecb2c40159b310ad2547 _ certab1b4e0e332f1 (by decide +kernel)
  have cert8d99af9470d4a : Nat.Prime 0x9f7 := by norm_num
  have cert20e9c64c05a54 : Nat.Prime 0x137 := by norm_num
  have cert3d914f9348c9c : Nat.Prime 0x29 := by norm_num
  have cert6c658ee83fb7e : Nat.Prime 0x71 := by norm_num
  have certe81d47bc1914d : Nat.Prime 0x58f := by norm_num
  have cert63b9e8f8bd5ea : Nat.Prime 0x96e5729 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,3), (3,1), (41,1), (113,1), (1423,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert3d914f9348c9c | exact cert6c658ee83fb7e | exact certe81d47bc1914d
  have cert7c3cfbdadfa6c : Nat.Prime 0x44be4750db := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (311,1), (158226217,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert20e9c64c05a54 | exact cert63b9e8f8bd5ea
  have certc32ab09a499d7 : Nat.Prime 0x201c3127d08b9d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (2551,1), (295250120923,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert8d99af9470d4a | exact cert7c3cfbdadfa6c
  have certd460044bdf0d5 : Nat.Prime 0xd75d15afb2daa7831 := Hex.ECPP.compact_sound _ 0x1 0x832d9aadaa09c695b 0xbc3e3d59ddd46e9e6 _ certc32ab09a499d7 (by decide +kernel)
  have certc8324f3a2847b : Nat.Prime 0x2e86e3012be7c85eb51f221 := Hex.ECPP.compact_sound _ 0x2bb0cf5beb4068df7a60e83 0x1c753109d51d6a810cc39e7 0x201335bb6107d56669b561f _ certd460044bdf0d5 (by decide +kernel)
  have cert1912fc3f17ee6 : Nat.Prime 0x454a61917ea2f32577517753b1 := Hex.ECPP.compact_sound _ 0xe7fe4eab4f265ff7a01d7bc5f 0x31159e7ffc08017198ef5afcc 0x9fbf6f63c076754623ee00ef4 _ certc8324f3a2847b (by decide +kernel)
  have cert98959a71fd194 : Nat.Prime 0xbe6e0dc207ce17461e2c1d2df9ced7cb := Hex.ECPP.compact_sound _ 0xbe6e0dc207ce17461e2c1d2df0d5f7cb 0x1ab4cae79832925a1384c93f9bace8a7 0x242c4f429ccdd51ccce2675418bc2394 _ cert1912fc3f17ee6 (by decide +kernel)
  have certe862559ad9467 : Nat.Prime 0x46f2adcbf44e2a59d9fb77c3c3d246d0263433c5 := Hex.ECPP.compact_sound _ 0x0 0x2e84bd12d19679fa5c85cefe1da387346ed2c026 0x3f96ea1176c101c1ab6d2019ad9f06f3cfa2b367 _ cert98959a71fd194 (by decide +kernel)
  have cert90f4e39a08c80 : Nat.Prime 0x1291f5f5770569ead4c2e6b580089820385c967107f414b0b99ac1 := Hex.ECPP.compact_sound _ 0x0 0x935e704c7cb85041662942419ab20e1ad0982219b12b1d188c8fe 0x2bb5734c6c7d881ea0779526c9c0f607a4ea1dcbe9286df04fb8f _ certe862559ad9467 (by decide +kernel)
  have certbc9933abcf16d : Nat.Prime 0x699e26e414eeca679a148028483112855c1ed707f766cce969f784b := Hex.ECPP.compact_sound _ 0x0 0x33ecea54c30e5112a0c4c513ecc337b28c30bb5bb8f751f9656d96 0x5fdc012058cf3f46f584a1a4b327ee633b1dcbf154b4187be65011d _ cert90f4e39a08c80 (by decide +kernel)
  have cert64a980f672d50 : Nat.Prime 0x2ac35d77e606314994be28ff2f46b903a114c8040f288bb313d68904c485b834aa3fd := Hex.ECPP.compact_sound _ 0x93bbb2e78869422c6ca1ef0b4258e0a394749291731d9a55dc62ef7e78ed015e9fc0 0xa5d5e58f0c2c08f90e35cab2f3fa3aad7b46564be99497bf7e57208779c4c07c259e 0x196f11d13e22c03ae9f3be20855b7cf5758f21a02e1243c55971315ce028964b525de _ certbc9933abcf16d (by decide +kernel)
  have certe8111966cdfa8 : Nat.Prime 0x789afd9c26bd770185804f9fb35575cc3c520f319f375f1b562cec0ee8fe5df0ce278c3 := Hex.ECPP.compact_sound _ 0x1184f72f1937f941f180110c8122f4997a88dbb68c4fa401cb4aee606003bc5e05355ce 0x705e713f75ad62f9f4c17359ad3934a79986f6cd87de3e31b15c6e5071618929c8dcaa6 0x6dd902fb8ecbea925991491fcbd0c1543d3413626da667cb6bdfc7a5873881102eb2fa3 _ cert64a980f672d50 (by decide +kernel)
  have certbbec00020644d : Nat.Prime 0x1644763158bd50c10c79ec5b735e581e71f652c8e395ed324f9d8e6f9ea22c966cff8d22e9489 := Hex.ECPP.compact_sound _ 0x0 0xf32c3d5a73cabbdabcceed1c69e09f845e7f872408da91694c72bdd9f4af8be15d2a0ff9c8c6 0x38bbbc065f7a8376597f3f6a739aa1e63415e24fc063c65eaccba27dcf24b841c176c04f598c _ certe8111966cdfa8 (by decide +kernel)
  have cert508da6d27fe10 : Nat.Prime 0x9bdf3b596d2d354757557680279468d51dbc4349f9cc16cd31508079d6c0fbbf1a0a8c8f0f7c9 := Hex.ECPP.compact_sound _ 0x0 0x4a52603b685fa4a353d24caea53db82cc9ac2433c89c0e5b167c49ce271e1087242f326e67d9d 0x970aaffed1ab34024a66c38ffac71cc07b1f60993a428a43fed55a1a0ae11d03323f4f258449b _ certbbec00020644d (by decide +kernel)
  have cert121e261f06086 : Nat.Prime 0x4431a9f71fc3c74f363563d81150eddd3d025d73ebab7a1c2eadc9f79f6b943de96e3c67617565 := Hex.ECPP.compact_sound _ 0x0 0x29cc651db93369315a1382deb60be0ffb0ca350275f60d760fa7109ce6386e92bdf60d0f0b2308 0x7b8c3682f7152ee12b12bdbc902ec6d39163228e66690b3e4dcb9617df8e615db5d6711321ee9 _ cert508da6d27fe10 (by decide +kernel)
  have certeeca91fd439b6 : Nat.Prime 0x83 := by norm_num
  have cert2b084c9efd915 : Nat.Prime 0x14cb := by norm_num
  have certf346692204a77 : Nat.Prime 0x1d7b := by norm_num
  have cert8e9881ff49e17 : Nat.Prime 0xeb41eb945 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (131,1), (5323,1), (7547,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certeeca91fd439b6 | exact cert2b084c9efd915 | exact certf346692204a77
  have cert16df5b91d45af : Nat.Prime 0x1454dee1fdbf6492b := Hex.ECPP.compact_sound _ 0x0 0x127bd9feea0d7a26c 0xc5da4ec8dfbbd6a1 _ cert8e9881ff49e17 (by decide +kernel)
  have certad12e4ccb6cde : Nat.Prime 0x1a1fcd2281236c39653a9 := Hex.ECPP.compact_sound _ 0x0 0x11066cb185ff2c72f33c7 0x11b8e8cbb3f373441b22c _ cert16df5b91d45af (by decide +kernel)
  have cert05543f555cc61 : Nat.Prime 0x10422363f9ebb3efd2ade677d31 := Hex.ECPP.compact_sound _ 0x0 0xc2d35643af98b03107921c0783 0x10effa8b6de69a10fc946dcac4 _ certad12e4ccb6cde (by decide +kernel)
  have cert4470ec0174680 : Nat.Prime 0x4b928a05d7ba79b68c17eef68327590a87ddbdc37 := Hex.ECPP.compact_sound _ 0x0 0x212e4d51cd7164529d772809b7167e0d6fe13ad22 0x7b1ef13d35360a2055fb1257ad982074f2ae89c _ cert05543f555cc61 (by decide +kernel)
  have certb1b2e2dd2df90 : Nat.Prime 0x5c97f5fdbfde83f915558f8875bd269f982dfd075748c83 := Hex.ECPP.compact_sound _ 0x0 0x2a173943158e63592026c2b007816db45b5030fe2f13011 0x47a2ac2a953cb25c310d1f014004eb54b5f87b33adecd92 _ cert4470ec0174680 (by decide +kernel)
  have cert2b4c238106176 : Nat.Prime 0x75987e49e44d795bb73849ea257e7097299ed8040fcad1faab := Hex.ECPP.compact_sound _ 0x75987e49e44d795bb73849ea257e7097299ed8040fc1d91aab 0x21e3803ed505013e6054ab0cdb0aa6027380f15c772d31da49 0x60c6dafae9bf624b8458ce696731670b441e11074e12a55f87 _ certb1b2e2dd2df90 (by decide +kernel)
  have certda17e490aa5c8 : Nat.Prime 0xcc793725cb5fca08d9dd2e6759c2c4cb18a20b6d908f382d1abb5a0808c13 := Hex.ECPP.compact_sound _ 0xcc793725cb5fca08d9dd2e6759c2c4cb18a20b6d908f3623ae959c1808c13 0x2917b193a52719f3e297e7f7d6863739d9628e1c268075867582d1accd148 0x9b3d317d72fe7e68f97673a1d41055513f2dc0492cb012de895b57343f7c3 _ cert2b4c238106176 (by decide +kernel)
  have cert2bd887f363483 : Nat.Prime 0x10c5f18619aedb92b9df24ce7a5cfa229cce6b783e1fdb827669da77b452675 := Hex.ECPP.compact_sound _ 0x0 0xd03040241061d748b67a23c98ca6f86d64713ce45bc28a5cb2d64e83993126 0x5ac2db4d2f3300224c26666623590c971290e5330b29205bf4f3e1fc757ca8 _ certda17e490aa5c8 (by decide +kernel)
  have cert36b15fdfb481c : Nat.Prime 0xbe3fb5921c97902145379ee536e08e0b05607188a5aca76aba222eb8ff27300340606a5 := Hex.ECPP.compact_sound _ 0x0 0x2a14791969bbc60a32011fb9ed381a97130f7a7b56407bfeb1d7c26fa314e4be5505cbd 0xa1b02acb48740f91f06cc8cefd578c2fd755f4b749eeacdbb104a6ad336506ad4ffdd6d _ cert2bd887f363483 (by decide +kernel)
  have cert030641dadf4b3 : Nat.Prime 0xb4c6094715ab03b39d0519bb4c64def7f8dbfaef65137c2c2ff31b69d87956b45472b43de9 := Hex.ECPP.compact_sound _ 0x0 0x78400ea189321bbcd5b0190e0d5ac8466414164cb353c401bc6d06c3810fca3af290624c64 0xb82c58b1121ada5dbf2130243c281164233ed34acfaf0cff9b19abb9731ef69df3a4a8223 _ cert36b15fdfb481c (by decide +kernel)
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have cert8d1ede4f889e0 : Nat.Prime 0x13d := by norm_num
  have certe89c2e1cadcb4 : Nat.Prime 0xca9f := by norm_num
  have cert101aa9e016795 : Nat.Prime 0x893644241 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,6), (5,1), (7,1), (317,1), (51871,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert8d1ede4f889e0 | exact certe89c2e1cadcb4
  have certe918478d62ff2 : Nat.Prime 0x9a5d0ca893 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,2), (36832559681,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert101aa9e016795
  have cert203a363bedd28 : Nat.Prime 0x6734fef5af599e647 := Hex.ECPP.compact_sound _ 0x0 0x48fb29e65f3de48d6 0x206341396629e0ef9 _ certe918478d62ff2 (by decide +kernel)
  have cert14279c51ba317 : Nat.Prime 0x8a137bcb6f3185101755a1c9419 := Hex.ECPP.compact_sound _ 0x0 0x915ead28f67f4e6f3f3319adc3 0xcb5bd3fe3c1420f916e6aeb146 _ cert203a363bedd28 (by decide +kernel)
  have certa9ddf00af7119 : Nat.Prime 0x2425cbc7a91321ca4c5cb0ca6ae2b47 := Hex.ECPP.compact_sound _ 0x0 0x18199baa6208462c9eb9c51802ce754 0x1c482540cd0aedbe6538eccb0f73391 _ cert14279c51ba317 (by decide +kernel)
  have cert2416cf4403aa9 : Nat.Prime 0x491a7c5aaf2d023fcb37b51a3eecf31c1e16f249 := Hex.ECPP.compact_sound _ 0x0 0x76e2ca2d68641b5398b4a889a5e44ea4404a23 0x3fc8b70240bff977ccd528d010272a9722e0ab0c _ certa9ddf00af7119 (by decide +kernel)
  have cert807d46045eaa5 : Nat.Prime 0x27092692d815689965256fe70a3a764a236583ff86cde9057f := Hex.ECPP.compact_sound _ 0x0 0x23ab6351150ad2f0438b2f5a02af682b46561cc3080f3f21a6 0x221a14dfa4f5c74ad4dc85c7237e7e978b0b805865fd5125c4 _ cert2416cf4403aa9 (by decide +kernel)
  have cert97f6c93dc2afb : Nat.Prime 0x111400e03e895dc31c4060f51328c09f151d5481ebe64ebaa5d := Hex.ECPP.compact_sound _ 0x223d1600000 0xa91186735bad2dcc62039a203c0cd654f978581d2e6f4ce681 0xadeb86cc0206f33a86000e63f65b1a593c79abdfc1395c98eb _ cert807d46045eaa5 (by decide +kernel)
  have cert48fdb35c277ba : Nat.Prime 0xc1dd11f185e35258ceb2cc9dfb43ff29bb06fb45c89b905401d71 := Hex.ECPP.compact_sound _ 0x8a1800ed72bc19a3cdf2559e14837755bcc8df0675cf8799d194f 0x94090f6916afd1b1b8defa3abcaf735b82e3adafb4e84b1b02b4b 0xb911eb281d8a6acb248a10f6f543fb7ff7d15c042592654d7bdf3 _ cert97f6c93dc2afb (by decide +kernel)
  have certc7cdecbe55bdb : Nat.Prime 0xfe72278cffba5c148f4aac8f59d22b6a0bdd00a108506819a3bb75 := Hex.ECPP.compact_sound _ 0x0 0x65abe5c905645deb62e2b4f9d7c65f15a30ce733ec26a63084a70d 0x1cd8fe1b9de62a5c71430f172727f20653468eade10a4dc795785e _ cert48fdb35c277ba (by decide +kernel)
  have cert910005217ed89 : Nat.Prime 0x1912d6e5b72250f379a505308fc9c985fd9f30600c91f409610068814f7b358fe3 := Hex.ECPP.compact_sound _ 0x0 0xd97ff86fa3685ad14123cb30fdd49ba91c4e38f93bd84ed9d97677c01c3caafc1 0x14028932dc35b061db301ed30eca86cdb1fcb33309f35510797dea95ca984cb06d _ certc7cdecbe55bdb (by decide +kernel)
  have certab80f73947e11 : Nat.Prime 0x31a4814d6455d0b4415cfffb699c26deef1c638dcfc1d6bd8d175cfb5885b593cd5a4d94f := Hex.ECPP.compact_sound _ 0x31a4814d6455d0b4415cfffb699c26deef1c638dcfc1d6bd8d175cfb5885b593cd29075ac 0xd30ba63df63d37bb20ada6318d93eaf77312f477ee437aef55a50f50490e1db331e0a4ec 0x1a6179163b00afcd8a382c1e110a33bc1152a5c726e8a8d3054a356792201189c40781c01 _ cert910005217ed89 (by decide +kernel)
  have certc4626dfbf6250 : Nat.Prime 0x95c07f0db5ebded3c22ccb3229554c4200cd62991ff724e8a9dfb5468f2b48cc612402135d7d := Hex.ECPP.compact_sound _ 0x31463a3 0x3c730fce1ad63b2fd1756164a0f20b9cf35157ee2f811f2fc0004d0bf8f4023b8f2fc5b4f8da 0x10fbb2ab9520bafff5f9ce096df21a0294306b9c00b83ca627d0790c247755b5161fffd21325 _ certab80f73947e11 (by decide +kernel)
  have cert138c4c9a5ae1f : Nat.Prime 0x44fb := by norm_num
  have cert535fa30d7e25d : Nat.Prime 0x17 := by norm_num
  have certa080bd4f0f513 : Nat.Prime 0xa85 := by norm_num
  have certb24802b75cfe4 : Nat.Prime 0x25cdf9 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,3), (5,1), (23,1), (2693,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert535fa30d7e25d | exact certa080bd4f0f513
  have cert79a7f6cd2c9cd : Nat.Prime 0x5beb1e7ac5d3 := by
    apply PartialOrderPrime.sound (b:=10) (L:=[(2,1), (3,1), (5,1), (7,1), (11,1), (17659,1), (2477561,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert4fc82b26aecb4 | exact cert138c4c9a5ae1f | exact certb24802b75cfe4
  have cert6bdbeb273d1b0 : Nat.Prime 0x137e0f4815baa08e94852d5 := Hex.ECPP.compact_sound _ 0x0 0x5d777dfb593f78342598a8 0xe4e5b3897a8042f056bff1 _ cert79a7f6cd2c9cd (by decide +kernel)
  have cert37b9a49f7208a : Nat.Prime 0x2acb6cfac93c7b217ecdbedfa99 := Hex.ECPP.compact_sound _ 0x0 0x10a325e9719da735613b2d1bc17 0xa3e85775367f7436d151639131 _ cert6bdbeb273d1b0 (by decide +kernel)
  have cert0df03223e9c6f : Nat.Prime 0x96f911a1a828471b1a82f1a26db0a79 := Hex.ECPP.compact_sound _ 0x0 0x14a8327ab2f542bf0cc73a1dcb32cec 0x4d728d5fe96c89c7b9b004c24b61bb2 _ cert37b9a49f7208a (by decide +kernel)
  have cert3af297e08cd4a : Nat.Prime 0xbb78b2a1532e7d7a14436b910ddb460611ad893 := Hex.ECPP.compact_sound _ 0x0 0x88a7983af65c0d9c6b9b89490b56c3efb30e857 0x3611b9f40ad93ede8b5da16f8e10ae1c4695aed _ cert0df03223e9c6f (by decide +kernel)
  have cert665f16da7d90b : Nat.Prime 0x45bf635130633feb0a6a5a9b6a29ea769f0ac08e3120f := Hex.ECPP.compact_sound _ 0x45bf635130633feb0a6a5a9b6a29ea769f0ab3ec3120f 0x50e816afc61cf35f2ed11a6fdc07658e6c22f52b4feb 0xb6d7db7e5c65462fc7915a5a17f8ff9c4adcc1ecc51f _ cert3af297e08cd4a (by decide +kernel)
  have cert9d88c88a0ecf5 : Nat.Prime 0x1d339186eff18bebd85321917233951cbcd6a53997580a9e667 := Hex.ECPP.compact_sound _ 0x0 0x158c280628aa9409e3602aa6f9094f9b8e43190593d9d2ff754 0x126dc52fcd485546cf616826c48afa7c3be8e9e5627d6f93409 _ cert665f16da7d90b (by decide +kernel)
  have certcfda90d7a6fd1 : Nat.Prime 0xc309d000b8f33bfe67a4af259dcc74a226bd3c504739115a770a091fb := Hex.ECPP.compact_sound _ 0x0 0xb5ea42d2f6f5901642334ca69ac9ab693939060d81234056b8205557c 0x2662571dc17714a7e8f3fdef256e9237e5719aa9dec87394ea023da01 _ cert9d88c88a0ecf5 (by decide +kernel)
  have certc519919cf4d8f : Nat.Prime 0x15d345efc06c3baf84778e87e57fd7414e181aafc7b49089ae1df233279eb38bd9 := Hex.ECPP.compact_sound _ 0x0 0x61e570f67080265dda605b6177955f3dfd62ca7ef780a8cc31a623d96c049cab3 0x12d6fddf9b4db0b53945b2a35d5d125ceb6ad34dbbc3635ba9185f4086456ee5a5 _ certcfda90d7a6fd1 (by decide +kernel)
  have cert40294312b0a04 : Nat.Prime 0x375a38ad39850b230ee25652d920c8a21577b4b70bc41604bade20c0128fcefa7177d81 := Hex.ECPP.compact_sound _ 0x123170184f82e5e4c554e9014594fca9819c58cf1fc1861231648a56d78e347d09f592b 0x3065f3c9f7e1f0b2233684512bf2567c5ea9efe431fba68bd2397a28575d278aa350a20 0x32375f72263f93138e8138fb56a81ff7d99b370a3fd55a2be4e44761a1987fa03c06f26 _ certc519919cf4d8f (by decide +kernel)
  have certff5f010479ddc : Nat.Prime 0x1fc8ce8b78076565218bf79192add3351253e6662bea099efab52f2d7bdb68f5c0b552317 := Hex.ECPP.compact_sound _ 0x0 0x1b1fbc8af75dbb98cdcfca3954aa207aa5689be29edd3cc41118ef8c59db4da085e384f9d 0x3b7874417a55774a0dd40ee44b1df11ed7d78ebb2c70684549c5105714faabe5995c665c _ cert40294312b0a04 (by decide +kernel)
  have cert5668e8d4975e1 : Nat.Prime 0xd0367107a14873377cc1e4c49ddcb092a90f954c1c395115f4f93f46d369f48ca81d0a1d667 := Hex.ECPP.compact_sound _ 0x0 0xf8890efa07556c35f4256e59cab2f70ac21772e4b9f2c604b7a02332dd69a43d6c80a06f97 0x82c095a1c0887c85f53ddd6d0740dc470e8a25b176bb2cf1a0e1dd129dd9d9784b811271869 _ certff5f010479ddc (by decide +kernel)
  have cert35135aaa6cc23 : Nat.Prime 0x1d := by norm_num
  have cert7a61b53701bef : Nat.Prime 0x25 := by norm_num
  have cert49d180ecf5613 : Nat.Prime 0x43 := by norm_num
  have cert69f5ac79cf1ed : Nat.Prime 0x2683 := by norm_num
  have cert922c7954216cc : Nat.Prime 0x7f := by norm_num
  have certe078af3026edb : Nat.Prime 0x1d3 := by norm_num
  have cert41a460a88811e : Nat.Prime 0x1cf5b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (127,1), (467,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert922c7954216cc | exact certe078af3026edb
  have cert7af8b1dd767a7 : Nat.Prime 0x24ea001953b3 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (7,1), (37,1), (67,1), (9859,1), (118619,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert7a61b53701bef | exact cert49d180ecf5613 | exact cert69f5ac79cf1ed | exact cert41a460a88811e
  have certd2345d2f29267 : Nat.Prime 0xae0fe3b76ccb6b7 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (3,2), (29,1), (37,1), (40587442607027,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert35135aaa6cc23 | exact cert7a61b53701bef | exact cert7af8b1dd767a7
  have cert943d8b1283d1d : Nat.Prime 0x1190d474ac2d0ce57f25ecf1f := Hex.ECPP.compact_sound _ 0x0 0x7f18ded82f733adf0524dc21 0xf1da51ba7f9e4ca58b41d34c _ certd2345d2f29267 (by decide +kernel)
  have cert76bdd021d960f : Nat.Prime 0x3b6c858779b9f9ca9771ee519327e32d := Hex.ECPP.compact_sound _ 0x0 0x2f083dc46eac192023c2bcf20aa79087 0x21e65d2e97713280e3ec406e958422db _ cert943d8b1283d1d (by decide +kernel)
  have cert1a72e9618def5 : Nat.Prime 0x357d1e53af12a112af5d29b37a1fc10ea177af6f9 := Hex.ECPP.compact_sound _ 0x0 0x1a77b8873e2c28b7006b9d9e4701061933d998782 0x17e9efeffc778d69c0485d64c912a54efb69d224 _ cert76bdd021d960f (by decide +kernel)
  have cert0c81b31ae97b9 : Nat.Prime 0x21e6dc13bfd81a24d15d9aac61321e3392dd9861721a31ed := Hex.ECPP.compact_sound _ 0x0 0x115e1e8100e239015e307eee4652086aeeb5fbb4bede9abd 0xe093941d314ba49419ce34053913409bb2bbd0952a10d1a _ cert1a72e9618def5 (by decide +kernel)
  have cert7815bcfeb3be7 : Nat.Prime 0x52a2b870239ebfb9be54290417392d4c6f7dfeaa29a9aabf9 := Hex.ECPP.compact_sound _ 0x0 0x18b46ec3e37c12018af397df4d988f7cce18fafe20e10c7a7 0x7763f88d5c06ae9fa32ae1e0ca8cfacf1728f4d3a3e4aba0 _ cert0c81b31ae97b9 (by decide +kernel)
  have certb5b98e19325dd : Nat.Prime 0x3858a3ab85164ace56a885b20ae3ce0c816f7684a3e1764a33c899155 := Hex.ECPP.compact_sound _ 0x31463a3 0x28bf89f77fb9b4a1e61ada5ec3499b4ac6f04a7e00bbd7c749687bb13 0x95a094fe099a5a1c513cca628bcae6b2876100ecee0e0df44c72114e _ cert7815bcfeb3be7 (by decide +kernel)
  have cert0c4311d9f7459 : Nat.Prime 0x6e8be71b41dafc435184204c8ddd70381f33c69ea157efab58e6ff60f369 := Hex.ECPP.compact_sound _ 0x17c71a1dec61cb5eb0b06667b41ac6ab3a9744ce33dc35dc715993e6bd16 0x4900d529aa083c1be2a990bcd52aad8d26c524586a94ac49caf98a8dfbca 0xc2d03cfbd95841347019c933cdaabbf2dd51baa8ce30039df0da03c6111 _ certb5b98e19325dd (by decide +kernel)
  have cert2bd602667bfab : Nat.Prime 0x1ba2f9c6d076bf10d461081323775c025c54f9db7f6ec1d3bdbbd7e090951 := Hex.ECPP.compact_sound _ 0x10737fab70f298f3cb40cf6c7ed0ca07277b0772b9e7512fdb05fc2d3801b 0x89b965603568fa38ddc745361b3f19a85df2dc3c49cd9a5abf269fe66a38 0x2510ad26abe225c8f70f5c93659662211cc459effe16d0b92d654d72c110 _ cert0c4311d9f7459 (by decide +kernel)
  have cert91ea95dc05f27 : Nat.Prime 0x177f9361fc5ae163a38b1d9bcf732f3107e731a2ecaf8de5089780876a086978963 := Hex.ECPP.compact_sound _ 0x0 0x157e6beaa4c496058df1420e0d0ab14f3a8c6a8453baa2c67290bea73c7fa328dea 0x3de57e928f15c64b03f936d50c2c317e59a9d7dd177aff45224249135e334274a2 _ cert2bd602667bfab (by decide +kernel)
  have cert61d524e504f7c : Nat.Prime 0x19fa07ed51f8772925cac9bb3e54552b33d898d90bd2b82d6ba48e42eab57743f0453 := Hex.ECPP.compact_sound _ 0x0 0x10a09eb3224a5c156c5faa112cff330bab1611d8fbfa9b1d6345061668f4d5d04cacc 0x14b2e75467671ec08925c94b32e4a3cc509f1c117fc5e3f304d055208c033e206b477 _ cert91ea95dc05f27 (by decide +kernel)
  have cert5439f18db2617 : Nat.Prime 0x7a73e2f3cc9ad806f4b1de534f33fae722b81f980609f961d556635d7786ad37b7fbb0af632dd := Hex.ECPP.compact_sound _ 0x0 0x40f200c4e22a084070f7cc7155a380eda6b2075c78d7c865d17fcd1b379824564b6e2e5d9627 0x3070adde20e6e583fc969382700cb10d949e1436a37d402ff68d20df791a60ab83612e13ffe69 _ cert61d524e504f7c (by decide +kernel)
  have certc8e6cd2682753 : Nat.Prime 0x4c886dd85fe0c70458ef2af411807cd075b313b491532cb295839a33444416ac12cb9a7c751ebd := Hex.ECPP.compact_sound _ 0x2be8efbfc3cfbab1617350bde26161b7509091d62c4d3eb2f1aef75b367cbd82de723fee44d8ca 0x61c3b235792b9ffd61d448d3c9dafb91dfb7332d21dfab247294716ff674dd4287c3af305238f 0x2bae25f80d145145eaa366efbb58dc91ba7591de146b4ed49cbeff45e2927034819b46549afb5e _ cert5439f18db2617 (by decide +kernel)
  have certb3c9c9708a03a : Nat.Prime 0x745d := by norm_num
  have cert52114cd7f4b36 : Nat.Prime 0xb4bf := by norm_num
  have cert481efa9151267 : Nat.Prime 0x878f5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (46271,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert52114cd7f4b36
  have cert1a47380aa38a4 : Nat.Prime 0x2bafa68b4359 := by
    apply PartialOrderPrime.sound (b:=13) (L:=[(2,3), (3,1), (11,2), (29789,1), (555253,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4fc82b26aecb4 | exact certb3c9c9708a03a | exact cert481efa9151267
  have cert5c1a62682fd3a : Nat.Prime 0x52ae87c50b9c92b882d := Hex.ECPP.compact_sound _ 0x0 0x4fc1a1d50390712a723 0x4a5bf22792dd99e054c _ cert1a47380aa38a4 (by decide +kernel)
  have certcec03a276c3df : Nat.Prime 0x4d39567abfd842283020cc9 := Hex.ECPP.compact_sound _ 0x3d8c8c2491435ad541e81fa 0x26d5bfccd3db95fcd228fb2 0xaa217333df22244e6ec29e _ cert5c1a62682fd3a (by decide +kernel)
  have cert90f7e305585d7 : Nat.Prime 0x349ecbc3c7f134426eaae95e0d5933d := Hex.ECPP.compact_sound _ 0x28e4463fd2788fdfe1e241ef2e5586a 0x225c10698b0e9124f5f0e9dbbe4dd4c 0x1ea6afd58b71c99c1160a5cc9d6464a _ certcec03a276c3df (by decide +kernel)
  have cert88daedd51dedd : Nat.Prime 0x9b64f1be2a744e53e040e538150658fff := Hex.ECPP.compact_sound _ 0x0 0x5293e521c8834b47a8b653d9c54402664 0x4128aa676162e72eb270e4844fb499a89 _ cert90f7e305585d7 (by decide +kernel)
  have cert5821bf9e45eb7 : Nat.Prime 0x11f383ff49add82b252a41d95ceaa85aa16c135447 := Hex.ECPP.compact_sound _ 0x11f383ff49add82b252a41d95ceaa85aa168fef0a4 0xf83a07872571db8c2f633cd8fe946482152073f38 0x6700a6831b912ec439d30543b979f9a7aa3422fd8 _ cert88daedd51dedd (by decide +kernel)
  have certaee3bb534868d : Nat.Prime 0x61425c282430e231c25bf35a45730b9f9c9bf96ec5a3 := Hex.ECPP.compact_sound _ 0x0 0x2d88b65515e183e5fc2431985b26f0f70888bf76f547 0x8b3d8137bb4b377e878dd884197bb70605c43522418 _ cert5821bf9e45eb7 (by decide +kernel)
  have cert597c1f580a43d : Nat.Prime 0xe0e9751cd3b10b131174a25231d8ddfbda15ba44b8073 := Hex.ECPP.compact_sound _ 0xe0e9751cd3b10b131174a25231d8ddfbda15ada2b8073 0x950caa3d5bf6b974455de6086ff5c9fc5b5c1441ffa7 0x4e581e2b5d85aad8e92d7093a2d2b898d2e04dc555c56 _ certaee3bb534868d (by decide +kernel)
  have cert325d06332966e : Nat.Prime 0xe7cdd485cb14b4ae31ca518893504bb3761541cb54a3485ea9 := Hex.ECPP.compact_sound _ 0xc2311b695873e2020bbbe95e7995412de4598515714c43367f 0x4f19c290e78f748d71a260067bb96f4cbed9793c348fae5bf2 0x6695d348a526e1880483150f11c8ba24048db1e236286e3721 _ cert597c1f580a43d (by decide +kernel)
  have cert169a9720bb2a4 : Nat.Prime 0xcecd07140f69110073fc8354fe24f5c126de3ffb822586bf9e97f63ce135 := Hex.ECPP.compact_sound _ 0xcecd07140f69110073fc8354fe24f5c126de3ffb82256628dc3c173ce135 0x4edc4ba09528e76d58c7c48836852e108baf44f3d725665115645d2fd015 0x4d0537ede50efd4a27e8ec1e1a029115ffded896e04d27c58ba2df95cb2e _ cert325d06332966e (by decide +kernel)
  have certcb95061008352 : Nat.Prime 0x685ef7bcd8be4c2ab7199aba07df102844417c8098cd03cf0b418b52673e8d979 := Hex.ECPP.compact_sound _ 0x0 0x513be01a489129d6ee1dd2a96c57c7a9ba5d30322571eb8b7776e59bde0456ec8 0x4a69bd6ca654193353a3390967de0d3b24ca65e4de31e3224a77f75d0fa57ef80 _ cert169a9720bb2a4 (by decide +kernel)
  have cert59a6ce3369b70 : Nat.Prime 0xd7c655ab2b176af74f09af2118c5e82740070f6ce6dfc278dea55404072f15b3fe0d := Hex.ECPP.compact_sound _ 0x1 0x6807b12c7304d8f0ab70c562e60296c4aa02afc5cf7b20db991e59ba6f76631dc8c6 0xd686c3298ae9aa22860fb506927171879101b0042951fe76f533ab13926c573c4407 _ certcb95061008352 (by decide +kernel)
  have certcb4634481fd1b : Nat.Prime 0x15125e5db735497226b7f21a3b6b53abd53a879b3a2fedfc6f40d34e431852c75616f5 := Hex.ECPP.compact_sound _ 0xc735e5fd6718d16e4749929ad0a495398328eb7c2af7d68182c09d7ed0ff98f093091 0x746dcf0cc1eceea8293e6559577aa1a1f08ebd6f209007fcd10d4c706385a76c594b8 0x10e5556cdf5e480b5c22f39ae715b78bf6754ffccbc90316c1a4721c05dac261388c8 _ cert59a6ce3369b70 (by decide +kernel)
  have cert46c3611c032f4 : Nat.Prime 0x3ac3b5459635390e006a1c29c645f78d40e80f809d2194589f5db795c2d176c2d21e38e1dde7501bc905 := Hex.ECPP.compact_sound _ 0x2ce9461ce4648addb33369192133684ea1a3d72371d3170a8e19e5c0f50de03c66c76b7282eb5af5ae76 0x26d29f7e85909b8b78dfeff78792dc80fb232b6ae418899505f16857bcacc8109c391d9181b064e11300 0x6d3ce9103ad7cbd1f2028feea14faa0554392cbc4d5252a54560c372f29f7899de83f486dd4542fc8d3 _ certcb4634481fd1b (by decide +kernel)
  have cert44cb730c42048 : Nat.Prime 0x2b := by norm_num
  have cert8a8b6089b6da2 : Nat.Prime 0x166f := by norm_num
  have certdb3defda18faf : Nat.Prime 0x1f3 := by norm_num
  have cert36c1cc2f9d702 : Nat.Prime 0x259 := by norm_num
  have cert5d9e09b09389f : Nat.Prime 0x425 := by norm_num
  have cert2b91772f2cabe : Nat.Prime 0x1098552e3 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (7,1), (499,1), (601,1), (1061,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact certdb3defda18faf | exact cert36c1cc2f9d702 | exact cert5d9e09b09389f
  have cert15e3f967d6ea2 : Nat.Prime 0x2ee63e349ea3b5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (43,1), (5743,1), (4454699747,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert44cb730c42048 | exact cert8a8b6089b6da2 | exact cert2b91772f2cabe
  have cert4f3e4d511e8ba : Nat.Prime 0x5a1a79b01b180a3c3ebf := Hex.ECPP.compact_sound _ 0x0 0x4faaa5b3c36558bc0515 0x55d5c8041abfef693d30 _ cert15e3f967d6ea2 (by decide +kernel)
  have certe60cf1008e4c3 : Nat.Prime 0x4bb3d6c9b78982137adf20f046f3 := Hex.ECPP.compact_sound _ 0x0 0x34436238440ac3f25d06b59b1f55 0x9f8c3d87496e7a311cbe8fd7bca _ cert4f3e4d511e8ba (by decide +kernel)
  have certe64ecee7cde99 : Nat.Prime 0x28f7d8ddf910bcb5cb688bda07ca599971a517 := Hex.ECPP.compact_sound _ 0x28f7d8ddf910bcb5cb688bda07ca58cf51a517 0x72560f097c31d3fa9965d9426122f3a50722b 0x277dc9f141341d094f4d6269bc09dcae489637 _ certe60cf1008e4c3 (by decide +kernel)
  have cert9cdc57897525a : Nat.Prime 0x51efb1bbf221796b96d59c8de214d81daacf847 := Hex.ECPP.compact_sound _ 0x51efb1bbf221796b96d59c8de214d81d79894a4 0x1096ea121408840cc34f6fadd74a428213ce701 0x12413748ea94c6087abe9440d8c194faa4fd3bd _ certe64ecee7cde99 (by decide +kernel)
  have cert974894926570e : Nat.Prime 0x1a10b01a39d6861029cb8b143fe2309be1fb6d2d61 := Hex.ECPP.compact_sound _ 0x0 0x10dc9b15a307abc386154255a0f6985bc0be962290 0x39e5a49f1ac92cc94d4c79a45050fe1a51053eca3 _ cert9cdc57897525a (by decide +kernel)
  have certe5df218b7fbcb : Nat.Prime 0x3e5fc6059f47b8b7c360eb9b62b41ee5fb692247aac6641a84711 := Hex.ECPP.compact_sound _ 0x1 0x10c762762dc5b979499b94a966598954e7258a4bda11bab25b39e 0x7eb0e500a767db6d37eff713f5c8bd32c482548baa4ac3c56897 _ cert974894926570e (by decide +kernel)
  have cert00a72c989ed51 : Nat.Prime 0xfec17084ef39c46ada1581bf7bfe028e7c7c190b794a17d0c035796d392621 := Hex.ECPP.compact_sound _ 0x0 0x4094a12e3eb298f28493b0b7bd28b5a0f56fbead21a59b7e79c2b8ccfc55df 0xd51ceb553943a9f7ad5e05b9aa5f04ed2ea74529d81b1cc0da1905927db0bd _ certe5df218b7fbcb (by decide +kernel)
  have certc27b6963859aa : Nat.Prime 0x6ec941e2fe9a6655e6f2e08e7d035e16fea564ef8541f895f50fb097c8d789dbc1bbeac3eb := Hex.ECPP.compact_sound _ 0x6ec941e2fe9a6655e6f2e08e7d035e16fea564ef8541f895f50fb097c8d789d99dea8ac3eb 0x3878fd40481ff98b438dc1f0109069fde3bfb70c072f03b34051eaafaa1db1f988bc200d51 0x3e72af3980fecf3fa5d0fa588f5eb66a77161aa4eff68628941135963def61312fb3312a22 _ cert00a72c989ed51 (by decide +kernel)
  have cert753c4ded6428a : Nat.Prime 0x1efd2110612ec313e29037a215c96050e560c174559c225f8599ca71acfa502ca758be3dbf45fe1c5fd := Hex.ECPP.compact_sound _ 0x1efd2110612ec313e29037a215c96050e560c174559c225f8599ca71acfa502bcb1cbec8e1a9241c5fd 0xaec0ce56240b99221ad7a7e1a2740c5c9d3f0c9589b41faf9b889bd2f13209ed428c32c9b16563d668 0xbb7a097c9c284f1c444d53503ef0116625215620e8e19ab5189c9e8e840646287142f7c6b0ac829703 _ certc27b6963859aa (by decide +kernel)
  exact ⟨cert0fa3113ddcf2a, cert121e261f06086, cert030641dadf4b3, certc4626dfbf6250, cert5668e8d4975e1, certc8e6cd2682753, cert46c3611c032f4, cert753c4ded6428a⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock80 : Nat.Prime 0x3bf3c336787452186eedbd29ee7effd99f1daa30b123d6cbb1794988510449b4209643c2d3a6f3cd37 ∧ Nat.Prime 0x331ec517ea2905405b22aefea0629dca5d7d6e6200c9cbeb98bf1355b715d1b7d4522848b8956de2a4124b9 ∧ Nat.Prime 0xd22f67e50e905a2ed7824909d8f2b87b1689410376b18ff4069378b1320beae24ccb38d3be1b8d85bdcf113 ∧ Nat.Prime 0x7936dc93618fa312c6a3203921e2b9015ff3028ba5a871fd2044c4d6d4001b586f57b4d8c31d2972f1613731 ∧ Nat.Prime 0x3b35e0b7827fd4e7a3be324141b3a1bd6905e660ca27a7805a050a5ee1d32001d023a04f298bda070e2a0d ∧ Nat.Prime 0x86d5317d94220644496e097dde5a5997f3b181dd0c3861b38d27e6159788ceeb179755d4ef8eae2efa26b012b03b ∧ Nat.Prime 0x3bcce1b14b68b3c04ff2a7a9fc4a896f87af7d61c56657fe10b9a987a07b0ea545f26464bfaea3f3bc3024b7 ∧ Nat.Prime 0xd2f3aef188818eedc5d9fd5234a4dcda869fa4ab7a2698a8c7274f25daf6d329f794801acb741b60c56e9c5f1f := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have certb052c4451a252 : Nat.Prime 0x2cff := by norm_num
  have cert28522179c80b3 : Nat.Prime 0x59fe1 := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,5), (11519,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact certb052c4451a252
  have certdfe62e836a0a6 : Nat.Prime 0xe3 := by norm_num
  have cert27d719c754aac : Nat.Prime 0x115 := by norm_num
  have cert3ac7212930229 : Nat.Prime 0xb8375 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (227,1), (277,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certdfe62e836a0a6 | exact cert27d719c754aac
  have cert400ffdfdad25a : Nat.Prime 0x72c7f2e86488d := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,1), (5,1), (11,2), (368609,1), (754549,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert28522179c80b3 | exact cert3ac7212930229
  have cert3ceb1ae662625 : Nat.Prime 0x25d03a2272795820f80f9 := Hex.ECPP.compact_sound _ 0x0 0x9c541852794f03d9be96 0x1f78d0fad0f9262d62e3 _ cert400ffdfdad25a (by decide +kernel)
  have certff31ffb269f67 : Nat.Prime 0x916472afb0f1656d02936e671c4424341 := Hex.ECPP.compact_sound _ 0x0 0x1ec44f01505895fd02c56259b7e059cc8 0x38ae1c3d08ddcf7d0b1c11c0e20546aac _ cert3ceb1ae662625 (by decide +kernel)
  have cert4f6d4812d247b : Nat.Prime 0x808542b5ef776d5f876cf23341450a61dc4a42065 := Hex.ECPP.compact_sound _ 0x808542b5ef776d5f876cf23341450a61dc4a42064 0x25b58c660790930b71385e21ff4d0d5964a2950a3 0x6102dee686892afac0b2339812bd7f75f4e54dde5 _ certff31ffb269f67 (by decide +kernel)
  have cert528671802b3ac : Nat.Prime 0xb887559858a2e8f978e15b12f92579b6aecfc17c3e1f := Hex.ECPP.compact_sound _ 0x0 0x78038a28e13a6a8c3536fe4230e9e36bfaebe6b0f787 0x68d147276b4016290ce342eb54e9eb6038de5a6312db _ cert4f6d4812d247b (by decide +kernel)
  have cert13f5728a91fe9 : Nat.Prime 0x25f3b777c3aa5f3eed0ffb7b9bcfa12158e2be602a903680ef := Hex.ECPP.compact_sound _ 0x0 0x904805c58b850b333b38a7641f350d6a154e92c28f5b41a27 0x23115f405e1ace55c66ba86ddad44538e64749b191e982aaea _ cert528671802b3ac (by decide +kernel)
  have cert4a57cd6fa83c5 : Nat.Prime 0x1a0b5c7083dbcf2d17c5c84c25813c02d91e657ea45cecc9183c8f433d71 := Hex.ECPP.compact_sound _ 0x0 0x190d2b8c80eda9a0312154301958792fc2dadd241e0ef1a9fb7133f2719b 0x10e993acd12c4abe6cf47cae4889a790293561bdbdee30c856adb8f0262e _ cert13f5728a91fe9 (by decide +kernel)
  have certd39de0814c814 : Nat.Prime 0xb036591156cb11158bbed664300abaa051142385d1ae82d88c33068ec26fb27be348f := Hex.ECPP.compact_sound _ 0x0 0x9fffb392a8adca2b41c76edc33a4ed47e8f59c693c77cee40be45206ca0765c5b81bc 0x9fb54e877e33a34cf3e705688d64602eeed5e1f454a91e32e1cec8b0cf0259e4fa507 _ cert4a57cd6fa83c5 (by decide +kernel)
  have cert39cbdd8645091 : Nat.Prime 0x4fe25e8e33927fb5f5940e358a6799334b9af3c2ed8772fb33dea3218b231469b3bd4d7c579790b := Hex.ECPP.compact_sound _ 0x4fe25e8e33927fb5f5940e358a6799334b9af3c2ed8772fb33dea3218b231467aa5127be679790b 0x20567cdff94dc519be0e4234f0e930a64da651081acfe3ea72ec81ec656840e86732f8555b44b52 0x452e1410f4e4283eaca3ebdb7da2a7208691d73b2d720044f21c845029a6ba27f7cff6fe730b004 _ certd39de0814c814 (by decide +kernel)
  have certd0b5fbdb03816 : Nat.Prime 0x3bf3c336787452186eedbd29ee7effd99f1daa30b123d6cbb1794988510449b4209643c2d3a6f3cd37 := Hex.ECPP.compact_sound _ 0x657ce5c5f3a8cba4c9f741df68903bb6c3392b2eadbafe7cd44fab08c181608c64af9e0f6e501fa0a 0x2481563335d4e08efedda60794b2b4fed536095d8970b7df7eee562a43030a8978b2f3799dccd7f8bf 0x373f7ba7f93ea49daba751f490780380d6c664cc9be5f4c7b426671207db78c601acbcd972e758f8e3 _ cert39cbdd8645091 (by decide +kernel)
  have cert954f95d35f507 : Nat.Prime 0x92b := by norm_num
  have cert31489056e0916 : Nat.Prime 0x2f := by norm_num
  have certb671601227f1b : Nat.Prime 0xc1e01 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,9), (3,1), (11,1), (47,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert4fc82b26aecb4 | exact cert31489056e0916
  have certea248311da059 : Nat.Prime 0xb1f8b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (5,1), (11,1), (47,2)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert31489056e0916
  have cert23f117ecee1e6 : Nat.Prime 0x21b2105a62d := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (794113,1), (728971,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certb671601227f1b | exact certea248311da059
  have certc4f64b0a6692f : Nat.Prime 0xe7b09cf17deeb5 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,2), (3,1), (2347,1), (2315541390893,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert954f95d35f507 | exact cert23f117ecee1e6
  have cert95093729a04cf : Nat.Prime 0xc61546d926f80225421f := Hex.ECPP.compact_sound _ 0x0 0x2b7a054875a77a30fb22 0x5ab9f88cab8b803046c5 _ certc4f64b0a6692f (by decide +kernel)
  have cert0d7abde82ec46 : Nat.Prime 0xd745cea606415e71b404e960bd := Hex.ECPP.compact_sound _ 0x0 0x11b116bdb20deaed03503d9ad7 0x32e9a0783d0fd601838eb5e42d _ cert95093729a04cf (by decide +kernel)
  have certab6c25e9c16db : Nat.Prime 0x72f03650eb4968b7268022d9887d548ef9 := Hex.ECPP.compact_sound _ 0x0 0x48d1bc913447725088ba8321991128b54c 0x21f9f676451dcf19907ea4ae44ae06d984 _ cert0d7abde82ec46 (by decide +kernel)
  have cert40e6aa7d17ee8 : Nat.Prime 0xcdef1bee9e13c7f6c524e31e20bdf9df838c470799 := Hex.ECPP.compact_sound _ 0x8643c7742601e63bb2bb4e0da72607d69a14a1b2f1 0x2f88695f15e010889097d0cb63cf359f5616aa77b9 0xbd2e6e68fc6d4cc193c5ade14da5be88a969e4119 _ certab6c25e9c16db (by decide +kernel)
  have cert2306d45706911 : Nat.Prime 0x24bd7402bfd9c1d916579793e11c21cb1c9ed9b60f6ec1adcb2f5 := Hex.ECPP.compact_sound _ 0x0 0xe963bfc5141522d70a1c3309546b0aaf0a0d170d95f54416b940 0xabff2d151a1b602f1267dd9b061fd3e4c504e3978dc2dfc70187 _ cert40e6aa7d17ee8 (by decide +kernel)
  have certd4c186407084a : Nat.Prime 0x190eedd6919f29d9e4f1fb5e8eacf8717ba7d981e855392aa6c08a564b8c9859 := Hex.ECPP.compact_sound _ 0x1cfa8899481a33a0d5f0e5b06ba1d2f4cb2ac72db41f0812477104c7fab6613 0xf46f3f10fc1957cd580d6f733137f7acf5ed45eadc491cb652949d06ba9f038 0xd6fcf55a9d41dabeb8c276f90746d3ea340d7e75c3a321ccdeb996d12b3af1d _ cert2306d45706911 (by decide +kernel)
  have cert3ed2d45a4d01f : Nat.Prime 0x713bc61e27e90a4deedeb7b33918fe6a4ddb4c65dd5e08327908422502ea57e9665 := Hex.ECPP.compact_sound _ 0x713bc61e27e90a4deedeb7b33918fe6a4ddb4c65dd5e08319ccc42b0254d7de9665 0x14a7dcf4d5fdbb294493d78b46b7a2d68d4a3dde8a0f81709f1ba6355630ccfa345 0x317a47243a4faa1ac2feddf07ef21ab5d1ef48ed6bbe146c39586da6810b566a759 _ certd4c186407084a (by decide +kernel)
  have cert5722b1970df1a : Nat.Prime 0x741ee34856bf8c703190e7744bf2b08ef5bc3e691a58df1e773f5d0ce522f9ef3fdc00b5 := Hex.ECPP.compact_sound _ 0x0 0x4aaf39ca33eb1b77ced050e9022bb09cfb2cf9ee63bafbe289c78d212c5f2de690e33664 0x2edba8045843cfe49237ef9fea976be1be9acf1f075b1dc2cdeed56a15d84ccb6da661db _ cert3ed2d45a4d01f (by decide +kernel)
  have cert92414c023fb58 : Nat.Prime 0x6218a6a8088ff89438a051e618c786b701ffb0be99d2051f5f560914b37af009b445da6049c53 := Hex.ECPP.compact_sound _ 0x6218a6a8088ff89438a051e618c786b701ffb0be99d2051f5f560914b37af009b4239d4a49c53 0x32ceba11c83a7f381e23bbd83c3602ecf7d7ee38858f462418745af9cdac916c1e33acaf19e9a 0x5d992322ae1b16c68dd04fac0ba57201d2436cc1964ade7372e15c2159fe0e83afb45e413cc87 _ cert5722b1970df1a (by decide +kernel)
  have certde519bd81af99 : Nat.Prime 0x412a803600302411f6de0067ead60bedf2c3eb59af7dda9dee757665cae3d2a6246e5d995cb8b871 := Hex.ECPP.compact_sound _ 0x0 0xe5a9b380c162d7a70af8cb23df7b25278defc3bb88ce624beec793c3fec54f165d6642acff1b835 0x59a267e37decee7ba2d4c9d67c2219d4effacc887921731ffaf90b76ccbbb286466b5c92e16cc58 _ cert92414c023fb58 (by decide +kernel)
  have cert980e2e70d31b2 : Nat.Prime 0x331ec517ea2905405b22aefea0629dca5d7d6e6200c9cbeb98bf1355b715d1b7d4522848b8956de2a4124b9 := Hex.ECPP.compact_sound _ 0x49f4f81a5719d244d641a51a087ac1f5a35df37ec4ea002578d19dd870473d974b5c568257f8ffeed83385 0xfc73a3f8165fdb61744d64303596dd362f464852e929245c0a4a23289156335520fe525290f41ca73b2e94 0x43592776281701039c34cb038a8eceee1f26817468db4a90e7da38a1ed6e9f38ff28486f4407dc989cfd9b _ certde519bd81af99 (by decide +kernel)
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have cert3d914f9348c9c : Nat.Prime 0x29 := by norm_num
  have cert535fa30d7e25d : Nat.Prime 0x17 := by norm_num
  have certec00affb85283 : Nat.Prime 0xc07 := by norm_num
  have cert0d8f0445ef827 : Nat.Prime 0x159c95 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,2), (5,1), (23,1), (3079,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert535fa30d7e25d | exact certec00affb85283
  have cert1c3f60c5260ec : Nat.Prime 0x40d5bf1 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,4), (3,1), (1416341,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert0d8f0445ef827
  have certef3ab6b9c5cdb : Nat.Prime 0x3683b8e635 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (7,1), (41,1), (67984369,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert3d914f9348c9c | exact cert1c3f60c5260ec
  have certc61e3d3a277a8 : Nat.Prime 0x19d5d48c55e924c7d := Hex.ECPP.compact_sound _ 0x0 0x14c0420da6840f898 0x67c9cccc0243b884 _ certef3ab6b9c5cdb (by decide +kernel)
  have certabca32d0d9fd3 : Nat.Prime 0x56898d18447728f145701df := Hex.ECPP.compact_sound _ 0x0 0x221edca5d11f5d7c47fd53e 0x4a6fb44cedf487a71d506af _ certc61e3d3a277a8 (by decide +kernel)
  have certcdc12f0d9f6e3 : Nat.Prime 0xc7ff68aed06c31925ecf4f1f712e9 := Hex.ECPP.compact_sound _ 0x0 0x512a343035f0890c20fb852a882c8 0x90015ffe426cd265035b73f021ea7 _ certabca32d0d9fd3 (by decide +kernel)
  have certe60ed867bce45 : Nat.Prime 0x494a488c8fc0a5e9a6661db415d79299 := Hex.ECPP.compact_sound _ 0x0 0x465a2ab94fd594ff6805b3e6fb34fc11 0x3a49c5aa6230ca89250df8288d6b6d4a _ certcdc12f0d9f6e3 (by decide +kernel)
  have cert4a6b5cb6aa8a3 : Nat.Prime 0x16c26897281dcf3972825b9a4fbb082410aab1 := Hex.ECPP.compact_sound _ 0x0 0xc95b2cc08438defc8ab720653d99536f8e7e6 0xb9bbe6ee0a53a701aca25098001a8b5275dff _ certe60ed867bce45 (by decide +kernel)
  have cert9eab48db15055 : Nat.Prime 0x106fc7e61ccdd44f1afa53f5cae91108f87a2ee475f045273feb := Hex.ECPP.compact_sound _ 0x106fc7e61ccdd44f1afa53f5cae91108f87a2ee475f03c2e5feb 0x18e7a336b57445efeeea827a0a170522796e2aa400211b8abab 0x3a7d05cd0bc64c6ca6ac0926834d575c38e9ad310ea450563e6 _ cert4a6b5cb6aa8a3 (by decide +kernel)
  have cert6a4df17f76d08 : Nat.Prime 0x92e6c8d981d7264bafe0e27b75ad1a8acd5c81b73c7249ee6af3b709 := Hex.ECPP.compact_sound _ 0x92e6c8d981d7264bafe0e27b75ad1a8acd5c81b71bdb87928bf3b709 0x383748be316e2278d9cad80fd0b952b26d3109531b08adbb0a22defc 0x5c8d69641d87b89db77c575c02d48b4574a587b01d5c7937654ecfb1 _ cert9eab48db15055 (by decide +kernel)
  have certcb78bb8bd110b : Nat.Prime 0x1dd6e0cc2e5fb3c75fb9ae0113e72b2b5ccce96d1ca9c0b98cee3b04ff := Hex.ECPP.compact_sound _ 0x0 0x491aaaca9060292437bd1f10f8fe783c13faf96e6b52a3a8f8b3ed3ee 0x120ef23e0eab6ce383f2702e39abcb87d5f3161e8d0ed95e1a748f1531 _ cert6a4df17f76d08 (by decide +kernel)
  have certe7686677a6829 : Nat.Prime 0x1a0d78d68a8a91ff1bed3a08b23bc5f168377030cfd952b3f0584da9b7637b7d := Hex.ECPP.compact_sound _ 0x0 0xc6de4033b7737f8fc11a4cc99b99d7c889afc8e9a3b77e85a67642deb8ef2ad 0x14c66db28efd27fd5ccec2596e9a0954b2afc7acb0f302e00383d516404ceb57 _ certcb78bb8bd110b (by decide +kernel)
  have certc5fba11139990 : Nat.Prime 0x72ff7762ff87a8701145222a62bbd7bb8db802102c4f89652e0fd530025305c0dd := Hex.ECPP.compact_sound _ 0x45d54f22a86f1b22f9d6fe967a69ba69960570db99aeabc540dc08b0b7b035a374 0x7447169d1a79229d8768609709b3f8f3c08baba15e2bd14abc9ff33bd898bd2a3 0x1242615bd0c75534513704a704e778d59de7a3c0ac1650dd0ed976319d408f860a _ certe7686677a6829 (by decide +kernel)
  have certe78a704bd3661 : Nat.Prime 0x3453235ca8deedb90455d603996bb62e1e530d646ec72c7c0fc3d55f7d70bee4622b8c6e16d25 := Hex.ECPP.compact_sound _ 0x0 0x3bd1ca307ac3de7d8bd98ae33193248c6afc46366a31d06010df64ef523ce48180c54dc233d 0x2715f57be5abd7cb90a5f089e4ed0bc4f9edfd8586bcdfe0b9b07dff2e763758b514f488ff385 _ certc5fba11139990 (by decide +kernel)
  have certda3d802f4ffbc : Nat.Prime 0x2280c3a7dba66dd98fcd28a27d13e62474f76c6d3d41fdfdd2ca60e2f91f72a36908d218aa85678d35c9 := Hex.ECPP.compact_sound _ 0x9521508007d40c762575a26df6b326fe971942e98925bba2e570486de9af3a23b7d3d776d0cc7802631 0xcd364dd62f6d014a56fd5ff8a175972c38d4bcc009dedafc8c1e34a279666f4007ad8f63dec4d9fb5ba 0x57ab7a447c90c907c8b4fc221e42646ffc2d9a9d3f092c589f07e80839b999b770a7ae41c1c6a0f06e9 _ certe78a704bd3661 (by decide +kernel)
  have certe779062580604 : Nat.Prime 0xd22f67e50e905a2ed7824909d8f2b87b1689410376b18ff4069378b1320beae24ccb38d3be1b8d85bdcf113 := Hex.ECPP.compact_sound _ 0xd22f67e50e905a2ed7824909d8f2b87b1689410376b18ff4069378b1320beae24ccb38d3be1b8d858c88d70 0x35dc3dd1c7daf7b445e9d52f0e4087fbd41a2e4b04e64f13e3a706c4785e9d0cfc794e4e6636bbc237ee86 0xa59e70ee7c73f9b1ed09bfa9c18e434030bc25c58ed27fc57462c7d79c52506a64acd496393183bfa3d6473 _ certda3d802f4ffbc (by decide +kernel)
  have certf292c8c5c2fe9 : Nat.Prime 0x23b := by norm_num
  have cert44cb730c42048 : Nat.Prime 0x2b := by norm_num
  have cert0fd42b3f73c44 : Nat.Prime 0x6d := by norm_num
  have certf747870ae666c : Nat.Prime 0x10d := by norm_num
  have cert5092c37bcbc9f : Nat.Prime 0x1a5 := by norm_num
  have cert71438952c8c52 : Nat.Prime 0x4893eb := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (3,1), (7,1), (269,1), (421,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact certf747870ae666c | exact cert5092c37bcbc9f
  have cert2e851668eb1b4 : Nat.Prime 0x51a6687 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,1), (3,2), (4756459,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert71438952c8c52
  have cert96482c090e435 : Nat.Prime 0x1a4709a17789 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,3), (3,2), (43,1), (109,1), (85616263,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert44cb730c42048 | exact cert0fd42b3f73c44 | exact cert2e851668eb1b4
  have cert4a115e963a06f : Nat.Prime 0x3dd100bde1ad3f0b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,3), (5,1), (571,1), (28892406577033,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact certf292c8c5c2fe9 | exact cert96482c090e435
  have cert0c59349c63a71 : Nat.Prime 0x6af914e3686a22afb52db85b := Hex.ECPP.compact_sound _ 0x0 0x3aef61f0697c812fdaa827f8 0x352fdd26e907655589a125d0 _ cert4a115e963a06f (by decide +kernel)
  have cert1ac57137313ad : Nat.Prime 0x5aaed3be31e0c903b8090c7e772c3b1 := Hex.ECPP.compact_sound _ 0x0 0x1d4a2b666f442c916cd2ec61eded7a5 0x95bf85c02bb5dafc4bb708c6ef5628 _ cert0c59349c63a71 (by decide +kernel)
  have certb547de34fb808 : Nat.Prime 0x72fdf1410dffaae655368e9e6b2f3c1be1 := Hex.ECPP.compact_sound _ 0x93564c9a9ce3fa31e3a7e2a91e2af275d 0x68ed17aa524e1b7712dfefea4c1f2e5f38 0x72e488297f05c7dfd12afc37cf76e0fc27 _ cert1ac57137313ad (by decide +kernel)
  have cert2e226a03cc4b8 : Nat.Prime 0x94fe5f8c608344cd557f2a496b2aaf865e06571c1 := Hex.ECPP.compact_sound _ 0x545a6b013790183d0c0c0c74b80d7478f390d5f72 0x1ebe89d9df45c8a18dec3b7c856a52d138361e928 0x243899977b8910c4c33b4f5fea92769f81a80e85b _ certb547de34fb808 (by decide +kernel)
  have cert598194dee3649 : Nat.Prime 0xf201ea980f78a478add6ab01c41f2125537df637c4c4c9f5 := Hex.ECPP.compact_sound _ 0x1 0x983847a961b19c78778b97f6733853fb5e87224dd6677b8 0xdb8af42d612d267eda713cd3ed706fa7b67c112f5320cbf3 _ cert2e226a03cc4b8 (by decide +kernel)
  have cert8099bf1af2067 : Nat.Prime 0x80174c98470fd901b55f90c9d5aac8ff5648068467d712b0e8c22649 := Hex.ECPP.compact_sound _ 0x80174c98470fd901b55f90c9d5aac8ff5648068467d712b01ea22649 0x739943b4d0a3eea5193a2057038567564c791c518e66c008bb76cfa7 0x64e04fbaa5890a388e2f6b9d7920c9060f257cc8ba9749d16d603dbb _ cert598194dee3649 (by decide +kernel)
  have certd91670b68b15f : Nat.Prime 0x4757d1f25e84f0db6d418563925a45819b1c0c3a400606ac1f21ffc3416b96a72ed73 := Hex.ECPP.compact_sound _ 0x4757d1f25e84f0db6d418563925a45819b1c0c3a400606ac1f21ffc3416b9617a0d73 0x2e5af638257c1d62e691431b103fc19892da5fa405ec7f4eb493c50c029b6a9b8a6d4 0x95352f302db764d4b682b1a23d7f32c1dbaba70ad8a7bef5c0892330e9a697e53ca0 _ cert8099bf1af2067 (by decide +kernel)
  have cert0369655d0b030 : Nat.Prime 0x4a958808c67eb0719129e7a41e9c15da74a93060ee5b9288022e8ebb39348cd52662df2c3f := Hex.ECPP.compact_sound _ 0x85ea51b3a162eb01ace886355b24e5547b589cdb8aea7af4de0f587f126953942bf80984 0xe5a70e40aa6bbe53766c2f30d232cd5cb6fb1b1e3fdc91554a52a809a6c6098dc2eccd74b 0x1d128a97390b25150b9213e637a115732f3b2181327e805ac27e2e0d49933d2bd6adb7ef64 _ certd91670b68b15f (by decide +kernel)
  have certa8b4a1ed4c605 : Nat.Prime 0x20a16b83d6d76d31af825557cd64498f930a02d0419971dd9fa31bc0e2fbcb7611cdf71cedd := Hex.ECPP.compact_sound _ 0x223d1600000 0x204b0d376101c3a2303ed7b1de37b282d4c0eaed736186022fbfe63977e7c957312a69eb405 0x80a77982adc2d0346dbe74f77fc1e0cf69b419c5e5270b7b69333800b581868379f1befbef _ cert0369655d0b030 (by decide +kernel)
  have certf7d92c8339ecf : Nat.Prime 0x7936dc93618fa312c6a3203921e2b9015ff3028ba5a871fd2044c4d6d4001b586f57b4d8c31d2972f1613731 := Hex.ECPP.compact_sound _ 0x7936dc93618fa312c6a3203921e2b9015ff3028ba5a871fd2044c4d6d4001b586f57b4d8c31d2972ee4cd38e 0x29eca44dc85c4cf8331d0e4baed1a916f7bb71d0036eed12b3633c5edf41c3d6d0f1885b53284693b23193fb 0xa61bf384d089842fe2b52fec3cc0edd22b00f5450034759437b96f894d1372942e0b6fc23870c7c64bc91e _ certa8b4a1ed4c605 (by decide +kernel)
  have certd554f1a19f5ac : Nat.Prime 0x143b := by norm_num
  have certeb1e33e8a81b6 : Nat.Prime 0x1f := by norm_num
  have cert76ecc5d625c67 : Nat.Prime 0xb76d := by norm_num
  have cert7ff8d87591564 : Nat.Prime 0x58d8cd := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,2), (31,1), (46957,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certeb1e33e8a81b6 | exact cert76ecc5d625c67
  have certee5bd934ccf4d : Nat.Prime 0xb1b19b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (5822669,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7ff8d87591564
  have cert6faae8d218c7c : Nat.Prime 0x315e1175b265 := by
    apply PartialOrderPrime.sound (b:=6) (L:=[(2,2), (3,2), (5,2), (5179,1), (11645339,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact certd554f1a19f5ac | exact certee5bd934ccf4d
  have cert21526d7cd7f45 : Nat.Prime 0x2327d734689e23e0e853 := Hex.ECPP.compact_sound _ 0x0 0x1d4b7d380a5b5c35ddb2 0x136cc2a9680096a374f9 _ cert6faae8d218c7c (by decide +kernel)
  have certa1df563b80ad7 : Nat.Prime 0x7b1b3a0dc518549992de1da20b := Hex.ECPP.compact_sound _ 0x0 0x571d45f19b8d601a15b4c0e797 0x6bf9c640f42d2153aa8e952665 _ cert21526d7cd7f45 (by decide +kernel)
  have certf1e71a7c7295c : Nat.Prime 0x19678d1c593d4cd7ed7419cf9be6b6a56d := Hex.ECPP.compact_sound _ 0x0 0xb8886e6f3152d4d767075b816e6253cf9 0x17dfc30ccf02e2922125c2eec7696aaa44 _ certa1df563b80ad7 (by decide +kernel)
  have cert9e3808a60f65e : Nat.Prime 0x1cc74dda1d17710c9ba8e89127b5350d22ad := Hex.ECPP.compact_sound _ 0x3351ddbec64e19b8143ee5eb82e389e504b 0x101a3ebe462ba6c0cd4af7b16774323ea71f 0x1820c26f1acaeeffbe6499ff389e00381cce _ certf1e71a7c7295c (by decide +kernel)
  have cert1c42eac4033de : Nat.Prime 0xff46a6434f2d7f79a68347f9c5231f9c16c70e29 := Hex.ECPP.compact_sound _ 0x24fc1071a756be9a2afd381ab61c098c5ba66ec2 0x1c9695ba5567f8f4f8252d17b96080f4fc5a6baa 0x980c368328242af4b688696eb5435e5c206d702 _ cert9e3808a60f65e (by decide +kernel)
  have certa206cc1576de9 : Nat.Prime 0x175a02831abc7a645d2972d3c77112974b7e3edd8e9e9511f := Hex.ECPP.compact_sound _ 0x0 0x1649c28c9ba39d61ac9572083a7cc72b23643856a3309a94c 0xdfa9b1023b7f4ec4e4e9057d6e1162bd2770b98ddf5d8cdb _ cert1c42eac4033de (by decide +kernel)
  have certfbcb4cac42b2f : Nat.Prime 0x3ec1e6c057da88edba5f6499250e99268b8a504d2c3f87e7ef7 := Hex.ECPP.compact_sound _ 0x3ec1e6c057da88edba5f6499250e99268b8a504d2c3f56a1b54 0x1de60af41a4188a2b61d5c549d149f10d42b042a46ec803a7dc 0x1b9974b475b099007ff325de20d6507c9ad5c447ad32dfb1e7c _ certa206cc1576de9 (by decide +kernel)
  have certe480dc2bf16da : Nat.Prime 0x2388a97c9ef9677028f848776463a1f4090893a8f206127e52c001e38279d3b := Hex.ECPP.compact_sound _ 0x2388a97c9ef9677028f848776463a1f4090893a8f206127e52c001e35133998 0x54c5b4eb81069c78f63a09124623e4d54943bafd982d37d50aa3a7de344669 0x6a99f676265af92fca50dcfa6d5c216cf4cb1c20277a850c4fc29ad3319ac4 _ certfbcb4cac42b2f (by decide +kernel)
  have certdebf3c72ce8e5 : Nat.Prime 0x6a99fc75dcec36507ae8d9662d2ae5d9a9bb190e97275ca2c5c912d1cd57b55 := Hex.ECPP.compact_sound _ 0x0 0x2b1ef7b21c54329d2e5795d12be2b392f9e0d17601c9e7b5c2c587633ab6cf2 0x6906e4ee35de48fb53c083d9a55fed27c9a36c10f9855bcdd8dc326233ff791 _ certe480dc2bf16da (by decide +kernel)
  have cert40c512a9b2e7e : Nat.Prime 0x193eb7696971705ccf1b647bd27248aea81b9e74750198a5d578125f8cb24c29d1 := Hex.ECPP.compact_sound _ 0x8ded1c968fb6eeaeb5e0eb23261f6c0925cbcc4063106124bed0108921fa3a3e9 0x607af3c481e9db3da471e3b3b1dddf79cfee78562a2b691c2d12f3e3b2e39c2d9 0x18cffd7cbbd16fac589d3e1c9539dd61a639d507e071f61c0f10958bf372705c02 _ certdebf3c72ce8e5 (by decide +kernel)
  have certba76580f1e4f1 : Nat.Prime 0x327d6ed2d2e2e0b99e36c8f7a4e4915d432a5ffa1ea2b0a5fd51a6bdbcc753a3d1 := Hex.ECPP.compact_sound _ 0x5ea323bc4e6da332f20a371c390d0f3a05d6425fd2f6c762165bc8221a7d4ef0b 0x17761b96edb308c270bf1372bbe9813053079e82a826432b50d89aa70b6c184017 0x17db691549ba2138b134e0e8e36c99726e9396d4ba578627539900e4d8bddf8d5f _ cert40c512a9b2e7e (by decide +kernel)
  have cert1edf8161c0cf5 : Nat.Prime 0x89aa002ad2fe98ba19615ff33797345847f67d0eab98d429de16d9c3bb66fbe8cded := Hex.ECPP.compact_sound _ 0xfb5533926cf56e7ab98b955e4b39658e428ebefe463b020f8036338666ea245dc44 0x815b61899411e92942c46a196e976c36b7e6b1abbe9895be77c2afd6be5f41cb4dcf 0x5a15e89b3fa1a4b3d9d02d1095521e45a647780e6ae2ed6d6ea10afc368599ed19a6 _ certba76580f1e4f1 (by decide +kernel)
  have cert9e436006dd3ed : Nat.Prime 0x83360828d11aa9916030cf73d0fc1de42495e4ed2cf81c34b1a7b9763c548aaf56c8f5 := Hex.ECPP.compact_sound _ 0x1 0x678fdb3c3c3d7c182f2af5267460e8d5c851ece6704c5283c94f2268819c75bdc48725 0xb8d8f867f540609605723a07b6900b377d0eabe73c994837d55198448e78f78c96561 _ cert1edf8161c0cf5 (by decide +kernel)
  have cert9799a903aa098 : Nat.Prime 0xbd2f3766e34837dffe4bb1dc485d6b3af2d7d9bce45260819e230d46b7a2ba9439d0e50fc08a491 := Hex.ECPP.compact_sound _ 0x2db48fa12f8108e22dd97d59e27eeba188b8abf269dde16f5c0d16f6905ec318b402605e812d66e 0xb7646442d63e7ed4e411f6046e8643a2633f6e56e64bfa20ec7d7f94abce73109d053b1e1b492d2 0x8a3ca0688893392df76921f3484f894872e40e365015b44371f9d1779766063968f8d1274bbe3d7 _ cert9e436006dd3ed (by decide +kernel)
  have cert94498ec2a942e : Nat.Prime 0x3b35e0b7827fd4e7a3be324141b3a1bd6905e660ca27a7805a050a5ee1d32001d023a04f298bda070e2a0d := Hex.ECPP.compact_sound _ 0x25c74ea7b4c23bc0877b988d7188f39afdb8df02a6fae8b180386e01a9426268d886e8da601540257d0cad 0x23a565f75608b79aa9aabb71229d5130d5cdafbf42fa2d4e752ae95040eaff3c9d0201cf62569656cc5228 0x94f991157cb7dd6a954195edc58e34318a383797862275995f94b42e1da4d09633dfbd6b5793ab985320c _ cert9799a903aa098 (by decide +kernel)
  have cert4523540f1504c : Nat.Prime 0x11 := by norm_num
  have cert7c3afe3a3e156 : Nat.Prime 0x13bb := by norm_num
  have cert4a49baf25a7c5 : Nat.Prime 0x24feb := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (5,1), (5051,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert7c3afe3a3e156
  have cert16dc368a89b42 : Nat.Prime 0x65 := by norm_num
  have cert4d0198f4905a0 : Nat.Prime 0x3b3 := by norm_num
  have cert748e4662fbe9f : Nat.Prime 0xe0c1a7 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (7,1), (11,1), (101,1), (947,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert4fc82b26aecb4 | exact cert16dc368a89b42 | exact cert4d0198f4905a0
  have cert9ac43d5171c8d : Nat.Prime 0x8a0a0e1c8875 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (17,1), (151531,1), (14729639,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4523540f1504c | exact cert4a49baf25a7c5 | exact cert748e4662fbe9f
  have certb057e6912ac61 : Nat.Prime 0x33c3c54ab32bf := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (151775791057013,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert9ac43d5171c8d
  have certdfc570a1b06f7 : Nat.Prime 0x2b135e7dc73bc399cb3 := Hex.ECPP.compact_sound _ 0x0 0x18024c89d39d082e74d 0x23a490bdd3ebd787052 _ certb057e6912ac61 (by decide +kernel)
  have cert485bf79e4851a : Nat.Prime 0x43ed7b2b28431805b19028abd15a7 := Hex.ECPP.compact_sound _ 0x0 0x4161e8f31605d1570df94236bce55 0x15874027884d87a14d7bcdb9b0d16 _ certdfc570a1b06f7 (by decide +kernel)
  have certafc9504904843 : Nat.Prime 0x4b1fb6ec75287f5eed74130620603540d4db7 := Hex.ECPP.compact_sound _ 0x0 0xf29ba50f59c67704d96ec968f507d8df7116 0x21c4b204b9d0a797542c72c60814b00be0938 _ cert485bf79e4851a (by decide +kernel)
  have cert568fd94e1d111 : Nat.Prime 0x8ae060e89f951d763c781babbf7451af3e5ad30f := Hex.ECPP.compact_sound _ 0x0 0x75d162a2d10d60d14e8f1e5ad0995be2316d8859 0x6e965e586c9710ea1a26a309c5bb7b4a7258fc69 _ certafc9504904843 (by decide +kernel)
  have cert20c4aa715915b : Nat.Prime 0x509a99aaae125c254eada097f791b77e89566a276fcfb85d7550d := Hex.ECPP.compact_sound _ 0x4baae05580609b47b2651e1d15161961883ac5249179a6b2cf874 0xa374eaa37dba84b5b6f12bc5104c7000a823cd320456d5b624d5 0x1f09ff195b05c1255d576de19ba4c2a9c9252479e20c7e3f87a09 _ cert568fd94e1d111 (by decide +kernel)
  have cert6c24d72571339 : Nat.Prime 0x134d429d278d92bbf7fb186684d8f6a3174edf1df76baa817f91f167978d := Hex.ECPP.compact_sound _ 0x134d429d278d92bbf7fb186684d8f6a3174edf1df76baa817f91f167978c 0xff8c391d090d67d40fd0bfb3963f47d82bace28ae424220ede0ca844b3b 0x113947eba85c815427ce8505bfca541ca5fb8838dbe89d0e43e1dff59f0c _ cert20c4aa715915b (by decide +kernel)
  have cert9c507a24bfb3f : Nat.Prime 0x661def0e4183ec77c8de82ab60010c4c24db3cae0289b3cac51d29cd7633126081 := Hex.ECPP.compact_sound _ 0x661def0e4183ec77c8de82ab60010c4c24db3cae0289b3cac4fc930b1a54126081 0x80b5aefcf63adf25cfa4d046ecd6188bc0444ff171ce7e51c143bac5d82ebd868 0x1cdb6ece29ad28e07cc37d8133d53068d3c3bdbe05fbf7847e72a9b7cc18bc3f8c _ cert6c24d72571339 (by decide +kernel)
  have cert15982bb6fdf0f : Nat.Prime 0x4492108b9ecd90b5a6ec6c66a9443228c304b242c41739c39c13de36dcc67c1fea889b3 := Hex.ECPP.compact_sound _ 0x0 0x21ff3069461069f6768f85bbe918889fa67a94589f9ee3e0b284211417f848700eb83fa 0x32938a2ab2365a321591c7cc3b8f692139cdf332a15ab9390b008fb9358d5e90afce209 _ cert9c507a24bfb3f (by decide +kernel)
  have cert52b418f510fdd : Nat.Prime 0x2ebcb1bd9c2d3ba33d1408bd136267597b04edfcb0f2302914f239bea77bf05602cec32d678b97633 := Hex.ECPP.compact_sound _ 0x2ebcb1bd9c2d3ba33d1408bd136267597b04edfcb0f2302914f239bea77bf05602cec32d66fc09633 0x29a68afa41d687c5cf21a35a3bb72f3f6c1f3d33041b90bdf5a446f61f5f4af523f2b1489ec6eab1e 0xe42424eac3f5df24ab5d9027d29f32fd747f9a811579cff360fb13f22e5ae9f4feabba9e9c6e1879 _ cert15982bb6fdf0f (by decide +kernel)
  have certb03bd8d360c19 : Nat.Prime 0x17a75fb4865aa47ecd9973ac311f7d6e3952aeb23330e1bc35a9c9211eb744460f29e0e2c404efb5fc43 := Hex.ECPP.compact_sound _ 0x0 0xa6a295b368fa9d09d145000e59f4215b1630024772a5b5d6276e914378373fc70523fb36b3aa0cfa244 0x8d5fb3c653fcc48664bb2167704294d5e894fe38445d5577be1bec41988c9b7adbff1dcb3952ff0b6bb _ cert52b418f510fdd (by decide +kernel)
  have cert6fe3f873342a6 : Nat.Prime 0x15405ffc30b56fc9ecb7ddecb4224ab1078048f419ff21e92fcc5fff9a7d2a356612e97ebf9f64c11384101 := Hex.ECPP.compact_sound _ 0x14774bc3f2a61ebfa07bab80079905c1356b645793288c3fb6aae6e9e5d0a7c33fbec8d7cf64b223cd5a3a3 0x630d205e55bcf8b7188f2ea35828792520aca73decd2f5917ace0a2d4838d6d725b50243385e8892bab1ff 0xd9f5e738b4667ef00a048bb1b74bfafe3c087a2a9e780759aa1bfbfcfe6d673bb36f0e974213f554ef8646 _ certb03bd8d360c19 (by decide +kernel)
  have cert16fa03b675b95 : Nat.Prime 0x86d5317d94220644496e097dde5a5997f3b181dd0c3861b38d27e6159788ceeb179755d4ef8eae2efa26b012b03b := Hex.ECPP.compact_sound _ 0x86d5317d94220644496e097dde5a5997f3b181dd0c3861b38d27e6159788ceeb179755d4ef8eae2efa26acfe4c98 0x2d4fc49f69e4d7cd562ea848ef5b56b2e1b7fbc0d2cb78101eeff1c56e360fafc3457d83bc75d141b56ad3a81bf3 0x54c5a8bdc475a1c5e29a35a81ad7fdff36e1393e474e4c7ecc14c23728fbdcd6a12911296fbe01555c064082fadc _ cert6fe3f873342a6 (by decide +kernel)
  have cert7a61b53701bef : Nat.Prime 0x25 := by norm_num
  have cert3068430da9e4b : Nat.Prime 0xb3 := by norm_num
  have certab16ce326c754 : Nat.Prime 0x33b := by norm_num
  have cert49d180ecf5613 : Nat.Prime 0x43 := by norm_num
  have certec11f26d671bc : Nat.Prime 0x62b := by norm_num
  have certbe3246f200066 : Nat.Prime 0x70ffc7 := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,1), (5,1), (7,1), (67,1), (1579,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert49d180ecf5613 | exact certec11f26d671bc
  have cert09c24ff8c3c5c : Nat.Prime 0x1baafdbae2e25 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (37,1), (179,1), (827,1), (7405511,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7a61b53701bef | exact cert3068430da9e4b | exact certab16ce326c754 | exact certbe3246f200066
  have cert21129cafb4abb : Nat.Prime 0x3ef255f4586ad563b3 := Hex.ECPP.compact_sound _ 0x0 0xf2125f339deddfb57 0x1b36bf39d335b392e _ cert09c24ff8c3c5c (by decide +kernel)
  have cert5040c12235918 : Nat.Prime 0x7d6e206910006075580ccdc68839f := Hex.ECPP.compact_sound _ 0x0 0x276f53d30607e2b11a08e3007b456 0x29460af9f304f1f3bb4c9ba5b74b2 _ cert21129cafb4abb (by decide +kernel)
  have cert67737215fd13a : Nat.Prime 0xf016df1d225f3ca235105572ce924b51a3 := Hex.ECPP.compact_sound _ 0x0 0x8fd27651b86d0002a8fb449dd334c35dd2 0x310c755cec7fc8c658778792535f9dec39 _ cert5040c12235918 (by decide +kernel)
  have certc097265757981 : Nat.Prime 0x2d0449d57671db5e698b39a5d5967bf1cfad := Hex.ECPP.compact_sound _ 0x0 0x5730e80d5e07612904af4d7474d0fd227dd 0x26a6ed574391e6c15edda783d2f9f7a76ad2 _ cert67737215fd13a (by decide +kernel)
  have cert815714f370c66 : Nat.Prime 0x2fbe871c6308d5bad0716729a3474be33cdd188a0dfe39f := Hex.ECPP.compact_sound _ 0x0 0x13f5327a3e67b564d2236a705c7c702b16758ff51ce6735 0x37c8c634380a373ece40e0b73225de5376d0b9c4b25e73 _ certc097265757981 (by decide +kernel)
  have certe3909b401bd69 : Nat.Prime 0x5a6806570086fab57e32bc181503b02e1404d95ac5795da8e3 := Hex.ECPP.compact_sound _ 0x0 0x15f9652fb7c0a27c7284bc8b604ecd62f3aa22dd755b8e1c8f 0x34f6bda5b7fad7db6a60e7100f25864b80cdbdbb115b8ba2cd _ cert815714f370c66 (by decide +kernel)
  have certec8c0e97d2a28 : Nat.Prime 0xada367df3511ff4139c9f2fd73c62ca82742311e9f6494ed2d75c6b := Hex.ECPP.compact_sound _ 0xada367df3511ff4139c9f2fd73c62ca82742311e9f6472b01775c6b 0x2f808e2bc7f7ade6b37df74137e13fe14eaacf28c02eeec44f6b25b 0x185446489ed86857732ad085cf71f166125cac71983cbbc213bb5b4 _ certe3909b401bd69 (by decide +kernel)
  have cert157384ee11bf5 : Nat.Prime 0x229d6c124f4eda08b610966ad37f6f840d5bfb5057e0a14077ba438038951 := Hex.ECPP.compact_sound _ 0x0 0x1f175e138d1cce1c09ebb977cbbcd0e9c8ff35fd044b5002aeebef8611a7 0x16cd4cc409996fd598fbc8b8d2b506d9c58eec062f923a1c74170bca37473 _ certec8c0e97d2a28 (by decide +kernel)
  have cert1f9358778ff8e : Nat.Prime 0x4452d33719fcf3f5962c8e584f2b830f8fbd2661fbd424cdedf7a202d1554870c53509 := Hex.ECPP.compact_sound _ 0x599b2ff3ba4e258e36ee1274753e792e5245e1b7940e054c491bbb888bafd72b120e1 0x19e0b89e9b83c73f0ec3cf4a64830ee633d3e1b8a2d83a83d9a1527280fdc935992de5 0x2806a61148ed3b39ca9b9aceb851a1a9a7549a5ef521f6389167459ebdfa35fc4ec860 _ cert157384ee11bf5 (by decide +kernel)
  have cert56159fe4aea50 : Nat.Prime 0x41f5856fddd2b6f4426e1b9b38ce1d9271dfc6a6305e15a562871a9c975028ec7cbbd4ef81 := Hex.ECPP.compact_sound _ 0x0 0x1285aabc2809b4ffcc70ba17dca387db959512bb0838c9d22a9f3a8f9c551f29106717a000 0x100fdc95856b8139b42979c8f52251725945f226db41f58f00330cb935a68c0597a5ea7ce _ cert1f9358778ff8e (by decide +kernel)
  have certb167eb804c887 : Nat.Prime 0x25dffb9f3c5fff0e422539da219e5afb17637e7f8ecbda9921912a9cbdb6340ce343d3b136ab := Hex.ECPP.compact_sound _ 0x0 0x14ced0c8ad556e1b2c97825fe73e2a35ced38ed42feba76856129bec56cb951dfba5b5126b25 0x20625198571021e2636d92d8e4e8c4dc399571efc0f429229c264ef10834703220adf2dd6ef1 _ cert56159fe4aea50 (by decide +kernel)
  have cert91a4e188512f0 : Nat.Prime 0x3bcce1b14b68b3c04ff2a7a9fc4a896f87af7d61c56657fe10b9a987a07b0ea545f26464bfaea3f3bc3024b7 := Hex.ECPP.compact_sound _ 0x0 0xed0aad7db8e2f3bd33aaa42a705656cb3592ad3e71a3c6770ab059960d2e164f315d757dae13c09116bfc67 0x2c46dc5edf473187d955dd466db63873f96e0f04566d6ca5138b0f46f0b52aa42fb8e1b5689c9bc3a43e6851 _ certb167eb804c887 (by decide +kernel)
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have cert3346f2bbf6c34 : Nat.Prime 0x6b := by norm_num
  have cert28096b238fafb : Nat.Prime 0x371 := by norm_num
  have certf8ed4cf121033 : Nat.Prime 0x97771 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,4), (3,1), (5,2), (11,1), (47,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert31489056e0916
  have cert96061e92f58e4 : Nat.Prime 0x49 := by norm_num
  have cert8e71b24534e9f : Nat.Prime 0x7c9 := by norm_num
  have cert79c07ee620ceb : Nat.Prime 0x9b6627 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (5,1), (7,1), (73,1), (1993,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert7902699be42c8 | exact cert96061e92f58e4 | exact cert8e71b24534e9f
  have cert64a22933ae31d : Nat.Prime 0x26e0f59bc2d9e59e39b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,1), (13,2), (19,1), (107,1), (881,1), (620401,1), (10184231,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert3fdba35f04dc8 | exact cert9400f1b21cb52 | exact cert3346f2bbf6c34 | exact cert28096b238fafb | exact certf8ed4cf121033 | exact cert79c07ee620ceb
  have cert340f22c6e8747 : Nat.Prime 0xa3847a8770f91b48387b3602fb := Hex.ECPP.compact_sound _ 0x0 0x4ed43d4fc0a4238b925a5b793a 0xa0d0182b16968e4fb0350d2041 _ cert64a22933ae31d (by decide +kernel)
  have cert830830dc8c2f8 : Nat.Prime 0x112e115599ddde373fab88dc530cd357b45 := Hex.ECPP.compact_sound _ 0x0 0x10f6ff7dbc293ddda1a3ff5546dbc85679 0xe47124370c78e63294a8cce1b37b9a03da _ cert340f22c6e8747 (by decide +kernel)
  have certf7e144ac7d8f3 : Nat.Prime 0x23cae1bf1ad1a75e7af16653394822fb4f62edfaf6511 := Hex.ECPP.compact_sound _ 0x0 0x17500eca4b40ecf6f6acf57a7df6c8801788e84b53a8 0x14711e9d0da315632cae187fc9b0fbf07697bd80280fe _ cert830830dc8c2f8 (by decide +kernel)
  have certf864dcab0d78c : Nat.Prime 0xa2773fbe1a5ead9acb73e819f87f99436a0abbe11e87bb6a0a763 := Hex.ECPP.compact_sound _ 0x0 0x5d41be1037da80504b58772dca0b583775a36df9ef98daaf151ff 0x6daf35679c417e007b2ea4aa6fb226b99e9cec50587c60ef2027d _ certf7e144ac7d8f3 (by decide +kernel)
  have cert099278b7b8393 : Nat.Prime 0x2a4ccde60887a1b69f745916241d23d1f3ce9133980d9acc080f01e3a6f := Hex.ECPP.compact_sound _ 0x1c373fdd44f53028f5ec24ab742c6d459cbd63b2e1fdf399d906df9baa5 0x1afd6f1385732f1d9144edc9a63dc848bf095c56395e2c58d65c2280742 0x29d81454eb4010d5dfe58fe3d7f154159f7df3934934a1e55c4c864f113 _ certf864dcab0d78c (by decide +kernel)
  have certba85e75671876 : Nat.Prime 0xc3b638c865c920da4683bd4a6bf8fec502359cc92f6ee35b1decd79452d8d2b := Hex.ECPP.compact_sound _ 0x0 0x1c97f4eaa9877a0ab22a93ec58093ad067322b026d5c96431ed4ed5e14bbf0c 0x4bf653616e6bfaa6deb583d2e6bfb6e208de63eed17bdf8651e3c3bcc8cf537 _ cert099278b7b8393 (by decide +kernel)
  have certc416aef4c2ddb : Nat.Prime 0x10449e586efc468ff0220f26045c74353c13210ffe3f94d0923701560759bff4e1afd := Hex.ECPP.compact_sound _ 0xd9af4a99476247c4fd7d3796951ba307651008e8d524c290c1f2dd24c46bab7e6201 0xda73908d791b65507b1792a184580fedcccc915365ce74a8b445301bffa518dd655e 0xd7daa8a453d9ca970b60a966ccce70328737255d2eca364b1338914af1a0c041935 _ certba85e75671876 (by decide +kernel)
  have cert71bfc21632d12 : Nat.Prime 0xb3dc7a1d3177c6633a12963cea81a88bd8a8ca9b44936fc2d7c1b1f1c77a6c9127761559b829d := Hex.ECPP.compact_sound _ 0x0 0xcc728b3960532e8f384a065b013a2771ebf58d43990ad99f0e66112f9d55054f69a8eb15c443 0x1fa4ed6d7bf81f3edc7179942520a29592718e8c44bbc6c86a1c13931367a0a11c6f960af5fbe _ certc416aef4c2ddb (by decide +kernel)
  have cert0f5c5e480a479 : Nat.Prime 0x1a87597387fe61ca4b9f78627c1546889e92e8f9d2a1d0138de45bbc45c8dedcdffbcbac99443525a3d5 := Hex.ECPP.compact_sound _ 0x1a87597387fe61ca4b9f78627c1546889e92e8f9d2a1d0138de45bbc45c8dedcdffbcbac99443525a3d4 0xb41f775daebcfde41ecf4c057dec34d882be8a2837072905dc89f4396102c06de312b392587af45483f 0x19d3e1a6aec6572e8079a2dc458516eaab4f98388277150aaf78f6e94aa2b6371d9b37f905dcf38d4bdf _ cert71bfc21632d12 (by decide +kernel)
  have cert87b1c25322e3a : Nat.Prime 0xd2f3aef188818eedc5d9fd5234a4dcda869fa4ab7a2698a8c7274f25daf6d329f794801acb741b60c56e9c5f1f := Hex.ECPP.compact_sound _ 0xd2f3aef188818eedc5d9fd5234a4dcda869fa4ab7a2698a8c7274f25daf6d329f794801acb741b60c4a47c5f1f 0x403f97d0ebae41f1eed752be55483e63f6ef743fac88ca991dbde25331d9867adf8bac0cc0c5a6529bbe402ea7 0x5ea7a91c31f9e535730bcd50ed615eb1db0b8c6296a216d051aa8e9ce3510032d8016ceea43b9a9ec3d30dfa4 _ cert0f5c5e480a479 (by decide +kernel)
  exact ⟨certd0b5fbdb03816, cert980e2e70d31b2, certe779062580604, certf7d92c8339ecf, cert94498ec2a942e, cert16fa03b675b95, cert91a4e188512f0, cert87b1c25322e3a⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem certifiedBlock88 : Nat.Prime 0x2dcc1eb572cf3be705fb2a6a789f301c9412065f6f87cd945055602f796a841756dc982e03b9774f362f0485bcc53a2d7efde6429af94641672e7af1 ∧ Nat.Prime 0xa0240398a34bab83dbde7b642bf9922339860ffbd445ba5e7e1f501e128aca00259b66b5a9a57c939d97ec95372a9385 ∧ Nat.Prime 0x203883c862e6bc7877276292e0712b541a17b3c0009472b964cdf0212efa9128f137ae3b26c9ca02a046a32f7e0f0931f0fa0c2a685cf9d50bf := by
  have certd4735e3a265e1 : Nat.Prime 0x2 := by norm_num
  have cert4e07408562bed : Nat.Prime 0x3 := by norm_num
  have cert9400f1b21cb52 : Nat.Prime 0x13 := by norm_num
  have cert7902699be42c8 : Nat.Prime 0x7 := by norm_num
  have cert4fc82b26aecb4 : Nat.Prime 0xb := by norm_num
  have cert3fdba35f04dc8 : Nat.Prime 0xd := by norm_num
  have certcdad86ca9450d : Nat.Prime 0x3fd := by norm_num
  have cert26fc14a4d9fca : Nat.Prime 0x29e09 := by
    apply PartialOrderPrime.sound (b:=11) (L:=[(2,3), (3,1), (7,1), (1021,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact certcdad86ca9450d
  have certba8c2fdcedaee : Nat.Prime 0x4948fd := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (7,1), (171529,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert7902699be42c8 | exact cert26fc14a4d9fca
  have certfedb76ffc95e6 : Nat.Prime 0x77169b3 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (13,1), (4802813,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert3fdba35f04dc8 | exact certba8c2fdcedaee
  have cert88b1f1834b18c : Nat.Prime 0xd6eacc10b := by
    apply PartialOrderPrime.sound (b:=3) (L:=[(2,1), (3,1), (7,1), (11,1), (124873139,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert7902699be42c8 | exact cert4fc82b26aecb4 | exact certfedb76ffc95e6
  have certb5231e87d3b1c : Nat.Prime 0x5fb48edf6e7 := by
    apply PartialOrderPrime.sound (b:=5) (L:=[(2,1), (3,1), (19,1), (57691390219,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert9400f1b21cb52 | exact cert88b1f1834b18c
  have cert696f16586f45d : Nat.Prime 0x3e600e301f8d4f307 := Hex.ECPP.compact_sound _ 0x0 0x2b21586cc1fb6dae8 0x337823355ad6edcd8 _ certb5231e87d3b1c (by decide +kernel)
  have certf1ce154cc60cb : Nat.Prime 0x4facb21f793caa72e48d := Hex.ECPP.compact_sound _ 0x0 0x36abd9878413c8f28880 0x2029ae7a94fa05bc8030 _ cert696f16586f45d (by decide +kernel)
  have cert3d308fd85aa35 : Nat.Prime 0xc410adc50790f1130fd0d9941 := Hex.ECPP.compact_sound _ 0x0 0x8b6f4a8d936271860790e2eb8 0x913066cba255552861ad8144f _ certf1ce154cc60cb (by decide +kernel)
  have cert8e8d774392203 : Nat.Prime 0xbab74467fcc404a2cc8eb88b831c6fb3 := Hex.ECPP.compact_sound _ 0xbab74467fcc3f6df0c976ab1b57c6fb3 0x87f0e48f41e7348ae43a17525bb8b273 0x93b62cd5abafcf1214e635193688d414 _ cert3d308fd85aa35 (by decide +kernel)
  have certe2943e14d4606 : Nat.Prime 0x161c6afe77b2732bcaa650e8ec52d47ac95b05 := Hex.ECPP.compact_sound _ 0x0 0x1343729b49ecb56396f4bea92b687d886309d6 0x102962c9a99e06a9318552ee680693ba222115 _ cert8e8d774392203 (by decide +kernel)
  have cert402e580747064 : Nat.Prime 0x3e80020e909408035d91f59652c52e92d98345b90c15 := Hex.ECPP.compact_sound _ 0x0 0x118fbdb6db6c4d913e4217be835f61064926fb5f03a2 0xf7daaf552ecd14c01b2ea55297f15608eb2288ff317 _ certe2943e14d4606 (by decide +kernel)
  have cert15e7d00f3f857 : Nat.Prime 0x513fe14687a70ec21228bfa95d9f554721475ad7810b0c0641 := Hex.ECPP.compact_sound _ 0x476327b0ccb5efb2d10729458259df884510182fc831439de7 0x1d7c8ff32b8c6f9392b114a1133889801b14bafe91f46c9c21 0x1e668836945999a511eafca18ff150e35e3587c4a4f0a3e8b0 _ cert402e580747064 (by decide +kernel)
  have cert15ad12b4188e3 : Nat.Prime 0xe165d8940f3754dca8eccb6c59fb5347f129dbfd9caec0c0536f65f := Hex.ECPP.compact_sound _ 0x0 0x6059acfd14ce70f6742ea7b91d3f98ebbe4e8a9954a96161288fca5 0x7ac4680fef0c6154c3977af969eaa3e788af7541a1224f028a0bd2b _ cert15e7d00f3f857 (by decide +kernel)
  have cert236366e1039c0 : Nat.Prime 0xb722bff84c5cf4f349406548091b354e3eec6ac09683bf964f53ab9d := Hex.ECPP.compact_sound _ 0x0 0x5f23bf754a9495a35508460956ae31c5c2cb2b12b8f5c825d427ac22 0x8a0ae5b29804491d84acaf79dab892b43e43bad1ccfe1772d66980bf _ cert15ad12b4188e3 (by decide +kernel)
  have cert7c7ba3ef228f5 : Nat.Prime 0x35d7c8069053ffae87c61e32fb78e37f9c5dd47949d94384d64699f0d1693 := Hex.ECPP.compact_sound _ 0x0 0xc2451206b0e699bcb82336fbf3d545837fb81389ec67bdd908af5353c81f 0x20eb9431d9b9f28990d006e976ac1484ab46005eb4761e7a4f066c1a1a29a _ cert236366e1039c0 (by decide +kernel)
  have cert0cc863dc514bb : Nat.Prime 0x1babea93a792bb6a215548ab318f4be2feada9174671aca1cab47f9ed64dc82f5 := Hex.ECPP.compact_sound _ 0x0 0x9af149326a458252ac11cab8424aa68bb4ebd6a988fb574621429be0c6d5e511 0x1359c66b8e83a70d691a53162a63463b4a81f378f8bb04c168ea5de1ea32032fb _ cert7c7ba3ef228f5 (by decide +kernel)
  have certade411d167ac1 : Nat.Prime 0x3757d5274f2576d442aa9156631e97c5fa7c308f165ee2615fa89a71a3fa6db2e5 := Hex.ECPP.compact_sound _ 0x31463a3 0x16458eb0c1a785b41f978fb4455cc1003f3bd34fd7151df411a457a92f731a5f8b 0x27ab5afa66f3901347fe1ed78067b88bbd51297f757a9dcbbada87d74f792953ca _ cert0cc863dc514bb (by decide +kernel)
  have cert2bdc5d55ea03a : Nat.Prime 0x13da51571d6174fc841ef8c522874e90b9e1dd96b03d3b4da4f4b6406ff924afe5996fd6ceaa81fd := Hex.ECPP.compact_sound _ 0x118cedffe7cd65c22c2f2384f9ae3674c02ed8c2f514a090590a8da4e96b8e9261427d37b13ef6b 0xb6cf187b520755afdfc4f8ac84d49c5bfb6db9ee7e07aaefaddeb5241b027991b46babf8620d845 0x98030cfe4617a752ef7483c79e2e7a3c92bf230c5c7c5881a65a97b2f9699fd108936ca4a13cc8d _ certade411d167ac1 (by decide +kernel)
  have cert5c54d9a4a089e : Nat.Prime 0x52fc6757634f8dd12b1cc4ec73da743ce600753cabdb81a421409e5298b1af281eb35ece03347353726896f11a8a9 := Hex.ECPP.compact_sound _ 0x28beafee4d98c5d48ed3776037a73a5a36f530a3f0833a868cdc02397c0e978c8658a7693ad5591859516022ca789 0x236594cae6be173f33982b62f926aeb99b20cb611bb5c4b64c0d4ae2e85d953cc60da4abe2f06867dccad74629686 0xd9d56622243e2c76c18ed5befea6b041dd472b129801e18fc45bc3bf596bb6b41ef8d5c58d909467c7dc7109c1ad _ cert2bdc5d55ea03a (by decide +kernel)
  have certf136c11f705a5 : Nat.Prime 0x100a5f6f5b3b0b5bb17df8b790b419ad11678dfd9b65aab6198529c280c6f2eb6372cf079c58f3927ea7556656cef78b90023 := Hex.ECPP.compact_sound _ 0xfdff4bc5e44a9a450eb2f6291db760db863f37cf815ab999ea27ababc3618300ff954384cf8a962206c850f114cdca30be 0xb15cf52bc3152ed9e8afd4f3ca744393515283463cdbfada81c93156cdcf80427d01b7b246b6b2decb799585f26e9e56474e 0xaeb2e3d071d3c8a4be25e7348b25e73f3d169b0eacb251ab9cdcadcebc6d70faf0f84689bdcc685f394bdd1cf73b0da4387 _ cert5c54d9a4a089e (by decide +kernel)
  have cert0ea78f0e9aca4 : Nat.Prime 0xa541dd97cf771dd47b6c4217adde7b46f7ff4eeb78aa3bf0748c7ecc3a0f9628b3bd5bcfc6b9866109d6ed5381757a5a1758de05 := Hex.ECPP.compact_sound _ 0x0 0x1a502cbca2759d9bd253bed1331cead7d61eada7f67e7cd8546db132025270d939d9939b4667b285a9acf48c3eeae304ec379a3f 0x418252ad2672fa1eee84a48d3a82bb4dff24691af9fcd5ad07aff528a2c08d981730200020ff9291d91f026f6d17a793cab72abe _ certf136c11f705a5 (by decide +kernel)
  have cert4d36bc1b26da9 : Nat.Prime 0x158f1526aa1f39f384d75a6954b11ed3837541a859a866b50e2705494fa4e514e3f1b203598e8d9f0f241a73b05f888ac5ce259fcd5143791 := Hex.ECPP.compact_sound _ 0x0 0xfde559c04df5fe64b59dbc0df127d4ffef999f1fcc37005a1e110ef098cbecf008ac6b76858d02a6aa6b2547a8d7a504522793d2944ef147 0x2c38f439e7cc7907004f48f774fe3ccfbd2d26a8b24fe873bea90b6dc8e987460560cd2d8ac882893a4874e5d5623d5c91125349e585ed8f _ cert0ea78f0e9aca4 (by decide +kernel)
  have certeb38297cc3a6e : Nat.Prime 0x1840f7cb7f632131f57245b67f4742adf3e3e9dd64dd738bafebe5f270483a2028beecfc8e5e9a687d8d0f60f5241721b730fd7519ca1bc5e7 := Hex.ECPP.compact_sound _ 0x14d9758484516b940f1ead31dda8f70d7eb20e728f312fcac330fe452acf5b53004afc5bf28d9be5a3f971490dce898f5012a0ad0c820cb000 0xea4c1d0e293d28f10d1edbad5685b20353cf7ec9c722f60b425e3529f2d959a8200e01718381b06c0a46171d406d6690bb2578fd83ac6382e 0x8bd3a5ffacb99be705648240afcfeb75e46b3e0e718850d080e4ff5c5e303a15efb3a5c356ae3a70a15d0fd866a22c2385472af0a4a58f8e8 _ cert4d36bc1b26da9 (by decide +kernel)
  have cert204dc9b1504d4 : Nat.Prime 0x2dcc1eb572cf3be705fb2a6a789f301c9412065f6f87cd945055602f796a841756dc982e03b9774f362f0485bcc53a2d7efde6429af94641672e7af1 := Hex.ECPP.compact_sound _ 0x2976d514ef237286284f003ca2f7aebfef61c734e7b63ebdd97e584e0da251221ee5272b7f1470dc11829381b1cb9be70466ad5ccfe01824276f43c4 0xd19b4c730d509a9393285b456629fd81feeaf77b38ccf2712c5a96de43e4f38de0459cace663279df1224ae610b14a006f4dcb5acf1979dd4ab1d7b 0x27d4ebc8edeec045dfc8c2f204690934e12d083c7c180784622d74b555aa689a42a8e92aff1a2129401a842f904fb24e64294552153c431d94e363bb _ certeb38297cc3a6e (by decide +kernel)
  have certbbb965ab0c80d : Nat.Prime 0x53 := by norm_num
  have cert4a8596a7790b5 : Nat.Prime 0xad := by norm_num
  have cert67af609d40bb8 : Nat.Prime 0x4d1fb := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (11,1), (83,1), (173,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4fc82b26aecb4 | exact certbbb965ab0c80d | exact cert4a8596a7790b5
  have certef2d127de37b9 : Nat.Prime 0x5 := by norm_num
  have certf36e412aea00d : Nat.Prime 0x11a7 := by norm_num
  have certd029fa3a95e17 : Nat.Prime 0x3d := by norm_num
  have certcd70bea023f75 : Nat.Prime 0x59 := by norm_num
  have cert2858dcd1057d3 : Nat.Prime 0x35 := by norm_num
  have certfadb19bfbddde : Nat.Prime 0x223 := by norm_num
  have cert302d38d82a2df : Nat.Prime 0x84b5d5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (5,2), (53,1), (547,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certef2d127de37b9 | exact cert2858dcd1057d3 | exact certfadb19bfbddde
  have cert2ae07f43d2f36 : Nat.Prime 0x15fcc83c33 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (61,1), (89,1), (8697301,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certd029fa3a95e17 | exact certcd70bea023f75 | exact cert302d38d82a2df
  have cert8152509300ced : Nat.Prime 0x1e5297f4652565 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (5,1), (4519,1), (94435294259,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact certf36e412aea00d | exact cert2ae07f43d2f36
  have certbd1c2710ad64f : Nat.Prime 0x1ed4c2de37043f008b7b := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,1), (3,3), (315899,1), (8535061895128421,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact cert67af609d40bb8 | exact cert8152509300ced
  have certf0aeea4cf3e77 : Nat.Prime 0x2c45a35f25eaccbb88598e7760c7ebc92b := Hex.ECPP.compact_sound _ 0x0 0x1b7779e0c04be0b4dccdc8b3bff1b06abc 0xc145e9ad9398c4f8f1ce38ae9a86faa6 _ certbd1c2710ad64f (by decide +kernel)
  have cert3daac969af525 : Nat.Prime 0x3a9b4f778ed0d781b9dde34c4f207e38dc8e4ff3 := Hex.ECPP.compact_sound _ 0x3a9b4f778ed0d781b9dde34c4f207e38d3956ff3 0x15a51680b9ab81dc297f2abab11c5a3a0c6b1d70 0x3513475ba80ce988dd819efa62e9711174299152 _ certf0aeea4cf3e77 (by decide +kernel)
  have cert78547b0da6c61 : Nat.Prime 0x16576ab82ca25ed744f1b5758092cbcc778f06b485c3 := Hex.ECPP.compact_sound _ 0x16576ab82ca25ed744f1b5758092cbcc756b355485c3 0x3589c4728ceb0a106e4100390e9c290c108f8d19d6b 0x17499a889775ff10112c2a04916529c9e4224634925 _ cert3daac969af525 (by decide +kernel)
  have cert627b7db8363ef : Nat.Prime 0x61616ae3605c82cee13c63659ad2b4a421ad3994c6a92383 := Hex.ECPP.compact_sound _ 0x61616ae3605c82cee13c63659ad2b4a421ad3994bdb04383 0x54cd2e8a4c088fec310235d1a3d443ef67d7abc3045ea51a 0x4cb27a6696be4ccbe2ad0483e61797f4ef0bc512d765d151 _ cert78547b0da6c61 (by decide +kernel)
  have cert2f92e22732a2a : Nat.Prime 0x21791b5cbe3c6c9a9a9de0ee8998835909d2b913423c7ba4ecdb := Hex.ECPP.compact_sound _ 0x7b8f73c9740537a558129af3f7f1d793104e90cf93679a3f8cf 0x10e019bd2b94e4e84dc9f63c9b4f65d26460f49986d1d9ebdc9c 0xcee1622066d7ce6a21010920db66b1baf68485f2f385c5a1060 _ cert627b7db8363ef (by decide +kernel)
  have cert0e9f327b576a5 : Nat.Prime 0x2afb82fde8521bd34909ad198fecf7593a77764fef3435df17d441dd5a4e48d59 := Hex.ECPP.compact_sound _ 0x0 0xa2b8774399eabefe472996f42e648047c9795d85fca170605e6fd9d79f05b306 0x1c6738ec59789661595890e99f5dc28ff34f566a2318a4f20984404c3999c1bff _ cert2f92e22732a2a (by decide +kernel)
  have certa04bad57e6e9d : Nat.Prime 0x177edbeaab2e6215cebcba0f291c987555e047f6305bb5ee15e5bcdf662639079017 := Hex.ECPP.compact_sound _ 0x0 0x446c55280bacd6da4488a6adb92624f2786c6caa43355e5986a44391308117cf1de 0x449d3500475b14d6bcb060ef5409cc875c49ed420475a75c08a6b38cf271023639c _ cert0e9f327b576a5 (by decide +kernel)
  have certb2880970d9af9 : Nat.Prime 0x2224579100bf6687b06a3e5e07bd8d8a80cdf9d5e4715191c8c7d87aab7896e4c91a1f := Hex.ECPP.compact_sound _ 0x0 0xbb64301521deb6709bfb802e39073bf6b703ea302bf94f11130811ee683b330412b7c 0xfa411d814ba48072d5be63c84ed57d57736e175312d5a35a6d3d4b6369b6965efb304 _ certa04bad57e6e9d (by decide +kernel)
  have cert53f65ce9f8567 : Nat.Prime 0x1578a3fd903371468d89e99dbc4083874da917c45019257e6aae656baf3baa7120b25d31296f := Hex.ECPP.compact_sound _ 0x0 0xef8ec9e178062dc6b4c0e7c23116a3ecd9bf7588c03054437a83ce632f87aecf066f8701aa5 0x140016216cefe54e122b3cd05ab00c6f2baa44208bf0d5848048d87b3e9691eb0b1c61d58656 _ certb2880970d9af9 (by decide +kernel)
  have cert411bac73f6bb3 : Nat.Prime 0x104aca6f26ab08b3c8e5e583f017f3cd6aad8e49f65efbbcd788318cd571d8757432a3e082cd8b5 := Hex.ECPP.compact_sound _ 0x0 0x15308b7e8e92c12d512dd9dc6b1bfc77e402298dad60b164ae5e1cf9ac14bfe772c8e05f954029 0xfae781be1aad0de4a64c120992feb349271ee1f1a1574517e73d638a7d0d3fe55888343ef496d2 _ cert53f65ce9f8567 (by decide +kernel)
  have cert73b36dccd78fc : Nat.Prime 0x15610b0e092ceb1ad692a6b06d1627d8329dbde393fbaedae20bc166a3e3ebaae9877c13192ac1b9993a91 := Hex.ECPP.compact_sound _ 0x1 0x14fd935536f183f7321d6821272c2a3935441819fa224dd2ef68e66908d4b8e396beea260f34c8b032ead7 0x5308c48713d12e1bcc93e0377df118b269a4519c317d2e51796162ab49313801b9075d18849965c26f96c _ cert411bac73f6bb3 (by decide +kernel)
  have cert84cd40595eaa8 : Nat.Prime 0x2ac2161c1259d635ad254d60da2c4fb0653b7bc727f377f6e5db9d52e8addf34e3642b82693bd69a352c45 := Hex.ECPP.compact_sound _ 0x248765f83effe1ec5e2e87f3e9e1efb17d9cf51d96da813aa3e607887315b6965f1e05ecd3d4821a4a8126 0x19e3e098c6b72929f58a2dd9cfd9362a6ba742b28f922b5538df9bb47321981507a0bd70258e1086d67a3c 0x4c80b317326ac1bf07e824dbfff743bc0ebd11548172e7c0d1394c1b89e4edd8b3e8e5e658c47b66d599f _ cert73b36dccd78fc (by decide +kernel)
  have certcc3fb0aab51c3 : Nat.Prime 0x4af0ed64d385a770a1f1bc9be0c5ed1ba126e8beddde64fff5e7a7455126b609c888648f51ade10b6cd3bb77a485 := Hex.ECPP.compact_sound _ 0x4af0ed64d385a770a1f1bc9be0c5ed1ba126e8beddde64fff5e7a7455126b609c888648f51ade10b6cd3bb77a484 0x489460fc03d5c3cd39d95ad22680088e787554aa679448a48e180bc9e0df666166a5ba7f2ec53303532b129b30cf 0x3dc2c767a4ab0d058bd58f73ab331b8af4598095d186129cf9afdb7e57094f6da80f64164e1e8654dc458c18c61d _ cert84cd40595eaa8 (by decide +kernel)
  have certcc8d101212223 : Nat.Prime 0xa0240398a34bab83dbde7b642bf9922339860ffbd445ba5e7e1f501e128aca00259b66b5a9a57c939d97ec95372a9385 := Hex.ECPP.compact_sound _ 0x1b2ab882f9b2a69a0b686ab8a18290495a6b3e949f5a0fce6fb9ffb10a16adf3601a4bc8a5aca6a59903b071a6113572 0x2e954c8f5d0b63843475abd2a51b2e9e4828471020b895d81023f6e59c0621b29c68ede2dd6e240aa4c5f98a7332e497 0x6e3c52803af6bf5a05729fd6ccdd691681ea5f30200abc25a1f9abcd4e72e0b90c3ea5068f5fb835cc43260607f18e0e _ certcc3fb0aab51c3 (by decide +kernel)
  have cert44cb730c42048 : Nat.Prime 0x2b := by norm_num
  have cert3c61752810703 : Nat.Prime 0x5d1 := by norm_num
  have certd80eae6e96d14 : Nat.Prime 0x89 := by norm_num
  have cert86ca719e42d65 : Nat.Prime 0x13eb := by norm_num
  have cert0526018b5300d : Nat.Prime 0x6a979f := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (5,1), (137,1), (5099,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact certd80eae6e96d14 | exact cert86ca719e42d65
  have certb08f749fa5088 : Nat.Prime 0x2cbf2c0f1ea7 := by
    apply PartialOrderPrime.sound (b:=7) (L:=[(2,1), (5,1), (11,1), (43,1), (1489,1), (6985631,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact certef2d127de37b9 | exact cert4fc82b26aecb4 | exact cert44cb730c42048 | exact cert3c61752810703 | exact cert0526018b5300d
  have cert00ce3f7699fbf : Nat.Prime 0x218f610b56fd5 := by
    apply PartialOrderPrime.sound (b:=2) (L:=[(2,2), (3,1), (49199589564071,1)]) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> first | exact certd4735e3a265e1 | exact cert4e07408562bed | exact certb08f749fa5088
  have cert416de45b04260 : Nat.Prime 0x91a0524ce25acbd7a064b := Hex.ECPP.compact_sound _ 0x0 0x70aec01d63ef49613fe61 0x3e252bfd235b1ff6ef2c9 _ cert00ce3f7699fbf (by decide +kernel)
  have certf672808131c45 : Nat.Prime 0x17c23706364efd78f929abfc593c093 := Hex.ECPP.compact_sound _ 0x0 0x121b6f5afcca5102fbfa4402d4717fc 0xec352e5fa2eaee82d0360249c06d3 _ cert416de45b04260 (by decide +kernel)
  have cert59af02d6c016c : Nat.Prime 0x50b01a15f4fb59590d8cfa227e1c9884d932e9dded := Hex.ECPP.compact_sound _ 0x0 0x19b48859e679c32a90c52d06cf77071155d5634144 0x264ca779c9148bc370796b17fe59b929ac80534237 _ certf672808131c45 (by decide +kernel)
  have cert9983eec41b5c4 : Nat.Prime 0x1e11f8e0b1c9d1c6ab884b511952f913f0f3be6ad56439b := Hex.ECPP.compact_sound _ 0x1e11f8e0b1c9d1c6ab884b511952f913f0f3be6aa41dff8 0x8c8a81dead3fd390eb3478fbc4b67107bf19a7071dd683 0x1655bd4a4740604954a3478adf78503da0d91324e673b7b _ cert59af02d6c016c (by decide +kernel)
  have cert3abfa9660b806 : Nat.Prime 0x61ba68da41cfe9c5ad7af4c6dd833dd9e5cfc6b85e045b29 := Hex.ECPP.compact_sound _ 0x2fb700787f60b1725a02e2336663fc2d87d8b7e16d69a8f4 0x4a5b090158c8c737eaefbe616dd4bcf5e564066a2261c9be 0x4ffe38c28bd191be57989e70e1c1efbef771b6f270505954 _ cert9983eec41b5c4 (by decide +kernel)
  have cert71b57d57ebedf : Nat.Prime 0x75bad01d385fe13350c01be011927ec64ed8250c3ae4ea503c99c1 := Hex.ECPP.compact_sound _ 0x42ec65798d3838d176e09dd90fa330236971e410bd265645a10ae4 0x47b915f8bea2a01eae908a8e7408c7cd9a87cc41a188fb6a917db9 0x2de7466023ae04163b842bb401b534e89afc7ec370f7fce3b733fe _ cert3abfa9660b806 (by decide +kernel)
  have cert0d90015209f7d : Nat.Prime 0x6a046c32ff233134cdf34a6806afb6ff3da95f40bf9210c141cb06643f7bf9 := Hex.ECPP.compact_sound _ 0x38b4fe9c5194899bcd2b72b23cd9a2b133e3cb6b9059dcee8b56a6f44f2576 0x17cd75102e0030d079173e2ce2cf1a8611e86eb54421ff4cc75607dfb79661 0xd758f32b9eadefee24539696c7894588f02243effa3459eced39e7d25cfd3 _ cert71b57d57ebedf (by decide +kernel)
  have certace4a0b48365f : Nat.Prime 0x7de5407c8ef9ca6eb490e85b87f0a9545c2aeaae16a301c40904dc24cf185d5 := Hex.ECPP.compact_sound _ 0xdc3bff74dd9cda00000 0x25fb264b54ad30bc1cd3e1214b37982cda61023ba2a19a9f7c42569ea74d4a9 0x5d0f5599586374ce4940bfc003cf73041e5267afcdd794e5cef08f1fe210072 _ cert0d90015209f7d (by decide +kernel)
  have certfe38de566e3d8 : Nat.Prime 0x11ab826c4b7836a5c8375ba0c2c52ae01ee77966f58045f7860964ed0e06468a85eb := Hex.ECPP.compact_sound _ 0x0 0x4df2514a2c18efaf9ccbc352e5988110323c0feb36fca35f6de3befed9a38f9b6 0xa9d4cc11573ebb24146f3a68aa8ad45c9ee28a67c4368210f92081c6f80d5821d0e _ certace4a0b48365f (by decide +kernel)
  have cert91a8ef7aaf0be : Nat.Prime 0x1682f5dfc1c1fdf702ec6eaef6433b1899bfa647364647f0394ccac522cbb10706baa35f := Hex.ECPP.compact_sound _ 0x0 0x14269bc4c64d478ebbc4bcb85b20114643d4bdc7c7d1e10e91fb5e5eb53dc709ac7a3ba9 0x13a99720accd4691b0a8e72e2f096e4a9713cd4688c0d3f1e46a048544d7a588ad8d4c56 _ certfe38de566e3d8 (by decide +kernel)
  have cert2da09f0b84520 : Nat.Prime 0x1c756495f3309e6f610926585cbfb3d8347580e4bb85d9e89f4266e7a1cca1bd17ee7ea17071 := Hex.ECPP.compact_sound _ 0x1c756495f3309e6f610926585cbfb3d8347580e4bb85d9e89f4266e7a1cc812655929fa17071 0x87e35231f46d7f9b206d2758db09b71f14db57c3296c9e53c9b07e14ee05f1ddb73a2d0fce5 0x112c2099ebebe7e4694a29ae423506360d481d1f09f0189c34ff1ba975c0080106b21de6ed03 _ cert91a8ef7aaf0be (by decide +kernel)
  have cert5a7a49e42f460 : Nat.Prime 0x25259b935ab76e4e1201197546d09a982e39808681f66c1ecd20740937f9aecfe83403864572b8ed := Hex.ECPP.compact_sound _ 0x25259b935ab76e4e1201197546d09a982e39808681f66c1ecd20740937f9aecfe83403864572b8ec 0xa99db65fcf0795272979c00567686c4a75db911e626ef16a90e48f2271052507c28b1a753eae850 0x109bb358a166476eea5e40edf8c264b7e917064e038a5c9c8b43c12c2107c412f4690a665fe6cb69 _ cert2da09f0b84520 (by decide +kernel)
  have cert8259fc058956b : Nat.Prime 0x7588fe403d08630304f77a8d121009258241f0a98334215c244aaab8b50bf20259ea013f48b855cc31 := Hex.ECPP.compact_sound _ 0x2c80f0d3a81304baf90c30762faf314126e6e0bdf0c2510b8dc4c51402357ac44b15aec1e463ceddb3 0x2f27a9974a5ecfc86793f3a2e5fb23c4a38cae68c8c968b02bf82d8dc43f2b10275065ab2a9564a7c9 0x48f6427fb603ec36f5b5c3234a68db6b8044a220e859e9524ac2ae58a0a944f253a20071df7ad1e25e _ cert5a7a49e42f460 (by decide +kernel)
  have cert967b5fc7acadd : Nat.Prime 0x28e59453b31c908f9774ea74e1067366bca458b0c38888313f2022a153a97d436d84c9c4c2dc391ffec1b41 := Hex.ECPP.compact_sound _ 0x18692053917a7a3dd3d3790bd2c0506781b3d7684eda2c428ef372c0930315446b2a20c3cb419f632129cb 0x8acd963d6ffe48ff54f70a9d1ff31cf58a448ff6dcccc790499457033526a4d47d0c16dc0d82d51857006 0x2046800af11bd9c508eeac3775421b5a133f83b0142c1120b1675c04e2a49a19ae853650bcd3c25a224d2c4 _ cert8259fc058956b (by decide +kernel)
  have certa1cfae176b0a2 : Nat.Prime 0x2c2c819625442812d5372d245a8817afe8d3e33a0674d165237fe54e66709c2a210cb1041e553d3162f64347eb691eb99 := Hex.ECPP.compact_sound _ 0x1c15573eac9882d17bcda4136271a0acf1c79b6837e9bef4a90a4d0453ee676d15abd600d80d3cea65a733bc66fc7b250 0x22e6356ac918118d182bc92b891630d917314660c8c4da7ee3b0181fdf8a7d05805c6bf614a9c71da146d01edcb690044 0xf92783b03ca83fe954a1c0bc11e16f588d26cb7de9f71839c3124fa320d528a80a8e28467d0248e849f92438248ac759 _ cert967b5fc7acadd (by decide +kernel)
  have cert939caa80e127a : Nat.Prime 0x3e1e963b2467d85a7bd5977b1f4f614f5f69f7899914467638fc8a51c5c62a1bf7695e58324cebe221a97d2aa7bf65962211 := Hex.ECPP.compact_sound _ 0x1 0x7740a2399484b53850cd21a35d7a3992b8b170b663aa1eb71b91721807477ddddfd02d1d7a691277c2102c780bdd4e3b405 0x3bcf688c09a29f7e60030f9c897c99de72566bc0defd40c7af1da75469e86edb6bd44ea6d16dd1787da4fbb363d88ab16812 _ certa1cfae176b0a2 (by decide +kernel)
  have cert2092e5c4278f9 : Nat.Prime 0xce859b33f2b442ba18f1de46194e327f64cf9e2c8f1969816512236c3c94820741204a62406f90e75e14aff071729469c88d1ed8fd := Hex.ECPP.compact_sound _ 0xce859b33f2b442ba18f1de46194e327f64cf9e2c8f1969816512236c3c94820741204a62406f90e75e14afe2adb29d1beebf7ed8fd 0x2d1da4d605ae0bece6d8f827866caa1dbba66ffb3951281052f8e5ee58234da3286bbf2441fe395893828c588b6f7670cebbad40af 0x4ab723026f9f4ec0435be7f25a34dafd9360eb2eb2fb08eba04ba3c5b32196be8551b4d4076253c835f44204771482a03917e6bff0 _ cert939caa80e127a (by decide +kernel)
  have certf6769a849b7a4 : Nat.Prime 0x203883c862e6bc7877276292e0712b541a17b3c0009472b964cdf0212efa9128f137ae3b26c9ca02a046a32f7e0f0931f0fa0c2a685cf9d50bf := Hex.ECPP.compact_sound _ 0x7671f662fa50825d54f5e133302b38de88bebd4d4972fd37384cab07690200993e3687eaf8b285601c5c5d08d113da89ffd81ee1ebb724980b 0x1077e6aa787137fcb89616c09e9750680f12433bf7b1b4584c49c8572c46eba067e6d8c19f8c1196251e3e3a9354d33ac4d0e7ddb270ce08bd9 0x56004aed64968b25319578bdec778b64ccfa9efe8c8e1521ea0dfc9708de8183258a5b295a7901a0ffd4d61db42e303c13a1d6ab694bd348e0 _ cert2092e5c4278f9 (by decide +kernel)
  exact ⟨cert204dc9b1504d4, certcc8d101212223, certf6769a849b7a4⟩

def large : List ℕ := [0x3bedf, 0xfe255, 0x1bf7f0d, 0x272a0cb, 0x579197, 0xcc2447d5, 0x176c89ebb3, 0x12e25112db, 0x5976a3ca89, 0x172c4734093, 0x4b218b26edc5, 0x18e77977a4035, 0x157dfaa05c7ea9, 0x886fbfabc7854bf, 0x33199f08eebfe93, 0x6c5682d2cd960c3f, 0x1bcee63edd046b87, 0x29a9fa51cec25e3167, 0x373d1b37765f48f49de6d, 0xd6db134605e1164110d, 0x203bcb724916c9f9bbf7, 0x613e2dcd986dd7f55ec11, 0x1ce4c29a7447e828fff0063, 0x41d053d82bba3cf23aca02f1, 0x43642d3f0c190ec40aa06155, 0xaaf42c783df3358a3ab76a1f, 0x1289da00ff7d7307f16839a1f3, 0x10139703805d1b066ab97710c75, 0x249f7f952b02bca7aa6ba05f7cb81, 0x245f32747869030a6e4f650ebbe51, 0x4fd105a76d0f1961dd870acbdf06d, 0xf6330dc0d7507f514c23ba9dd6710d, 0xaf2b3231c39db376ebb4229243fa9407, 0x50ee97bb441a585f4c251a4a3113d2ed, 0xebaf38488b2c3544f60f742e675dfb7244d, 0x4b499928fd107c4a1bf29fa805a61db0bd, 0x2bf2f5f313b1724ff4d7007350ceb16562f4a54c5, 0x2f6080a33c5cf257e8293e163c1042fcd7babbca4b, 0x6277a726be6fc3459c10c2b0a7e594db9dbe9, 0x5af8ec4796ffaf36745fdaede66e7494db6a62b, 0x5a4820d65d376ee03a179ca5fa9ff9dd0868107, 0x1e2b63b375ed8a899dadbcb9b72fad2a7173f2af, 0x1bc4ddff3d967344ea97b2da68c651f991dfbbcdb, 0x1b35d944b149a7a7eff42b198aeb6cde739ae811e5a2953b3, 0xc091ba44f6cd636379fb743a63f8945ce6941f2c7447, 0x6182446d14877a25fe6f1df40253ec138ab1cb2d2245, 0xac79f824b5dd1955a47ee637a497f8fb037db8e20337e9, 0x1e6d9259aa0eb634cf94cf0a8a3c664679082d397598744f, 0x1e691fc5f726c990cd3632c8a98dba768688e4f735c5b4af, 0x23390078efaf13b0ec96f38f5289c81717bb821d472a66b3, 0x2de83589de5412d683b1a99768e49ec71b1c97d55a40dc031, 0x16038ecdb47a26c2623b7f21861d71ec201858ffcc85ec7743e7, 0x924cba6aeb0085bd8a6085eb63aadc6b748c5272c0c9f51c54bd37d, 0x6c4c383911fc9204dca56158a1e25697459c360a5b1b8ce7c160f, 0x4d9be56115ab4a4d8e3f5d2cc76e5ab352c0ceadcc7fb351e4aa6652f, 0x20c9f81ba135ce5fe95b203bc2ae96a04c08848822ff8c5b955f7377, 0x22908fb50a42b5908d5d4c42cb48dcffaea5dc838f7f1d80042a7373bb7, 0x52731b765afd2b84a87954eb02e9a9da7c05ffc20d1ec37b9dc8913b81, 0xdbf05b6f5654b3bd7fc09735b35fd60df7e3b0cff6b5fa48877f6c931a77f325, 0xe1861809ec3c7069c6905e3406fc6337e000369586381ec785d6726fc1b1, 0x30cbca38abbd2754cb8cafa83234ee019a83c423dcedda70b27073d545d, 0x30b8c35fb16b8ea03b5c80a764562a960d64795fc58b35fab7ad49590d299, 0x12942a4769b8be969a2b9e5e31b2c0fe7350fbfebfe1b76e843171abfffad3488a7, 0x2769ab13cbf36473b988166e60325344fe1827ab350ba8e792ff399cabe210b4f7d, 0xe8517bcc7fce52e2794bf8d8c9bf7a9151f371c43342babe032b682a4be84f021, 0xe65a0ae1b00c39daeb959c4295c6b1fa697dc31231c64995c0198b8c8e84a44fb, 0x2b1ae9c2c1c7ef166b395c3937c759ba507fde67656b13aafec6d170ca02744ed965, 0x1146a0b9f5ffcd03806005cdd057acc288065d4ef913eb0dd8c0e2471d649635a792f3f37b, 0x82af7cd4bb53c82909991b38daed3a0e83a51fc9c968d7ffd3d9fe20ed02c9984f4b, 0x4aecf3e045f9fd0f153677acd43b7a9f8385581e0cf0e6e90f0f10bc33b73e6360554f85acf1, 0xa784ecb7f0cdabf68ca9107a767d9fce9bf19cb5084bfcfbbbeaeb1b2cac5c0c6578087173, 0x3ac3b5459636981cd8668351d560f9962e1bd87000c2c487b3ef5fe375b1971e17c3723ed5f7c55c7d75, 0x4aecf3e03b91e866b0db30047ffe292cb88cc6fbea057212c9b2c90848c702c1c32dd3c15b9d, 0x4431a9f71fc3c74f363563d81150eddd3d025d73ebab7a1c2eadc9f79f6b943de96e3c67617565, 0xb4c6094715ab03b39d0519bb4c64def7f8dbfaef65137c2c2ff31b69d87956b45472b43de9, 0x95c07f0db5ebded3c22ccb3229554c4200cd62991ff724e8a9dfb5468f2b48cc612402135d7d, 0xd0367107a14873377cc1e4c49ddcb092a90f954c1c395115f4f93f46d369f48ca81d0a1d667, 0x4c886dd85fe0c70458ef2af411807cd075b313b491532cb295839a33444416ac12cb9a7c751ebd, 0x3ac3b5459635390e006a1c29c645f78d40e80f809d2194589f5db795c2d176c2d21e38e1dde7501bc905, 0x1efd2110612ec313e29037a215c96050e560c174559c225f8599ca71acfa502ca758be3dbf45fe1c5fd, 0x3bf3c336787452186eedbd29ee7effd99f1daa30b123d6cbb1794988510449b4209643c2d3a6f3cd37, 0x331ec517ea2905405b22aefea0629dca5d7d6e6200c9cbeb98bf1355b715d1b7d4522848b8956de2a4124b9, 0xd22f67e50e905a2ed7824909d8f2b87b1689410376b18ff4069378b1320beae24ccb38d3be1b8d85bdcf113, 0x7936dc93618fa312c6a3203921e2b9015ff3028ba5a871fd2044c4d6d4001b586f57b4d8c31d2972f1613731, 0x3b35e0b7827fd4e7a3be324141b3a1bd6905e660ca27a7805a050a5ee1d32001d023a04f298bda070e2a0d, 0x86d5317d94220644496e097dde5a5997f3b181dd0c3861b38d27e6159788ceeb179755d4ef8eae2efa26b012b03b, 0x3bcce1b14b68b3c04ff2a7a9fc4a896f87af7d61c56657fe10b9a987a07b0ea545f26464bfaea3f3bc3024b7, 0xd2f3aef188818eedc5d9fd5234a4dcda869fa4ab7a2698a8c7274f25daf6d329f794801acb741b60c56e9c5f1f, 0x2dcc1eb572cf3be705fb2a6a789f301c9412065f6f87cd945055602f796a841756dc982e03b9774f362f0485bcc53a2d7efde6429af94641672e7af1, 0xa0240398a34bab83dbde7b642bf9922339860ffbd445ba5e7e1f501e128aca00259b66b5a9a57c939d97ec95372a9385, 0x203883c862e6bc7877276292e0712b541a17b3c0009472b964cdf0212efa9128f137ae3b26c9ca02a046a32f7e0f0931f0fa0c2a685cf9d50bf]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem large_prime : ∀ q ∈ large, q.Prime := by
  simp only [large, List.forall_mem_cons]
  obtain ⟨certf7f412fa62ccf, certa0777662ea91c, cert446f05a450007, certf0acd26a23f53, cert41d1a8407af2a, cert3f73a97b91ebf, cert975173e10a242, cert66ce726509d53⟩ := certifiedBlock0
  obtain ⟨certb20e84745fbf5, cert8c21710df160e, cert2b22cc2825f35, certd96d28900387d, certa6b831c2aa62d, cert1c6b09cc81873, certa354c4474c31b, certb391d1d086ae3⟩ := certifiedBlock8
  obtain ⟨cert2d440caaad26d, certe6aa4f23eeaea, cert7710fa412795d, certdb791e081b56e, cert5c66754c5987a, cert8d8ce9496415a, cert7ac1dcdfb87dd, certb4cbdcb362c97⟩ := certifiedBlock16
  obtain ⟨cert661796cffc563, cert19818e9c176b9, cert690845b9838cb, certfd699e7cef965, cert2dc76a876d168, cert874e76e383ada, cert7b368e44b936f, certc5bf69580ecc7⟩ := certifiedBlock24
  obtain ⟨certb3be630fa0cac, cert6e833dae4ba49, cert3612c15c533fc, cert2bfde90b65f1f, certead452fb4f5cc, cert30681963ba8e6, cert134a375242f21, cert00b8d3551d767⟩ := certifiedBlock32
  obtain ⟨certfb8194fa47c9f, cert35c1a95ae9e26, certe2f6deede3fb2, cert157128c421fd8, cert2041548bdb9e4, certdd49b8d61c3f2, cert46f58c7c2f908, cert8c89b8e4213eb⟩ := certifiedBlock40
  obtain ⟨certab9299e204b46, cert01bec2d782901, cert23a7e3fc196b0, cert2bf841b0614c0, cert46f319b3e79e8, certcd6c7095ad3cd, cert81ef339896874, cert1e77df1a6f7ec⟩ := certifiedBlock48
  obtain ⟨cert66c3c60665067, cert28e0d976138d9, cert2e249d0e9d08c, cert408f5fa77a919, certe3fab374cc705, cert6f938c6734de4, certe05176f2600a1, certdbca1e46d4ec7⟩ := certifiedBlock56
  obtain ⟨certad468a8b53641, certc988d0190e5ea, cert95e34ab16a68a, cert673d4f9319773, cert90359a58746bf, certca908a12c0706, certf97e7f8a5c699, certbf580193e9f7c⟩ := certifiedBlock64
  obtain ⟨cert0fa3113ddcf2a, cert121e261f06086, cert030641dadf4b3, certc4626dfbf6250, cert5668e8d4975e1, certc8e6cd2682753, cert46c3611c032f4, cert753c4ded6428a⟩ := certifiedBlock72
  obtain ⟨certd0b5fbdb03816, cert980e2e70d31b2, certe779062580604, certf7d92c8339ecf, cert94498ec2a942e, cert16fa03b675b95, cert91a4e188512f0, cert87b1c25322e3a⟩ := certifiedBlock80
  obtain ⟨cert204dc9b1504d4, certcc8d101212223, certf6769a849b7a4⟩ := certifiedBlock88
  exact ⟨certf7f412fa62ccf, certa0777662ea91c, cert446f05a450007, certf0acd26a23f53, cert41d1a8407af2a, cert3f73a97b91ebf, cert975173e10a242, cert66ce726509d53, certb20e84745fbf5, cert8c21710df160e, cert2b22cc2825f35, certd96d28900387d, certa6b831c2aa62d, cert1c6b09cc81873, certa354c4474c31b, certb391d1d086ae3, cert2d440caaad26d, certe6aa4f23eeaea, cert7710fa412795d, certdb791e081b56e, cert5c66754c5987a, cert8d8ce9496415a, cert7ac1dcdfb87dd, certb4cbdcb362c97, cert661796cffc563, cert19818e9c176b9, cert690845b9838cb, certfd699e7cef965, cert2dc76a876d168, cert874e76e383ada, cert7b368e44b936f, certc5bf69580ecc7, certb3be630fa0cac, cert6e833dae4ba49, cert3612c15c533fc, cert2bfde90b65f1f, certead452fb4f5cc, cert30681963ba8e6, cert134a375242f21, cert00b8d3551d767, certfb8194fa47c9f, cert35c1a95ae9e26, certe2f6deede3fb2, cert157128c421fd8, cert2041548bdb9e4, certdd49b8d61c3f2, cert46f58c7c2f908, cert8c89b8e4213eb, certab9299e204b46, cert01bec2d782901, cert23a7e3fc196b0, cert2bf841b0614c0, cert46f319b3e79e8, certcd6c7095ad3cd, cert81ef339896874, cert1e77df1a6f7ec, cert66c3c60665067, cert28e0d976138d9, cert2e249d0e9d08c, cert408f5fa77a919, certe3fab374cc705, cert6f938c6734de4, certe05176f2600a1, certdbca1e46d4ec7, certad468a8b53641, certc988d0190e5ea, cert95e34ab16a68a, cert673d4f9319773, cert90359a58746bf, certca908a12c0706, certf97e7f8a5c699, certbf580193e9f7c, cert0fa3113ddcf2a, cert121e261f06086, cert030641dadf4b3, certc4626dfbf6250, cert5668e8d4975e1, certc8e6cd2682753, cert46c3611c032f4, cert753c4ded6428a, certd0b5fbdb03816, cert980e2e70d31b2, certe779062580604, certf7d92c8339ecf, cert94498ec2a942e, cert16fa03b675b95, cert91a4e188512f0, cert87b1c25322e3a, cert204dc9b1504d4, certcc8d101212223, certf6769a849b7a4, by simp⟩

def primeTest (q : ℕ) : Bool :=
  if q < 10000 then decide q.Prime else large.contains q

theorem primeTest_sound {q : ℕ} (hq : primeTest q = true) : q.Prime := by
  unfold primeTest at hq
  split at hq
  · exact of_decide_eq_true hq
  · exact large_prime _ (by simpa using hq)

end OMA.SequencePrimeData


namespace OMA.PrimorialWitness

open OMA.S_oeis_a238506 OMA.SequencePrimeData
private def primes : Array ℕ := #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in

private def ranksChecked : PLift (∀ i : Fin 100,
    (primes[i.val]!).Prime ∧ Nat.count Nat.Prime (primes[i.val]!) = i.val) := ⟨by decide +kernel⟩

private def prod (k : ℕ) := ∏ j ∈ Finset.range k, primes[j]!

private theorem prod_exact {k : ℕ} (bound : k ≤ 100) : P k = prod k := by
  apply Finset.prod_congr rfl
  intro j hj
  have jlt : j < k := Finset.mem_range.mp hj
  obtain ⟨hp,hr⟩ := ranksChecked.down ⟨j,by omega⟩
  change Nat.count Nat.Prime (primes[j]!) = j at hr
  calc
    Nat.nth Nat.Prime j = Nat.nth Nat.Prime (Nat.count Nat.Prime (primes[j]!)) := congrArg _ hr.symm
    _ = primes[j]! := Nat.nth_count hp

private def variants (n i : ℕ) : List ℤ :=
  [(prod i : ℤ) + (prod n / prod i : ℕ), (prod i : ℤ) - (prod n / prod i : ℕ),
    (prod i / 2 : ℕ) + 2 * (prod n / prod i : ℕ), (prod i / 2 : ℕ) - 2 * (prod n / prod i : ℕ)]

private def check (n i q : ℕ) : Bool :=
  decide (2 ≤ i ∧ i ≤ n ∧ n ≤ 100) && primeTest q &&
    (variants n i).any (fun x => x.natAbs == q)

private theorem check_sound {n i q : ℕ} (h : check n i q = true) : 0 < a n := by
  obtain ⟨hr,hv⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨hi,hin,hn⟩ := of_decide_eq_true hb
  obtain ⟨z,hz,he⟩ := List.any_eq_true.mp hv
  have heq : z.natAbs = q := by simpa using he
  have hvv : cases n i = variants n i := by
    simp only [cases,variants,prod_exact hn,prod_exact (hin.trans hn)]
  rw [← hvv] at hz
  have mem : z ∈ (cases n i).filter (fun t => decide t.natAbs.Prime) := by
    exact List.mem_filter.mpr ⟨hz,by simp [heq,primeTest_sound ht]⟩
  have pos : 0 < ((cases n i).filter (fun t => decide t.natAbs.Prime)).length := by
    apply List.length_pos_iff_ne_nil.mpr
    intro hem
    rw [hem] at mem
    simp at mem
  exact pos.trans_le (Finset.single_le_sum
    (f:=fun j => ((cases n j).filter fun t => decide t.natAbs.Prime).length)
    (fun j _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hi,hin⟩))

private def walk (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (i,q)::xs => check n i q && walk (n+1) xs

private theorem walk_sound {i : ℕ} {xs : List (ℕ × ℕ)} (ok : walk i xs = true) :
    ∀ n, i ≤ n → n < i+xs.length → 0 < a n := by
  induction xs generalizing i with
  | nil => intro n lo hi; simp at hi; omega
  | cons row xs ih =>
    obtain ⟨j,q⟩ := row
    obtain ⟨here,tail⟩ := Bool.and_eq_true_iff.mp ok
    intro n lo hi
    by_cases e : n=i
    · exact e ▸ check_sound here
    · exact ih tail n (by omega) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi)
private def seq2 : List (ℕ × ℕ) := [(2, 0x5), (2, 0x7), (3, 0x17), (3, 0x2f), (4, 0x43), (5, 0x63d), (5, 0x761), (6, 0x9d), (6, 0x3bedf), (7, 0xfe255), (7, 0x1bf7f0d), (8, 0x272a0cb), (9, 0x579197), (10, 0xcc2447d5), (11, 0x176c89ebb3)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def ok2 : PLift (walk 2 seq2 = true) := ⟨by decide +kernel⟩
private theorem verify2 (n : ℕ) (lo : 2 ≤ n) (hi : n < 17) : 0 < a n := walk_sound ok2.down n lo hi
private def seq17 : List (ℕ × ℕ) := [(11, 0x12e25112db), (11, 0x5976a3ca89), (12, 0x172c4734093), (12, 0x4b218b26edc5), (13, 0x18e77977a4035), (14, 0x157dfaa05c7ea9), (15, 0x886fbfabc7854bf), (15, 0x33199f08eebfe93), (15, 0x6c5682d2cd960c3f), (16, 0x1bcee63edd046b87), (16, 0x29a9fa51cec25e3167), (15, 0x373d1b37765f48f49de6d), (18, 0xd6db134605e1164110d), (18, 0x203bcb724916c9f9bbf7), (19, 0x613e2dcd986dd7f55ec11)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def ok17 : PLift (walk 17 seq17 = true) := ⟨by decide +kernel⟩
private theorem verify17 (n : ℕ) (lo : 17 ≤ n) (hi : n < 32) : 0 < a n := walk_sound ok17.down n lo hi
private def seq32 : List (ℕ × ℕ) := [(20, 0x1ce4c29a7447e828fff0063), (21, 0x41d053d82bba3cf23aca02f1), (21, 0x43642d3f0c190ec40aa06155), (21, 0xaaf42c783df3358a3ab76a1f), (22, 0x1289da00ff7d7307f16839a1f3), (22, 0x10139703805d1b066ab97710c75), (24, 0x249f7f952b02bca7aa6ba05f7cb81), (24, 0x245f32747869030a6e4f650ebbe51), (24, 0x4fd105a76d0f1961dd870acbdf06d), (24, 0xf6330dc0d7507f514c23ba9dd6710d), (26, 0xaf2b3231c39db376ebb4229243fa9407), (26, 0x50ee97bb441a585f4c251a4a3113d2ed), (28, 0xebaf38488b2c3544f60f742e675dfb7244d), (27, 0x4b499928fd107c4a1bf29fa805a61db0bd), (31, 0x2bf2f5f313b1724ff4d7007350ceb16562f4a54c5)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def ok32 : PLift (walk 32 seq32 = true) := ⟨by decide +kernel⟩
private theorem verify32 (n : ℕ) (lo : 32 ≤ n) (hi : n < 47) : 0 < a n := walk_sound ok32.down n lo hi
private def seq47 : List (ℕ × ℕ) := [(24, 0x2f6080a33c5cf257e8293e163c1042fcd7babbca4b), (29, 0x6277a726be6fc3459c10c2b0a7e594db9dbe9), (28, 0x5af8ec4796ffaf36745fdaede66e7494db6a62b), (30, 0x5a4820d65d376ee03a179ca5fa9ff9dd0868107), (30, 0x1e2b63b375ed8a899dadbcb9b72fad2a7173f2af), (31, 0x1bc4ddff3d967344ea97b2da68c651f991dfbbcdb), (27, 0x1b35d944b149a7a7eff42b198aeb6cde739ae811e5a2953b3), (33, 0xc091ba44f6cd636379fb743a63f8945ce6941f2c7447), (33, 0x6182446d14877a25fe6f1df40253ec138ab1cb2d2245), (32, 0xac79f824b5dd1955a47ee637a497f8fb037db8e20337e9), (35, 0x1e6d9259aa0eb634cf94cf0a8a3c664679082d397598744f), (35, 0x1e691fc5f726c990cd3632c8a98dba768688e4f735c5b4af), (35, 0x23390078efaf13b0ec96f38f5289c81717bb821d472a66b3), (35, 0x2de83589de5412d683b1a99768e49ec71b1c97d55a40dc031), (37, 0x16038ecdb47a26c2623b7f21861d71ec201858ffcc85ec7743e7)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def ok47 : PLift (walk 47 seq47 = true) := ⟨by decide +kernel⟩
private theorem verify47 (n : ℕ) (lo : 47 ≤ n) (hi : n < 62) : 0 < a n := walk_sound ok47.down n lo hi
private def seq62 : List (ℕ × ℕ) := [(39, 0x924cba6aeb0085bd8a6085eb63aadc6b748c5272c0c9f51c54bd37d), (36, 0x6c4c383911fc9204dca56158a1e25697459c360a5b1b8ce7c160f), (35, 0x4d9be56115ab4a4d8e3f5d2cc76e5ab352c0ceadcc7fb351e4aa6652f), (37, 0x20c9f81ba135ce5fe95b203bc2ae96a04c08848822ff8c5b955f7377), (41, 0x22908fb50a42b5908d5d4c42cb48dcffaea5dc838f7f1d80042a7373bb7), (38, 0x52731b765afd2b84a87954eb02e9a9da7c05ffc20d1ec37b9dc8913b81), (44, 0xdbf05b6f5654b3bd7fc09735b35fd60df7e3b0cff6b5fa48877f6c931a77f325), (39, 0xe1861809ec3c7069c6905e3406fc6337e000369586381ec785d6726fc1b1), (41, 0x30cbca38abbd2754cb8cafa83234ee019a83c423dcedda70b27073d545d), (42, 0x30b8c35fb16b8ea03b5c80a764562a960d64795fc58b35fab7ad49590d299), (39, 0x12942a4769b8be969a2b9e5e31b2c0fe7350fbfebfe1b76e843171abfffad3488a7), (40, 0x2769ab13cbf36473b988166e60325344fe1827ab350ba8e792ff399cabe210b4f7d), (42, 0xe8517bcc7fce52e2794bf8d8c9bf7a9151f371c43342babe032b682a4be84f021), (43, 0xe65a0ae1b00c39daeb959c4295c6b1fa697dc31231c64995c0198b8c8e84a44fb), (43, 0x2b1ae9c2c1c7ef166b395c3937c759ba507fde67656b13aafec6d170ca02744ed965)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def ok62 : PLift (walk 62 seq62 = true) := ⟨by decide +kernel⟩
private theorem verify62 (n : ℕ) (lo : 62 ≤ n) (hi : n < 77) : 0 < a n := walk_sound ok62.down n lo hi
private def seq77 : List (ℕ × ℕ) := [(41, 0x1146a0b9f5ffcd03806005cdd057acc288065d4ef913eb0dd8c0e2471d649635a792f3f37b), (46, 0x82af7cd4bb53c82909991b38daed3a0e83a51fc9c968d7ffd3d9fe20ed02c9984f4b), (50, 0x4aecf3e045f9fd0f153677acd43b7a9f8385581e0cf0e6e90f0f10bc33b73e6360554f85acf1), (49, 0xa784ecb7f0cdabf68ca9107a767d9fce9bf19cb5084bfcfbbbeaeb1b2cac5c0c6578087173), (54, 0x3ac3b5459636981cd8668351d560f9962e1bd87000c2c487b3ef5fe375b1971e17c3723ed5f7c55c7d75), (50, 0x4aecf3e03b91e866b0db30047ffe292cb88cc6fbea057212c9b2c90848c702c1c32dd3c15b9d), (51, 0x4431a9f71fc3c74f363563d81150eddd3d025d73ebab7a1c2eadc9f79f6b943de96e3c67617565), (49, 0xb4c6094715ab03b39d0519bb4c64def7f8dbfaef65137c2c2ff31b69d87956b45472b43de9), (50, 0x95c07f0db5ebded3c22ccb3229554c4200cd62991ff724e8a9dfb5468f2b48cc612402135d7d), (50, 0xd0367107a14873377cc1e4c49ddcb092a90f954c1c395115f4f93f46d369f48ca81d0a1d667), (50, 0x4c886dd85fe0c70458ef2af411807cd075b313b491532cb295839a33444416ac12cb9a7c751ebd), (54, 0x3ac3b5459635390e006a1c29c645f78d40e80f809d2194589f5db795c2d176c2d21e38e1dde7501bc905), (50, 0x1efd2110612ec313e29037a215c96050e560c174559c225f8599ca71acfa502ca758be3dbf45fe1c5fd), (53, 0x3bf3c336787452186eedbd29ee7effd99f1daa30b123d6cbb1794988510449b4209643c2d3a6f3cd37), (50, 0x331ec517ea2905405b22aefea0629dca5d7d6e6200c9cbeb98bf1355b715d1b7d4522848b8956de2a4124b9)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def ok77 : PLift (walk 77 seq77 = true) := ⟨by decide +kernel⟩
private theorem verify77 (n : ℕ) (lo : 77 ≤ n) (hi : n < 92) : 0 < a n := walk_sound ok77.down n lo hi
private def seq92 : List (ℕ × ℕ) := [(51, 0xd22f67e50e905a2ed7824909d8f2b87b1689410376b18ff4069378b1320beae24ccb38d3be1b8d85bdcf113), (56, 0x7936dc93618fa312c6a3203921e2b9015ff3028ba5a871fd2044c4d6d4001b586f57b4d8c31d2972f1613731), (55, 0x3b35e0b7827fd4e7a3be324141b3a1bd6905e660ca27a7805a050a5ee1d32001d023a04f298bda070e2a0d), (58, 0x86d5317d94220644496e097dde5a5997f3b181dd0c3861b38d27e6159788ceeb179755d4ef8eae2efa26b012b03b), (56, 0x3bcce1b14b68b3c04ff2a7a9fc4a896f87af7d61c56657fe10b9a987a07b0ea545f26464bfaea3f3bc3024b7), (55, 0xd2f3aef188818eedc5d9fd5234a4dcda869fa4ab7a2698a8c7274f25daf6d329f794801acb741b60c56e9c5f1f), (41, 0x2dcc1eb572cf3be705fb2a6a789f301c9412065f6f87cd945055602f796a841756dc982e03b9774f362f0485bcc53a2d7efde6429af94641672e7af1), (60, 0xa0240398a34bab83dbde7b642bf9922339860ffbd445ba5e7e1f501e128aca00259b66b5a9a57c939d97ec95372a9385), (69, 0x203883c862e6bc7877276292e0712b541a17b3c0009472b964cdf0212efa9128f137ae3b26c9ca02a046a32f7e0f0931f0fa0c2a685cf9d50bf)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private def ok92 : PLift (walk 92 seq92 = true) := ⟨by decide +kernel⟩
private theorem verify92 (n : ℕ) (lo : 92 ≤ n) (hi : n < 101) : 0 < a n := walk_sound ok92.down n lo hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem verified : OMA.R_oeis_a238506_R1.H1 := by
  intro n lo hi
  by_cases h : n < 47
  · by_cases h : n < 17
    · exact verify2 n (by omega) (by omega)
    · by_cases h : n < 32
      · exact verify17 n (by omega) (by omega)
      · exact verify32 n (by omega) (by omega)
  · by_cases h : n < 77
    · by_cases h : n < 62
      · exact verify47 n (by omega) (by omega)
      · exact verify62 n (by omega) (by omega)
    · by_cases h : n < 92
      · exact verify77 n (by omega) (by omega)
      · exact verify92 n (by omega) (by omega)

end OMA.PrimorialWitness

theorem OMA.solution : OMA.R_oeis_a238506_R1.H1 := OMA.PrimorialWitness.verified
