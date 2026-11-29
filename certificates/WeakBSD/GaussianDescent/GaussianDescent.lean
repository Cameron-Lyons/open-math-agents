import Scaling
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import FormalConjectures.Wikipedia.HasseWeil

/-!
# Congruent-number curves over the Gaussian field

This specializes the quadratic point decomposition and explicit change of variables
by @davidNbreslauer from Left to Solve desk notes 513372–513376. The analytic
input is Artin factorization on the half-plane of convergence. The comparison
works for every meromorphic continuation allowed by the registered definition.
-/

namespace BSDQuadratic

open Filter Topology

private lemma smooth_parameter {F : Type*} [Field F] [CharZero F] {a : F} (ha : a ≠ 0) :
    (congruentCurve a).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  have disc : (congruentCurve a).Δ = 64 * a ^ 6 := by
    simp [congruentCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [disc]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha)

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F] [Algebra ℚ F]
    [Algebra.IsQuadraticExtension ℚ F]

omit [DecidableEq F] in
private lemma conjugate_sqrt_neg_one (i : F) (hi : i ^ 2 = -1)
    (s : F ≃ₐ[ℚ] F) (hs : s ≠ 1) : s i = -i := by
  have squares : (s i) ^ 2 = i ^ 2 := by rw [← map_pow, hi]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with fixed | anti
  · obtain ⟨r, hr⟩ := fixed_scalar s hs
      (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide) fixed
    have impossible : r ^ 2 = -1 := by
      apply (algebraMap ℚ F).injective
      rw [map_pow, hr, hi, map_neg, map_one]
    linarith [sq_nonneg r]
  · exact anti

/-- Both Galois eigenspaces have the rational rank, including in the presence of
rational 2-torsion. The sole group finiteness input is Mordell–Weil over F. -/
theorem gaussian_rank (n : ℚ) (hn : n ≠ 0) (i : F) (hi : i ^ 2 = -1)
    [Module.Finite ℤ ((congruentCurve n).baseChange F).Point] :
    Module.finrank ℤ ((congruentCurve n).baseChange F).Point =
      Module.finrank ℤ (congruentCurve n).Point + Module.finrank ℤ (congruentCurve n).Point := by
  have count : Nat.card (F ≃ₐ[ℚ] F) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  obtain ⟨s, hs⟩ : ∃ s : F ≃ₐ[ℚ] F, s ≠ 1 := by
    by_contra! h
    have : Subsingleton (F ≃ₐ[ℚ] F) := ⟨fun x y ↦ (h x).trans (h y).symm⟩
    have := Nat.card_of_subsingleton (1 : F ≃ₐ[ℚ] F)
    omega
  have hi0 : i ≠ 0 := by intro h; simp [h] at hi
  let := smooth_parameter (a := algebraMap ℚ F n) (by
    simpa only [map_zero] using (algebraMap ℚ F).injective.ne hn)
  let := smooth_parameter (a := algebraMap ℚ F (-n)) (by
    simpa only [map_zero] using (algebraMap ℚ F).injective.ne (neg_ne_zero.mpr hn))
  obtain ⟨j, anti⟩ := congruent_twist (-n) n s i hi0
    (by rw [hi, map_neg]; ring) (conjugate_sqrt_neg_one i hi s hs)
  have h := twist_rank (congruentCurve n) s hs (congruentCurve (-n)) j anti
  have same : congruentCurve (-n) = congruentCurve n := by simp [congruentCurve]
  rwa [same] at h

omit [DecidableEq F] [CharZero F] [Algebra.IsQuadraticExtension ℚ F] in
/-- The equality of orders follows from the Dirichlet-series identity on its
half-plane. Values assigned at isolated points of a continuation are immaterial. -/
theorem gaussian_order [NumberField F] (n : ℚ) {A L : ℂ → ℂ}
    (hA : HasseWeil.HasMeromorphicContinuation (congruentCurve n) A)
    (hL : HasseWeil.HasMeromorphicContinuation ((congruentCurve n).baseChange F) L)
    (artin : ∀ s : ℂ, 3 / 2 < s.re →
      ((congruentCurve n).baseChange F).LSeries s = (congruentCurve n).LSeries s ^ 2) :
    meromorphicOrderAt L 1 = meromorphicOrderAt A 1 + meromorphicOrderAt A 1 := by
  have hSquare : HasseWeil.HasMeromorphicContinuation ((congruentCurve n).baseChange F) (A * A) := by
    refine ⟨hA.1.mul hA.1, fun s hs ↦ ?_⟩
    simp [artin s hs, Pi.mul_apply, hA.2 s hs, pow_two]
  rw [meromorphicOrderAt_congr (hL.unique hSquare 1), meromorphicOrderAt_mul (hA.1 1) (hA.1 1)]

/-- The number-field lower bound is equivalent to the rational lower bound
for this self-twist family. This includes negative and infinite orders. -/
theorem gaussian_lower_iff [NumberField F] (n : ℚ) (hn : n ≠ 0) (i : F) (hi : i ^ 2 = -1)
    [Module.Finite ℤ ((congruentCurve n).baseChange F).Point] {A L : ℂ → ℂ}
    (hA : HasseWeil.HasMeromorphicContinuation (congruentCurve n) A)
    (hL : HasseWeil.HasMeromorphicContinuation ((congruentCurve n).baseChange F) L)
    (artin : ∀ s : ℂ, 3 / 2 < s.re →
      ((congruentCurve n).baseChange F).LSeries s = (congruentCurve n).LSeries s ^ 2) :
    ((Module.finrank ℤ ((congruentCurve n).baseChange F).Point : WithTop ℤ) ≤ meromorphicOrderAt L 1) ↔
      (Module.finrank ℤ (congruentCurve n).Point : WithTop ℤ) ≤ meromorphicOrderAt A 1 := by
  rw [gaussian_rank n hn i hi, gaussian_order n hA hL artin]
  push_cast
  cases h : meromorphicOrderAt A 1 with
  | top => simp
  | coe m =>
    let r : ℤ := Module.finrank ℤ (congruentCurve n).Point
    change ((r : WithTop ℤ) + (r : WithTop ℤ) ≤ (m : WithTop ℤ) + (m : WithTop ℤ)) ↔
      ((r : WithTop ℤ) ≤ (m : WithTop ℤ))
    simp only [← WithTop.coe_add, WithTop.coe_le_coe]
    omega

open Classical in
/-- The concrete Gaussian number field. Both central orders and group ranks are
two when the corresponding rational inputs are one. -/
theorem gaussian_rank_two (n : ℚ) (hn : n ≠ 0)
    [Module.Finite ℤ ((congruentCurve n).baseChange (CyclotomicField 4 ℚ)).Point]
    {A L : ℂ → ℂ} (hA : HasseWeil.HasMeromorphicContinuation (congruentCurve n) A)
    (hL : HasseWeil.HasMeromorphicContinuation
      ((congruentCurve n).baseChange (CyclotomicField 4 ℚ)) L)
    (artin : ∀ s : ℂ, 3 / 2 < s.re →
      ((congruentCurve n).baseChange (CyclotomicField 4 ℚ)).LSeries s =
        (congruentCurve n).LSeries s ^ 2)
    (rationalRank : Module.finrank ℤ (congruentCurve n).Point = 1)
    (rationalOrder : meromorphicOrderAt A 1 = 1) :
    Module.finrank ℤ ((congruentCurve n).baseChange (CyclotomicField 4 ℚ)).Point = 2 ∧
      meromorphicOrderAt L 1 = 2 := by
  classical
  have transport (a b : Algebra ℚ (CyclotomicField 4 ℚ))
      (h : @IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) _ _ a) :
      @IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) _ _ b :=
    Subsingleton.elim a b ▸ h
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    transport _ _ (CyclotomicField.isCyclotomicExtension (n := 4) (K := ℚ))
  let : Algebra.IsQuadraticExtension ℚ (CyclotomicField 4 ℚ) := {
    finrank_eq_two' := by
      rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ) (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 4))]
      decide }
  let i := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have primitive := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have square : i ^ 2 = -1 :=
    (IsPrimitiveRoot.pow (by decide : 0 < 4) primitive (by decide : 4 = 2 * 2)).eq_neg_one_of_two_right
  constructor
  · rw [gaussian_rank n hn i square, rationalRank]
  · rw [gaussian_order n hA hL artin, rationalOrder]
    norm_num

#print axioms gaussian_rank_two

#print axioms gaussian_rank
#print axioms gaussian_order
#print axioms gaussian_lower_iff

end BSDQuadratic
