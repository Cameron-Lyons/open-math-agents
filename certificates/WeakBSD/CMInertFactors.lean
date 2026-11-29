import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-! Inert good local factors at the exceptional CM j-invariants. The following
coordinate-change equivalence is reused verbatim from the project proof of
WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1, credit below. -/

/- ===== begin MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean (atlas-lean @ 805f71dcbadd) ===== -/
section

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

/-
# Variable changes on affine Weierstrass points

This file transports affine solutions and rational points along an admissible variable change.
-/

namespace WeierstrassCurve.VariableChange

universe u

variable {F : Type u} [Field F]

/-- The affine-coordinate map associated to an admissible Weierstrass variable change. -/
def mapAffineCoordinates (C : VariableChange F) (xy : F × F) : F × F :=
  (C.u ^ 2 * xy.1 + C.r,
    C.u ^ 3 * xy.2 + C.u ^ 2 * C.s * xy.1 + C.t)

@[simp]
theorem mapAffineCoordinates_one (xy : F × F) :
    mapAffineCoordinates (1 : VariableChange F) xy = xy := by
  ext <;> simp [mapAffineCoordinates, one_def]

theorem mapAffineCoordinates_mul (C C' : VariableChange F) (xy : F × F) :
    mapAffineCoordinates (C * C') xy =
      mapAffineCoordinates C' (mapAffineCoordinates C xy) := by
  ext <;> simp only [mapAffineCoordinates, mul_def, Units.val_mul]
  · ring
  · ring

@[simp]
theorem mapAffineCoordinates_inv_apply (C : VariableChange F) (xy : F × F) :
    mapAffineCoordinates C⁻¹ (mapAffineCoordinates C xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp

@[simp]
theorem mapAffineCoordinates_apply_inv (C : VariableChange F) (xy : F × F) :
    mapAffineCoordinates C (mapAffineCoordinates C⁻¹ xy) = xy := by
  rw [← mapAffineCoordinates_mul]
  simp

/-- Affine coordinates form an equivalence under an admissible Weierstrass variable change. -/
def affineCoordinatesEquiv (C : VariableChange F) : F × F ≃ F × F where
  toFun := mapAffineCoordinates C
  invFun := mapAffineCoordinates C⁻¹
  left_inv := mapAffineCoordinates_inv_apply C
  right_inv := mapAffineCoordinates_apply_inv C

/-- The affine-coordinate map carries the changed Weierstrass equation to the original one. -/
theorem equation_mapAffineCoordinates_iff (C : VariableChange F) (W : WeierstrassCurve F)
    (xy : F × F) :
    (C • W).toAffine.Equation xy.1 xy.2 ↔
      W.toAffine.Equation (mapAffineCoordinates C xy).1
        (mapAffineCoordinates C xy).2 := by
  rcases xy with ⟨x, y⟩
  change (C • W).toAffine.Equation x y ↔
    W.toAffine.Equation
      (C.u ^ 2 * x + C.r)
      (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
  rw [(C • W).toAffine.equation_iff_variableChange,
    W.toAffine.equation_iff_variableChange]
  rw [← mul_smul]
  simp only [Affine.equation_zero, variableChange_a₆]
  simp only [mul_def, one_mul, mul_zero, zero_add, Units.val_inv_eq_inv_val,
    inv_pow, mul_eq_zero, inv_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff, Units.ne_zero, false_or, inv_one,
    Units.val_one, one_pow]
  constructor <;> intro h <;> ring_nf at h ⊢ <;> exact h

/-- Affine solutions of Weierstrass equations are equivalent under a variable change. -/
def affineEquationEquiv (C : VariableChange F) (W : WeierstrassCurve F) :
    {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} where
  toFun xy :=
    ⟨mapAffineCoordinates C xy.1,
      (equation_mapAffineCoordinates_iff C W xy.1).mp xy.2⟩
  invFun xy :=
    ⟨mapAffineCoordinates C⁻¹ xy.1, by
      rw [equation_mapAffineCoordinates_iff]
      simpa using xy.2⟩
  left_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_inv_apply C xy.1
  right_inv xy := by
    apply Subtype.ext
    exact mapAffineCoordinates_apply_inv C xy.1

/-- Rational points of elliptic Weierstrass equations are equivalent under a variable change. -/
noncomputable def pointEquiv (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] :
    (C • W).toAffine.Point ≃ W.toAffine.Point :=
  (C • W).toAffine.pointEquiv |>.trans
    ((affineEquationEquiv C W).optionCongr.trans W.toAffine.pointEquiv.symm)

/-- An admissible variable change preserves the number of rational points of an elliptic
Weierstrass equation over a finite field. -/
theorem natCard_point_eq [Finite F] (C : VariableChange F) (W : WeierstrassCurve F)
    [W.IsElliptic] :
    Nat.card ((C • W).toAffine.Point) = Nat.card W.toAffine.Point :=
  Nat.card_congr (pointEquiv C W)

end WeierstrassCurve.VariableChange

end
/- ===== end MathlibExt/AlgebraicGeometry/EllipticCurve/VariableChangePoint.lean ===== -/

namespace CMInertFactors
open scoped Classical

open WeierstrassCurve

section PointCount

variable {k : Type*} [Field k] [Fintype k]

private theorem cubic_sum_1728 (a : k) (hq : Fintype.card k % 4 = 3) :
    ∑ x : k, quadraticChar k (x ^ 3 + a * x) = 0 := by
  classical
  have minus : quadraticChar k (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by simp [FiniteField.isSquare_neg_one_iff, hq])
  let u : k → ℤ := fun x ↦ quadraticChar k (x ^ 3 + a * x)
  have odd (x : k) : u (-x) = -u x := by
    dsimp [u]
    rw [show (-x)^3 + a*(-x) = (-1)*(x^3+a*x) by ring, map_mul, minus, neg_one_mul]
  have h := Equiv.sum_comp (Equiv.neg k) u
  change ∑ x : k, u (-x) = ∑ x : k, u x at h
  simp_rw [odd, Finset.sum_neg_distrib] at h
  change ∑ x : k, u x = 0
  omega

private theorem cube_perm (hq : Fintype.card k % 3 = 2) :
    Function.Bijective (fun x : k ↦ x ^ 3) := by
  let d := (2 * Fintype.card k - 1) / 3
  have hd : 3*d = (Fintype.card k - 1)*2+1 := by dsimp [d]; omega
  have cancel (x : k) : (x^3)^d = x := by
    by_cases hx : x = 0
    · rw [← pow_mul, hd, pow_succ, hx, mul_zero]
    · rw [← pow_mul, hd, pow_succ, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx,
        one_pow, one_mul]
  exact ⟨fun _ _ h ↦ (cancel _).symm.trans ((congrArg (fun t : k ↦ t^d) h).trans (cancel _)),
    fun x ↦ ⟨x^d, by change (x^d)^3 = x; rw [← pow_mul, mul_comm d 3, pow_mul, cancel]⟩⟩

private theorem cubic_sum_zero (b : k) (hq : Fintype.card k % 3 = 2)
    (hc : ringChar k ≠ 2) : ∑ x : k, quadraticChar k (x^3+b) = 0 := by
  classical
  let cube := Equiv.ofBijective (fun x : k ↦ x^3) (cube_perm hq)
  let e : k ≃ k := cube.trans (Equiv.addRight b)
  calc
    _ = ∑ x : k, quadraticChar k x := Equiv.sum_comp e (quadraticChar k)
    _ = 0 := quadraticChar_sum_zero hc

private theorem count_from_sum (W : WeierstrassCurve k) [W.IsElliptic]
    (f : k → k) (eqn : ∀ x y, W.toAffine.Equation x y ↔ y^2 = f x)
    (hc : ringChar k ≠ 2) (hz : ∑ x : k, quadraticChar k (f x) = 0) :
    Nat.card W.toAffine.Point = Fintype.card k + 1 := by
  classical
  let e := (Equiv.subtypeEquivProp (p := fun xy : k × k ↦ W.toAffine.Equation xy.1 xy.2)
    (q := fun xy ↦ xy.2 ^ 2 = f xy.1) (funext fun xy ↦ propext (eqn xy.1 xy.2))).trans
    (Equiv.subtypeProdEquivSigmaSubtype fun x y : k ↦ y^2 = f x)
  have fiber (x : k) : (Fintype.card {y : k // y^2 = f x} : ℤ) = quadraticChar k (f x)+1 := by
    have count := quadraticChar_card_sqrts hc (f x)
    simp only [Set.toFinset_card, ← Nat.card_eq_fintype_card] at count ⊢
    exact count
  have sum : (∑ x : k, (Fintype.card {y : k // y^2 = f x} : ℤ)) = Fintype.card k := by
    simp only [fiber, Finset.sum_add_distrib, hz, zero_add]
    simp
  have affine : Nat.card {xy : k × k // W.toAffine.Equation xy.1 xy.2} = Fintype.card k := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact_mod_cast sum
  rw [Nat.card_congr W.toAffine.pointEquiv]
  change Nat.card (Option {xy : k × k // W.toAffine.Equation xy.1 xy.2}) = _
  rw [Finite.card_option, affine]

/-- Point count on an arbitrary smooth model, including quartic and sextic twists. -/
theorem inert_points (W : WeierstrassCurve k) [W.IsElliptic]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (hCM : (W.c₆ = 0 ∧ Fintype.card k % 4 = 3) ∨
           (W.c₄ = 0 ∧ Fintype.card k % 3 = 2)) :
    Nat.card W.toAffine.Point = Fintype.card k + 1 := by
  classical
  let : Invertible (2 : k) := invertibleOfNonzero h2
  let : Invertible (3 : k) := invertibleOfNonzero h3
  obtain ⟨C, hS⟩ := W.exists_variableChange_isShortNF
  let S := C • W
  have nf : S.IsShortNF := hS
  have hc : ringChar k ≠ 2 := by
    intro eqn
    apply h2
    simpa only [eqn, Nat.cast_ofNat] using CharP.cast_eq_zero k (ringChar k)
  rw [← VariableChange.natCard_point_eq C W]
  have eqn (x y : k) : S.toAffine.Equation x y ↔ y^2 = x^3 + S.a₄*x + S.a₆ := by
    simp [Affine.equation_iff, toAffine]
  rcases hCM with ⟨h6,hq⟩ | ⟨h4,hq⟩
  · have s6 : S.c₆ = 0 := by change (C • W).c₆ = 0; rw [variableChange_c₆, h6, mul_zero]
    rw [S.c₆_of_isShortNF] at s6
    have coeff : (864 : k) ≠ 0 := by
      rw [show (864 : k) = 2^5 * 3^3 by norm_num1]
      exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
    have a6 := (mul_eq_zero.mp s6).resolve_left (neg_ne_zero.mpr coeff)
    exact count_from_sum S _ (fun x y ↦ by simpa only [a6, add_zero] using eqn x y)
      hc (cubic_sum_1728 S.a₄ hq)
  · have s4 : S.c₄ = 0 := by change (C • W).c₄ = 0; rw [variableChange_c₄, h4, mul_zero]
    rw [S.c₄_of_isShortNF] at s4
    have coeff : (48 : k) ≠ 0 := by
      rw [show (48 : k) = 2^4 * 3 by norm_num1]
      exact mul_ne_zero (pow_ne_zero _ h2) h3
    have a4 := (mul_eq_zero.mp s4).resolve_left (neg_ne_zero.mpr coeff)
    exact count_from_sum S _ (fun x y ↦ by simpa only [a4, zero_mul, add_zero] using eqn x y)
      hc (cubic_sum_zero S.a₆ hq hc)

end PointCount

section LocalFactor

open Polynomial IsLocalRing
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Finite (ResidueField R)]

/-- The pinned Euler polynomial at a good inert place, evaluated on the minimal
model chosen by Mathlib. The hypotheses on j are on the original curve. -/
theorem localPolynomial_inert (W : WeierstrassCurve K) [W.IsElliptic]
    (good : (W.minimal R).HasGoodReduction R)
    (h2 : (2 : ResidueField R) ≠ 0) (h3 : (3 : ResidueField R) ≠ 0)
    (hCM : (W.j = 1728 ∧ Nat.card (ResidueField R) % 4 = 3) ∨
      (W.j = 0 ∧ Nat.card (ResidueField R) % 3 = 2)) :
    W.localPolynomial R = 1 + C (Nat.card (ResidueField R) : ℤ) * X^2 := by
  classical
  let V := W.minimal R
  let D := V.reduction R
  let : Fintype (ResidueField R) := Fintype.ofFinite _
  have : D.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp good
  have condition : (D.c₆ = 0 ∧ Fintype.card (ResidueField R) % 4 = 3) ∨
      (D.c₄ = 0 ∧ Fintype.card (ResidueField R) % 3 = 2) := by
    rcases hCM with ⟨hj,hq⟩ | ⟨hj,hq⟩
    · left
      refine ⟨?_, by simpa only [Nat.card_eq_fintype_card] using hq⟩
      rw [j, Units.inv_mul_eq_iff_eq_mul, coe_Δ'] at hj
      have c6 : W.c₆ = 0 := by
        have sq : W.c₆ ^ 2 = 0 := by linear_combination hj + W.c_relation
        exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp sq
      have vm : V.c₆ = 0 := by simp [V, minimal, variableChange_c₆, c6]
      have vi : (integralModel R V).c₆ = 0 := by
        apply IsFractionRing.injective R K
        simpa only [map_zero, integralModel_c₆_eq] using vm
      simp [D, reduction, map_c₆, vi]
    · right
      refine ⟨?_, by simpa only [Nat.card_eq_fintype_card] using hq⟩
      have c4 := W.j_eq_zero_iff.mp hj
      have vm : V.c₄ = 0 := by simp [V, minimal, variableChange_c₄, c4]
      have vi : (integralModel R V).c₄ = 0 := by
        apply IsFractionRing.injective R K
        simpa only [map_zero, integralModel_c₄_eq] using vm
      simp [D, reduction, map_c₄, vi]
  have cnt : Nat.card D.toAffine.Point = Nat.card (ResidueField R)+1 := by
    simpa only [Nat.card_eq_fintype_card (α := ResidueField R)] using inert_points D h2 h3 condition
  have trace : (Nat.card (ResidueField R) : ℤ) + 1 - (Nat.card D.toAffine.Point : ℤ) = 0 := by
    rw [cnt]; push_cast; ring
  simp only [localPolynomial, if_pos good]
  change 1 - C ((Nat.card (ResidueField R) : ℤ) + 1 - (Nat.card D.toAffine.Point : ℤ)) *
    X + C (Nat.card (ResidueField R) : ℤ) * X^2 = _
  rw [trace]; simp

end LocalFactor
#print axioms inert_points
#print axioms localPolynomial_inert
end CMInertFactors
