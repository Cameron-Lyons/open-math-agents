import Mathlib

namespace CongruentDyadic
open WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open scoped WithZero Classical

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


/-- Over an unramified dyadic DVR an integral Weierstrass equation cannot
have c₄ of order two. Indeed c₄ is a fourth power modulo eight. -/
theorem c4_not_order_two (W : WeierstrassCurve K) [IsIntegral R W]
    (h2 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (2:K) = WithZero.exp (-1:ℤ)) : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ ≠ WithZero.exp (-2:ℤ) := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  intro h
  change v W.c₄ = _ at h
  change v (2:K) = _ at h2
  let U := W.integralModel R
  let t : R := U.a₁^2*U.a₂ + 2*U.a₂^2 - 3*U.b₄
  have hi : U.c₄ - 2^3*t = U.a₁^4 := by dsimp [t,c₄,b₂]; ring
  have he : W.c₄ - 2^3*algebraMap R K t = W.a₁^4 := by
    simpa only [map_sub,map_mul,map_pow,map_ofNat, U, integralModel_c₄_eq, integralModel_a₁_eq]
      using congrArg (algebraMap R K) hi
  have ht : v (2^3*algebraMap R K t) < v W.c₄ := by
    rw [map_mul,map_pow,h2,h]
    calc
      _ ≤ (WithZero.exp (-1:ℤ))^3 * 1 := mul_le_mul_right (valuation_le_one _ t) _
      _ < _ := by rw [mul_one,← WithZero.exp_nsmul,WithZero.exp_lt_exp]; decide
  have ha := (v.map_sub_eq_of_lt_left ht).trans h
  rw [he,map_pow] at ha
  have hl := congrArg WithZero.log ha
  simp only [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at hl
  omega

/-- At the borderline v₂(Δ)=12, v₂(c₄)=6 prevents any smaller integral model.
A change improving the discriminant must lower its order by exactly twelve,
which would give c₄ of order two. -/
theorem minimal_of_orders (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (h2 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (2:K) = WithZero.exp (-1:ℤ))
    (hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ = WithZero.exp (-12:ℤ)) (hc : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = WithZero.exp (-6:ℤ)) :
    IsMinimal R W := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  change v W.Δ = _ at hΔ
  change v W.c₄ = _ at hc
  constructor
  apply maximalFor_iff_forall_gt.mpr
  refine ⟨by simpa using hW,?_⟩
  intro J hgt hJ
  let : IsIntegral R (J • W) := hJ
  have hL := (valuation_Δ_aux R (J • W)).property
  change (valuation_Δ_aux R ((1 : VariableChange K) • W)).val < (valuation_Δ_aux R (J • W)).val at hgt
  rw [one_smul,valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral] at hgt
  rw [valuation_Δ_aux_eq_of_isIntegral] at hL
  let z := v ((J.u⁻¹ : Kˣ) : K)
  have hz : z ≠ 0 := (_root_.map_ne_zero _).mpr (Units.ne_zero _)
  have he : v (J • W).Δ = z^12 * WithZero.exp (-12:ℤ) := by
    rw [variableChange_Δ,map_mul,map_pow,hΔ]
  change v W.Δ < v (J • W).Δ at hgt
  change v (J • W).Δ ≤ 1 at hL
  rw [he,hΔ] at hgt
  rw [he] at hL
  have hn := mul_ne_zero (pow_ne_zero 12 hz) (WithZero.exp_ne_zero (a:=(-12:ℤ)))
  have hl := (WithZero.log_lt_log WithZero.exp_ne_zero hn).mpr hgt
  have hu := (WithZero.log_le_log hn one_ne_zero).mpr hL
  simp only [WithZero.log_mul (pow_ne_zero 12 hz) WithZero.exp_ne_zero, WithZero.log_pow,
    WithZero.log_one,WithZero.log_exp,nsmul_eq_mul] at hl hu
  have hz1 : WithZero.log z = 1 := by omega
  have hz' : z = WithZero.exp (1:ℤ) := by rw [← hz1,WithZero.exp_log hz]
  apply c4_not_order_two R (J • W) h2
  rw [variableChange_c₄,map_mul,map_pow,hc,show v ((J.u⁻¹ : Kˣ) : K) = _ from hz',
    ← WithZero.exp_nsmul,← WithZero.exp_add]
  rfl

#print axioms c4_not_order_two
#print axioms minimal_of_orders
end CongruentDyadic
