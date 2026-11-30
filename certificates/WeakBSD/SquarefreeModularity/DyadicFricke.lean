import BSDOddSquarefreeGammaZero

/-! Level-64 Fricke inversion for the translated conductor-32 eta product.
The translation implements the dyadic character on indices 1 mod 4. -/
namespace DyadicFricke
open UpperHalfPlane hiding I
open Complex TunnellFricke TunnellEtaLevel

noncomputable def shifted (z : ℂ) := h (4*z+1/2)

theorem fricke (z : ℂ) (hz : 0<z.im) :
    shifted (-1/(64*z)) = -(64:ℂ)*z^2*shifted z := by
  let w : ℂ := 4*z + 1/2
  have hw : 0<(w-1).im := by
    dsimp [w]
    simp [mul_im]
    linarith
  let v : ℍ := ⟨w-1,hw⟩
  have hl := lower 1 v
  change h ((w-1)/(2*((1:ℤ):ℂ)*(w-1)+1)) =
      I^(-(1:ℤ))*(2*((1:ℤ):ℂ)*(w-1)+1)^2*h (w-1) at hl
  norm_num [Complex.inv_I] at hl
  have hh : h (w-1) = -I*h w := by
    simpa [sub_eq_add_neg,Complex.inv_I] using trans (-1) w
  have hz0 : z≠0 := (⟨z,hz⟩:ℍ).ne_zero
  have he : (w-1)/(2*(w-1)+1) = 4*(-1/(64*z))+1/2 := by
    dsimp [w]
    rw [show 2*(4*z+1/2-1)+1 = 8*z by ring]
    field_simp
    ring
  unfold shifted
  rw [← he]
  rw [hh] at hl
  calc _ = (-I)*(2*(w-1)+1)^2*(-I*h w) := by convert hl using 1 <;> ring
       _ = _ := by
         rw [show 2*(w-1)+1 = 8*z by dsimp [w]; ring]
         change _ = -(64:ℂ)*z^2*h w
         linear_combination 64*z^2*h w*Complex.I_sq


/-- On the support of the eta coefficients, translation by one eighth multiplies
each normalized coefficient by the quadratic character of 2. -/
theorem dyadic_phase (x : ℂ) (hx : x^4 = -1) (n : ℕ) :
    (BSDTwistBaseCoefficients.base n:ℂ)*x^n =
      x*((jacobiSym 2 n:ℤ):ℂ)*(BSDTwistBaseCoefficients.base n:ℂ) := by
  by_cases hn : n%4=1
  · have ho : Odd n := Nat.odd_iff.mpr (by omega)
    have he : x^8 = 1 := by rw [show 8=4*2 by decide,pow_mul,hx]; norm_num
    have hpow : x^n = x^(n%8) := by
      conv_lhs => rw [← Nat.mod_add_div n 8,pow_add,pow_mul,he,one_pow,mul_one]
    rw [hpow,jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight]
    rcases (show n%8=1 ∨ n%8=5 by omega) with h|h
    · simp [h,show n%2=1 by omega,mul_comm]
    · simp [h,show n%2=1 by omega,pow_succ x 4,hx]; ring
  · have hz : BSDTwistBaseCoefficients.base n = 0 :=
      (BSDTwistCuspFamily.base_coeff n).symm.trans (TunnellInert.eta_zero_of_mod_four hn)
    simp [hz]

#print axioms dyadic_phase

#print axioms fricke
end DyadicFricke
