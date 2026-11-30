import RankOne

/-! Unramified rank-one Weil characters factor through the infinite cyclic
quotient W_F/I_F. Here 1 is geometric Frobenius. -/

namespace LocalRankOne
noncomputable section
open PowerSeries
variable (p : ℕ) [Fact p.Prime]

def frob : Multiplicative ℤ := Multiplicative.ofAdd 1

def cyclicCharacters : (Multiplicative ℤ →* ℂˣ) ≃ ℂˣ where
  toFun φ := φ frob
  invFun c := { toFun := fun t => c ^ t.toAdd
                map_one' := by change c ^ (0 : ℤ) = 1; simp
                map_mul' := fun _ _ => zpow_add _ _ _ }
  left_inv := by
    intro φ
    apply MonoidHom.ext
    intro t
    change φ frob ^ t.toAdd = φ t
    rw [← map_zpow]
    apply congrArg φ
    apply Multiplicative.toAdd.injective
    simp [frob]
  right_inv := by intro c; change c ^ (1 : ℤ) = c; simp

def correspondence :=
  (unramifiedCharacters p).trans cyclicCharacters.symm

/-- Equality of the coefficients computed on powers of p and Frobenius. -/
theorem localCoefficients (χ : {χ : G p →* ℂˣ // ∀ u : U p, χ u.val = 1}) (n : ℕ) :
    χ.val (uniformizer p ^ n) = correspondence p χ (frob ^ n) := by
  rw [map_pow, map_pow]
  change χ.val (uniformizer p) ^ n = (χ.val (uniformizer p) ^ (1 : ℤ)) ^ n
  simp

/-- The Euler series calculated from Frobenius is the multiplicative inverse
of its degree-one Euler polynomial. -/
theorem eulerFactor (φ : Multiplicative ℤ →* ℂˣ) :
    (mk (fun n : ℕ => (φ (frob ^ n) : ℂ)) : PowerSeries ℂ) *
      (1 - C (φ frob : ℂ) * X) = 1 := by
  have e := congrArg (rescale (φ frob : ℂ)) (mk_one_mul_one_sub_eq_one ℂ)
  simp only [map_mul, map_sub, map_one, rescale_X] at e
  convert e using 2
  ext n
  simp [coeff_rescale]

#print axioms cyclicCharacters
#print axioms localCoefficients
#print axioms eulerFactor
end
end LocalRankOne
