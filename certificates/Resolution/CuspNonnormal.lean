import CuspAlgebra

/-! The cusp is genuinely nonnormal: the fraction t³/t² is integral, but t
does not occur in the coordinate ring of the cusp. -/
namespace CuspModel
open Polynomial
variable (k : Type*) [Field k]

theorem cusp_not_integrally_closed : ¬ IsIntegrallyClosed (cusp k) := by
  intro normal
  let A := cusp k
  let K := FractionRing A
  let ι := algebraMap A K
  let d : A := conductor k
  let e : A := ⟨X^3,by simp [A,mem_cusp,coeff_X_pow]⟩
  have de : e^2 = d^3 := by
    apply Subtype.ext
    change ((X:k[X])^3)^2 = (X^2)^3
    ring
  have inj : Function.Injective ι := IsFractionRing.injective A K
  have d0 : ι d ≠ 0 := fun h => conductor_nonzero k (inj (h.trans (map_zero ι).symm))
  let x := ι e / ι d
  have sq : x^2 = ι d := by
    dsimp only [x]
    rw [div_pow,div_eq_iff (pow_ne_zero _ d0),←map_pow,de,map_pow]
    ring
  have integral : IsIntegral A x := IsIntegral.of_pow (n:=2) (by decide)
    (sq ▸ isIntegral_algebraMap (A:=K) (x:=d))
  let : IsIntegrallyClosed A := normal
  obtain ⟨a,ha⟩ := (IsIntegrallyClosed.isIntegral_iff (K:=K)).mp integral
  have h : a*d=e := inj (by rw [map_mul]; exact (eq_div_iff d0).mp ha)
  have poly : (a:k[X])*X^2 = X^3 := congrArg (fun b:A => (b:k[X])) h
  have eq : (a:k[X]) = X := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X:k[X])≠0))
    rw [poly]; ring
  have no : (a:k[X]).coeff 1=0 := a.property
  rw [eq,coeff_X_one] at no
  exact one_ne_zero no

#print axioms cusp_not_integrally_closed
end CuspModel
