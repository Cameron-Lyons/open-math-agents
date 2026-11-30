import GaussianDescent
import GaussianRank
import Rank34

/-! The unconditional rank of every rational congruent-number curve over the
Gaussian number field. The quadratic rank decomposition is BSDQuadratic.gaussian_rank
(GaussianDescent.lean, signed commit 5fd6490ae50f3abaf382799485b886d3baa5a237).
Finite generation is the registered Mordell–Weil theorem in JoinedMW. -/
namespace GaussianRankFamily
open WeierstrassCurve BSDTwistPointTrace
abbrev K := GaussianRank.K

theorem rank_double (n : ℚ) (hn : n ≠ 0) :
    Module.finrank ℤ ((BSDQuadratic.congruentCurve n).baseChange K).Point = 2 * Module.finrank ℤ (BSDQuadratic.congruentCurve n).Point := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨QuadraticAlgebra.finrank_eq_two _ _⟩
  let : (BSDQuadratic.congruentCurve n).IsElliptic := by
    constructor
    apply isUnit_iff_ne_zero.mpr
    change (curve n).Δ ≠ 0
    rw [delta_curve]
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero hn)
  let : IsAddFG ((BSDQuadratic.congruentCurve n).baseChange K).Point :=
    Affine.fg_point_of_numberField
  let i : K := ⟨0,1⟩
  have hi : i^2 = -1 := by ext <;> norm_num [i,pow_two] <;> rfl
  simpa only [two_mul] using BSDQuadratic.gaussian_rank n hn i hi

theorem area34 : Module.finrank ℤ ((BSDQuadratic.congruentCurve (34:ℚ)).baseChange K).Point=4 := by
  rw [rank_double 34 (by norm_num)]
  have e : BSDQuadratic.congruentCurve (34:ℚ)=Congruent34.E := by
    ext <;> norm_num [BSDQuadratic.congruentCurve,Congruent34.E]
  rw [e,Congruent34.rational_rank]

#print axioms rank_double
#print axioms area34
end GaussianRankFamily
