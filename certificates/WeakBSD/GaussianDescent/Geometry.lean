import Algebra
import Field
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace BSDQuadratic
open WeierstrassCurve.Affine
variable {K F : Type*} [Field K] [Field F] [DecidableEq K] [DecidableEq F] [Algebra K F]
variable (E : WeierstrassCurve.Affine K) (s : F ≃ₐ[K] F)
noncomputable abbrev galPoints : (E.baseChange F).Point →ₗ[ℤ] (E.baseChange F).Point :=
  (Point.map (W':=E) s.toAlgHom).toIntLinearMap

noncomputable def fixedEquiv (h : s≠1) (deg : (Module.finrank K F).Prime) :
    (E.baseChange K).Point ≃ₗ[ℤ] plus (galPoints E s) := by
  let up := (Point.baseChange (W':=E) K F).toIntLinearMap
  let localMap := up.codRestrict (plus (galPoints E s)) (fun P =>
    (plus_iff _ _).2 (Point.map_baseChange s.toAlgHom P))
  refine LinearEquiv.ofBijective localMap ⟨?_,?_⟩
  · intro P Q hPQ
    exact Point.map_injective (W':=E) (Algebra.ofId K F) (congrArg Subtype.val hPQ)
  · rintro ⟨P,hP⟩
    have fixed := (plus_iff (galPoints E s) P).mp hP
    cases P with
    | zero => exact ⟨0,Subtype.ext rfl⟩
    | some x y valid =>
      have hxy := Point.some.inj fixed
      obtain ⟨u,hu⟩ := fixed_scalar s h deg hxy.1
      obtain ⟨v,hv⟩ := fixed_scalar s h deg hxy.2
      subst x
      subst y
      have upper : (E.baseChange F).Nonsingular ((Algebra.ofId K F) u) ((Algebra.ofId K F) v) := valid
      have lower := (E.baseChange_nonsingular (Algebra.ofId K F).injective u v).mp upper
      exact ⟨Point.some _ _ lower,Subtype.ext rfl⟩

/-- For an actual curve base-changed to a separable quadratic field extension,
the extra integral rank is the anti-fixed Mordell–Weil rank. -/
theorem rank_quadratic [Algebra.IsQuadraticExtension K F] [Algebra.IsSeparable K F]
    [Module.Finite ℤ (E.baseChange F).Point] (h : s≠1) :
    Module.finrank ℤ (E.baseChange F).Point = Module.finrank ℤ E.Point +
      Module.finrank ℤ (minus (galPoints E s)) := by
  have inv (P : (E.baseChange F).Point) : galPoints E s (galPoints E s P)=P := by
    cases P with
    | zero => rfl
    | some x y valid => change Point.some (s (s x)) (s (s y)) _ = Point.some x y _
                        simp only [twice]
  have rank := rank_split (galPoints E s) inv
  have equiv := (fixedEquiv E s h (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)).finrank_eq
  have same : E.baseChange K=E := WeierstrassCurve.map_id E
  rw [same] at equiv
  rwa [←equiv] at rank

/-- Extract both lower-field terms from a geometric quadratic twisting isomorphism.
The descent hypothesis is on the map of points, not on either rank. -/
theorem twist_rank [Algebra.IsQuadraticExtension K F] [Algebra.IsSeparable K F]
    [Module.Finite ℤ (E.baseChange F).Point] (h : s≠1) (T : WeierstrassCurve.Affine K)
    (j : (T.baseChange F).Point ≃ₗ[ℤ] (E.baseChange F).Point)
    (anti : ∀ P, j (galPoints T s P)= -galPoints E s (j P)) :
    Module.finrank ℤ (E.baseChange F).Point = Module.finrank ℤ E.Point + Module.finrank ℤ T.Point := by
  have f := (fixedEquiv T s h (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)).finrank_eq
  have eqT : T.baseChange K=T := WeierstrassCurve.map_id T
  rw [eqT] at f
  have a := (antiEquiv (galPoints T s) (galPoints E s) j anti).finrank_eq
  rw [rank_quadratic E s h,←a,←f]

#print axioms twist_rank
#print axioms fixedEquiv
#print axioms rank_quadratic
end BSDQuadratic
