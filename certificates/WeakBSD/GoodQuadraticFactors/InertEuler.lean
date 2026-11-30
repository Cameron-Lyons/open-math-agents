import SmallFields
import Twist
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.RingTheory.PowerSeries.Expand

/-! The quadratic trace relation yields the inert good Euler identity in the
arithmetic-function ring used by Mathlib's global Hasse--Weil L-function. -/
namespace InertEuler
open WeierstrassCurve ArithmeticFunction
noncomputable section
variable {k l : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field l] [Fintype l] [DecidableEq l] [Algebra k l]

def a (E : Affine k) : ℤ := Fintype.card k + 1 - (Nat.card E.Point : ℤ)
def D (q t : ℤ) : PowerSeries ℤ :=
  1 - PowerSeries.C t * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2
def S (q t : ℤ) := PowerSeries.invOfUnit (D q t) 1
def factor (E : Affine k) : ArithmeticFunction ℤ := ofPowerSeries (Fintype.card k) (S (Fintype.card k) (a E))

private theorem invD (q t : ℤ) : D q t * S q t = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp [D])

theorem series_pair (q t : ℤ) : S q t * S q (-t) =
    PowerSeries.expand 2 (by decide) (S (q^2) (t^2-2*q)) := by
  let ex := PowerSeries.expand (R:=ℤ) 2 (by decide)
  have den : D q t * D q (-t) = ex (D (q^2) (t^2-2*q)) := by
    simp [D,ex,PowerSeries.expand_X,map_ofNat]
    ring
  have left : (S q t * S q (-t)) * (D q t * D q (-t)) = 1 := by
    calc
      _ = (D q t * S q t)*(D q (-t)*S q (-t)) := by ac_rfl
      _ = 1 := by rw [invD,invD,one_mul]
  have right : (D q t * D q (-t)) * ex (S (q^2) (t^2-2*q)) = 1 := by
    rw [den,←map_mul,invD,map_one]
  exact left_inv_eq_right_inv left right

theorem inert_factor (E T : Affine k) [E.IsElliptic] (deg : Module.finrank k l = 2)
    (tw : a T = -a E) :
    factor E * factor T = factor (E.baseChange l) := by
  have hq : Fintype.card l = Fintype.card k ^ 2 := by
    rw [Module.card_eq_pow_finrank (K:=k) (V:=l),deg]
  have htr : a (E.baseChange l) = (a E)^2 - 2*(Fintype.card k : ℤ) :=
    AllQuadraticTraces.quadratic_trace E deg
  simp only [factor,htr,tw,hq,Nat.cast_pow,← map_mul]
  rw [series_pair,ofPowerSeries_pow _ (by decide : 2 ≠ 0),PowerSeries.expand_apply]

theorem nonsquare_twist (A B : k) (d : kˣ)
    [(FiniteTwist.short A B).IsElliptic] [(FiniteTwist.short ((d:k)^2*A) ((d:k)^3*B)).IsElliptic]
    (odd : ringChar k ≠ 2) (hd : ¬IsSquare (d:k)) (deg : Module.finrank k l = 2) :
    factor (FiniteTwist.short A B) * factor (FiniteTwist.short ((d:k)^2*A) ((d:k)^3*B)) =
      factor ((FiniteTwist.short A B).baseChange l) := by
  apply inert_factor _ _ deg
  change FiniteTwist.trace _ _ = -FiniteTwist.trace A B
  rw [FiniteTwist.twist_trace A B d odd,quadraticChar_neg_one_iff_not_isSquare.mpr hd]
  ring

section LocalField
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]

omit [DecidableEq (IsLocalRing.ResidueField R)] in
/-- The genuine localEulerFactor equals the finite-residue point-count
formula at a good place, also for residue characteristic two. -/
theorem registered (W : WeierstrassCurve K) (E : Affine (IsLocalRing.ResidueField R))
    (hg : (W.minimal R).HasGoodReduction R)
    (e : ((W.minimal R).reduction R).toAffine.Point ≃ E.Point) :
    W.localEulerFactor R = factor E := by
  classical
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  rw [if_pos hg, Nat.card_congr e,Nat.card_eq_fintype_card (α := IsLocalRing.ResidueField R)]
  simp only [factor,S,D,a,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_mul,
    Polynomial.coe_pow,Polynomial.coe_C,Polynomial.coe_one,Polynomial.coe_X]
variable {S M : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field M] [Algebra S M] [IsFractionRing S M]
  [Fintype (IsLocalRing.ResidueField S)] [DecidableEq (IsLocalRing.ResidueField S)]
  [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)]

/-- At a good inert pair, the product of the two actual downstairs
arithmetic local factors is the actual upstairs arithmetic local factor. -/
theorem registered_inert (W V : WeierstrassCurve K) (U : WeierstrassCurve M)
    (E T : Affine (IsLocalRing.ResidueField R)) [E.IsElliptic]
    (deg : Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) = 2)
    (hW : (W.minimal R).HasGoodReduction R) (hV : (V.minimal R).HasGoodReduction R)
    (hU : (U.minimal S).HasGoodReduction S)
    (eW : ((W.minimal R).reduction R).toAffine.Point ≃ E.Point)
    (eV : ((V.minimal R).reduction R).toAffine.Point ≃ T.Point)
    (eU : ((U.minimal S).reduction S).toAffine.Point ≃ (E.baseChange (IsLocalRing.ResidueField S)).Point)
    (tw : a T = -a E) :
    W.localEulerFactor R * V.localEulerFactor R = U.localEulerFactor S := by
  rw [registered W E hW eW, registered V T hV eV, registered U _ hU eU]
  exact inert_factor E T deg tw
end LocalField
#print axioms registered_inert
#print axioms inert_factor
#print axioms nonsquare_twist
end
end InertEuler
