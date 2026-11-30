import Twist
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

namespace FiniteTwist
open WeierstrassCurve Polynomial
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]

/-- A bijection of residue points suffices, so the short model need not be the
particular minimal model chosen by Mathlib. -/
theorem pinned_good (W : WeierstrassCurve K) (A B : (IsLocalRing.ResidueField R))
    (hg : (W.minimal R).HasGoodReduction R)
    (e : ((W.minimal R).reduction R).toAffine.Point ≃ (short A B).Point) :
    W.localPolynomial R = good (Polynomial.C (Fintype.card (IsLocalRing.ResidueField R) : ℤ))
      (Polynomial.C (trace A B)) Polynomial.X := by
  classical
  rw [WeierstrassCurve.localPolynomial, if_pos hg, Nat.card_congr e]
  simp only [good, trace, Nat.card_eq_fintype_card (α := (IsLocalRing.ResidueField R))]

theorem pinned_pair (W V : WeierstrassCurve K) (A B : (IsLocalRing.ResidueField R)) (d : (IsLocalRing.ResidueField R)ˣ)
    [(short A B).IsElliptic] [(short ((d:(IsLocalRing.ResidueField R))^2*A) ((d:(IsLocalRing.ResidueField R))^3*B)).IsElliptic]
    (odd : ringChar (IsLocalRing.ResidueField R) ≠ 2)
    (hW : (W.minimal R).HasGoodReduction R) (hV : (V.minimal R).HasGoodReduction R)
    (eW : ((W.minimal R).reduction R).toAffine.Point ≃ (short A B).Point)
    (eV : ((V.minimal R).reduction R).toAffine.Point ≃ (short ((d:(IsLocalRing.ResidueField R))^2*A) ((d:(IsLocalRing.ResidueField R))^3*B)).Point) :
    let q := Polynomial.C (Fintype.card (IsLocalRing.ResidueField R) : ℤ)
    let a := Polynomial.C (trace A B)
    let prod := W.localPolynomial R * V.localPolynomial R
    (quadraticChar (IsLocalRing.ResidueField R) (d:(IsLocalRing.ResidueField R)) = 1 → prod = (good q a X)^2) ∧
    (quadraticChar (IsLocalRing.ResidueField R) (d:(IsLocalRing.ResidueField R)) = -1 → prod = good (q^2) (a^2-2*q) (X^2)) := by
  dsimp only
  rw [pinned_good W A B hW eW, pinned_good V _ _ hV eV, twist_trace A B d odd]
  constructor
  · intro h; simp [h, pow_two]
  · intro h; simpa [h] using inert (Polynomial.C (Fintype.card (IsLocalRing.ResidueField R) : ℤ)) (Polynomial.C (trace A B)) X

#print axioms pinned_pair
end FiniteTwist
