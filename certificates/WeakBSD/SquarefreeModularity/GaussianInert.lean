import GaussianSplit
import QuadraticHasseCount
import Mathlib.FieldTheory.Finite.GaloisField

/-! All inert Euler polynomials of the Gaussian congruent-number curve.
The only ground field below the range of quadratic_trace is handled by an
exact count on the nine elements of the quadratic algebra over ZMod 3. -/
namespace GaussianRank
open NumberField IsDedekindDomain WeierstrassCurve IsLocalRing Polynomial
open BSDLocalModelTransport BSDTwistPointTrace BSDTwistEulerLocal

private abbrev Fp2 (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

private instance gaussianFintype (p : ℕ) [Fact p.Prime] : Fintype (Fp2 p) :=
  Fintype.ofEquiv (ZMod p × ZMod p) (QuadraticAlgebra.equivProd (-1 : ZMod p) 0).symm

private theorem fp2_card (p : ℕ) [Fact p.Prime] : Fintype.card (Fp2 p) = p^2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-1 : ZMod p) 0),Fintype.card_prod,ZMod.card,pow_two]

private instance irred (p : ℕ) [Fact p.Prime] [hp : Fact (p%4=3)] :
    Fact (∀ r : ZMod p, r^2 ≠ -1+0*r) := ⟨by
  intro r h
  apply ((ZMod.exists_sq_eq_neg_one_iff (p:=p)).mp ⟨r,by simpa [pow_two] using h.symm⟩) hp.out⟩

private theorem point_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ht : (2:F)≠0) :
    Nat.card (curve (1:F)).toAffine.Point =
      (Finset.univ.filter (fun xy : F×F => xy.2^2=xy.1^3-xy.1)).card+1 := by
  let W := curve (1:F)
  have hd : W.Δ ≠ 0 := by simpa [W,delta_curve] using pow_ne_zero 6 ht
  have e : {xy : F×F // W.toAffine.Nonsingular xy.1 xy.2} ≃
      {xy : F×F // xy.2^2=xy.1^3-xy.1} := Equiv.subtypeEquivRight (fun xy => by
    rw [← W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hd,Affine.equation_iff]
    simp [W,curve,sub_eq_add_neg])
  have h := Nat.card_congr (W.toAffine.nonsingularPointEquiv.trans e.optionCongr)
  change Nat.card W.toAffine.Point = Nat.card (Option {xy : F×F // xy.2^2=xy.1^3-xy.1}) at h
  rw [Finite.card_option,Nat.card_eq_fintype_card (α:={xy : F×F // xy.2^2=xy.1^3-xy.1}),Fintype.card_subtype] at h
  exact h

private theorem nine_solutions :
    (Finset.univ.filter (fun xy : Fp2 3×Fp2 3 => xy.2^2=xy.1^3-xy.1)).card=15 := by decide

private theorem prime_trace_zero (p : ℕ) [Fact p.Prime] (hmod : p%4=3) (ht : (2:ZMod p)≠0) :
    (p:ℤ)+1-Nat.card (curve (1:ZMod p)).toAffine.Point=0 := by
  have h0 := TunnellInert.inert_trace_zero 1 (⟨p,Fact.out⟩ : Nat.Primes) hmod
  change (p:ℤ) - ((Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2^2=xy.1^3-((1:ℕ):ZMod p)^2*xy.1)).card:ℤ)=0 at h0
  simp only [Nat.cast_one,one_pow,one_mul] at h0
  rw [point_card ht,Nat.cast_add,Nat.cast_one]
  linarith

private theorem inert_trace (p : ℕ) [Fact p.Prime] [hp : Fact (p%4=3)] :
    (p:ℤ)^2+1-Nat.card (curve (1:Fp2 p)).toAffine.Point = -(2*(p:ℤ)) := by
  have hmod := hp.out
  have ht : (2:ZMod p)≠0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).trans_ne (by omega))
  have ht' : (2:Fp2 p)≠0 := by
    simpa only [map_ofNat] using ((_root_.map_ne_zero (algebraMap (ZMod p) (Fp2 p))).mpr ht)
  by_cases hsmall : p=3
  · subst p
    rw [point_card ht']
    rw [nine_solutions]
    norm_num
  have h6 : 6 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  let W := curve (1:ZMod p)
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by simpa [W,delta_curve] using pow_ne_zero 6 ht)⟩
  have h := QuadraticHasseCount.quadratic_trace (L:=Fp2 p) W
    (QuadraticAlgebra.finrank_eq_two _ _) h6
  have hw : Affine.baseChange W (Fp2 p) = curve (1:Fp2 p) := by
    change (curve (1:ZMod p)).map _ = curve _
    rw [curve_map,map_one]
  rw [hw,fp2_card,ZMod.card,Nat.cast_pow] at h
  have hW : (p:ℤ)+1-Nat.card W.toAffine.Point=0 := prime_trace_zero p hmod ht
  rw [hW] at h
  simpa using h

/-- Every inert registered polynomial is (1+pX)² at its place of norm p². -/
theorem inert_polynomial (p : ℕ) [Fact p.Prime] (hp : p%4=3) :
    (E.baseChange ((inertPlace p hp).adicCompletion K)).localPolynomial
      ((inertPlace p hp).adicCompletionIntegers K) = (1+C (p:ℤ)*X)^2 := by
  have : Fact (p%4=3) := ⟨hp⟩
  let v := inertPlace p hp
  let k := ResidueField (v.adicCompletionIntegers K)
  have hk : Nat.card k = p^2 := inert_residue_card p hp
  have : Finite k := Nat.finite_of_card_ne_zero (hk ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let : Fintype k := Fintype.ofFinite k
  let e : k ≃+* Fp2 p := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card (α:=k),hk,fp2_card])
  have ht : (2:ZMod p)≠0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).trans_ne (by omega))
  have ht' : (2:Fp2 p)≠0 := by
    simpa only [map_ofNat] using ((_root_.map_ne_zero (algebraMap (ZMod p) (Fp2 p))).mpr ht)
  rw [gaussian_polynomial v e ht',fiberPolynomial,if_pos (by
    simpa [delta_curve] using pow_ne_zero 6 ht'),Nat.card_eq_fintype_card (α:=Fp2 p),fp2_card,
    Nat.cast_pow,inert_trace p]
  simp only [map_neg,map_mul,map_ofNat,map_pow]
  ring

open ArithmeticFunction
local instance placeFact (l : HeightOneSpectrum (𝓞 ℚ)) : Fact (Nat.Prime (placePrime l:ℕ)) := ⟨(placePrime l).property⟩

/-- The change of Dirichlet index from p to p² at an inert place produces
the convolution square of the rational Euler factor. -/
theorem inert_eulerFactor (l : HeightOneSpectrum (𝓞 ℚ)) (hp : (placePrime l:ℕ)%4=3) :
    let v := inertPlace (placePrime l) hp
    (E.baseChange (v.adicCompletion K)).localEulerFactor (v.adicCompletionIntegers K) =
      (((curve (1:ℚ)).baseChange (l.adicCompletion ℚ)).localEulerFactor (l.adicCompletionIntegers ℚ))^2 := by
  let p : ℕ := placePrime l
  have : Fact p.Prime := ⟨(placePrime l).property⟩
  let v := inertPlace p hp
  have ht : (2:ZMod p)≠0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).trans_ne (by
    change p%4=3 at hp
    omega))
  have hR := registered_eq_fiber 1 squarefree_one (by decide) l
  simp only [Nat.cast_one] at hR
  change registeredPolynomial 1 l = fiberPolynomial (curve (1:ZMod p)) at hR
  rw [fiberPolynomial,if_pos (by simpa [delta_curve] using pow_ne_zero 6 ht),
    Nat.card_eq_fintype_card (α:=ZMod p),ZMod.card,prime_trace_zero p hp ht] at hR
  simp only [_root_.map_zero,zero_mul,sub_zero] at hR
  let G := (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  let B := BSDTwistLFunction.localSeries 1 l
  let T : PowerSeries ℤ := PowerSeries.X
  have hcoe : ((p:ℤ[X]):PowerSeries ℤ)=(p:PowerSeries ℤ) :=
    map_natCast Polynomial.coeToPowerSeries.ringHom p
  have hg : (1+(p:PowerSeries ℤ)*T)^2 * G = 1 := by
    dsimp only [G,localPowerSeries]
    rw [inert_polynomial p hp]
    convert PowerSeries.mul_invOfUnit _ 1 (by simp : PowerSeries.constantCoeff
      (((1+C (p:ℤ)*X)^2 : ℤ[X]):PowerSeries ℤ)=1) using 2
    simp only [T,Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,
      Polynomial.coe_X,map_natCast,hcoe]
  have hb : (1+(p:PowerSeries ℤ)*T^2) * B = 1 := by
    change _ * PowerSeries.invOfUnit ((registeredPolynomial 1 l):PowerSeries ℤ) 1 = _
    rw [hR]
    convert PowerSeries.mul_invOfUnit _ 1 (by simp : PowerSeries.constantCoeff
      (((1+C (p:ℤ)*X^2) : ℤ[X]):PowerSeries ℤ)=1) using 2
    simp only [T,Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,
      Polynomial.coe_X,map_natCast,hcoe]
  have hh := PowerSeries.HasSubst.X_pow (R:=ℤ) (n:=2) (by decide)
  let f : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := PowerSeries.substAlgHom hh
  have hT : f T = T^2 := PowerSeries.substAlgHom_X hh
  have hg' := congrArg f hg
  simp only [map_mul,map_add,map_pow,map_one,map_natCast,hT] at hg'
  change ofPowerSeries (Nat.card (ResidueField (v.adicCompletionIntegers K))) G =
    (ofPowerSeries (Nat.card (ResidueField (l.adicCompletionIntegers ℚ))) B)^2
  rw [inert_residue_card p hp,BSDTwistLFunction.residue_card,ofPowerSeries_pow p (by decide : 2≠0),← map_pow]
  apply congrArg (ofPowerSeries p)
  rw [← PowerSeries.coe_substAlgHom hh]
  change f G = B^2
  apply inv_unique (x:=(1+(p:PowerSeries ℤ)*T^2)^2) hg'
  rw [← mul_pow,hb,one_pow]

#print axioms inert_eulerFactor
#print axioms inert_polynomial
end GaussianRank
