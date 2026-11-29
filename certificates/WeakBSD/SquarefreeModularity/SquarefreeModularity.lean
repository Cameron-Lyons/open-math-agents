import BSDOddSquarefreeGammaZero
import DyadicMinimal

/-!
# Modularity of the even squarefree congruent-number twists

The local-to-global comparison and the modular form construction below are
adapted from @kaleidoKurt, BSDOddSquarefreeGammaZero.lean at commit
41af13b00ec720da33bd9d195d098df1bb8b8815. The base eta-form, arithmetic,
transformation law and convergence theorems are credited in that source.
The new input handles the dyadic minimality boundary for even squarefree q.
-/

namespace CongruentDyadic
open WeierstrassCurve Polynomial IsDedekindDomain HeightOneSpectrum IsLocalRing
open BSDLocalModelTransport BSDTwistPointTrace BSDTwistEulerLocal
open scoped WithZero Classical
noncomputable section

section DVR
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- If 2 and q both have order one, the displayed model has invariant orders
(12,6). The impossibility of order two for integral c₄ forces minimality. -/
theorem even_local_polynomial (q : ℕ) [CharZero K] (hq : q ≠ 0)
    (h2 : Irreducible (2:R)) (hq' : Irreducible (q:R)) (h3 : IsUnit (3:R)) :
    (curve (q:K)).localPolynomial R = fiberPolynomial (curve (q:ResidueField R)) := by

  let W := curve (q:K)
  let M := curve (q:R)
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hmap : M⁄K = W := by rw [baseChange,curve_map]; simp [W]
  let : IsIntegral R W := ⟨M,hmap.symm⟩
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    change (curve (q:K)).Δ ≠ 0; rw [delta_curve]; exact pow_ne_zero _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hq)))⟩


  have val_irred (x : R) (hx : Irreducible x) :
      v (algebraMap R K x) = WithZero.exp (-1:ℤ) := by
    rw [show v (algebraMap R K x) = (IsDiscreteValuationRing.maximalIdeal R).intValuation x from
      valuation_of_algebraMap _ _, intValuation_singleton _ hx.ne_zero hx.maximalIdeal_eq]
  have hv2 : v (2:K) = WithZero.exp (-1:ℤ) := by simpa only [map_ofNat] using val_irred _ h2
  have hvq : v (q:K) = WithZero.exp (-1:ℤ) := by simpa using val_irred _ hq'
  have hv3 : v (3:K) = 1 := by
    have hu : v (algebraMap R K 3) = 1 := (valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr h3)
    simpa only [map_ofNat] using hu
  let : IsMinimal R W := minimal_of_orders R W hv2 (by
    change v (curve (q:K)).Δ = _
    rw [delta_curve,map_pow,map_mul,hv2,hvq,←WithZero.exp_add,←WithZero.exp_nsmul]
    rfl) (by
    change v (curve (q:K)).c₄ = _
    rw [c4_curve,show (48:K) = 2^4*3 by norm_num,map_mul,map_mul,map_pow,map_pow,hv2,hvq,hv3,
      mul_one,←WithZero.exp_nsmul,←WithZero.exp_nsmul,←WithZero.exp_add]
    rfl)

  have hred : W.reduction R = curve (q:ResidueField R) := by
    have hi : W.integralModel R = M := by
      apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      exact (baseChange_integralModel_eq R W).trans hmap.symm
    rw [reduction,hi,show M = curve (q:R) from rfl,curve_map,map_natCast]
  let J := (W.exists_isMinimal R).choose
  have hJ : J • W = W.minimal R := rfl
  obtain ⟨C,hC⟩ := minimal_change_lifts R J hJ
  change W.localPolynomial R = _
  rw [localPolynomial_eq_fiber,reduction_change R C (by rw [hC,hJ]),fiberPolynomial_change,hred]

end DVR
open NumberField
local instance primeFact (l : Nat.Primes) : Fact (Nat.Prime (l:ℕ)) := ⟨l.property⟩

theorem all_registered_fiber (q : ℕ) (hsq : Squarefree q)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    registeredPolynomial q v = fiberPolynomial (curve (q:ZMod (placePrime v))) := by
  let l := placePrime v
  let R := v.adicCompletionIntegers ℚ
  let k := v.adicCompletion ℚ
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  let r : R ≃+* ℤ_[l] := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  let e : ResidueField R ≃+* ZMod l := (ResidueField.mapEquiv r).trans PadicInt.residueField
  have hi : Irreducible (l:R) := (MulEquiv.irreducible_iff r).mp
    (by rw [map_natCast]; exact PadicInt.irreducible_p)
  have hu (n : ℕ) (hn : ¬(l:ℕ) ∣ n) : IsUnit (n:R) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    apply fun h ↦ (show (n:ZMod l) ≠ 0 by simpa [ZMod.natCast_eq_zero_iff] using hn) ?_
    simpa only [map_natCast, map_zero] using congrArg e h
  have hu₂ (h : (l:ℕ) ≠ 2) : IsUnit (2:R) := by
    have hh : ¬(l:ℕ) ∣ 2 := by
      intro hh
      exact h ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left l.property.ne_one)
    simpa using hu 2 hh
  have hqirr (hdiv : (l:ℕ) ∣ q) : Irreducible (q:R) := by
    obtain ⟨t,ht⟩ := hdiv
    have hu' : ¬(l:ℕ) ∣ t := by
      intro hd
      apply (Nat.squarefree_iff_prime_squarefree.mp hsq (l:ℕ) l.property)
      rw [ht]
      exact Nat.mul_dvd_mul_left _ hd
    rw [ht,Nat.cast_mul]
    exact (irreducible_mul_isUnit (hu t hu')).mpr hi
  have hlocal : (curve (q:k)).localPolynomial R = fiberPolynomial (curve (q:ResidueField R)) := by
    by_cases h : (l:ℕ) = 2
    · have h₂ : Irreducible (2:R) := by simpa only [h, Nat.cast_ofNat] using hi
      by_cases hd : (l:ℕ) ∣ q
      · apply even_local_polynomial R q hsq.ne_zero h₂ (hqirr hd)
        simpa using hu 3 (by rw [h]; decide)
      · exact localPolynomial_curve R q hsq.ne_zero (Or.inr ((irreducible_mul_isUnit (hu q hd)).mpr h₂))
    apply localPolynomial_curve R q hsq.ne_zero
    by_cases hdiv : (l:ℕ) ∣ q
    · exact Or.inr ((irreducible_isUnit_mul (hu₂ h)).mpr (hqirr hdiv))
    · exact Or.inl ((hu₂ h).mul (hu q hdiv))
  unfold registeredPolynomial
  rw [baseChange,curve_map,map_natCast]
  refine hlocal.trans ?_
  exact (fiberPolynomial_map _ e).symm.trans (congrArg fiberPolynomial ((curve_map e.toRingHom _).trans (congrArg curve (map_natCast e.toRingHom q))))

theorem all_registered_twist (q : ℕ) (hq : Squarefree q)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    registeredPolynomial q v = (registeredPolynomial 1 v).comp (C (legendreSym (placePrime v) q)*X) := by
  let l := placePrime v
  rw [all_registered_fiber q hq, registered_eq_fiber 1 squarefree_one (by decide)]
  change fiberPolynomial (curve (q:ZMod l)) = (fiberPolynomial (curve ((1:ℕ):ZMod l))).comp (C (legendreSym l q)*X)
  by_cases h2 : (l:ℕ)=2
  · rw [fiber_bad l q (Or.inl h2),fiber_bad l 1 (Or.inl h2),one_comp]
  rw [fiber_good l 1 h2 l.property.not_dvd_one]
  have hone : legendreSym l (1:ℕ)=1 := by simp
  rw [hone,one_mul]
  by_cases hq' : (l:ℕ) ∣ q
  · have hzero : legendreSym l q=0 := (legendreSym.eq_zero_iff l _).mpr (by
      exact_mod_cast (ZMod.natCast_eq_zero_iff q l).mpr hq')
    rw [fiber_bad l q (Or.inr hq'),hzero]
    simp
  · rw [fiber_good l q h2 hq']
    have hs : legendreSym l q ^ 2 = 1 := legendreSym.sq_one l (by
      exact_mod_cast (show (q:ZMod l) ≠ 0 by simpa [ZMod.natCast_eq_zero_iff] using hq'))
    simp only [add_comp,sub_comp,mul_comp,one_comp,C_comp,X_comp,pow_comp,mul_pow,← map_pow,hs,map_one,one_mul,map_mul]
    ring

open BSDTwistLFunction ArithmeticFunction Filter
open scoped BigOperators

private theorem rescale_poly (a : ℤ) (P : ℤ[X]) :
    ((P.comp (C a * X) : ℤ[X]) : PowerSeries ℤ) = PowerSeries.rescale a (P : PowerSeries ℤ) := by
  have hc (b : ℤ) : PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
    have hb : PowerSeries.C b = (b:PowerSeries ℤ) := map_intCast PowerSeries.C b
    rw [hb,map_intCast]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [add_comp,coe_add,map_add,hP,hQ]
  | monomial n b => simp only [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,Polynomial.coe_mul,
      coe_C,coe_X,coe_pow,map_mul,map_pow,hc,PowerSeries.rescale_X]

private theorem constant_polynomial (q : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    PowerSeries.constantCoeff (registeredPolynomial q v : PowerSeries ℤ) = 1 := by
  unfold registeredPolynomial localPolynomial
  split_ifs <;> simp

theorem all_localSeries_twist (q : ℕ) (hq : Squarefree q) (v : HeightOneSpectrum (𝓞 ℚ)) :
    localSeries q v = PowerSeries.rescale (legendreSym (placePrime v) q) (localSeries 1 v) := by
  let χ := legendreSym (placePrime v) q
  let P := (registeredPolynomial 1 v : PowerSeries ℤ)
  let Q := (registeredPolynomial q v : PowerSeries ℤ)
  have hpoly : Q = PowerSeries.rescale χ P := by
    dsimp [Q,P,χ]; rw [all_registered_twist q hq v,rescale_poly]
  apply inv_unique (x:=Q)
  · exact PowerSeries.mul_invOfUnit Q 1 (constant_polynomial q v)
  · have h1 : P * localSeries 1 v = 1 := PowerSeries.mul_invOfUnit P 1 (constant_polynomial 1 v)
    rw [hpoly,←map_mul,h1,map_one]

theorem all_local_coeff_twist (q : ℕ) (hq : Squarefree q) (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    PowerSeries.coeff k (localSeries q v) =
      legendreSym (placePrime v) q ^ k * PowerSeries.coeff k (localSeries 1 v) := by
  rw [all_localSeries_twist q hq,PowerSeries.coeff_rescale]

theorem all_local_factor_twist (q : ℕ) (hq : Squarefree q) (v : HeightOneSpectrum (𝓞 ℚ)) :
    ofPowerSeries (placePrime v) (localSeries q v) =
      twist q (ofPowerSeries (placePrime v) (localSeries 1 v)) := by
  ext n
  let l := placePrime v
  have hl : 1 < (l:ℕ) := l.property.one_lt
  change ofPowerSeries l (localSeries q v) n = jacobiSym q n * ofPowerSeries l (localSeries 1 v) n
  by_cases hn : ∃ k : ℕ, (l:ℕ)^k=n
  · obtain ⟨k,rfl⟩ := hn
    rw [ofPowerSeries_apply_pow hl,ofPowerSeries_apply_pow hl,jacobiSym.pow_right,
      ←jacobiSym.legendreSym.to_jacobiSym (l:ℕ) q,all_local_coeff_twist q hq]
  · simp only [ofPowerSeries_apply hl,Function.extend_apply' _ _ _ hn,Pi.zero_apply,mul_zero]

private theorem convergence (q n : ℕ) :
    ∀ᶠ s : Finset (HeightOneSpectrum (𝓞 ℚ)) in atTop,
      (∏ v ∈ s, ofPowerSeries (placePrime v) (localSeries q v)) n = (curve (q:ℚ)).LFunction n := by
  let u (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ := placePrime v
  have hu : Function.Injective u := fun a b h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  let : Northcott u := ⟨fun n ↦ (Set.finite_Iic n).preimage hu.injOn⟩
  have h := tendsTo_eulerProduct_ofPowerSeries u (localSeries q)
    (fun v ↦ PowerSeries.constantCoeff_invOfUnit _ 1) n
  change ∀ᶠ s in atTop, _ = eulerProduct _ n
  simpa only [LFunction,localEulerFactor,residue_card,u] using h

/-- Every registered Dirichlet coefficient on the entire squarefree family:
a_n(E_q) = (q/n) a_n(E_1). -/
theorem all_lfunction_coeff_twist (q : ℕ) (hq : Squarefree q) (n : ℕ) :
    (curve (q:ℚ)).LFunction n = jacobiSym q n * (curve (1:ℚ)).LFunction n := by
  obtain ⟨s,hs,ht⟩ := ((convergence q n).and (convergence 1 n)).exists
  rw [← hs,show (curve (1:ℚ)).LFunction n = _ from (by simpa using ht.symm)]
  simp_rw [all_local_factor_twist q hq,← map_prod]
  rfl

open BSDTwistCuspFamily BSDTwistBaseCoefficients
open BSDGammaZeroTwist UpperHalfPlane CongruenceSubgroup MatrixGroups

theorem squarefree_modularity (q : ℕ) (hq : Squarefree q) :
    ∃ G : CuspForm (Gamma0 (32*(4*q)^2)) 2,
      (∀ n : ℕ, (qExpansion 1 G).coeff n = ((curve (q:ℚ)).LFunction n : ℂ)) ∧
      (qExpansion 1 G).coeff 1 = 1 ∧
      ∀ a b : ℕ, a.Coprime b → (qExpansion 1 G).coeff (a*b) =
        (qExpansion 1 G).coeff a * (qExpansion 1 G).coeff b := by
  let : NeZero (4*q) := ⟨Nat.mul_ne_zero (by decide) hq.ne_zero⟩
  obtain ⟨F,_,hF⟩ := BSDEtaLevel32.base_eta_level32
  obtain ⟨G,hG⟩ := jacobi_twist q F
  have hcoeff (n : ℕ) : (qExpansion 1 G).coeff n =
      (jacobiWeight q n : ℂ) * (base n : ℂ) := (hG n).trans (by rw [hF])
  refine ⟨G,fun n => ?_,?_,fun a b hab => ?_⟩
  · rw [hcoeff,all_lfunction_coeff_twist q hq,Int.cast_mul]
    by_cases hn : Odd n
    · simp [jacobiWeight,hn,base]
    · have hz : base n = 0 := (base_coeff n).symm.trans (eta_even n (Nat.not_odd_iff_even.mp hn))
      change (jacobiWeight q n : ℂ) * (base n : ℂ) = (jacobiSym q n : ℂ) * (base n : ℂ)
      rw [hz]
      simp
  · rw [hcoeff,base_mult.map_one]
    simp [jacobiWeight]
  · rw [hcoeff,hcoeff,hcoeff,jacobiWeight_mul,base_mult.map_mul_of_coprime hab]
    push_cast
    ring

theorem short_model_witness (q : ℕ) (hq : Squarefree q) :
    let E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-(q:ℚ)^2,0⟩
    ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (Gamma0 N) 2,
      (qExpansion 1 f).coeff 1 = 1 ∧
      (∀ a b : ℕ, a.Coprime b → (qExpansion 1 f).coeff (a*b) =
        (qExpansion 1 f).coeff a * (qExpansion 1 f).coeff b) ∧
      ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
        (qExpansion 1 f).coeff (p^k) = (E.LFunction (p^k) : ℂ) := by
  obtain ⟨G,hall,h1,hmul⟩ := squarefree_modularity q hq
  refine ⟨32*(4*q)^2,by have := hq.ne_zero; positivity,G,h1,hmul,?_⟩
  exact fun p _ k _ => hall (p^k)

/-- Entire continuation of the registered L-series, including the even twists. -/
theorem squarefree_continuation (q : ℕ) (hq : Squarefree q) :
    ∃ L, HasseWeil.HasAnalyticContinuation (curve (q:ℚ)) L := by
  let : NeZero (32*(4*q)^2) := ⟨by have := hq.ne_zero; positivity⟩
  obtain ⟨G,hG,_,_⟩ := squarefree_modularity q hq
  exact ⟨_,BSDTwistContinuation.continuation_of_coefficients _ (strictWidthInfty_Gamma0 _) G hG⟩

/-- Entire continuation for the rational rank-two curve y²=x³−1156x. -/
theorem curve34_continuation :
    ∃ L, HasseWeil.HasAnalyticContinuation (⟨0,0,0,-1156,0⟩ : WeierstrassCurve ℚ) L := by
  have e : curve ((34:ℕ):ℚ) = (⟨0,0,0,-1156,0⟩ : WeierstrassCurve ℚ) := by
    ext <;> norm_num [curve]
  rw [← e]
  exact squarefree_continuation 34 (by decide +kernel)

#print axioms curve34_continuation
#print axioms all_registered_fiber
#print axioms squarefree_modularity
#print axioms short_model_witness
#print axioms squarefree_continuation
end
end CongruentDyadic
