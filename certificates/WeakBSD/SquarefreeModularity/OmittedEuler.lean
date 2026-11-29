import BSDOddSquarefreeGammaZero

/-! Finite Euler denominators in the quadratic base-change plan by @Pascallisch
(desk #522453). The imported residue-field comparison, finiteness of affine
points, and their sources are credited in the pinned BSD library.
-/

namespace OmittedEuler
open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain NumberField
open scoped Classical BigOperators Topology

section Local
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [Finite (ResidueField R)]

noncomputable def denominator (s : ℂ) :=
  ((W.localPolynomial R).map (Int.castRingHom ℂ)).eval ((Nat.card (ResidueField R) : ℂ)^(-s))

theorem entire : Differentiable ℂ (denominator R W) := by
  have hq : (Nat.card (ResidueField R) : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α:=ResidueField R)).ne'
  let P := (W.localPolynomial R).map (Int.castRingHom ℂ)
  exact P.differentiable.comp (differentiable_neg.const_cpow (.inl hq))

theorem central_ne_zero : denominator R W 1 ≠ 0 := by
  let q := Nat.card (ResidueField R)
  let n := Nat.card ((W.minimal R).reduction R).toAffine.Point
  have hq : 1 < q := Finite.one_lt_card
  have hn : 0 < n := Nat.card_pos
  have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold denominator localPolynomial
  simp only [Complex.cpow_neg_one]
  split_ifs <;> simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_one,Polynomial.map_C,Polynomial.map_X,Polynomial.eval_add,
    Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,
    Polynomial.eval_C,Polynomial.eval_X, Int.coe_castRingHom]
  · change 1-((q:ℤ)+1-(n:ℤ):ℤ)*(q:ℂ)⁻¹+((q:ℤ):ℂ)*((q:ℂ)⁻¹)^2 ≠ 0
    push_cast
    have h : 1-((q:ℂ)+1-(n:ℂ))*(q:ℂ)⁻¹+(q:ℂ)*((q:ℂ)⁻¹)^2 = (n:ℂ)/(q:ℂ) := by
      field_simp
      ring
    rw [h]
    exact div_ne_zero hnc hqc
  · intro h
    change 1 - (q:ℂ)⁻¹ = 0 at h
    have hc : (q:ℂ) = 1 := inv_eq_one.mp (sub_eq_zero.mp h).symm
    exact (by omega : q ≠ 1) (by exact_mod_cast hc)
  · intro h
    change 1 + (q:ℂ)⁻¹ = 0 at h
    have hi : (q:ℂ)⁻¹ = -1 := by linear_combination h
    have he : (q:ℂ) = -1 := by simpa using congrArg Inv.inv hi
    have hc : (q:ℂ)+1=0 := by rw [he]; norm_num
    have h' : q+1=0 := by exact_mod_cast hc
    omega
  · exact one_ne_zero

end Local

variable {K : Type*} [Field K] [NumberField K]
noncomputable def finiteDenominator (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : ℂ) := ∏ v ∈ S, denominator (v.adicCompletionIntegers K) (E.baseChange (v.adicCompletion K)) s

theorem finite_entire (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Differentiable ℂ (finiteDenominator E S) := by
  let (v : HeightOneSpectrum (𝓞 K)) : Finite (ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  exact Differentiable.fun_finsetProd (u:=S) (f:=fun v =>
    denominator (v.adicCompletionIntegers K) (E.baseChange (v.adicCompletion K))) (fun v _ => entire (v.adicCompletionIntegers K) (E.baseChange (v.adicCompletion K)))

private theorem finite_meromorphic (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Meromorphic (finiteDenominator E S) := fun z => ((finite_entire E S).analyticAt z).meromorphicAt

theorem finite_unit (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    AnalyticAt ℂ (finiteDenominator E S) 1 ∧ finiteDenominator E S 1 ≠ 0 := by
  let (v : HeightOneSpectrum (𝓞 K)) : Finite (ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  constructor
  · exact (finite_entire E S).analyticAt _
  · exact Finset.prod_ne_zero_iff.mpr (fun v _ => central_ne_zero (v.adicCompletionIntegers K) (E.baseChange (v.adicCompletion K)))

theorem order_omit (E : WeierstrassCurve K) (S : Finset (HeightOneSpectrum (𝓞 K))) (F : ℂ → ℂ) :
    meromorphicOrderAt (finiteDenominator E S * F) 1 = meromorphicOrderAt F 1 :=
  meromorphicOrderAt_mul_of_ne_zero (finite_unit E S).1 (finite_unit E S).2

/-- Two globally meromorphic functions agreeing on the convergence half-plane
have the same germ on a punctured neighbourhood of the center. -/
private theorem germ_of_halfplane {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (eqn : ∀ z : ℂ, 3/2 < z.re → f z = g z) : f =ᶠ[𝓝[≠] 1] g := by
  have h2 : meromorphicOrderAt (f-g) 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3/2)).mem_nhds
      (by norm_num)) fun z hz => sub_eq_zero.2 (eqn z hz)
  have h1 : meromorphicOrderAt (f-g) 1 = ⊤ := not_not.1 fun hn =>
    (hf.sub hg).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨1,hn⟩ 2 h2
  exact (meromorphicOrderAt_eq_top_iff.1 h1).mono fun z hz => sub_eq_zero.1 hz

/-- An identity of incomplete registered L-series on their convergence
half-plane implies addition of the central orders of the full continuations.
The three independently chosen sets may contain good, multiplicative and
additive primes. -/
theorem order_add_of_incomplete_identity {K' : Type*} [Field K'] [NumberField K']
    (C : WeierstrassCurve K') (E T : WeierstrassCurve K)
    (U : Finset (HeightOneSpectrum (𝓞 K'))) (S V : Finset (HeightOneSpectrum (𝓞 K)))
    {LC LE LT : ℂ → ℂ} (hc : HasseWeil.HasMeromorphicContinuation C LC)
    (he : HasseWeil.HasMeromorphicContinuation E LE) (ht : HasseWeil.HasMeromorphicContinuation T LT)
    (comparison : ∀ z : ℂ, 3/2 < z.re →
      finiteDenominator C U z * C.LSeries z =
        (finiteDenominator E S z * E.LSeries z) * (finiteDenominator T V z * T.LSeries z)) :
    meromorphicOrderAt LC 1 = meromorphicOrderAt LE 1 + meromorphicOrderAt LT 1 := by
  have mc := (finite_meromorphic C U).mul hc.1
  have me := (finite_meromorphic E S).mul he.1
  have mt := (finite_meromorphic T V).mul ht.1
  have eqn := germ_of_halfplane mc (me.mul mt) (by
    intro z hz
    simpa only [Pi.mul_apply,hc.2 z hz,he.2 z hz,ht.2 z hz] using comparison z hz)
  have ord := meromorphicOrderAt_congr eqn
  rwa [meromorphicOrderAt_mul (me 1) (mt 1),order_omit,order_omit,order_omit] at ord

#print axioms order_add_of_incomplete_identity

#print axioms central_ne_zero
#print axioms finite_unit
#print axioms order_omit
end OmittedEuler
