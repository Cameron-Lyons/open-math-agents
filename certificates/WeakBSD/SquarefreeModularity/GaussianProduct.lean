import GaussianInert
import GaussianDyadic
import GaussianComparison

/-! Group the registered finite Euler products by rational residue
characteristic. Multiplying by the dyadic Euler denominator removes the
single ramified factor before taking the coefficientwise limit. -/
namespace GaussianRank
open NumberField WeierstrassCurve IsDedekindDomain IsLocalRing ArithmeticFunction
open BSDTwistPointTrace BSDTwistEulerLocal BSDTwistLFunction Filter
open scoped Classical BigOperators
noncomputable section

private abbrev V := HeightOneSpectrum (𝓞 K)
private abbrev U := HeightOneSpectrum (𝓞 ℚ)
private abbrev A := ArithmeticFunction ℤ
private abbrev fac {k : Type} [Field k] [NumberField k] (W : WeierstrassCurve k)
    (v : HeightOneSpectrum (𝓞 k)) : A := (W.baseChange (v.adicCompletion k)).localEulerFactor (v.adicCompletionIntegers k)
private abbrev rat := fac (curve (1:ℚ))
private abbrev gauss := fac E

private def below (v : V) : U :=
  Rat.HeightOneSpectrum.primesEquiv.symm
    ⟨ringChar ((𝓞 K) ⧸ v.asIdeal),CharP.char_is_prime ((𝓞 K) ⧸ v.asIdeal) _⟩

private theorem below_iff (v : V) (l : U) : below v=l ↔ ((placePrime l:ℕ):𝓞 K) ∈ v.asIdeal := by
  let F := (𝓞 K) ⧸ v.asIdeal
  have hc : (ringChar F).Prime := CharP.char_is_prime F _
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff F (ringChar F),
    Nat.prime_dvd_prime_iff_eq hc (placePrime l).property]
  exact Rat.HeightOneSpectrum.primesEquiv.symm_apply_eq.trans Subtype.ext_iff

private def twoPlace : U := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2,Nat.prime_two⟩

private theorem above_two (l : U) : l=twoPlace ↔ (placePrime l:ℕ)=2 := by
  let eqv := Rat.HeightOneSpectrum.primesEquiv (R:=𝓞 ℚ)
  change l=eqv.symm (⟨2,Nat.prime_two⟩:Nat.Primes) ↔ _
  exact eqv.eq_symm_apply.trans Subtype.ext_iff

local instance rationalPlaceFact (l : U) : Fact (Nat.Prime (placePrime l:ℕ)) := ⟨(placePrime l).property⟩

private theorem rat_two : rat twoPlace=1 := by
  have h := registered_eq_fiber 1 squarefree_one (by decide) twoPlace
  have hp : (placePrime twoPlace:ℕ)=2 := (above_two _).mp rfl
  rw [fiber_bad _ 1 (Or.inl hp)] at h
  change ofPowerSeries _ (PowerSeries.invOfUnit ((registeredPolynomial 1 twoPlace):PowerSeries ℤ) 1)=1
  rw [h,Polynomial.coe_one]
  have hu : PowerSeries.invOfUnit (1:PowerSeries ℤ) 1=1 := by
    simpa using PowerSeries.invOfUnit_mul (1:PowerSeries ℤ) 1 (by simp)
  rw [hu,map_one]

private theorem block_exists (l : U) : ∃ t : Finset V,
    (∀ v, v∈t ↔ below v=l) ∧
      (∏ v ∈ t,gauss v) = if l=twoPlace then gauss dyadicPlace else (rat l)^2 := by
  let p : ℕ := placePrime l
  have hp : p.Prime := (placePrime l).property
  have : Fact p.Prime := ⟨hp⟩
  by_cases hl : l=twoPlace
  · have h2 : p=2 := (above_two l).mp hl
    refine ⟨{dyadicPlace},?_,by simp [hl]⟩
    intro v
    rw [Finset.mem_singleton,below_iff]
    change v=dyadicPlace ↔ (p:𝓞 K) ∈ v.asIdeal
    rw [h2]
    exact (dyadic_unique v).symm
  have hp2 : p≠2 := fun h => hl ((above_two l).mpr h)
  by_cases hs : p%4=1
  · obtain ⟨v,w,hvw,H,_,_⟩ := split_places hs
    refine ⟨{v,w},fun u => by simpa [below_iff] using (H u).symm,?_⟩
    have hv := split_eulerFactor l hs v ((H v).mpr (Or.inl rfl))
    have hw := split_eulerFactor l hs w ((H w).mpr (Or.inr rfl))
    simp only [Finset.prod_insert (show v ∉ ({w}:Finset V) by simpa using hvw),Finset.prod_singleton,if_neg hl]
    change gauss v * gauss w = (rat l)^2
    rw [show gauss v=rat l from hv,show gauss w=rat l from hw,pow_two]
  have hi : p%4=3 := by have := hp.eq_two_or_odd; omega
  let v := inertPlace p hi
  have hv : (p:𝓞 K) ∈ v.asIdeal := Ideal.mem_span_singleton_self _
  refine ⟨{v},?_,by simpa only [Finset.prod_singleton,if_neg hl] using inert_eulerFactor l hi⟩
  intro u
  rw [Finset.mem_singleton,below_iff]
  exact ⟨fun h => h ▸ hv, inert_unique p hi u⟩

private def block (l : U) : Finset V := (block_exists l).choose
private theorem mem_block (l : U) (v : V) : v∈block l ↔ below v=l := (block_exists l).choose_spec.1 v
private theorem prod_block (l : U) :
    (∏ v∈block l,gauss v) = if l=twoPlace then gauss dyadicPlace else (rat l)^2 :=
  (block_exists l).choose_spec.2

abbrev dyadicPolynomial : Polynomial ℤ :=
  (E.baseChange (dyadicPlace.adicCompletion K)).localPolynomial (dyadicPlace.adicCompletionIntegers K)

noncomputable def dyadicDen : ArithmeticFunction ℤ := ofPowerSeries 2 (dyadicPolynomial:PowerSeries ℤ)

private theorem cancel_dyadic : dyadicDen * gauss dyadicPlace = 1 := by
  change ofPowerSeries 2 _ * ofPowerSeries _ (PowerSeries.invOfUnit (dyadicPolynomial:PowerSeries ℤ) 1)=1
  rw [dyadic_residue_card,← map_mul,PowerSeries.mul_invOfUnit _ 1,map_one]
  unfold dyadicPolynomial localPolynomial
  split_ifs <;> simp

private theorem stable_mul {ι : Type*} {L : Filter ι} (f g : ι → A) (a b : A)
    (hf : ∀ n, ∀ᶠ i in L, f i n=a n) (hg : ∀ n, ∀ᶠ i in L, g i n=b n) (n : ℕ) :
    ∀ᶠ i in L, (f i*g i) n=(a*b) n := by
  have h := (eventually_all_finset n.divisorsAntidiagonal).mpr
    (fun d _ => (hf d.1).and (hg d.2))
  filter_upwards [h] with i hi
  simp only [ArithmeticFunction.mul_apply]
  exact Finset.sum_congr rfl fun d hd => congrArg₂ (· * ·) (hi d hd).1 (hi d hd).2

private theorem stable_fac {k : Type} [Field k] [NumberField k] (W : WeierstrassCurve k) (n : ℕ) :
    ∀ᶠ t : Finset (HeightOneSpectrum (𝓞 k)) in atTop, (∏ v ∈ t,fac W v) n = W.LFunction n := by
  let q (v : HeightOneSpectrum (𝓞 k)) := Nat.card (ResidueField (v.adicCompletionIntegers k))
  let G (v : HeightOneSpectrum (𝓞 k)) := (W.baseChange (v.adicCompletion k)).localPowerSeries (v.adicCompletionIntegers k)
  have : Northcott q := BSDResearch.local_card_northcott (K:=k)
  exact tendsTo_eulerProduct_ofPowerSeries q G (fun v => PowerSeries.constantCoeff_invOfUnit _ 1) n

private theorem finite_cancel (t : Finset U) (ht : twoPlace ∈ t) :
    dyadicDen*(∏ v∈t.biUnion block,gauss v)=(∏ l∈t,rat l)^2 := by
  rw [Finset.prod_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr (fun v hi hj =>
    hij (((mem_block i v).mp hi).symm.trans ((mem_block j v).mp hj))))]
  simp_rw [prod_block]
  rw [← Finset.mul_prod_erase t _ ht,← Finset.mul_prod_erase t rat ht,rat_two,one_mul,if_pos rfl,
    ← mul_assoc,cancel_dyadic,one_mul,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1

theorem incomplete_coefficients :
    dyadicDen * E.LFunction = (curve (1:ℚ)).LFunction^2 := by
  ext n
  have hG (m : ℕ) : ∀ᶠ t : Finset U in atTop,
      (∏ v ∈ t.biUnion block,gauss v) m = E.LFunction m := by
    obtain ⟨s,hs⟩ := eventually_atTop.mp (stable_fac E m)
    filter_upwards [eventually_ge_atTop (s.image below)] with t ht
    apply hs
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨below v,ht (Finset.mem_image_of_mem _ hv),(mem_block _ _).mpr rfl⟩
  have hg := stable_mul (fun _ : Finset U => dyadicDen) _ dyadicDen E.LFunction
    (fun _ => .of_forall fun _ => rfl) hG n
  have hr := stable_mul _ _ _ _ (stable_fac (curve (1:ℚ))) (stable_fac (curve (1:ℚ))) n
  obtain ⟨t,ht,hg',hr'⟩ := ((eventually_ge_atTop ({twoPlace}:Finset U)).and (hg.and hr)).exists
  rw [← hg',finite_cancel t (ht (Finset.mem_singleton_self _)),pow_two,hr',pow_two]

#print axioms incomplete_coefficients
end
end GaussianRank
