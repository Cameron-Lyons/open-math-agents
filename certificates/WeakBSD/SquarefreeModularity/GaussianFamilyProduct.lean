import GaussianFamilyInert
import GaussianDyadic
import FiniteEulerRemoval

/-! Group all good Gaussian factors by the rational prime underneath.
The finite set of omitted rational primes consists of the divisors of 2n.
Every Gaussian prime above an omitted prime is removed as well. -/
namespace GaussianFamily
open NumberField WeierstrassCurve IsDedekindDomain IsLocalRing Filter ArithmeticFunction
open BSDTwistPointTrace BSDTwistEulerLocal BSDTwistLFunction FiniteEulerRemoval
open scoped Classical BigOperators
noncomputable section
abbrev K := GaussianRank.K
abbrev V := Places K
abbrev U := Places ℚ
def below (v : V) : U := Rat.HeightOneSpectrum.primesEquiv.symm
  ⟨ringChar ((𝓞 K) ⧸ v.asIdeal),CharP.char_is_prime ((𝓞 K) ⧸ v.asIdeal) _⟩
theorem below_iff (v : V) (l : U) : below v=l ↔ ((placePrime l:ℕ):𝓞 K) ∈ v.asIdeal := by
  let F := (𝓞 K) ⧸ v.asIdeal
  have hc : (ringChar F).Prime := CharP.char_is_prime F _
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff F (ringChar F),
    Nat.prime_dvd_prime_iff_eq hc (placePrime l).property]
  exact Rat.HeightOneSpectrum.primesEquiv.symm_apply_eq.trans Subtype.ext_iff

private theorem finite_fiber (l : U) : ∃ b : Finset V, ∀ v, v∈b ↔ below v=l := by
  let p : ℕ := placePrime l
  have hP : p.Prime := (placePrime l).property
  have : Fact p.Prime := ⟨hP⟩
  by_cases h2 : p=2
  · refine ⟨{GaussianRank.dyadicPlace},fun v => ?_⟩
    rw [Finset.mem_singleton,below_iff]
    change v=GaussianRank.dyadicPlace ↔ (p:𝓞 K)∈v.asIdeal
    rw [h2]
    exact (GaussianRank.dyadic_unique v).symm
  by_cases hs : p%4=1
  · obtain ⟨v,w,_,H,_,_⟩ := GaussianRank.split_places hs
    exact ⟨{v,w},fun u => by simpa [below_iff] using (H u).symm⟩
  have hi : p%4=3 := by have := hP.eq_two_or_odd; omega
  let v := GaussianRank.inertPlace p hi
  refine ⟨{v},fun u => ?_⟩
  rw [Finset.mem_singleton,below_iff]
  exact ⟨fun h => h ▸ Ideal.mem_span_singleton_self _,GaussianRank.inert_unique p hi u⟩

def block (l : U) := (finite_fiber l).choose
theorem mem_block (v : V) (l : U) : v∈block l ↔ below v=l := (finite_fiber l).choose_spec v

def bad (n : ℕ) : Finset U := (2*n).primeFactors.attach.image (fun q =>
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨q.val,Nat.prime_of_mem_primeFactors q.property⟩)
private theorem mem_bad (n : ℕ) (hn : n≠0) (l : U) (h : (placePrime l:ℕ) ∣ 2*n) : l∈bad n := by
  have hp := (placePrime l).property.mem_primeFactors h (mul_ne_zero (by decide) hn)
  exact Finset.mem_image.mpr ⟨⟨placePrime l,hp⟩,Finset.mem_attach _ _,
    Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply l⟩

private theorem block_product (n : ℕ) (hn : n≠0) (l : U) (hl : l∉bad n) :
    (∏ v∈block l,fac (curve (n:K)) v)=(fac (curve (n:ℚ)) l)^2 := by
  let p : ℕ := placePrime l
  have hP : p.Prime := (placePrime l).property
  have : Fact p.Prime := ⟨hP⟩
  have h2 : p ≠ 2 := fun h => hl (mem_bad n hn l (by change p ∣ 2*n; rw [h]; exact dvd_mul_right _ _))
  have hpn : ¬ p∣n := fun h => hl (mem_bad n hn l (dvd_mul_of_dvd_right h 2))
  by_cases hs : p%4=1
  · obtain ⟨v,w,hvw,H,_,_⟩ := GaussianRank.split_places hs
    have he : block l={v,w} := by ext u; simpa [mem_block,below_iff] using H u
    rw [he,Finset.prod_insert (by simpa using hvw : v ∉ ({w}:Finset V)),Finset.prod_singleton]
    rw [show fac (curve (n:K)) v=fac (curve (n:ℚ)) l from split_factor n l hs hpn v ((H v).mpr (Or.inl rfl)),
      show fac (curve (n:K)) w=fac (curve (n:ℚ)) l from split_factor n l hs hpn w ((H w).mpr (Or.inr rfl)),pow_two]
  have hi : p%4=3 := by have := hP.eq_two_or_odd; omega
  let v := GaussianRank.inertPlace p hi
  have he : block l={v} := by
    ext u
    rw [mem_block,below_iff,Finset.mem_singleton]
    exact ⟨GaussianRank.inert_unique p hi u,fun h => h ▸ Ideal.mem_span_singleton_self _⟩
  rw [he,Finset.prod_singleton]
  exact inert_factor n l hi hpn

private theorem diff_blocks (t s : Finset U) :
    t.biUnion block \ s.biUnion block = (t\s).biUnion block := by
  ext v
  simp [Finset.mem_biUnion,mem_block]

private theorem finite_product (n : ℕ) (hn : n≠0) (t : Finset U) :
    (∏ v∈(t.biUnion block)\(bad n).biUnion block,fac (curve (n:K)) v) =
      (∏ l∈t\bad n,fac (curve (n:ℚ)) l)^2 := by
  rw [diff_blocks,Finset.prod_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr (fun v hi hj =>
    hij (((mem_block v i).mp hi).symm.trans ((mem_block v j).mp hj)))),←Finset.prod_pow]
  exact Finset.prod_congr rfl fun l hl => block_product n hn l (Finset.mem_sdiff.mp hl).2

theorem incomplete_coefficients (n : ℕ) (hn : n≠0) :
    denSet (curve (n:K)) ((bad n).biUnion block)*(curve (n:K)).LFunction =
      (denSet (curve (n:ℚ)) (bad n)*(curve (n:ℚ)).LFunction)^2 := by
  ext m
  have hg : ∀ᶠ t : Finset U in atTop,
      (∏ v∈(t.biUnion block)\(bad n).biUnion block,fac (curve (n:K)) v) m =
      (denSet (curve (n:K)) ((bad n).biUnion block)*(curve (n:K)).LFunction) m := by
    obtain ⟨s,hs⟩ := eventually_atTop.mp (stable_removed (curve (n:K)) ((bad n).biUnion block) m)
    filter_upwards [eventually_ge_atTop (s.image below)] with t ht
    apply hs
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨below v,ht (Finset.mem_image_of_mem _ hv),(mem_block _ _).mpr rfl⟩
  have hr := stable_mul _ _ _ _ (stable_removed (curve (n:ℚ)) (bad n)) (stable_removed (curve (n:ℚ)) (bad n)) m
  obtain ⟨t,hg',hr'⟩ := (hg.and hr).exists
  rw [←hg',finite_product n hn t,pow_two,hr',pow_two]

#print axioms incomplete_coefficients
end
end GaussianFamily
