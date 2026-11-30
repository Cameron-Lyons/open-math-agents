import GaussianSplit

/-! Good-place polynomial transport for the full congruent-number family,
and the equality of Euler factors above split Gaussian primes. The good
prime hypothesis allows both odd and even parameters. -/
namespace GaussianFamily
open NumberField IsDedekindDomain WeierstrassCurve IsLocalRing
open BSDTwistPointTrace BSDTwistEulerLocal BSDTwistLFunction BSDLocalModelTransport

theorem good_polynomial {k : Type*} [Field k] [NumberField k]
    (n : ℕ) (v : HeightOneSpectrum (𝓞 k)) {F : Type*} [Field F]
    (e : ResidueField (v.adicCompletionIntegers k) ≃+* F)
    (h2 : (2:F)≠0) (hn : (n:F)≠0) :
    ((curve (n:k)).baseChange (v.adicCompletion k)).localPolynomial (v.adicCompletionIntegers k) =
      fiberPolynomial (curve (n:F)) := by
  let R := v.adicCompletionIntegers k
  let K := v.adicCompletion k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hu : IsUnit (2*(n:R)) := (residue_ne_zero_iff_isUnit _).mp (fun h =>
    (mul_ne_zero h2 hn) (by simpa only [map_mul,map_ofNat,map_natCast,map_zero] using congrArg e h))
  have hn0 : n≠0 := by rintro rfl; exact hn (by simp)
  have he : (curve (n:k)).baseChange K = curve (n:K) := by
    change (curve (n:k)).map _ = curve _
    rw [curve_map,map_natCast]
  rw [he]
  refine (localPolynomial_curve (K:=K) R n hn0 (Or.inl hu)).trans
    ((fiberPolynomial_map _ e).symm.trans ?_)
  rw [curve_map,map_natCast]

local instance placeFact (l : HeightOneSpectrum (𝓞 ℚ)) : Fact (Nat.Prime (placePrime l:ℕ)) :=
  ⟨(placePrime l).property⟩

theorem split_factor (n : ℕ) (l : HeightOneSpectrum (𝓞 ℚ))
    (hp : (placePrime l:ℕ)%4=1) (hn : ¬ (placePrime l:ℕ) ∣ n)
    (v : HeightOneSpectrum (𝓞 GaussianRank.K)) (hv : ((placePrime l:ℕ):𝓞 GaussianRank.K) ∈ v.asIdeal) :
    ((curve (n:GaussianRank.K)).baseChange (v.adicCompletion GaussianRank.K)).localEulerFactor
      (v.adicCompletionIntegers GaussianRank.K) =
    ((curve (n:ℚ)).baseChange (l.adicCompletion ℚ)).localEulerFactor (l.adicCompletionIntegers ℚ) := by
  let p : ℕ := placePrime l
  have : Fact p.Prime := ⟨(placePrime l).property⟩
  obtain ⟨a,b,_,hab,ha,hb⟩ := GaussianRank.split_places (p:=p) hp
  have hex : Nonempty (ResidueField (v.adicCompletionIntegers GaussianRank.K) ≃+* ZMod p) := by
    rcases (hab v).mp hv with rfl|rfl
    · exact ha
    · exact hb
  obtain ⟨e⟩ := hex
  have ht : (2:ZMod p)≠0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).trans_ne (by
    change p%4=1 at hp
    omega))
  have hq : Nat.card (ResidueField (v.adicCompletionIntegers GaussianRank.K))=p :=
    (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])
  have hn' : (n:ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  let r := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv l).toAlgEquiv.toRingEquiv
  let eQ := (ResidueField.mapEquiv r).trans PadicInt.residueField
  have hpol := (good_polynomial n v e ht hn').trans (good_polynomial n l eQ ht hn').symm
  unfold localEulerFactor localPowerSeries
  rw [hpol,hq,BSDTwistLFunction.residue_card]

#print axioms good_polynomial
#print axioms split_factor
end GaussianFamily
