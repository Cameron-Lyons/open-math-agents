import GaussianFamilySplit
import GaussianInert

/-! At an odd prime p ≡ 3 (mod 4) not dividing n the congruent-number
curve with parameter n is already isomorphic to the parameter-one curve
over the prime field. This also identifies their fibers in any residue
extension, including the norm-p² place of the Gaussian field. -/
namespace GaussianFamily
open NumberField IsDedekindDomain WeierstrassCurve IsLocalRing
open BSDLocalModelTransport BSDTwistPointTrace BSDTwistEulerLocal BSDTwistLFunction

theorem inert_fiber {F : Type*} [Field F] (p n : ℕ) [Fact p.Prime] [CharP F p]
    (hp : p%4=3) (hn : ¬ p ∣ n) :
    fiberPolynomial (curve (n:F)) = fiberPolynomial (curve (1:F)) := by
  let f := ZMod.castHom (dvd_refl p) F
  have hz : (n:ZMod p)≠0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  have hnF : (n:F) ≠ 0 := by simpa only [map_natCast] using (map_ne_zero f).mpr hz
  have fermat : (n:F)^(p-1)=1 := by
    simpa only [map_pow,map_natCast,map_one] using congrArg f (ZMod.pow_card_sub_one_eq_one hz)
  let u := (n:F)^((p+1)/4)
  have hu : u≠0 := pow_ne_zero _ hnF
  have h4 : u^4=(n:F)^2 := by
    rw [show u^4 = (n:F)^(((p+1)/4)*4) by rw [←pow_mul]]
    rw [show ((p+1)/4)*4=(p-1)+2 by omega,pow_add,fermat,one_mul]
  let v : VariableChange F := ⟨Units.mk0 u hu,0,0,0⟩
  have he : v • curve (n:F)=curve (1:F) := by
    ext <;> simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,v,curve,Units.val_inv_eq_inv_val]
    field_simp
    linear_combination -h4
  rw [←he,fiberPolynomial_change]

private theorem local_like_one {k : Type*} [Field k] [NumberField k]
    (n p : ℕ) [Fact p.Prime] (hp : p%4=3) (hn : ¬ p ∣ n)
    (v : HeightOneSpectrum (𝓞 k)) {F : Type*} [Field F] [CharP F p]
    (e : ResidueField (v.adicCompletionIntegers k) ≃+* F) :
    ((curve (n:k)).baseChange (v.adicCompletion k)).localEulerFactor (v.adicCompletionIntegers k) =
    ((curve (1:k)).baseChange (v.adicCompletion k)).localEulerFactor (v.adicCompletionIntegers k) := by
  let f := ZMod.castHom (dvd_refl p) F
  have ht : (2:ZMod p)≠0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).trans_ne (by omega))
  have htF : (2:F)≠0 := by simpa only [map_ofNat] using (map_ne_zero f).mpr ht
  have hnF : (n:F)≠0 := by
    apply fun h => (show (n:ZMod p)≠0 by simpa [ZMod.natCast_eq_zero_iff] using hn) (f.injective ?_)
    simpa only [map_natCast,map_zero] using h
  have h1 := good_polynomial 1 v e htF (by simp)
  simp only [Nat.cast_one] at h1
  have he := ((good_polynomial n v e htF hnF).trans (inert_fiber p n hp hn)).trans h1.symm
  unfold localEulerFactor localPowerSeries
  rw [he]

local instance inertPlaceFact (l : HeightOneSpectrum (𝓞 ℚ)) : Fact (Nat.Prime (placePrime l:ℕ)) :=
  ⟨(placePrime l).property⟩

theorem inert_factor (n : ℕ) (l : HeightOneSpectrum (𝓞 ℚ))
    (hp : (placePrime l:ℕ)%4=3) (hn : ¬ (placePrime l:ℕ) ∣ n) :
    let v := GaussianRank.inertPlace (placePrime l) hp
    ((curve (n:GaussianRank.K)).baseChange (v.adicCompletion GaussianRank.K)).localEulerFactor
      (v.adicCompletionIntegers GaussianRank.K) =
    (((curve (n:ℚ)).baseChange (l.adicCompletion ℚ)).localEulerFactor (l.adicCompletionIntegers ℚ))^2 := by
  let p : ℕ := placePrime l
  have : Fact p.Prime := ⟨(placePrime l).property⟩
  let v := GaussianRank.inertPlace p hp
  let k := ResidueField (v.adicCompletionIntegers GaussianRank.K)
  have hk : Nat.card k=p^2 := GaussianRank.inert_residue_card p hp
  have : Finite k := Nat.finite_of_card_ne_zero (hk ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let : Fintype k := Fintype.ofFinite k
  let : Fintype (GaloisField p 2) := Fintype.ofFinite _
  let e : k ≃+* GaloisField p 2 := FiniteField.ringEquivOfCardEq (by
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,hk,GaloisField.card p 2 (by decide)])
  let r := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv l).toAlgEquiv.toRingEquiv
  let eQ := (ResidueField.mapEquiv r).trans PadicInt.residueField
  have hG := local_like_one n p hp hn v e
  have hQ := local_like_one n p hp hn l eQ
  have he : GaussianRank.E=curve (1:GaussianRank.K) := by
    ext <;> simp [GaussianRank.E,CongruentOne.E,WeierstrassCurve.baseChange,curve]
  have H := GaussianRank.inert_eulerFactor l hp
  rw [he] at H
  exact hG.trans (H.trans (congrArg (·^2) hQ.symm))

#print axioms inert_fiber
#print axioms inert_factor
end GaussianFamily
