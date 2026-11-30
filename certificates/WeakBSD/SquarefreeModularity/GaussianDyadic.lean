import GaussianIntegers

/-! The rational prime two has a single Gaussian place of norm two.
This identifies the one exceptional factor in the incomplete product. -/
namespace GaussianRank
open NumberField IsDedekindDomain

private noncomputable abbrev uniformizer : 𝓞 K := integersEquiv ⟨1,1⟩
private noncomputable abbrev ii : 𝓞 K := integersEquiv ⟨0,1⟩
private noncomputable abbrev D : Ideal (𝓞 K) := Ideal.span {uniformizer}

private theorem D_square : D^2=Ideal.span {(2:𝓞 K)} := by
  have h1 : uniformizer^2=2*ii := by
    have hz : (⟨1,1⟩:GaussianInt)^2=2*⟨0,1⟩ := by decide
    simpa only [map_pow,map_mul,map_ofNat] using congrArg integersEquiv hz
  have h2 : (2:𝓞 K)=uniformizer^2*(-ii) := by
    have hz : (2:GaussianInt)=(⟨1,1⟩:GaussianInt)^2*(-⟨0,1⟩) := by decide
    simpa only [map_pow,map_mul,map_neg,map_ofNat] using congrArg integersEquiv hz
  rw [Ideal.span_singleton_pow]
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ⟨_,h1⟩)
    (Ideal.span_singleton_le_span_singleton.mpr ⟨_,h2⟩)

private theorem D_norm : D.absNorm=2 := by
  have h := congrArg Ideal.absNorm D_square
  rw [map_pow,show (2:𝓞 K)=((2:ℕ):𝓞 K) from rfl,Ideal.absNorm_span_natCast,
    RingOfIntegers.rank,QuadraticAlgebra.finrank_eq_two] at h
  exact Nat.pow_left_injective (by decide : (2:ℕ)≠0) h

noncomputable def dyadicPlace : HeightOneSpectrum (𝓞 K) where
  asIdeal := D
  isPrime := Ideal.isPrime_of_irreducible_absNorm (D_norm ▸ Nat.prime_two)
  ne_bot := by intro h; have he := D_norm; rw [h,Ideal.absNorm_bot] at he; contradiction

theorem dyadic_square : dyadicPlace.asIdeal^2=Ideal.span {(2:𝓞 K)} := D_square

theorem dyadic_unique (v : HeightOneSpectrum (𝓞 K)) : (2:𝓞 K) ∈ v.asIdeal ↔ v=dyadicPlace := by
  constructor
  · intro hv
    have h : D*D ≤ v.asIdeal := by rw [← pow_two,D_square]; exact (Ideal.span_singleton_le_iff_mem _).mpr hv
    exact HeightOneSpectrum.ext ((dyadicPlace.isMaximal.eq_of_le v.isPrime.ne_top
      ((v.isPrime.mul_le.mp h).elim id id)).symm)
  · rintro rfl
    have h : D^2 ≤ D := by rw [pow_two]; exact Ideal.mul_le_right
    exact (Ideal.span_singleton_le_iff_mem _).mp (D_square ▸ h)

theorem dyadic_residue_card :
    Nat.card (IsLocalRing.ResidueField (dyadicPlace.adicCompletionIntegers K))=2 :=
  (BSDResearch.local_card_eq_norm dyadicPlace).trans D_norm

#print axioms dyadic_square
#print axioms dyadic_unique
#print axioms dyadic_residue_card
end GaussianRank
