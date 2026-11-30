import GaussianRank
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

/-! Integral coordinates and inert rational primes in the number field used
for the Gaussian congruent-number curve. -/
namespace GaussianRank
open NumberField QuadraticAlgebra

private abbrev Igauss : K := ⟨0,1⟩

private theorem I_integral : IsIntegral ℤ Igauss := by
  apply IsIntegral.of_pow (n:=2) (by decide)
  have h : Igauss^2 = -1 := by ext <;> norm_num [Igauss,pow_two]
  rw [h]
  exact isIntegral_one.neg

private theorem real_integer {r : ℚ} (h : IsIntegral ℤ (algebraMap ℚ K r)) :
    ∃ a : ℤ, (a:ℚ)=r :=
  IsIntegrallyClosed.isIntegral_iff.mp <|
    (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp h

private theorem half_coordinates {a b c : ℤ} (h : a^2+b^2=4*c) : Even a ∧ Even b := by
  rcases Int.even_or_odd a with ha | ⟨u,rfl⟩ <;>
    rcases Int.even_or_odd b with hb | ⟨v,rfl⟩
  · exact ⟨ha,hb⟩
  · obtain ⟨u,rfl⟩ := ha
    ring_nf at h
    omega
  · obtain ⟨v,rfl⟩ := hb
    ring_nf at h
    omega
  · ring_nf at h
    omega

theorem integral_coordinates {z : K} (hz : IsIntegral ℤ z) :
    (∃ a : ℤ, (a:ℚ)=z.re) ∧ ∃ b : ℤ, (b:ℚ)=z.im := by
  have hs : IsIntegral ℤ (star z) := hz.map (starRingAut.toRingHom.toIntAlgHom)
  have hr : algebraMap ℚ K (2*z.re) = z+star z := by ext <;> simp; ring
  have hi : algebraMap ℚ K (2*z.im) = Igauss*(star z-z) := by ext <;> simp [Igauss]; ring
  have hn : algebraMap ℚ K (z.re^2+z.im^2) = z*star z := by
    change (⟨z.re^2+z.im^2,0⟩ : K) = z*star z
    ext <;> simp <;> ring
  obtain ⟨a,ha⟩ := real_integer (hr ▸ hz.add hs)
  obtain ⟨b,hb⟩ := real_integer (hi ▸ I_integral.mul (hs.sub hz))
  obtain ⟨c,hc⟩ := real_integer (hn ▸ hz.mul hs)
  have h : a^2+b^2=4*c := by
    exact_mod_cast (show (a:ℚ)^2+(b:ℚ)^2=4*(c:ℚ) by rw [ha,hb,hc]; ring)
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := half_coordinates h
  constructor
  · use u
    rw [hu,Int.cast_add] at ha
    linarith
  · use v
    rw [hv,Int.cast_add] at hb
    linarith

/-- The embedding sends each Gaussian integer to the same two coordinates. -/
def embedInt : GaussianInt →+* K where
  toFun w := ⟨w.re,w.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

private theorem embedInt_integral (w : GaussianInt) : IsIntegral ℤ (embedInt w) := by
  have h : embedInt w = algebraMap ℤ K w.re + algebraMap ℤ K w.im * Igauss := by
    ext <;> simp [embedInt,Igauss]
  rw [h]
  exact (isIntegral_algebraMap).add ((isIntegral_algebraMap).mul I_integral)

def toIntegers : GaussianInt →+* 𝓞 K where
  toFun w := ⟨embedInt w,embedInt_integral w⟩
  map_zero' := Subtype.ext embedInt.map_zero
  map_one' := Subtype.ext embedInt.map_one
  map_add' x y := Subtype.ext (embedInt.map_add x y)
  map_mul' x y := Subtype.ext (embedInt.map_mul x y)

noncomputable def integersEquiv : GaussianInt ≃+* 𝓞 K :=
  RingEquiv.ofBijective toIntegers (by
    constructor
    · intro v w h
      have he : embedInt v = embedInt w := congrArg (fun u : 𝓞 K => (u:K)) h
      ext
      · exact_mod_cast (show (v.re:ℚ)=(w.re:ℚ) from congrArg QuadraticAlgebra.re he)
      · exact_mod_cast (show (v.im:ℚ)=(w.im:ℚ) from congrArg QuadraticAlgebra.im he)
    · intro w
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := integral_coordinates w.2
      exact ⟨⟨a,b⟩,Subtype.ext (QuadraticAlgebra.ext ha hb)⟩)

/-- The rational prime remains prime in the actual ring of integers precisely
in the inert congruence class. -/
theorem prime_integer_iff (p : ℕ) [Fact p.Prime] :
    Prime (p : 𝓞 K) ↔ p%4=3 := by
  rw [← map_natCast integersEquiv p, MulEquiv.prime_iff]
  exact GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p

open IsDedekindDomain

def inertPlace (p : ℕ) [Fact p.Prime] (h : p%4=3) : HeightOneSpectrum (𝓞 K) where
  asIdeal := Ideal.span {(p : 𝓞 K)}
  isPrime := (Ideal.span_singleton_prime ((prime_integer_iff p).mpr h).ne_zero).mpr
    ((prime_integer_iff p).mpr h)
  ne_bot := by simp [((prime_integer_iff p).mpr h).ne_zero]

theorem inert_unique (p : ℕ) [Fact p.Prime] (h : p%4=3) (v : HeightOneSpectrum (𝓞 K))
    (hv : (p : 𝓞 K) ∈ v.asIdeal) : v = inertPlace p h := by
  apply HeightOneSpectrum.ext
  exact ((inertPlace p h).isMaximal.eq_of_le v.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hv)).symm

theorem inert_residue_card (p : ℕ) [Fact p.Prime] (h : p%4=3) :
    Nat.card (IsLocalRing.ResidueField ((inertPlace p h).adicCompletionIntegers K)) = p^2 := by
  rw [BSDResearch.local_card_eq_norm]
  change (Ideal.span {(p : 𝓞 K)}).absNorm = _
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, QuadraticAlgebra.finrank_eq_two]

#print axioms inert_unique
#print axioms inert_residue_card
#print axioms integersEquiv
#print axioms prime_integer_iff
end GaussianRank
