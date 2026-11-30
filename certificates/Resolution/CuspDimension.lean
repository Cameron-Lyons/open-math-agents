import CuspAlgebra

/-! Dimension under integral injective extensions of domains, by lying over,
going up and incomparability. In particular the cusp has dimension exactly one. -/
namespace CuspModel
open Polynomial

theorem dimension_of_integral_inclusion (R S : Type*) [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] (injective : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  apply le_antisymm
  · change (⨆ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞)) ≤ _
    apply iSup_le
    intro p
    obtain ⟨Q,hQ,hcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := S) p.head.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).mp injective]; exact bot_le)
    let : Q.LiesOver p.head.asIdeal := ⟨hcomap.symm⟩
    obtain ⟨q,len,_,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp p Q
    rw [←len]
    exact Order.LTSeries.length_le_krullDim q
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun _ _ h => Ideal.IsIntegral.comap_lt_comap h)

theorem cusp_dimension (k : Type*) [Field k] : ringKrullDim (cusp k) = 1 := by
  let : Module.Finite (cusp k) k[X] := finite_model k
  rw [dimension_of_integral_inclusion (cusp k) k[X] Subtype.val_injective,
    Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]

#print axioms dimension_of_integral_inclusion
#print axioms cusp_dimension
end CuspModel
