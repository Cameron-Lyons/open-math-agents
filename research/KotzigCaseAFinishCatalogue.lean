import research.KotzigCaseAFinishGeometry

/-! # Exact finishing with all catalogue-scale gates discharged -/
namespace KotzigCaseAFinishCatalogue
open Filter Topology Finset KotzigCoupling KotzigFinishingLaw KotzigReservoir KotzigCyclicPrescribed
open KotzigExactRequest KotzigCaseACoreScales KotzigCaseAFinishScales KotzigCaseAFinishGeometry

noncomputable def error (n : ℕ) : ℝ :=
  KotzigFinishingEstimateFinite.error n (p n) (eta n) (u n) (beta n) (t n) (zeta n)
    ⌈(palette n/2)*n⌉₊+
  (2*(n:ℝ)+1)*(2*Real.exp (-((auxiliary n).middle*u n*n)/8))+
  2*Real.exp (-(auxiliary n).middle*n/4)+
  ((2*(n:ℝ)+1)^2*Real.exp (1-(min (auxiliary n).absorber (u n))^3*n/12)+
    2*Real.exp (-(auxiliary n).absorber*n/4))

/-- Uniform over all finite joint laws with the prescribed marginals.
No unproved parameter gates remain in this exact-finishing estimate. -/
theorem finishing : ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 0 < n) {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (C : Ω → Fin n → Bool) (W : Ω → Field n),
      HasLaw ρ V (fun _ => 1/4800) → HasLaw ρ C (fun _ => palette n) →
      HasLaw ρ W (rates (mu n) (mu n)) →
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) →
      (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) →
      prob ρ (fun w => ¬Exact hn (bitSet (V w) ∪ verts (W w))
        (bitSet (C w) ∪ rainbowPool (W w)) (density n) (xi n)) ≤ error n := by
  filter_upwards [KotzigCaseAFinishScales.inputs,KotzigCaseAFinishScales.valid,
    rounding_gates,sampling_gates,capacity,KotzigCaseAFinishGeometry.gates]
    with n inp valid rounding sampling cap gates
  intro hn Ω _ ρ nn V C W vl cl wl vd cd
  have μ0 : 0 < mu n := by
    have D0 : (0:ℝ) < KotzigThreshold.scale n := by exact_mod_cast KotzigThreshold.scale_pos n
    exact lt_of_lt_of_le (by positivity) inp.1
  have ξ0 : 0 < xi n := by
    have D0 : (0:ℝ) < KotzigThreshold.scale n := by exact_mod_cast KotzigThreshold.scale_pos n
    exact lt_of_lt_of_le (by positivity) inp.2.2.1
  exact KotzigCaseAFinishingFinite.cyclic_finishing hn (auxiliary n) (1/4800) (palette n)
    (density n) (mu n) (xi n) (zeta n)
    (by norm_num) cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1 cap.2.2.2.2.1
    μ0 inp.2.2.2.2.1 ξ0 valid
    rounding.1 rounding.2.1 rounding.2.2.1 rounding.2.2.2
    sampling.1 sampling.2.1 sampling.2.2
    gates.1 gates.2.1 gates.2.2.1 gates.2.2.2.1 gates.2.2.2.2.1
    gates.2.2.2.2.2.1 gates.2.2.2.2.2.2.1 gates.2.2.2.2.2.2.2.1
    gates.2.2.2.2.2.2.2.2.1 gates.2.2.2.2.2.2.2.2.2.1 gates.2.2.2.2.2.2.2.2.2.2
    ρ nn V C W vl cl wl vd cd

end KotzigCaseAFinishCatalogue
