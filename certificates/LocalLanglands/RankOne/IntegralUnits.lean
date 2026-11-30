import RankOne

/-! The valuation-zero subgroup is the actual integral-unit group and is open.
Consequently the rank-one characters classified by evaluation have open kernel. -/

namespace LocalRankOne
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem valuationZeroIff (x : G p) : v p x = 0 ↔ ‖(x : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero]
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  constructor
  · intro h
    change (x : ℚ_[p]).valuation = 0 at h
    simp [h]
  · intro h
    have he : (p : ℝ) ^ (-(x : ℚ_[p]).valuation) = (p : ℝ) ^ (0 : ℤ) := by simpa using h
    have := (zpow_right_inj₀ (by linarith : 0 < (p : ℝ)) (by linarith : (p : ℝ) ≠ 1)).mp he
    unfold v
    omega

def includeUnits : ℤ_[p]ˣ →* U p :=
  (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom).codRestrict (U p) (by
    intro u
    apply (valuationZeroIff p _).mpr
    exact PadicInt.norm_units u)

/-- The subgroup on which an unramified character is trivial really is Z_p^×. -/
def integralUnits : ℤ_[p]ˣ ≃* U p :=
  MulEquiv.ofBijective (includeUnits p) <| by
    constructor
    · intro u w h
      apply Units.ext
      apply PadicInt.ext
      exact congrArg (fun u : U p => (u.val : ℚ_[p])) h
    · intro u
      have hn := (valuationZeroIff p u.val).mp u.property
      let a : ℤ_[p] := ⟨u.val, hn.le⟩
      have ha : IsUnit a := PadicInt.isUnit_iff.mpr hn
      refine ⟨ha.unit, ?_⟩
      apply Subtype.ext
      apply Units.ext
      change ((ha.unit.val : ℤ_[p]) : ℚ_[p]) = (u.val : ℚ_[p])
      rw [ha.unit_spec]

theorem openUnits : IsOpen (U p : Set (G p)) := by
  have hs : (U p : Set (G p)) = (fun x : G p => (x : ℚ_[p])) ⁻¹'
      Metric.sphere (0 : ℚ_[p]) 1 := by
    ext x
    change v p x = 0 ↔ dist (x : ℚ_[p]) 0 = 1
    simpa using valuationZeroIff p x
  rw [hs]
  exact (IsUltrametricDist.isOpen_sphere (0 : ℚ_[p]) (by norm_num : (1 : ℝ) ≠ 0)).preimage
    Units.continuous_val

theorem openKernel (χ : G p →* ℂˣ) (h : ∀ u : U p, χ u.val = 1) :
    IsOpen (χ.ker : Set (G p)) :=
  Subgroup.isOpen_mono (fun x hx => h ⟨x,hx⟩) (openUnits p)

#print axioms integralUnits
#print axioms openKernel
end
end LocalRankOne
