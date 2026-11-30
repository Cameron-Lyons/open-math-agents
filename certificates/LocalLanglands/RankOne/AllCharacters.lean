import IntegralUnits

/-! Separate the unit character and uniformizer value of every multiplicative
complex character of Q_p. -/

namespace LocalRankOne
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def projection : G p →* U p :=
  (MonoidHom.fst (U p) (Multiplicative ℤ)).comp (coordinates p).toMonoidHom

theorem projectUnit (u : U p) : projection p u.val = u := by
  apply Subtype.ext
  change u.val * uniformizer p ^ (-v p u.val) = u.val
  rw [show v p u.val = 0 from u.property]
  simp

theorem projectUniformizer : projection p (uniformizer p) = 1 := by
  apply Subtype.ext
  change uniformizer p * uniformizer p ^ (-v p (uniformizer p)) = 1
  simp

def fromPair (ψ : U p →* ℂˣ) (c : ℂˣ) : G p →* ℂˣ :=
  (ψ.comp (projection p)) * ((unramifiedCharacters p).symm c).val

/-- Algebraic characters, before imposing smoothness. -/
def characterCoordinates : (G p →* ℂˣ) ≃ (U p →* ℂˣ) × ℂˣ where
  toFun χ := (χ.comp (U p).subtype, χ (uniformizer p))
  invFun pair := fromPair p pair.1 pair.2
  left_inv := by
    intro χ
    apply MonoidHom.ext
    intro x
    change χ (unitPart p x).val * χ (uniformizer p) ^ v p x = χ x
    rw [← map_zpow, ← map_mul, assemble]
  right_inv := by
    intro ⟨ψ,c⟩
    apply Prod.ext
    · apply MonoidHom.ext
      intro u
      change ψ (projection p u.val) * c ^ v p u.val = ψ u
      rw [projectUnit, show v p u.val = 0 from u.property]
      simp
    · change ψ (projection p (uniformizer p)) * c ^ v p (uniformizer p) = c
      simp [projectUniformizer]

/-- Smoothness of a one-dimensional character is detected entirely on
valuation-zero units; the independent Frobenius coordinate is unrestricted. -/
theorem smoothIffRestriction (χ : G p →* ℂˣ) :
    IsOpen (χ.ker : Set (G p)) ↔ IsOpen ((χ.comp (U p).subtype).ker : Set (U p)) := by
  constructor
  · intro h
    exact h.preimage continuous_subtype_val
  · intro h
    let H := (χ.comp (U p).subtype).ker
    have hop : IsOpen ((U p).subtype '' (H : Set (U p))) :=
      (openUnits p).isOpenMap_subtype_val _ h
    apply Subgroup.isOpen_mono (H₁ := H.map (U p).subtype) _ hop
    intro x hx
    obtain ⟨u,hu,rfl⟩ := hx
    exact hu

#print axioms characterCoordinates
#print axioms smoothIffRestriction
end
end LocalRankOne
