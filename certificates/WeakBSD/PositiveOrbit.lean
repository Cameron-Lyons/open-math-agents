import PositiveDualFamily

/-! Singleton orbit witnesses for the positive dual prime family. -/
namespace BSDPositiveDualFamily
open WeierstrassCurve BSDPositiveDualPoints
open CategoryTheory ContinuousCohomology TopRep

/-- Every dyadic level has a strict majority with an orbit of cardinality one. -/
theorem orbit_majority_at_every_level (q : ℕ) (hq : q.Prime) (h8 : q % 8 = 3) (n : ℕ) :
    let E := D (q : ℚ)
    ∃ S : Finset {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0},
      Nat.card {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} < 2 * S.card ∧
      ∀ x ∈ S, ∃ z : cocycles E.galoisRepresentation 1,
        π E.galoisRepresentation 1 z = x.val.val ∧
        ¬2 ^ (n + 1) ∣ Nat.card (Set.range (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1)) := by
  classical
  dsimp only
  let E := D (q : ℚ)
  let zeroClass : {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} := ⟨0, by simp⟩
  refine ⟨{zeroClass}, ?_, ?_⟩
  · rw [layer_card q hq h8 (n + 1), Finset.card_singleton]
    decide
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    refine ⟨0, ?_, ?_⟩
    · exact map_zero _
    · have zeroRange : (fun g : Field.absoluteGaloisGroup ℚ ↦
          (((homogeneousCochains E.galoisRepresentation).iCycles 1
            (0 : cocycles E.galoisRepresentation 1)).1 1) g) =
          (fun _ ↦ (0 : E.galoisRepresentation)) := by rw [map_zero]; rfl
      change ¬2 ^ (n + 1) ∣ Nat.card (Set.range (fun g : Field.absoluteGaloisGroup ℚ ↦
        (((homogeneousCochains E.galoisRepresentation).iCycles 1
          (0 : cocycles E.galoisRepresentation 1)).1 1) g))
      rw [zeroRange, Set.range_const, Nat.card_unique]
      simp

#print axioms orbit_majority_at_every_level
end BSDPositiveDualFamily
