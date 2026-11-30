import TwoLayer
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1

/-! Replace all the individual summability obligations by the vanishing of one
finite Taylor jet, with its length determined by two adjacent descent counts.
Uses @theopavlove's two-layer criterion, notes #640135, #640150, #640174. -/
namespace BSDJet
open Worker7TwoLayerConvergence
private theorem length_iff {u v k : ℕ} (hp : 0 < u) :
    k < Nat.log 2 (v/u) ↔ 2^(k+1)*u ≤ v := by
  rw [←Nat.le_div_iff_mul_le hp]
  by_cases h : v/u = 0
  · simp [h]
  · exact Nat.le_log_iff_pow_le (by decide) h

theorem common_level (x : ℕ → ℕ) (v : ℕ → ℂ) (start : 0 < x 0) :
    (∀ k, v k ≠ 0 → ∃ m, x (m+1) < 2^(k+1)*x m) ↔
    ∃ m, 0 < x m ∧ ∀ k < Nat.log 2 (x (m+1)/x m), v k = 0 := by
  classical
  constructor
  · intro each
    by_cases ex : ∃ k, v k ≠ 0
    · let a := Nat.find ex
      obtain ⟨m,drop⟩ := each a (Nat.find_spec ex)
      have hp : 0 < x m := by
        by_contra! z; simp [Nat.eq_zero_of_le_zero z] at drop
      refine ⟨m,hp,fun k hk => ?_⟩
      by_contra h
      have ka : a ≤ k := Nat.find_min' ex h
      have zz := Nat.mul_le_mul_right (x m) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.add_le_add_right ka 1))
      exact drop.not_ge (zz.trans ((length_iff hp).mp hk))
    · refine ⟨0,start,fun k _ => ?_⟩
      by_contra h
      exact ex ⟨k,h⟩
  · rintro ⟨m,hp,z⟩ k nz
    exact ⟨m,lt_of_not_ge fun h => nz (z k ((length_iff hp).mpr h))⟩

noncomputable def count (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ) :=
  X E.Point E.tateShafarevich n

theorem h3_iff_jet : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1.H3 ↔
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
      HasseWeil.HasAnalyticContinuation E L →
      ∃ m, 0 < count E m ∧ ∀ k < Nat.log 2 (count E (m+1)/count E m),
        iteratedDeriv k L 1 = 0 := by
  have start (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : 0 < count E 0 := by
    have hR : R E.Point 0 = ⊤ := by ext x; simp [R]
    have hT : T E.tateShafarevich 0 = ⊥ := by ext x; simp [T,AddMonoidHom.mem_ker]
    simp [count,X,hR,hT]
  constructor
  · intro h E _ L cont
    apply (common_level (count E) (fun j => iteratedDeriv j L 1) (start E)).mp
    intro k nz
    exact (curve_certificate_iff E k).mp (h E L cont k nz)
  · intro h E _ L cont X k nz
    apply (curve_certificate_iff E k).mpr
    exact (common_level (count E) (fun j => iteratedDeriv j L 1) (start E)).mpr (h E L cont) k nz

#print axioms common_level
#print axioms h3_iff_jet
end BSDJet
