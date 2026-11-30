import FiniteDescent

/-! A finite-level characterization of the cofinal window in the registered BSD step. -/
namespace BSDMinimum
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
variable (A : Type*) [AddCommGroup A] (p : ℕ)

/-- Test a candidate using only successive torsion cardinalities. A candidate
achieves the minimum when all inequalities hold and one is an equality. -/
def Fits (s : ℕ → ℕ) (D B : ℕ) : Prop :=
  (∀ n, B * s n ≤ D * s (n+1)) ∧ ∃ m, B * s m = D * s (m+1)

theorem window_iff_fits (hfin : Finite {x : A // p • x = 0}) {D B : ℕ}
    (hD : 0 < D) : Window (size A p) D B ↔ Fits (size A p) D B := by
  have pos : ∀ n, 0 < size A p n := (torsion_growth A p hfin).1
  by_cases hB : 0 < B
  · rw [window_iff_least A p hfin hD hB]
    have step (n : ℕ) : D * size A p (n+1) = (D * multiplier A p n) * size A p n := by
      rw [exact_step,Nat.mul_assoc]
    constructor
    · rintro ⟨⟨m,hm⟩,lo⟩
      exact ⟨fun n => by rw [step]; exact Nat.mul_le_mul_right _ (lo ⟨n,rfl⟩),
        m,by rw [step]; exact congrArg (fun k => k * size A p m) hm.symm⟩
    · rintro ⟨lo,m,hm⟩
      rw [step] at hm
      have e := Nat.eq_of_mul_eq_mul_right (pos m) hm
      refine ⟨⟨m,e.symm⟩,?_⟩
      rintro _ ⟨n,rfl⟩
      exact Nat.le_of_mul_le_mul_right (step n ▸ lo n) (pos n)
  · obtain rfl : B = 0 := by omega
    constructor
    · rintro ⟨C,win⟩
      obtain ⟨n,hn,h,_⟩ := win 1
      have zero : 0^n = 0 := Nat.zero_pow (by omega)
      simp only [zero,Nat.mul_zero,Nat.le_zero] at h
      exact False.elim ((Nat.mul_pos (pow_pos hD _) (pos n)).ne' h)
    · rintro ⟨_,m,hm⟩
      rw [Nat.zero_mul] at hm
      exact False.elim ((Nat.mul_pos hD (pos _)).ne' hm.symm)

/-- A cardinality-only version of the registered elliptic-curve leaf. It does
not require the sibling rational-torsion plateau H2. -/
theorem h3_iff_finite_descents (one : H1) :
    H3 ↔ ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
        (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range)
      let T := Nat.card (nsmulAddMonoidHom (α:=E.Point) 2).ker
      ∃ a : ℕ, (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0:ℤ)<2) f) 1=0) ∧
        iteratedDeriv a (ModularForm.L (two_pos : (0:ℤ)<2) f) 1≠0 ∧
        Fits (size E.tateShafarevich 2) D (2^a*T) := by
  constructor <;> intro h E _ N _ f matchf <;>
    obtain ⟨a,below,at_a,remaining⟩ := h E N f matchf <;>
    obtain ⟨modTwo,shaTwo⟩ := one E <;>
    have dpos := @Nat.card_pos (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range) _ modTwo <;>
    refine ⟨a,below,at_a,?_⟩
  · exact (window_iff_fits E.tateShafarevich 2 shaTwo dpos).mp remaining
  · exact (window_iff_fits E.tateShafarevich 2 shaTwo dpos).mpr remaining

#print axioms window_iff_fits
#print axioms h3_iff_finite_descents
end BSDMinimum
