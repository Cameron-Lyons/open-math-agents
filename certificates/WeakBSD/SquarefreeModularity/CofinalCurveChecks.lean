import CofinalScale
import DualGrowth34

/-! Exact cofinal constants and exponents for three registered rational curves. -/
namespace CofinalCurveChecks
open UpperHalfPlane CongruenceSubgroup MatrixGroups WeierstrassCurve
noncomputable section

abbrev D (E : Affine ℚ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range)
abbrev T (E : Affine ℚ) := Nat.card (nsmulAddMonoidHom (α:=E.Point) 2).ker
def Window (E : Affine ℚ) (a C : ℕ) :=
  CofinalScale.Window (fun n => Nat.card (CofinalSharp.Kernel E.tateShafarevich n))
    (D E) (2^a*T E) C

private theorem kernel_card_one {A : Type*} [AddCommGroup A]
    (h : ∀ n (x : A), (2^n:ℕ) • x=0 → x=0) (n : ℕ) :
    Nat.card (CofinalSharp.Kernel A n)=1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨0,by simp⟩,fun x => Subtype.ext (h n x.val x.property)⟩

private theorem classify (E : Affine ℚ) (r a C : ℕ) (ht : 0<T E) (hd : D E=2^r*T E)
    (h : ∀ n (x : E.tateShafarevich), (2^n:ℕ) • x=0 → x=0) :
    Window E a C ↔ a=r ∧ 1≤C := by
  have card : Nat.card (CofinalSharp.Primary E.tateShafarevich)=1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨0,0,by simp⟩,fun x => Subtype.ext ?_⟩
    obtain ⟨n,hx⟩ := x.property
    exact h n x.val hx
  let : Finite (CofinalSharp.Primary E.tateShafarevich) := Nat.finite_of_card_ne_zero (by omega)
  have hdpos : 0<D E := hd ▸ Nat.mul_pos (by positivity) ht
  rw [Window,CofinalScale.finite_primary_iff _ _ _ _ hdpos (Nat.mul_pos (by positivity) ht),card,hd]
  constructor
  · rintro ⟨e,hC⟩
    exact ⟨(Nat.pow_right_injective (by decide : 2≤2) (Nat.eq_of_mul_eq_mul_right ht e)).symm,hC⟩
  · rintro ⟨rfl,hC⟩; exact ⟨rfl,hC⟩

theorem area_one (a C : ℕ) : Window CongruentOne.E a C ↔ a=0 ∧ 1≤C := by
  have hd := DyadicGrowthChecks.One.layer_succ 0
  change D CongruentOne.E * Nat.card (CofinalSharp.Kernel CongruentOne.E.tateShafarevich 1)=4 at hd
  rw [kernel_card_one CongruentOne.dyadic_zero,Nat.mul_one] at hd
  let e : (nsmulAddMonoidHom (α:=CongruentOne.E.Point) 2).ker ≃ CongruentOne.E.Point :=
    ⟨Subtype.val,fun x => ⟨x,CongruentOne.double_zero x⟩,fun _ => rfl,fun _ => rfl⟩
  have ht : T CongruentOne.E=4 := (Nat.card_congr e).trans DyadicGrowthChecks.One.points_card
  exact classify _ 0 a C (by omega) (by rw [hd,ht]; decide) CongruentOne.dyadic_zero

theorem matched_area_one (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (hf : ∀ n:ℕ, 1≤n → (qExpansion 1 f).coeff n=(CongruentOne.E.LFunction n:ℂ)) :
    ∃ a : ℕ, (∀ j<a, iteratedDeriv j (ModularForm.L (two_pos : (0:ℤ)<2) f) 1=0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0:ℤ)<2) f) 1≠0 ∧
      Window CongruentOne.E a 1 := by
  refine ⟨0,fun j hj => (Nat.not_lt_zero j hj).elim,?_,(area_one 0 1).mpr ⟨rfl,le_rfl⟩⟩
  rw [iteratedDeriv_zero]
  have he : BSDTwistPointTrace.curve (1:ℚ) = CongruentOne.E := by
    ext <;> norm_num [BSDTwistPointTrace.curve,CongruentOne.E]
  exact EtaCentral.all_matching_forms f (by simpa only [he] using hf)

theorem area34 (a C : ℕ) : Window Congruent34.E a C ↔ a=2 ∧ 1≤C := by
  have hd : D Congruent34.E=16 := Congruent34.rational_quotient_card
  have ht : T Congruent34.E=4 := Congruent34.rational_two_torsion_card
  exact classify _ 2 a C (by omega) (by rw [hd,ht]; decide) Congruent34.dyadic_zero

theorem area34_dual (a C : ℕ) : Window DualGrowth34.E a C ↔ a=2 ∧ 1≤C := by
  have hz : ∀ n (x : DualGrowth34.E.tateShafarevich), (2^n:ℕ) • x=0 → x=0 := by
    rw [show DualGrowth34.E=BSDPositiveDualPoints.D 34 by
      unfold DualGrowth34.E BSDPositiveDualPoints.D; norm_num]
    exact PositiveDual34.dyadic_zero
  have hd := DualGrowth34.layer_succ 0
  change D DualGrowth34.E * Nat.card (CofinalSharp.Kernel DualGrowth34.E.tateShafarevich 1)=8 at hd
  rw [kernel_card_one hz,Nat.mul_one] at hd
  have ht : T DualGrowth34.E=2 := DualGrowth34.kernel_card 0
  exact classify _ 2 a C (by omega) (by rw [hd,ht]; decide) hz

#print axioms area_one
#print axioms matched_area_one
#print axioms area34
#print axioms area34_dual
end
end CofinalCurveChecks
