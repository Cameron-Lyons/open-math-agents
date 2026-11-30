import BaseExample
import Rank34

/-! Exact dyadic growth on the rational congruent-number curves of areas 1 and 34.
The point enumeration below specializes the proof of Congruent34.rational_two_torsion_card
to area 1 and uses Fermat descent to exhaust all rational points. -/
namespace DyadicGrowthChecks
open UpperHalfPlane CongruenceSubgroup MatrixGroups WeierstrassCurve WeierstrassCurve.Affine

noncomputable def layer (E : Affine ℚ) (n : ℕ) : ℕ :=
  Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2^n)).range) *
  Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}

def Growth (E : Affine ℚ) (a : ℕ) : Prop :=
  ∃ M, ∀ n ≥ M, layer E n ≠ 0 ∧ layer E (n+1) = 2^a * layer E n

private theorem singleton_layer {A : Type*} [AddCommGroup A] (n : ℕ)
    (h : ∀ x : A, (2^n : ℕ) • x = 0 → x = 0) :
    Nat.card {x : A // (2^n : ℕ) • x = 0} = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨0,by simp⟩, fun x => Subtype.ext (h x.val x.property)⟩

namespace One
abbrev E := CongruentOne.E

private instance : E.IsElliptic := by
  constructor
  norm_num [isUnit_iff_ne_zero,E,CongruentOne.E,Δ,b₂,b₄,b₆,b₈]

private def pt (x : ℚ) (hx : x^3-x=0) : E.Point :=
  .some x 0 (equation_iff_nonsingular.mp ((equation_iff _ _).mpr
    (by simpa [E,CongruentOne.E,sub_eq_add_neg] using hx.symm)))

private def four : Fin 4 → E.Point :=
  ![0, pt 0 (by norm_num), pt 1 (by norm_num), pt (-1) (by norm_num)]

theorem points_card : Nat.card E.Point = 4 := by
  have bij : Function.Bijective four := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    · intro P
      have hp := CongruentOne.double_zero P
      cases P with
      | zero => exact ⟨0,rfl⟩
      | some x y h =>
        have hy : y=0 := by
          by_contra hn
          have hneg : y ≠ E.negY x y := by
            simp only [negY,zero_mul,sub_zero]
            exact fun he => hn (by linarith)
          rw [two_nsmul,Point.add_self_of_Y_ne hneg] at hp
          exact Point.some_ne_zero _ hp
        subst y
        have he : (0:ℚ)^2=x^3-x := by simpa [equation_iff,E,CongruentOne.E,sub_eq_add_neg] using h.1
        have prod : x*(x-1)*(x+1)=0 := by linear_combination -he
        rcases mul_eq_zero.mp prod with hz|hz
        · rcases mul_eq_zero.mp hz with hx|hx
          · subst x; exact ⟨1,rfl⟩
          · have hx' : x=1 := by linarith
            subst x; exact ⟨2,rfl⟩
        · have hx' : x= -1 := by linarith
          subst x; exact ⟨3,rfl⟩
  simpa using (Nat.card_congr (Equiv.ofBijective four bij)).symm

theorem layer_succ (n : ℕ) : layer E (n+1) = 4 := by
  have hr : (nsmulAddMonoidHom (α:=E.Point) (2^(n+1))).range = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨x,rfl⟩
    change (2^(n+1):ℕ) • x = 0
    rw [pow_succ',mul_nsmul,CongruentOne.double_zero,nsmul_zero]
  rw [layer,hr,singleton_layer _ (CongruentOne.dyadic_zero _),Nat.mul_one,
    Nat.card_congr (QuotientAddGroup.quotientBot (G := E.Point)).toEquiv,points_card]

theorem all_matching_forms (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2) (a : ℕ)
    (hf : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (lower : ∀ j<a, iteratedDeriv j (ModularForm.L (by decide : (0:ℤ)<2) f) 1=0)
    (_leading : iteratedDeriv a (ModularForm.L (by decide : (0:ℤ)<2) f) 1≠0) :
    Growth E a := by
  have he : BSDTwistPointTrace.curve (1:ℚ) = E := by
    ext <;> norm_num [BSDTwistPointTrace.curve,E,CongruentOne.E]
  have nz := EtaCentral.all_matching_forms f (by simpa only [he] using hf)
  have ha : a=0 := by
    by_contra hn
    exact nz (by simpa only [iteratedDeriv_zero] using lower 0 (Nat.pos_of_ne_zero hn))
  subst a
  refine ⟨1,?_⟩
  rintro (_|n) hn
  · omega
  · rw [layer_succ,layer_succ]
    decide
end One

namespace ThirtyFour
abbrev E := Congruent34.E

theorem layer_succ (n : ℕ) : layer E (n+1) = 4^(n+2) := by
  rw [layer,Congruent34.dyadic_quotient_card,singleton_layer _ (Congruent34.dyadic_zero _),Nat.mul_one]

theorem growth_iff (a : ℕ) : Growth E a ↔ a=2 := by
  constructor
  · rintro ⟨M,hM⟩
    have h := (hM (M+1) (by omega)).2
    rw [layer_succ,layer_succ] at h
    have hpow : (4:ℕ)^((M+1)+2)=4*4^(M+2) := by rw [pow_succ']
    rw [hpow] at h
    have eq : 4=2^a := Nat.eq_of_mul_eq_mul_right (by positivity) h
    exact Nat.pow_right_injective (by decide : 2≤2) (show (2:ℕ)^a=2^2 from eq.symm)
  · rintro rfl
    refine ⟨1,?_⟩
    rintro (_|n) hn
    · omega
    · rw [layer_succ,layer_succ]
      constructor
      · positivity
      · rw [pow_succ']
        norm_num
end ThirtyFour

#print axioms One.points_card
#print axioms One.layer_succ
#print axioms One.all_matching_forms
#print axioms ThirtyFour.layer_succ
#print axioms ThirtyFour.growth_iff
end DyadicGrowthChecks
