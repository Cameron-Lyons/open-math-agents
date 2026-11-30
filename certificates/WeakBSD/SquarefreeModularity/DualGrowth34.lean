import PositiveDual34
import DyadicGrowthChecks
import ShortIsogenyRank

/-! The full positive dyadic layers on the rational curve y²=x³+4624x.
The registered Sha computation is PositiveDual34.dyadic_zero. For the
rational-point factor we compute the 2-primary torsion and use rank two. -/
namespace DualGrowth34
open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord DyadicGrowthChecks

abbrev E := C (4624:ℚ)

private instance : E.IsElliptic := by
  constructor
  norm_num [E,discr,isUnit_iff_ne_zero]

private def T : E.Point := .some 0 0 (ns (by norm_num : (4624:ℚ) ≠ 0) (by norm_num))

private theorem two_cases {P : E.Point} (hp : (2:ℕ) • P=0) : P=0 ∨ P=T := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    have hy : y=0 := by
      by_contra hn
      have hneg : y ≠ E.negY x y := by
        simp only [negY,zero_mul,sub_zero]
        exact fun he => hn (by linarith)
      rw [two_nsmul,Point.add_self_of_Y_ne hneg] at hp
      exact Point.some_ne_zero _ hp
    subst y
    have he := (eqn 4624 x 0).mp h.1
    have hx : x=0 := (mul_eq_zero.mp (by simpa using he.symm : x*(x^2+4624)=0)).resolve_right
      (by nlinarith [sq_nonneg x])
    subst x
    rfl

private theorem T_not_double (P : E.Point) : (2:ℕ) • P ≠ T := by
  intro h
  rw [two_nsmul] at h
  cases P with
  | zero =>
    change (0:E.Point)+0=T at h
    rw [zero_add] at h
    exact Point.some_ne_zero _ h.symm
  | some x y hp =>
    by_cases hneg : y=E.negY x y
    · rw [Point.add_self_of_Y_eq hneg] at h
      exact Point.some_ne_zero _ h.symm
    have hy : y≠0 := fun h0 => hneg (by simp [negY,h0])
    rw [Point.add_self_of_Y_ne hneg] at h
    have hX := (Point.some.inj h).1
    change E.addX x x (E.slope x x y y)=0 at hX
    rw [slope_of_Y_ne rfl hneg] at hX
    simp only [addX,negY,zero_mul,add_zero,sub_zero,sub_neg_eq_add] at hX
    rw [← two_mul y] at hX
    field_simp at hX
    have he := (eqn 4624 x y).mp hp.1
    have hs : (x^2-4624)^2=0 := by linear_combination hX+8*x*he
    have hs' := sq_eq_zero_iff.mp hs
    have hxx : (x-68)*(x+68)=0 := by linear_combination hs'
    rcases mul_eq_zero.mp hxx with hx | hx
    · have hx' : x=68 := by linarith
      rw [hx'] at he
      have hs34 : IsSquare (34:ℚ) := ⟨y/136,by linear_combination -he/18496⟩
      exact (by decide +kernel : ¬ IsSquare (34:ℚ)) hs34
    · have hx' : x= -68 := by linarith
      rw [hx'] at he
      nlinarith [sq_nonneg y]

private theorem dyadic_exponent (n : ℕ) (P : E.Point) (h : (2^n:ℕ) • P=0) : (2:ℕ) • P=0 := by
  induction n generalizing P with
  | zero =>
    have hP : P=0 := by simpa using h
    simp [hP]
  | succ n ih =>
    rw [pow_succ',mul_nsmul] at h
    exact (two_cases (ih (2 • P) h)).resolve_right (T_not_double P)

theorem kernel_card (n : ℕ) :
    Nat.card (nsmulAddMonoidHom (α:=E.Point) (2^(n+1))).ker=2 := by
  let repr : Fin 2 → E.Point := ![0,T]
  have hk (i : Fin 2) : (2^(n+1):ℕ) • repr i=0 := by
    have hh : ∀ j : Fin 2, (2:ℕ) • repr j=0 := by decide +kernel
    rw [pow_succ',mul_nsmul,hh,nsmul_zero]
  let f (i:Fin 2) : (nsmulAddMonoidHom (α:=E.Point) (2^(n+1))).ker := ⟨repr i,hk i⟩
  have bij : Function.Bijective f := by
    constructor
    · have inj : Function.Injective repr := by
        intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
      exact fun _ _ e => inj (congrArg Subtype.val e)
    · intro x
      rcases two_cases (dyadic_exponent _ x.val x.property) with h|h
      · exact ⟨0,Subtype.ext h.symm⟩
      · exact ⟨1,Subtype.ext h.symm⟩
  simpa using (Nat.card_congr (Equiv.ofBijective f bij)).symm

theorem layer_succ (n : ℕ) : layer E (n+1) = 2*4^(n+1) := by
  let : IsAddFG E.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  have h := AddSubgroup.index_range_nsmul_of_fg E.Point (n:=2^(n+1)) (by positivity)
  change Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) (2^(n+1))).range)=_ at h
  have hs : Nat.card {x : E.tateShafarevich // (2^(n+1):ℕ) • x=0}=1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨0,by simp⟩,fun x => Subtype.ext ?_⟩
    have hg : ∀ z : E.tateShafarevich, (2^(n+1):ℕ) • z=0 → z=0 := by
      rw [show E=BSDPositiveDualPoints.D 34 by
        unfold E BSDPositiveDualPoints.D; norm_num]
      exact PositiveDual34.dyadic_zero (n+1)
    exact hg x.val x.property
  rw [layer,hs,Nat.mul_one,h,kernel_card,ShortIsogenyRank.dual34_rank,pow_right_comm]
  ring

theorem growth_iff (a : ℕ) : Growth E a ↔ a=2 := by
  constructor
  · rintro ⟨M,hM⟩
    have h := (hM (M+1) (by omega)).2
    rw [layer_succ,layer_succ] at h
    have hp : 2*4^((M+1)+1)=4*(2*4^(M+1)) := by rw [pow_succ']; ring
    rw [hp] at h
    have eq : 4=2^a := Nat.eq_of_mul_eq_mul_right (by positivity) h
    exact Nat.pow_right_injective (by decide : 2≤2) (show (2:ℕ)^a=2^2 from eq.symm)
  · rintro rfl
    refine ⟨1,?_⟩
    rintro (_|n) hn
    · omega
    · rw [layer_succ,layer_succ]
      constructor
      · positivity
      · rw [pow_succ']; ring

#print axioms kernel_card
#print axioms layer_succ
#print axioms growth_iff
end DualGrowth34
