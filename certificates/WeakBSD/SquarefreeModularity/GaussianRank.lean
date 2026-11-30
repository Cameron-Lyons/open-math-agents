import NumberFieldChecks
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Over the Gaussian rationals, the curve y²=x³−x still has Mordell-Weil
rank zero. Descent of the conjugation-invariant and anti-invariant parts
bounds the exponent of its point group by four. -/
namespace GaussianRank
open WeierstrassCurve QuadraticAlgebra

abbrev K := QuadraticAlgebra ℚ (-1) 0
instance : Fact (∀ r : ℚ, r^2 ≠ -1+0*r) := ⟨fun r => by nlinarith [sq_nonneg r]⟩
instance : NumberField K := {}

abbrev E : WeierstrassCurve.Affine K := CongruentOne.E.baseChange K

private noncomputable def conjK : K →ₐ[ℚ] K :=
  { (starRingAut:K ≃+* K).toRingHom with
    commutes' := fun r => by ext <;> simp [starRingAut] }

private theorem conjK_apply (x : K) : conjK x = star x := rfl

private noncomputable def F : E.Point →+ E.Point :=
  Affine.Point.map (W':=CongruentOne.E) conjK

private theorem F_invol (P : E.Point) : F (F P) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [F,Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨star_star _,star_star _⟩

/-- The classical right-triangle construction for a rational point with
nonzero ordinate, specialized to area one. -/
private theorem rational_y_zero {x y : ℚ} (he : y^2=x^3-x) : y=0 := by
  by_contra hy
  apply CongruentNumberOneProof.not_congruentNumber_one
  refine ⟨(x^2-1)/y,2*x/y,(x^2+1)/y,?_,?_⟩
  · field_simp; ring
  · field_simp; linear_combination he

private theorem eigentorsion (P : E.Point) (hP : F P=P ∨ F P = -P) : (2:ℕ) • P=0 := by
  cases P with
  | zero =>
    change (2:ℕ) • (0:E.Point) = 0
    rw [two_nsmul,zero_add]
  | some x y hp =>
    have hE : y^2=x^3-x := by
      simpa [E,CongruentOne.E,WeierstrassCurve.baseChange,sub_eq_add_neg] using
        (Affine.equation_iff _ _).mp hp.1
    have hyp : (star x=x ∧ star y=y) ∨ (star x=x ∧ star y= -y) := by
      simpa [F,conjK_apply,Affine.Point.map_some,Affine.Point.neg_some,
        Affine.negY,E,CongruentOne.E,WeierstrassCurve.baseChange] using hP
    have hx : x.im=0 := by
      have h := congrArg QuadraticAlgebra.im (hyp.elim And.left And.left)
      simp at h
      linarith
    have hreal := congrArg QuadraticAlgebra.re hE
    simp [pow_succ,hx] at hreal
    have hy : y=0 := by
      rcases hyp with ⟨_,h⟩|⟨_,h⟩
      · have h0 := congrArg QuadraticAlgebra.im h
        have hyi : y.im=0 := by simp at h0; linarith
        have hyr : y.re=0 := rational_y_zero (x:=x.re) (by rw [hyi] at hreal; nlinarith)
        ext <;> simp [hyr,hyi]
      · have h0 := congrArg QuadraticAlgebra.re h
        have hyr : y.re=0 := by simp at h0; linarith
        have hyi : y.im=0 := rational_y_zero (x:= -x.re) (by rw [hyr] at hreal; nlinarith)
        ext <;> simp [hyr,hyi]
    have hneg : -(Affine.Point.some x y hp) = Affine.Point.some x y hp := by
      simp [Affine.Point.neg_some,Affine.negY,E,CongruentOne.E,WeierstrassCurve.baseChange,hy]
    rw [two_nsmul]
    simpa only [hneg] using neg_add_cancel (Affine.Point.some x y hp)

theorem killed_by_four (P : E.Point) : (4:ℕ) • P=0 := by
  have hpos := eigentorsion (P+F P) (Or.inl (by rw [map_add,F_invol,add_comm]))
  have hneg := eigentorsion (P-F P) (Or.inr (by rw [map_sub,F_invol,neg_sub]))
  calc
    _ = (2:ℕ) • (P+F P) + (2:ℕ) • (P-F P) := by abel
    _ = 0 := by rw [hpos,hneg,zero_add]

theorem gaussian_rank : Module.finrank ℤ E.Point=0 := by
  apply Module.IsTorsion.finrank_eq_zero
  intro P
  refine ⟨⟨4,mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num)⟩,?_⟩
  change (4:ℤ) • P=0
  exact_mod_cast killed_by_four P

/-- The point (i,1−i) witnesses that two does not kill this group. -/
theorem exponent_four_sharp : ∃ P : E.Point, (4:ℕ) • P=0 ∧ (2:ℕ) • P≠0 := by
  let x : K := ⟨0,1⟩
  let y : K := ⟨1,-1⟩
  have hy : E.negY x y ≠ y := by
    intro he
    have h := congrArg QuadraticAlgebra.re he
    norm_num [Affine.negY,E,CongruentOne.E,WeierstrassCurve.baseChange,x,y] at h
  have hp : E.Nonsingular x y := by
    rw [Affine.nonsingular_iff]
    refine ⟨?_,Or.inr ?_⟩
    · rw [Affine.equation_iff]
      ext <;> norm_num [E,CongruentOne.E,WeierstrassCurve.baseChange,x,y,pow_succ]
    · simpa [Affine.negY,E,CongruentOne.E,WeierstrassCurve.baseChange] using Ne.symm hy
  let P : E.Point := .some x y hp
  refine ⟨P,killed_by_four P,?_⟩
  intro h
  rw [two_nsmul] at h
  have hn : -P = P := neg_eq_of_add_eq_zero_left h
  apply hy
  exact (Affine.Point.some.inj (show -P=P from hn)).2

#print axioms exponent_four_sharp
#print axioms killed_by_four
#print axioms gaussian_rank
end GaussianRank
