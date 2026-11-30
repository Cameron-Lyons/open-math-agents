import SidePointMap

/-! The image and kernel over the algebraic closure, extending the
surjectivity argument of BSDShortDescent.forward_surjective to nonzero a₂. -/
namespace SideFibers
open WeierstrassCurve WeierstrassCurve.Affine SideNeighbor SideChord SidePointMap
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem surjective {a b : K} (hb : b≠0) (hdisc : a^2-4*b≠0) :
    Function.Surjective (forwardHom hb hdisc) := by
  rintro (_ | ⟨u,v,h⟩)
  · exact ⟨0,map_zero _⟩
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq ((u-a)^2-4*b) (n:=2) (by decide)
  let x := (u-a+s)/2
  have he : x^2+(a-u)*x+b=0 := by dsimp [x]; linear_combination hs/4
  have hx : x≠0 := by intro hh; simp [hh] at he; exact hb he
  have hX : X a b x = u := by unfold X; field_simp; linear_combination he
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x*(x^2+a*x+b)) (n:=2) (by decide)
  have e := (eqn _ _ _ _).mp (forward_equation a b x y hx ((eqn _ _ _ _).mpr hy))
  change (Y b x y)^2 = X a b x*((X a b x)^2+(-2*a)*(X a b x)+(a^2-4*b)) at e
  rw [hX,←(eqn _ _ u v).mp h.1] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with hv|hv
  · refine ⟨.some x y (ns hb hdisc hy),?_⟩
    change forward a b hb hdisc (.some x y (ns hb hdisc hy))=Point.some u v h
    simp only [forward,dif_neg hx,Point.some.injEq]
    exact ⟨hX,hv⟩
  · have hneg : (-y)^2=x*(x^2+a*x+b) := by simpa using hy
    refine ⟨.some x (-y) (ns hb hdisc hneg),?_⟩
    change forward a b hb hdisc (.some x (-y) (ns hb hdisc hneg))=Point.some u v h
    simp only [forward,dif_neg hx,Point.some.injEq]
    refine ⟨hX,?_⟩
    calc Y b x (-y) = -(Y b x y) := by unfold Y; ring
         _ = _ := by rw [hv,neg_neg]

theorem kernel_two {a b : K} (hb : b≠0) (hdisc : a^2-4*b≠0) (P : (model a b).Point)
    (hz : forwardHom hb hdisc P=0) : (2:ℕ) • P=0 := by
  cases P with
  | zero => exact nsmul_zero _
  | some x y h =>
    change forward a b hb hdisc (.some x y h)=0 at hz
    by_cases hx : x=0
    · subst x
      have hy : y=0 := by simpa [sq_eq_zero_iff] using (eqn a b 0 y).mp h.1
      subst y
      rw [two_nsmul]
      exact Point.add_self_of_Y_eq (by simp [negY])
    · simp [forward,hx] at hz

#print axioms surjective
#print axioms kernel_two
end
end SideFibers
