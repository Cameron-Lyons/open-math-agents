import ShaShortNative

namespace BSDPositiveDualPoints
open WeierstrassCurve WeierstrassCurve.Affine BSDIsogenyChord
open scoped Classical
noncomputable section

abbrev Ω := AlgebraicClosure ℚ
abbrev D (p : ℚ) := C (4*p^2)
abbrev W (p : ℚ) := (D p)⁄Ω
abbrev G := Field.absoluteGaloisGroup ℚ

private theorem coeffs (p : ℚ) :
    (W p).a₁=0 ∧ (W p).a₂=0 ∧ (W p).a₃=0 ∧ (W p).a₄=4*(p:Ω)^2 ∧ (W p).a₆=0 := by
  simp [W,D,C,WeierstrassCurve.baseChange,WeierstrassCurve.map]

private theorem ns' {p : ℚ} (hp : p ≠ 0) {x y : Ω} (h : y^2=x^3+4*(p:Ω)^2*x) :
    (W p).Nonsingular x y := by
  change ((C (4*p^2))⁄Ω).Nonsingular x y
  rw [BSDIsogenyBaseChange.C_baseChange]
  apply ns ((map_ne_zero _).mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hp)))
  have hmap : (algebraMap ℚ Ω) p = (p:Ω) := by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ Ω) p
  simp only [map_mul,map_ofNat,map_pow,hmap]
  linear_combination h

private theorem translated {p : ℚ} {x y u v : Ω} (hx : x ≠ 0)
    {h : (W p).Nonsingular x y} {h' : (W p).Nonsingular u v}
    {hT : (W p).Nonsingular 0 0}
    (hX : u*x=4*(p:Ω)^2) (hY : v*x^2= -(4*(p:Ω)^2*y)) :
    Point.some u v h' = Point.some x y h + Point.some 0 0 hT := by
  obtain ⟨h1,h2,h3,h4,h6⟩ := coeffs p
  have he : y^2=x^3+4*(p:Ω)^2*x := by simpa [h1,h2,h3,h4,h6] using (Affine.equation_iff x y).mp h.1
  have hs : (W p).slope x 0 y 0=y/x := by rw [Affine.slope_of_X_ne hx]; simp
  rw [Point.add_of_X_ne hx,Point.some.injEq]
  constructor
  · simp [Affine.addX,hs]
    field_simp
    linear_combination x*hX - he
  · simp [Affine.addY,Affine.negAddY,Affine.negY,Affine.addX,hs]
    field_simp
    linear_combination x*hY + y*he

private theorem realizes {p : ℚ} {c : G → (W p).Point} {hT : (W p).Nonsingular 0 0}
    {u x y : Ω} (hx : x ≠ 0) (hxy : (W p).Nonsingular x y)
    (hc : ∀ σ:G, (σ.toAlgHom u=u ∧ c σ=0) ∨ (σ.toAlgHom u= -u ∧ c σ=Point.some 0 0 hT))
    (hp : ∀ σ:G, σ.toAlgHom u=u → σ.toAlgHom x=x ∧ σ.toAlgHom y=y)
    (hn : ∀ σ:G, σ.toAlgHom u= -u → σ.toAlgHom x*x=4*(p:Ω)^2 ∧
       σ.toAlgHom y*x^2= -(4*(p:Ω)^2*y)) :
    ∃ Q : (W p).Point, ∀ σ:G, c σ = Point.map (W' := D p) σ.toAlgHom Q-Q := by
  refine ⟨Point.some x y hxy, fun σ => ?_⟩
  rcases hc σ with ⟨hs,hz⟩ | ⟨hs,hc'⟩
  · obtain ⟨h1,h2⟩ := hp σ hs
    rw [hz,eq_sub_iff_add_eq,zero_add,Point.map_some,Point.some.injEq]
    exact ⟨h1.symm,h2.symm⟩
  · obtain ⟨h1,h2⟩ := hn σ hs
    rw [hc',eq_sub_iff_add_eq,add_comm,Point.map_some]
    exact (translated hx h1 h2).symm

theorem realize_normalized {p : ℚ} (hp : p ≠ 0) {s : ℚ} {u : Ω}
    (hs : s=1 ∨ s= -1 ∨ s=p ∨ s= -p) (hu : u^2=(s:Ω))
    {c : G → (W p).Point} {hT : (W p).Nonsingular 0 0}
    (hc : ∀ σ:G, (σ.toAlgHom u=u ∧ c σ=0) ∨ (σ.toAlgHom u= -u ∧ c σ=Point.some 0 0 hT)) :
    ∃ Q : (W p).Point, ∀ σ:G, c σ = Point.map (W' := D p) σ.toAlgHom Q-Q := by
  have hp0 : (p:Ω) ≠ 0 := Rat.cast_ne_zero.mpr hp
  have case_p (m : ℚ) (hm : m^2=p^2) (hmu : u^2=(m:Ω)) :
      ∃ Q : (W p).Point, ∀ σ:G, c σ = Point.map (W' := D p) σ.toAlgHom Q-Q := by
    have hm' : (m:Ω)^2=(p:Ω)^2 := by exact_mod_cast hm
    have hm0 : (m:Ω) ≠ 0 := by intro hz; rw [hz,zero_pow (by decide : 2 ≠ 0)] at hm'; exact (pow_ne_zero 2 hp0) hm'.symm
    have he : (4*(m:Ω)*u)^2=(2*(m:Ω))^3+4*(p:Ω)^2*(2*(m:Ω)) := by
      linear_combination 16*(m:Ω)^2*hmu + 8*(m:Ω)*hm'
    apply realizes (x:=2*(m:Ω)) (y:=4*(m:Ω)*u) (mul_ne_zero two_ne_zero hm0) (ns' hp he) hc
    · intro σ h; simp only [map_mul,map_ofNat,map_ratCast,map_zero,h,and_self]
    · intro σ h
      simp only [map_mul,map_ofNat,map_ratCast,h]
      constructor <;> first | linear_combination 4*hm' | linear_combination -16*(m:Ω)*u*hm'
  rcases hs with h | h | h | h <;> subst s
  · push_cast at hu
    rcases sq_eq_one_iff.mp hu with h | h <;> subst u <;>
      refine ⟨0,fun σ => ?_⟩ <;> have hσ := hc σ <;> norm_num at hσ ⊢ <;> exact hσ
  · push_cast at hu
    have hu0 : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
    have he : (0:Ω)^2=(2*(p:Ω)*u)^3+4*(p:Ω)^2*(2*(p:Ω)*u) := by
      linear_combination -8*(p:Ω)^3*u*hu
    apply realizes (x:=2*(p:Ω)*u) (y:=0) (mul_ne_zero (mul_ne_zero two_ne_zero hp0) hu0) (ns' hp he) hc
    · intro σ h; simp only [map_mul,map_ofNat,map_ratCast,map_zero,h,and_self]
    · intro σ h
      simp only [map_mul,map_ofNat,map_ratCast,h,map_zero,zero_mul,mul_zero,neg_zero,and_true]
      linear_combination -4*(p:Ω)^2*hu
  · exact case_p p rfl hu
  · exact case_p (-p) (by ring) hu

end
end BSDPositiveDualPoints
#print axioms BSDPositiveDualPoints.realize_normalized
