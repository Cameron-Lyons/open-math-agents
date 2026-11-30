import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

namespace ShaCubic
open WeierstrassCurve
variable {K : Type*} [Field K] [CharZero K]

def cubic (E : WeierstrassCurve K) (x : K) : K :=
  x^3 + (E.b₂/4)*x^2 + (E.b₄/2)*x + E.b₆/4

/-- Translating by a root gives t(t²+At+B); the discriminant of E is
16 B² times the discriminant of the remaining quadratic. -/
theorem shifted_discriminant (E : WeierstrassCurve K) (r : K) (hr : cubic E r=0) :
    let A := 3*r+E.b₂/4
    let B := 3*r^2+2*(E.b₂/4)*r+E.b₄/2
    E.Δ = 16*B^2*(A^2-4*B) := by
  dsimp only
  let u := E.b₂/4
  let v := E.b₄/2
  let w := E.b₆/4
  have d : E.Δ = 16*(u^2*v^2-4*v^3-4*u^3*w-27*w^2+18*u*v*w) := by
    dsimp [u,v,w,Δ,b₂,b₄,b₆,b₈]; ring
  have hw : w = -(r^3+u*r^2+v*r) := by change r^3+u*r^2+v*r+w=0 at hr; linear_combination hr
  rw [d,hw]
  change _ = 16*(3*r^2+2*u*r+v)^2*((3*r+u)^2-4*(3*r^2+2*u*r+v))
  ring

theorem other_root_iff (E : WeierstrassCurve K) [E.IsElliptic] (r : K) (hr : cubic E r=0) :
    (∃ s : K, s ≠ r ∧ cubic E s=0) ↔ IsSquare E.Δ := by
  let A := 3*r+E.b₂/4
  let B := 3*r^2+2*(E.b₂/4)*r+E.b₄/2
  have hd : E.Δ=16*B^2*(A^2-4*B) := shifted_discriminant E r hr
  have hΔ : E.Δ≠0 := E.coe_Δ' ▸ E.Δ'.ne_zero
  have hb : B ≠ 0 := fun h => hΔ (by simp [hd,h])
  have hf (t : K) : cubic E (r+t)=t*(t^2+A*t+B) := by
    dsimp [cubic,A,B] at hr ⊢
    linear_combination hr
  constructor
  · rintro ⟨s,hs,hroot⟩
    let t := s-r
    have ht : t≠0 := sub_ne_zero.mpr hs
    have hsum : r+t=s := by dsimp [t]; ring
    have he := hf t
    rw [hsum,hroot] at he
    have H := (mul_eq_zero.mp he.symm).resolve_left ht
    refine ⟨4*B*(2*t+A),?_⟩
    rw [hd]
    linear_combination -64*B^2*H
  · rintro ⟨z,hz⟩
    let w := z/(4*B)
    have hw : w^2=A^2-4*B := by
      dsimp [w]; field_simp [hb]; linear_combination hz.symm.trans hd
    let t := (-A+w)/2
    have ht : t^2+A*t+B=0 := by dsimp [t]; linear_combination hw/4
    have hn : t ≠ 0 := fun h => hb (by simpa [h] using ht)
    exact ⟨r+t,by simpa using hn,by rw [hf,ht,mul_zero]⟩

omit [CharZero K] in
/-- A square descends through any degree-three extension, by taking norms. -/
theorem square_cubic_extension {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    (h : Module.finrank K L=3) (d : K) :
    IsSquare (algebraMap K L d) ↔ IsSquare d := by
  constructor
  · rintro ⟨z,hz⟩
    by_cases h0 : d=0
    · simp [h0]
    have hn := congrArg (Algebra.norm K) hz
    rw [Algebra.norm_algebraMap,h,map_mul] at hn
    refine ⟨Algebra.norm K z/d,?_⟩
    field_simp [h0]
    linear_combination hn
  · rintro ⟨z,rfl⟩
    exact ⟨algebraMap K L z,map_mul _ _ _⟩

theorem root_field_criterion {L : Type*} [Field L] [CharZero L] [Algebra K L]
    [FiniteDimensional K L] (h : Module.finrank K L=3) (E : WeierstrassCurve K)
    [E.IsElliptic] (r : L) (hr : cubic (E.baseChange L) r = 0) :
    (∃ s : L, s ≠ r ∧ cubic (E.baseChange L) s=0) ↔ IsSquare E.Δ := by
  letI : (E.baseChange L).IsElliptic := (inferInstance : (E.map (algebraMap K L)).IsElliptic)
  rw [other_root_iff _ _ hr]
  change IsSquare (E.map (algebraMap K L)).Δ ↔ _
  rw [map_Δ]
  exact square_cubic_extension h _

#print axioms root_field_criterion
#print axioms other_root_iff
#print axioms square_cubic_extension
end ShaCubic
