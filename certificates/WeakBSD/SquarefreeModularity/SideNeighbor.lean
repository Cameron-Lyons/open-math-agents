import ComplementTests

/-! The other degree-two neighbors of the congruent-number curve. Replacing
t by -t exchanges the two roots away from (0,0). -/
namespace SideNeighbor
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {K : Type*} [Field K]
abbrev model (a b : K) : Affine K := ⟨0,a,0,b,0⟩
abbrev neighbor (t : K) := model (-6*t) (t^2)

theorem eqn (a b x y : K) : (model a b).Equation x y ↔ y^2=x*(x^2+a*x+b) := by
  rw [equation_iff]
  simp only [zero_mul,add_zero]
  ring_nf

theorem translated (t : K) :
    (⟨1,t,0,0⟩ : VariableChange K) • model 0 (-t^2) = model (3*t) (2*t^2) := by
  ext <;> simp [model,variableChange_def] <;> ring

theorem quotient_model (t : K) :
    model (-2*(3*t)) ((3*t)^2-4*(2*t^2))=neighbor t := by
  ext <;> dsimp <;> ring

theorem forward_equation (a b x y : K) (hx : x≠0) (h : (model a b).Equation x y) :
    (model (-2*a) (a^2-4*b)).Equation (x+a+b/x) (y*(x^2-b)/x^2) := by
  rw [eqn] at h ⊢
  field_simp
  linear_combination (x^2-b)^2 * h

theorem invariants (t : ℚ) : (neighbor t).c₄=528*t^2 ∧ (neighbor t).c₆=12096*t^3 ∧
    (neighbor t).Δ=512*t^6 := by
  constructor
  · simp [c₄,b₂,b₄]; ring
  constructor
  · simp [c₆,b₂,b₄,b₆]; ring
  · simp [Δ,b₂,b₄,b₆,b₈]; ring

theorem invariant_ratio (t : ℚ) (ht : t≠0) : (neighbor t).c₄^3/(neighbor t).Δ=66^3 := by
  rw [(invariants t).1,(invariants t).2.2]
  field_simp
  ring

theorem outside (t : ℚ) (ht : t≠0) : ComplementTests.Outside (neighbor t) := by
  have nonzero : (neighbor t).c₆ ≠ 0 := by rw [(invariants t).2.1]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  have zero (a : ℚ) : (ComplementTests.short a).c₆=0 := by simp [c₆,b₂,b₄,b₆]
  intro p _ _ v
  constructor <;> intro e <;> apply nonzero <;> rw [e,variableChange_c₆,zero,mul_zero]

theorem only_rational_two_root (t x : ℚ) (ht : t≠0) (he : (neighbor t).Equation x 0) : x=0 := by
  rw [eqn] at he
  rcases mul_eq_zero.mp (by simpa using he.symm : x*(x^2+-6*t*x+t^2)=0) with hx | hx
  · exact hx
  · exfalso
    apply Nat.prime_two.not_isSquare
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(x-3*t)/(2*t),?_⟩
    push_cast
    field_simp
    linear_combination -hx

#print axioms translated
#print axioms forward_equation
#print axioms invariant_ratio
#print axioms outside
#print axioms only_rational_two_root
end
end SideNeighbor
