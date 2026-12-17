import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded tests and removal of the cutoff

The parameter a is the reciprocal radius 1/R, so the value a = 0
corresponds to the unbounded midpoint. The identities need no positive
lower bound on the lengths of the sides.
-/

open scoped RealInnerProductSpace
namespace RadialTest

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def w (a : ℝ) (x : E) := 1 / (1 + (a * ‖x‖)^2)
noncomputable def f (a : ℝ) (x : E) := w a x * ‖x‖^2 / 2

theorem wp (a : ℝ) (x : E) : 0 < w a x := by
  unfold w
  positivity

theorem wu (a : ℝ) (x : E) : w a x ≤ 1 := by
  unfold w
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a * ‖x‖)]

theorem reduce (a : ℝ) (x : E) : w a x * (a * ‖x‖) ≤ 1 / 2 := by
  unfold w
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (1 - a * ‖x‖)]

theorem nonneg (a : ℝ) (x : E) : 0 ≤ f a x :=
  div_nonneg (mul_nonneg (wp _ _).le (sq_nonneg _)) (by norm_num)

/-- The upper bound a² f ≤ 1/2. -/
theorem bounded (a : ℝ) (x : E) : a^2 * f a x ≤ 1/2 := by
  unfold f w
  have hd : 0 < 1 + (a * ‖x‖)^2 := by positivity
  field_simp
  nlinarith

theorem product_le {a : ℝ} (ha : 0 ≤ a) (x y : E) :
    w a x * w a y * (a * ‖x‖) ≤ 1/2 := by
  calc
    _ ≤ w a x * 1 * (a * ‖x‖) := by
      have := wp a x
      gcongr
      exact wu a y
    _ ≤ 1/2 := by simpa only [mul_one] using reduce a x

theorem diff_weight {a : ℝ} (ha : 0 ≤ a) (x y : E) : |w a x - w a y| ≤ a * ‖x-y‖ := by
  have hx := wp a x
  have hy := wp a y
  have fac : w a x - w a y =
      (w a x * w a y * (a*‖x‖) + w a y * w a x * (a*‖y‖)) * (a * (‖y‖-‖x‖)) := by
    have dx : 0 < 1 + (a * ‖x‖)^2 := by positivity
    have dy : 0 < 1 + (a * ‖y‖)^2 := by positivity
    unfold w
    field_simp
    ring
  rw [fac, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ w a x * w a y * (a*‖x‖) + w a y * w a x * (a*‖y‖)),
    abs_mul, abs_of_nonneg ha, abs_sub_comm]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show w a x * w a y * (a*‖x‖) + w a y * w a x * (a*‖y‖) ≤ 1 by
      linarith only [product_le ha x y,product_le ha y x]) (by positivity))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) ha

variable [InnerProductSpace ℝ E]

noncomputable def G (a : ℝ) (x y : E) := (w a x * w a y / 2) • (x+y)

theorem identity (a : ℝ) (x y : E) : f a y - f a x = ⟪y-x,G a x y⟫ := by
  unfold f G w
  rw [real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
  have hx : 0 < 1 + (a * ‖x‖)^2 := by positivity
  have hy : 0 < 1 + (a * ‖y‖)^2 := by positivity
  field_simp
  ring

theorem symmetric (a : ℝ) (x y : E) : G a x y = G a y x := by
  unfold G
  rw [mul_comm, add_comm]

theorem zero (a : ℝ) : f a (0 : E) = 0 ∧ G a (0 : E) 0 = 0 := by
  simp [f,G]

theorem endpoint (x y : E) : G 0 x y = (1/2 : ℝ) • (x+y) := by
  simp [G,w]

theorem continuous (a : ℝ) (x y : E) :
    ContinuousAt (fun u : ℝ × E × E => G u.1 u.2.1 u.2.2) (a,x,y) := by
  unfold G w
  fun_prop (disch := positivity)

theorem G_bound {a : ℝ} (ha : 0 ≤ a) (x y : E) : a * ‖G a x y‖ ≤ 1/2 := by
  have hx := wp a x
  have hy := wp a y
  have hn : 0 ≤ w a x * w a y / 2 := by positivity
  unfold G
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_add_le x y) hn) ha)
  linarith only [product_le ha x y, product_le ha y x]

/-- Uniform in a, even when the positions are arbitrarily far from zero. -/
theorem uniform {a : ℝ} (ha : 0 ≤ a) (x y : E) :
    ‖G a x y - G a x x‖ ≤ ‖x-y‖ := by
  have hx := wp a x
  have hy := wp a y
  have hxy : w a x * w a y / 2 ≤ 1/2 := by
    have h := mul_le_mul (wu a x) (wu a y) hy.le zero_le_one
    linarith
  rw [show G a x y - G a x x = (w a x * w a y / 2) • (y-x) +
        (w a x * (w a y - w a x)) • x by unfold G; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ w a x * w a y / 2),
      abs_mul, abs_of_pos hx, abs_sub_comm (w a y), norm_sub_rev]
  have h₁ := mul_le_mul_of_nonneg_right hxy (norm_nonneg (x-y))
  have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (diff_weight ha x y) hx.le) (norm_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_right (reduce a x) (norm_nonneg (x-y))
  linarith only [h₁,h₂,h₃]

theorem pair_difference {a : ℝ} (ha : 0 ≤ a) (x y z : E) :
    ‖G a x y - G a z x‖ ≤ ‖x-y‖ + ‖x-z‖ := by
  rw [symmetric a z x]
  have t := norm_sub_le_norm_sub_add_norm_sub (G a x y) (G a x x) (G a x z)
  rw [norm_sub_rev (G a x x)] at t
  exact t.trans (add_le_add (uniform ha x y) (uniform ha x z))

end RadialTest

#print axioms RadialTest.nonneg
#print axioms RadialTest.bounded
#print axioms RadialTest.identity
#print axioms RadialTest.symmetric
#print axioms RadialTest.zero
#print axioms RadialTest.endpoint
#print axioms RadialTest.continuous
#print axioms RadialTest.G_bound
#print axioms RadialTest.diff_weight
#print axioms RadialTest.uniform
#print axioms RadialTest.pair_difference

namespace RadialTest

open Filter Topology MeasureTheory

structure Triangle (E : Type*) [NormedAddCommGroup E] where
  x : E
  y : E
  z : E
  u : E
  v : E
  w : E
  closed : u + v + w = 0

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def limits (T : Triangle E) (D : ℝ) : Prop :=
  ‖T.u‖ ≤ D ∧ ‖T.v‖ ≤ D ∧ ‖T.w‖ ≤ D ∧
  ‖T.x-T.y‖ ≤ D ∧ ‖T.y-T.z‖ ≤ D ∧ ‖T.z-T.x‖ ≤ D

noncomputable def test (a : ℝ) (T : Triangle E) :=
  ⟪T.u, G a T.x T.y⟫ + ⟪T.v, G a T.y T.z⟫ + ⟪T.w, G a T.z T.x⟫

theorem subtract_common (a : ℝ) (T : Triangle E) :
    test a T =
      ⟪T.u,G a T.x T.y - G a T.y T.z⟫ + ⟪T.w,G a T.z T.x - G a T.y T.z⟫ := by
  have hc : ⟪T.u + T.v + T.w, G a T.y T.z⟫ = 0 := by rw [T.closed, inner_zero_left]
  rw [inner_add_left, inner_add_left] at hc
  unfold test
  rw [inner_sub_right, inner_sub_right]
  linarith only [hc]

/-- A deterministic bound, independent of the norms of the positions. -/
theorem domination {a D : ℝ} (ha : 0 ≤ a) (T : Triangle E) (h : limits T D) :
    ‖test a T‖ ≤ 4*D^2 := by
  obtain ⟨hu,_,hw,hxy,hyz,hzx⟩ := h
  have hD : 0 ≤ D := (norm_nonneg _).trans hu
  have dl : ‖G a T.x T.y - G a T.y T.z‖ ≤ D+D := by
    rw [norm_sub_rev]
    have r := pair_difference ha T.y T.z T.x
    rw [norm_sub_rev T.y T.x] at r
    exact r.trans (add_le_add hyz hxy)
  have dr : ‖G a T.z T.x - G a T.y T.z‖ ≤ D+D := by
    have r := pair_difference ha T.z T.x T.y
    rw [norm_sub_rev T.z T.y] at r
    exact r.trans (add_le_add hzx hyz)
  rw [subtract_common]
  apply (norm_add_le _ _).trans
  have h₁ := (norm_inner_le_norm (𝕜 := ℝ) T.u _).trans
    (mul_le_mul hu dl (norm_nonneg _) hD)
  have h₂ := (norm_inner_le_norm (𝕜 := ℝ) T.w _).trans
    (mul_le_mul hw dr (norm_nonneg _) hD)
  exact (add_le_add h₁ h₂).trans (by linarith only)

theorem test_limit (T : Triangle E) : ContinuousAt (fun a => test a T) 0 := by
  unfold test G w
  fun_prop (disch := positivity)

/-- With the midpoint limit positive on a set of positive measure, the
inequalities from the two incidence averages cannot hold simultaneously.
No expectations of individual unbounded midpoints occur here. -/
theorem obstruction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Triangle E) (D : ℝ) (hD : ∀ ω, limits (T ω) D)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (h₀ : Tendsto a atTop (𝓝 0))
    (hm : ∀ s, AEStronglyMeasurable (fun ω => test s (T ω)) μ)
    (hle : ∀ n, (∫ ω, test (a n) (T ω) ∂μ) ≤ 0)
    (hn : ∀ ω, 0 ≤ test 0 (T ω))
    (hp : 0 < μ {ω | 0 < test 0 (T ω)}) : False := by
  have c : Integrable (fun _ : Ω => (4:ℝ)*D^2) μ := integrable_const _
  have hi : Integrable (fun ω => test 0 (T ω)) μ :=
    c.mono' (hm 0) (Eventually.of_forall fun ω => domination le_rfl _ (hD ω))
  have lim : Tendsto (fun n => ∫ ω, test (a n) (T ω) ∂μ) atTop
      (𝓝 (∫ ω, test 0 (T ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (4:ℝ)*D^2) (fun n => hm (a n)) c
    · exact fun n => Eventually.of_forall fun ω => domination (ha n) _ (hD ω)
    · exact Eventually.of_forall fun ω => (test_limit (T ω)).tendsto.comp h₀
  have hup := le_of_tendsto lim (Eventually.of_forall hle)
  have hlow : 0 < ∫ ω, test 0 (T ω) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg hn hi).mpr
    refine lt_of_lt_of_le hp (measure_mono ?_)
    intro ω hw
    exact (show 0 < test 0 (T ω) from hw).ne'
  exact (not_lt_of_ge hup) hlow

end RadialTest

#print axioms RadialTest.subtract_common
#print axioms RadialTest.domination
#print axioms RadialTest.test_limit
#print axioms RadialTest.obstruction

namespace RadialTest

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical in
noncomputable def masked (a : ℝ) (x X : E) : ℝ := if x = 0 then 0 else f a X

theorem masked_limit {X : ℕ → E} {x : E} (a : ℝ) (h : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => masked a x (X n)) atTop (𝓝 (f a x)) := by
  by_cases hx : x = 0
  · subst x
    simp [masked, (zero (E:=E) a).1]
  have c : ContinuousAt (fun y : E => f a y) x := by
    unfold f w
    fun_prop (disch := positivity)
  simpa [masked,hx,Function.comp_def] using c.tendsto.comp h

/-- Edgewise passage to the angular limit. The scaled change q can
diverge on a collapsed edge, even though q times its length converges. -/
theorem side_limit (a : ℝ) (u : E)
    {X Y : ℕ → E} {x y : E} (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    {d q : ℕ → ℝ} {L t : ℝ} (hXY : ∀ n, Y n - X n = d n • u)
    (hxy : y-x = L • u)
    (hd : Tendsto (fun n => q n * d n) atTop (𝓝 t))
    (hL : L ≠ 0 → Tendsto (fun n => q n * L) atTop (𝓝 t)) :
    Tendsto (fun n => q n * (masked a y (Y n) - masked a x (X n))) atTop
      (𝓝 (t * ⟪u, G a x y⟫)) := by
  by_cases h : L = 0
  · rw [h,zero_smul] at hxy
    have heq := sub_eq_zero.mp hxy
    subst y
    by_cases he : x = 0
    · subst x
      simp [masked, (zero (E:=E) a).2]
    have ht : Tendsto (fun n => (a,X n,Y n)) atTop (𝓝 (a,x,x)) :=
      tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds hy)
    have hg : Tendsto (fun n => G a (X n) (Y n)) atTop (𝓝 (G a x x)) := by
      simpa only [Function.comp_def] using (continuous a x x).tendsto.comp ht
    have hin : Tendsto (fun n => ⟪u,G a (X n) (Y n)⟫) atTop (𝓝 ⟪u,G a x x⟫) :=
      (tendsto_const_nhds (x := u)).inner hg
    apply (hd.mul hin).congr'
    refine Eventually.of_forall fun n => ?_
    simp only [masked, if_neg he, identity, hXY, real_inner_smul_left, mul_assoc]
  have hq : Tendsto q atTop (𝓝 (t/L)) := by
    simpa only [mul_div_cancel_right₀ _ h] using (hL h).div_const L
  have hm := hq.mul ((masked_limit a hy).sub (masked_limit a hx))
  rw [identity,hxy,real_inner_smul_left,← mul_assoc,div_mul_cancel₀ _ h] at hm
  exact hm

end RadialTest

#print axioms RadialTest.masked_limit
#print axioms RadialTest.side_limit
