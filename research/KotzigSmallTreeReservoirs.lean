import research.KotzigSmallTreeOccupancy

/-! # The simultaneous degree and occupancy events for MPS Lemma 6.6 -/
namespace KotzigSmallTreeReservoirs
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigThinning KotzigCyclicPrescribed
  KotzigRandomSwitcher KotzigExactRequest KotzigSmallTreeOccupancy

structure Prepared {n : ℕ} (hn : 0 < n) (A B D : Field n) (q p b ν : ℝ) : Prop where
  ordinary : ∀ v, (q/4)*(p*(1-b))*n ≤ ((KotzigDegrees.available (nd n hn) B v).card:ℝ)
  special : ∀ v, (q/4)*(p*b)*n ≤ ((KotzigDegrees.available (nd n hn) D v).card:ℝ)
  sparse : ∀ d, ((edges (nd n hn) (verts D) (verts A) d).card:ℝ) ≤ ν*n/2

private theorem degree {n : ℕ} (hn : 0 < n) {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ)
    (Y : Ω → Field n) (c a : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (h : HasLaw ρ Y (rates c a)) :
    prob ρ (fun w => ∃ v, ((KotzigDegrees.available (nd n hn) (Y w) v).card:ℝ) < c*a*n) ≤
      (2*(n:ℝ)+1)*(2*Real.exp (-(c*a*n)/8)) := by
  rw [h (fun z => ∃ v, ((KotzigDegrees.available (nd n hn) z v).card:ℝ) < c*a*n)]
  simpa using KotzigDegrees.degrees_failure (nd n hn) (nd_two hn) c a c0 a0 c1 a1

private theorem degree_small (c a ε : ℝ) (c0 : 0 < c) (a0 : 0 < a) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (2*(n:ℝ)+1)*(2*Real.exp (-(c*a*n)/8)) < ε := by
  filter_upwards [(KotzigDegrees.degrees_rate c0 a0).eventually_lt_const ε0,eventually_ge_atTop 1] with n lt hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (2*(n:ℝ)+1)*(2*Real.exp (-(c*a*n)/8)) by positivity)]

private theorem three {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (A B C E : Ω → Prop) (sub : ∀ w, E w → A w ∨ B w ∨ C w) :
    prob ρ E ≤ prob ρ A+prob ρ B+prob ρ C := by
  classical
  unfold prob; simp only [← sum_add_distrib]; apply sum_le_sum
  intro w _
  have point := sub w
  by_cases a : A w <;> by_cases b : B w <;> by_cases c : C w <;> by_cases e : E w <;> (simp_all; try linarith [nn w])

/-- Expose an active product-marginal field, then assign its designated
vertices with a fresh mask. The colour mask splits the active q/2 palette
into two equal parts. All colours satisfy the R2 bound simultaneously. -/
theorem prepared_whp (q p b ν ε : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (p0 : 0 < p) (p1 : p ≤ 1)
    (b0 : 0 < b) (b1 : b < 1) (ν0 : 0 < ν) (ε0 : 0 < ε) (room : 6*b*p^2 ≤ ν/4) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      (∑ w, ρ w) = 1 → ∀ A : Ω → Field n, HasLaw ρ A (rates (q/2) p) →
      prob (extend ρ (rates (1/2) b)) (fun w => ¬Prepared hn (A w.1) (masked false (A w.1) w.2)
        (masked true (A w.1) w.2) q p b ν) < ε := by
  let δ := ν/8
  let t := min (1/4:ℝ) (δ/96)
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  have t0 : 0 < t := lt_min (by norm_num) (by positivity)
  have t4 : t*4 ≤ 1 := by have := min_le_left (1/4:ℝ) (δ/96); dsimp [t]; linarith
  have ts : 96*t ≤ δ := by have := min_le_right (1/4:ℝ) (δ/96); dsimp [t]; linarith
  let z := Real.exp (-t*δ/2)
  have z1 : z < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos t0 δ0])
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (Real.exp_pos (-t*δ/2)).le z1).const_mul (4:ℝ)
  simp only [pow_one,mul_zero] at lim
  have small : 0 < ε/3 := by positivity
  have positive := sub_pos.mpr b1
  filter_upwards [lim.eventually_lt_const small,degree_small (q/4) (p*b) _ (by positivity) (by positivity) small,
    degree_small (q/4) (p*(1-b)) _ (by positivity) (by positivity) small,eventually_ge_atTop 1] with n geo goodD goodB hn'
  intro hn Ω _ ρ nn norm A law
  classical
  let mask : Fin n ⊕ Host n → ℝ := rates (1/2) b
  let ρ' := extend ρ mask
  let B (w : Ω × Field n) := masked false (A w.1) w.2
  let D (w : Ω × Field n) := masked true (A w.1) w.2
  have bl : HasLaw ρ' B (rates (q/4) (p*(1-b))) := by
    have eq : (fun i => rates (K:=Fin n) (V:=Host n) (q/2) p i*(1-mask i)) = rates (q/4) (p*(1-b)) := by
      funext i; cases i
      · dsimp [rates,mask]; ring
      · rfl
    simpa only [Bool.false_eq_true,↓reduceIte,eq] using thin_law ρ A (rates (q/2) p) mask law false
  have dl : HasLaw ρ' D (rates (q/4) (p*b)) := by
    have eq : (fun i => rates (K:=Fin n) (V:=Host n) (q/2) p i*mask i) = rates (q/4) (p*b) := by
      funext i; cases i
      · dsimp [rates,mask]; ring
      · rfl
    simpa only [↓reduceIte,eq] using thin_law ρ A (rates (q/2) p) mask law true
  let Low (Y : Ω × Field n → Field n) (s : ℝ) (w : Ω × Field n) :=
    ∃ v, ((KotzigDegrees.available (nd n hn) (Y w) v).card:ℝ) < (q/4)*s*n
  have lb : prob ρ' (Low B (p*(1-b))) < ε/3 := (degree hn ρ' B _ _ (by positivity) (by linarith)
    (by positivity) ((mul_le_mul_of_nonneg_left (show 1-b ≤ 1 by linarith) p0.le).trans (by simpa using p1)) bl).trans_lt goodB
  have ld : prob ρ' (Low D (p*b)) < ε/3 := (degree hn ρ' D _ _ (by positivity) (by linarith)
    (by positivity) ((mul_le_mul_of_nonneg_left b1.le p0.le).trans (by simpa using p1)) dl).trans_lt goodD
  let heavy (d : Fin n) (w : Ω × Field n) := ν*n/2 < ((edges (nd n hn) (verts (D w)) (verts (A w.1)) d).card:ℝ)
  have nn' (w : Ω × Field n) : 0 ≤ ρ' w := mul_nonneg (nn _) (weight_nonneg mask
    (fun i => by cases i <;> first | exact b0.le | norm_num [mask,rates])
    (fun i => by cases i <;> first | exact b1.le | norm_num [mask,rates]) _)
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have limit (d) : prob ρ' (heavy d) ≤ 4*z^n := by
    apply le_trans (prob_mono ρ' nn' ?_) ((single hn ρ nn norm A (q/2) p (1/2) b t (δ*n) p0.le p1
      (by norm_num) (by norm_num) b0.le b1.le t0.le t4 law d).trans ?_)
    · intro w large
      apply lt_of_le_of_lt _ large
      change b*p^2*(2*(2*(n:ℝ)+1))+(1+b)*(δ*n) ≤ ν*n/2
      dsimp [δ]
      nlinarith [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) n),
        mul_nonneg (mul_nonneg b0.le (sq_nonneg p)) (sub_nonneg.mpr nr),
        mul_nonneg (sub_nonneg.mpr b1.le) (mul_nonneg ν0.le (Nat.cast_nonneg (α:=ℝ) n))]
    · rw [show z^n = Real.exp (n*(-t*δ/2)) by rw [Real.exp_nat_mul]]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith [mul_nonneg (sub_nonneg.mpr nr) (sq_nonneg t),
        mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr ts)) (Nat.cast_nonneg (α:=ℝ) n)]
  have uni := union_bound univ ρ' (fun w _ => nn' w) univ heavy _ (fun d _ => limit d)
  have hv : prob ρ' (fun w => ∃ d, heavy d w) < ε/3 := by
    apply lt_of_le_of_lt _ (show (n:ℝ)*(4*z^n) < ε/3 by linarith)
    simp only [card_univ,Fintype.card_fin] at uni
    apply le_trans _ uni
    unfold prob
    apply sum_le_sum
    intro w _
    by_cases h : ∃ d, heavy d w <;> simp [h]
  apply lt_of_le_of_lt (three ρ' nn' (Low B (p*(1-b))) (Low D (p*b)) (fun w => ∃ d, heavy d w) _ ?_) _
  · intro w fail
    by_contra! no
    exact fail ⟨fun v => le_of_not_gt (fun h => no.1 ⟨v,h⟩),
      fun v => le_of_not_gt (fun h => no.2.1 ⟨v,h⟩),fun d => le_of_not_gt (fun h => no.2.2 d h)⟩
  · linarith

end KotzigSmallTreeReservoirs
