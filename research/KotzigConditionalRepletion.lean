import research.KotzigRepletePartition
import research.KotzigThinning

/-! # Retaining repletion for anchors chosen before one fresh mask
The anchors and target reservoir can have arbitrary dependence on the original
outcome. The conditional bound is uniform and is averaged only after the mask
is drawn. This is the thinning used between MPS Theorems 2.5 and 2.6. -/
namespace KotzigConditionalRepletion
open Finset Filter KotzigReservoir KotzigRandomSwitcher KotzigCyclicPrescribed KotzigCoupling
  KotzigFinishingLaw KotzigThinning

def Replete {n : ℕ} (hn : 0 < n) (X Z : Finset (Host n)) (s : ℝ) : Prop :=
  ∀ d, s ≤ ((edges (nd n hn) X Z d).card:ℝ)

/-- Explicit finite probability bound, including the union over all n colours. -/
theorem loss {n : ℕ} (hn : 0 < n) (X Z : Finset (Host n)) (s p t x : ℝ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t4 : t*4 ≤ 1) (rich : Replete hn X Z s) :
    prob (bitMass p) (fun w => ¬Replete hn X (Z ∩ bitSet w) (p*s-x)) ≤
      n*(2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x)) := by
  classical
  let E := edges (nd n hn) X Z
  let a (d : Fin n) (i : Host n) := ((E d).filter (fun e => e.2=i)).card
  have cap d i : a d i ≤ 4 := by
    apply le_trans (card_le_card ?_) (edge_load _ (nd_symm hn) (nd_two hn) X Z d i)
    exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,.inr (mem_filter.mp he).2⟩
  have sum (d) (U : Finset (Host n)) : ∑ i ∈ U, a d i = (edges (nd n hn) X (Z ∩ U) d).card := by
    dsimp only [a]; rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext e; simp only [E,edges,mem_filter,mem_product,mem_inter]; tauto
  let bad (d : Fin n) (w : Host n → Bool) := ((edges (nd n hn) X (Z ∩ bitSet w) d).card:ℝ) < p*s-x
  have one (d) : prob (bitMass p) (bad d) ≤ 2*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x) := by
    have h := KotzigRepleteSampling.weighted_tail (a d) (cap d) p t x p0 p1 t0 t4
    push_cast at h
    apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) ?_) h
    intro w small
    rw [← Nat.cast_sum,← Nat.cast_sum,sum,sum,inter_univ]
    change ((edges (nd n hn) X (Z ∩ bitSet w) d).card:ℝ) < p*s-x at small
    have := mul_le_mul_of_nonneg_left (rich d) p0
    exact le_abs.mpr (.inr (by linarith))
  have uni := union_bound univ (bitMass p) (fun w _ => bitMass_nonneg p0 p1 w) univ bad _
    (fun d _ => one d)
  simpa [prob,Replete,bad,lt_sub_iff_add_lt] using uni

/-- An independent p-sample of the original target retains at least half
the expected linear lower bound, uniformly over the original pair. -/
theorem fraction (p ξ ε : ℝ) (p0 : 0 < p) (p1 : p ≤ 1) (ξ0 : 0 < ξ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ X Z : Finset (Host n), Replete hn X Z (ξ*n) →
      prob (bitMass p) (fun w => ¬Replete hn X (Z ∩ bitSet w) ((p*ξ/2)*n)) < ε := by
  let t := min (1/4:ℝ) ((p*ξ)/192)
  have t0 : 0 < t := lt_min (by norm_num) (by positivity)
  have t4 : t*4 ≤ 1 := by have := min_le_left (1/4:ℝ) ((p*ξ)/192); dsimp [t]; linarith
  have ts : 192*t ≤ p*ξ := by have := min_le_right (1/4:ℝ) ((p*ξ)/192); dsimp [t]; linarith
  let q := Real.exp (-t*(p*ξ)/4)
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos t0 (mul_pos p0 ξ0)])
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (Real.exp_pos (-t*(p*ξ)/4)).le q1).const_mul (2:ℝ)
  simp only [mul_zero,pow_one] at lim
  filter_upwards [lim.eventually_lt_const ε0,eventually_ge_atTop 1] with n small hn
  intro pos X Z rep
  have eq : p*(ξ*n)-(p*ξ)*n/2 = (p*ξ/2)*n := by ring
  have h := loss pos X Z (ξ*n) p t ((p*ξ)*n/2) p0.le p1 t0.le t4 rep
  rw [eq] at h
  apply h.trans_lt
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have expSmall : Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*((p*ξ)*n/2)) ≤ q^n := by
    rw [show q^n = Real.exp (n*(-t*(p*ξ)/4)) by rw [Real.exp_nat_mul]]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (sq_nonneg t),
      mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr ts)) (Nat.cast_nonneg (α:=ℝ) n)]
  linarith [mul_le_mul_of_nonneg_left expSmall (Nat.cast_nonneg (α:=ℝ) n)]

/-- At fixed repletion density, an independent half-sample retains a quarter
of the original lower bound with failure tending to zero, uniformly in X,Z. -/
theorem half (ξ ε : ℝ) (ξ0 : 0 < ξ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ X Z : Finset (Host n), Replete hn X Z (ξ*n) →
      prob (bitMass (1/2)) (fun w => ¬Replete hn X (Z ∩ bitSet w) ((ξ/4)*n)) < ε := by
  simpa only [show (1/2:ℝ)*ξ/2 = ξ/4 by ring] using fraction (1/2) ξ ε (by norm_num) (by norm_num) ξ0 ε0

/-- Projection of independent vertex and colour masks onto the vertex mask. -/
theorem project_mask {K V : Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V] (p : ℝ) (E : (V → Bool) → Prop) :
    prob (bitMass (A:=K ⊕ V) p) (fun w => E (fun v => w (.inr v))) = prob (bitMass p) E := by
  classical
  let e := (Equiv.sumArrowEquivProdArrow K V Bool).symm
  unfold prob
  rw [← e.sum_comp,Fintype.sum_prod_type]
  have fac (k : K → Bool) (v : V → Bool) : bitMass p (e (k,v)) = bitMass p k * bitMass p v := by
    unfold bitMass
    rw [Fintype.prod_sum_type]
    rfl
  have atV (k : K → Bool) (v : V → Bool) : (fun i => e (k,v) (.inr i)) = v := rfl
  simp_rw [atV,fac,← mul_ite_zero,← mul_sum]
  rw [← sum_mul]
  have norm := bit_cylinders (A:=K) p ∅
  simp at norm
  rw [norm,one_mul]

/-- Average a uniform conditional estimate over an arbitrary initial coupling. -/
theorem average {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (norm : ∑ w, ρ w = 1) (p : ℝ) (E : Ω → (A → Bool) → Prop) (b : ℝ)
    (cond : ∀ w, prob (bitMass p) (E w) ≤ b) :
    prob (extend ρ (fun _ => p)) (fun w => E w.1 w.2) ≤ b := by
  classical
  unfold prob
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ w, ρ w * prob (bitMass p) (E w) := by
      apply sum_congr rfl
      intro w _
      unfold prob extend
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      by_cases h : E w z <;> simp [h,weight,bitMass]
    _ ≤ ∑ w, ρ w*b := sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (cond w) (nn w))
    _ = b := by rw [← sum_mul,norm,one_mul]

end KotzigConditionalRepletion
