import research.KotzigInducedEdgeTail
import research.KotzigExactRequest

/-! # Edges from designated small-tree vertices into the active reservoirs
Quantitative form of property R2 in MPS Lemma 6.6. First expose the active
union, then expose the fresh mask assigning its special vertices. -/
namespace KotzigSmallTreeOccupancy
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigThinning
  KotzigCyclicPrescribed KotzigRandomSwitcher KotzigInducedEdgeTail KotzigExactRequest

theorem vertex_law {K V : Type*} [Fintype K] [Fintype V] [DecidableEq K] [DecidableEq V]
    (c p : ℝ) (E : (V → Bool) → Prop) :
    mass (rates (K:=K) c p) (fun w => E (fun v => w (.inr v))) = prob (bitMass p) E := by
  classical
  let e := (Equiv.sumArrowEquivProdArrow K V Bool).symm
  unfold mass prob
  rw [← e.sum_comp,Fintype.sum_prod_type]
  have fac (k : K → Bool) (v : V → Bool) :
      weight (rates c p) (e (k,v)) = bitMass c k * bitMass p v := by
    unfold weight bitMass
    rw [Fintype.prod_sum_type]
    rfl
  have atV (k : K → Bool) (v : V → Bool) : (fun i => e (k,v) (.inr i)) = v := rfl
  simp_rw [atV,fac,← mul_ite_zero,← mul_sum]
  rw [← sum_mul]
  have norm := bit_cylinders (A:=K) c ∅
  simp at norm
  rw [norm,one_mul]

theorem average {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (norm : ∑ w, ρ w = 1) (p : A → ℝ) (E : Ω → (A → Bool) → Prop) (b : ℝ)
    (cond : ∀ w, mass p (E w) ≤ b) :
    prob (extend ρ p) (fun w => E w.1 w.2) ≤ b := by
  classical
  unfold prob
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ w, ρ w * mass p (E w) := by
      apply sum_congr rfl
      intro w _
      unfold mass extend
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      by_cases h : E w z <;> simp [h]
    _ ≤ ∑ w, ρ w*b := sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (cond w) (nn w))
    _ = b := by rw [← sum_mul,norm,one_mul]

private theorem union {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (E A B : Ω → Prop) (sub : ∀ w, E w → A w ∨ B w) : prob ρ E ≤ prob ρ A+prob ρ B := by
  classical
  unfold prob; rw [← sum_add_distrib]; apply sum_le_sum
  intro w _
  have point := sub w
  by_cases a : A w <;> by_cases b : B w <;> by_cases e : E w <;> simp_all

/-- For a single colour, up to an additive error (1+b)x, the maximum
expected count in this bound is b p² times the full directed class. The
vertex mask has density b and the active vertex union has density p. -/
theorem single {n : ℕ} (hn : 0 < n) {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (norm : ∑ w, ρ w = 1) (A : Ω → Field n) (c p k b t x : ℝ)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (k0 : 0 ≤ k) (k1 : k ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (t0 : 0 ≤ t) (t4 : t*4 ≤ 1) (law : HasLaw ρ A (rates c p)) (d : Fin n) :
    let s (w : Ω × Field n) := masked true (A w.1) w.2
    prob (extend ρ (rates k b)) (fun w => b*p^2*(2*(2*(n:ℝ)+1))+(1+b)*x <
      ((edges (nd n hn) (verts (s w)) (verts (A w.1)) d).card:ℝ)) ≤
      4*Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x) := by
  classical
  intro s
  let F (Y Z : Finset (Host n)) : ℝ := (edges (nd n hn) Y Z d).card
  let T := Real.exp ((2*(n:ℝ)+1)*(t*4)^2-t*x)
  let L (w : Ω) := x ≤ |F (verts (A w)) (verts (A w))-p^2*(2*(2*n+1))|
  let H (w : Ω × Field n) := x ≤ |F (verts (s w)) (verts (A w.1))-b*F (verts (A w.1)) (verts (A w.1))|
  have l : prob ρ L ≤ 2*T := by
    have h := internal_tail hn d p t x p0 p1 t0 t4
    rw [edges_count] at h
    push_cast at h
    exact (law (fun z => x ≤ |F (verts z) (verts z)-p^2*(2*(2*n+1))|)).le.trans
      ((vertex_law (K:=Fin n) c p (fun z => x ≤ |F (bitSet z) (bitSet z)-p^2*(2*(2*n+1))|)).le.trans h)
  have mask_eq (w : Ω × Field n) : verts (s w) = verts (A w.1) ∩ bitSet (fun v => w.2 (.inr v)) := by
    ext i; simp [s,verts,bitSet,masked]
  have h : prob (extend ρ (rates k b)) H ≤ 2*T := by
    apply average ρ nn norm (rates k b) (fun w m => H (w,m)) (2*T)
    intro w
    let Y := verts (A w)
    let E (m : Host n → Bool) := x ≤ |F (Y ∩ bitSet m) Y-b*F Y Y|
    have eq (m : Field n) : H (w,m) ↔ E (fun v => m (.inr v)) := by dsimp [H,E,Y]; rw [mask_eq]
    simp_rw [eq]
    exact (vertex_law (K:=Fin n) k b E).le.trans (left_tail hn Y Y d b t x b0 b1 t0 t4)
  have nn' (w : Ω × Field n) : 0 ≤ extend ρ (rates k b) w :=
    mul_nonneg (nn _) (weight_nonneg (rates k b) (fun i => by cases i <;> assumption) (fun i => by cases i <;> assumption) _)
  have split := union (extend ρ (rates k b)) nn' _ (fun w => L w.1) H (fun w (big :
      b*p^2*(2*(2*(n:ℝ)+1))+(1+b)*x < F (verts (s w)) (verts (A w.1))) => by
    by_contra! no
    have lo := (abs_lt.mp (lt_of_not_ge no.1)).2
    have hi := (abs_lt.mp (lt_of_not_ge no.2)).2
    change F (verts (A w.1)) (verts (A w.1))-p^2*(2*(2*n+1)) < x at lo
    change F (verts (s w)) (verts (A w.1))-b*F (verts (A w.1)) (verts (A w.1)) < x at hi
    nlinarith [mul_le_mul_of_nonneg_left lo.le b0])
  rw [marginal] at split
  change _ ≤ 4*T
  linarith

end KotzigSmallTreeOccupancy
