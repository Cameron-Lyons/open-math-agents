import research.KotzigFinishingEstimate

/-! # Splitting a marginal reservoir on an enlarged probability space -/
namespace KotzigThinning
open Finset KotzigCoupling KotzigFinishingLaw
variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

noncomputable def extend (ρ : Ω → ℝ) (p : A → ℝ) (w : Ω × (A → Bool)) := ρ w.1 * weight p w.2

private theorem norm (p : A → ℝ) : (∑ w, weight p w) = 1 := by
  simpa using KotzigDegrees.cylinder p ∅

theorem marginal (ρ : Ω → ℝ) (p : A → ℝ) (E : Ω → Prop) :
    prob (extend ρ p) (fun w => E w.1) = prob ρ E := by
  classical
  unfold prob
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro ω _
  by_cases e : E ω <;> simp [e,extend,← mul_sum,norm]

theorem lift_law {B : Type*} [Fintype B] [DecidableEq B] (ρ : Ω → ℝ) (p : A → ℝ)
    (X : Ω → B → Bool) (q : B → ℝ) (h : HasLaw ρ X q) :
    HasLaw (extend ρ p) (fun w => X w.1) q := fun E => (marginal ρ p (fun ω => E (X ω))).trans (h E)

private theorem law_sum {B : Type*} [Fintype B] [DecidableEq B] (ρ : Ω → ℝ)
    (X : Ω → B → Bool) (q : B → ℝ) (h : HasLaw ρ X q) (f : (B → Bool) → ℝ) :
    ∑ ω, ρ ω*f (X ω) = ∑ x, weight q x * f x := by
  classical
  have one (x : B → Bool) : (∑ ω, if X ω = x then ρ ω else 0) = weight q x := by
    have ht := h (fun y => y = x)
    calc
      _ = prob ρ (fun ω => X ω = x) := by
        unfold prob; apply sum_congr rfl; intro ω _; by_cases e : X ω = x <;> simp [e]
      _ = _ := ht.trans (by
        unfold mass
        rw [sum_eq_single x]
        · simp
        · intro b _ ne; simp [ne]
        · simp)
  calc
    _ = ∑ ω, ∑ x, (if X ω = x then ρ ω else 0)*f x := by
      apply sum_congr rfl; intro ω _; simp [ite_mul]
    _ = _ := by rw [sum_comm]; simp_rw [← sum_mul,one]

def masked (keep : Bool) (x m : A → Bool) (i : A) := x i && (m i == keep)

private theorem law_fibre (q p : A → ℝ) (keep : Bool) (w : A → Bool) :
    (∑ u : A → Bool, ∑ v : A → Bool, if masked keep u v = w then weight q u * weight p v else 0) =
      weight (fun i => q i*(if keep then p i else 1-p i)) w := by
  classical
  let side (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r
  let F i (a b : Bool) := if (a && (b == keep)) = w i then side (q i) a * side (p i) b else 0
  have term (u v : A → Bool) : (if masked keep u v = w then weight q u * weight p v else 0) =
      ∏ i, F i (u i) (v i) := by
    by_cases e : masked keep u v = w
    · rw [if_pos e,weight,weight,← prod_mul_distrib]
      apply prod_congr rfl; intro i _; exact (if_pos (congrFun e i)).symm
    · rw [if_neg e]; obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
  simp_rw [term,← Fintype.prod_sum]
  rw [← Fintype.prod_sum (fun i a => ∑ b, F i a b)]
  apply prod_congr rfl
  intro i _
  cases keep <;> cases e : w i <;> simp [F,side,e] <;> ring

/-- Intersecting a reservoir with the independently chosen mask or with
its complement preserves the exact product law at the new density. -/
theorem thin_law (ρ : Ω → ℝ) (X : Ω → A → Bool) (q p : A → ℝ) (h : HasLaw ρ X q) (keep : Bool) :
    HasLaw (extend ρ p) (fun w => masked keep (X w.1) w.2) (fun i => q i*(if keep then p i else 1-p i)) := by
  classical
  intro E
  let f (u : A → Bool) := ∑ v : A → Bool, if E (masked keep u v) then weight p v else 0
  have left : prob (extend ρ p) (fun w => E (masked keep (X w.1) w.2)) = ∑ ω, ρ ω*f (X ω) := by
    unfold prob
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro ω _
    dsimp only [f]
    rw [mul_sum]
    apply sum_congr rfl; intro v _
    by_cases e : E (masked keep (X ω) v) <;> simp [e,extend]
  rw [left,law_sum ρ X q h]
  unfold mass
  symm
  calc
    _ = ∑ z : A → Bool, ∑ u : A → Bool, ∑ v : A → Bool,
          if masked keep u v = z then (if E z then weight q u * weight p v else 0) else 0 := by
      apply sum_congr rfl; intro z _
      by_cases e : E z
      · simpa [e] using (law_fibre q p keep z).symm
      · simp [e]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro u _
      rw [sum_comm]
      dsimp only [f]; rw [mul_sum]
      apply sum_congr rfl; intro v _
      rw [sum_eq_single (masked keep u v)]
      · by_cases e : E (masked keep u v) <;> simp [e]
      · intro x _ ne; simp [Ne.symm ne]
      · simp

end KotzigThinning
