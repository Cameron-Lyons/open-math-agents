import research.KotzigCyclicPrescribed

/-! # Amplifying the cyclic prescribed-colour estimate
Taking the union of two independent sparse reservoirs squares the failure
bound for a decreasing event. This supplies the o(1/n) error needed for
the simultaneous finishing estimates in MPS Section 4.
-/
namespace KotzigAmplification
open Finset KotzigReservoir KotzigCoupling
variable {A : Type*} [Fintype A] [DecidableEq A]

private def joined (u v : A → Bool) (i : A) := u i || v i

private theorem union_fiber (p q : ℝ) (w : A → Bool) :
    (∑ u : A → Bool, ∑ v : A → Bool, if joined u v = w then weight (fun _ => p) u * weight (fun _ => q) v else 0) =
      weight (fun _ => p+q-p*q) w := by
  classical
  let side (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r
  let F (i : A) (a b : Bool) := if (a || b) = w i then side p a * side q b else 0
  have term (u v : A → Bool) : (if joined u v = w then weight (fun _ => p) u * weight (fun _ => q) v else 0) =
      ∏ i, F i (u i) (v i) := by
    by_cases e : joined u v = w
    · rw [if_pos e,weight,weight,← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      exact (if_pos (congrFun e i)).symm
    · rw [if_neg e]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
  simp_rw [term,← Fintype.prod_sum]
  rw [← Fintype.prod_sum (fun i a => ∑ b, F i a b)]
  apply prod_congr rfl
  intro i _
  cases e : w i <;> simp [F,side,e] <;> ring

/-- For a decreasing event, failure on the union forces failure on both independent draws. -/
theorem union_mass (p q : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (E : (A → Bool) → Prop) (down : ∀ u v, bitSet u ⊆ bitSet v → E v → E u) :
    mass (fun _ => p+q-p*q) E ≤ mass (fun _ => p) E * mass (fun _ => q) E := by
  classical
  let W (u v : A → Bool) := weight (fun _ => p) u * weight (fun _ => q) v
  have sup (u v : A → Bool) : bitSet u ⊆ bitSet (joined u v) ∧ bitSet v ⊆ bitSet (joined u v) := by
    constructor <;> intro i hi <;> simpa [bitSet,joined] using
      (show u i = true ∨ v i = true from by first | exact Or.inl (mem_filter.mp hi).2 | exact Or.inr (mem_filter.mp hi).2)
  have law : mass (fun _ => p+q-p*q) E = ∑ u, ∑ v, if E (joined u v) then W u v else 0 := by
    unfold mass
    calc
      _ = ∑ w, ∑ u, ∑ v, if joined u v = w then (if E w then W u v else 0) else 0 := by
        apply sum_congr rfl
        intro w _
        by_cases e : E w
        · simpa [e,W] using (union_fiber p q w).symm
        · simp [e]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        simp
  rw [law]
  unfold mass
  rw [sum_mul]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  have pu := weight_nonneg (fun _ : A => p) (fun _ => p0) (fun _ => p1) u
  have qv := weight_nonneg (fun _ : A => q) (fun _ => q0) (fun _ => q1) v
  by_cases e : E (joined u v)
  · simp [e,down _ _ (sup u v).1 e,down _ _ (sup u v).2 e,W]
  · rw [if_neg e]; split_ifs <;> positivity

open KotzigCyclicPrescribed
private theorem good_mono {n : ℕ} (hn : 0 < n) (p : ℝ) (a b : ℕ) (u v : Host n → Bool)
    (sub : bitSet u ⊆ bitSet v) (ok : Good hn p a b u) : Good hn p a b v := by
  intro U C size bound
  obtain ⟨S,T,G,M,s,t,dis,pal,miss,match'⟩ := ok U C size bound
  exact ⟨S,T,G,M,s,t.trans sub,dis,pal,miss,match'⟩

/-- The amplified estimate, after reserving half the density in the
allowable request-size bound. It is O(1/n²) for linear thresholds. -/
theorem cyclic_square_bound {n : ℕ} (hn : 0 < n) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (a b : ℕ) (ha : 0 < a) :
    mass (fun _ : Host n => p) (fun w => ¬ Good hn (p/2) a b w) *
      ((b:ℝ)*(p/2)^2*a)^4 ≤ (64*((2*n+1:ℕ):ℝ)^3)^2 := by
  let s := p/2
  let E (w : Host n → Bool) := ¬ Good hn s a b w
  have down u v (sub : bitSet u ⊆ bitSet v) : E v → E u :=
    fun fail ok => fail (good_mono hn s a b u v sub ok)
  have s0 : 0 ≤ s := by dsimp [s]; linarith
  have s1 : s ≤ 1 := by dsimp [s]; linarith
  have r0 : 0 ≤ s+s-s*s := by nlinarith [mul_nonneg s0 (sub_nonneg.mpr s1)]
  have rp : s+s-s*s ≤ p := by dsimp [s]; nlinarith [sq_nonneg p]
  have dom := decreasing_mass (fun _ => s+s-s*s) (fun _ => p) (fun _ => r0) (fun _ => rp) (fun _ => p1) E down
  have both := dom.trans (union_mass s s s0 s1 s0 s1 E down)
  let B := ((b:ℝ)*s^2*a)^2
  have base : mass (fun _ => s) E * B ≤ 64*((2*n+1:ℕ):ℝ)^3 := KotzigCyclicPrescribed.failure_bound hn s s0 s1 a b ha
  have nn : 0 ≤ mass (fun _ => s) E := by
    classical
    unfold mass
    apply sum_nonneg; intro w _
    split <;> first | exact weight_nonneg _ (fun _ => s0) (fun _ => s1) _ | exact le_rfl
  have b0 : 0 ≤ B := sq_nonneg _
  calc
    _ = mass (fun _ : Host n => p) E * B^2 := by dsimp [B,s,E]; ring
    _ ≤ (mass (fun _ => s) E*B)^2 := by
      rw [mul_pow,pow_two (mass _ _)]
      exact mul_le_mul_of_nonneg_right both (sq_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg nn b0) base 2

open Filter in
/-- Uniform o(1/n) failure probability for linearly sized source sets and error
tolerances, at fixed density. Requests can be chosen after the reservoir. -/
theorem cyclic_prescribed_o_inv {p α β ε : ℝ} (p0 : 0 < p) (p1 : p ≤ 1)
    (α0 : 0 < α) (β0 : 0 < β) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ a b : ℕ, α*n ≤ a → β*n ≤ b →
      (n:ℝ)*mass (fun _ : Host n => p) (fun w => ¬ Good hn (p/2) a b w) < ε := by
  let D := β*(p/2)^2*α
  have D0 : 0 < D := by dsimp [D]; positivity
  obtain ⟨N,big⟩ := exists_nat_gt (1728^2/(ε*D^4))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro n0 a b aL bL
  have nr : 0 < (n:ℝ) := by exact_mod_cast n0
  have a0 : 0 < a := by exact_mod_cast (mul_pos α0 nr).trans_le aL
  let P := mass (fun _ : Host n => p) (fun w => ¬ Good n0 (p/2) a b w)
  have P0 : 0 ≤ P := by
    classical
    apply sum_nonneg
    intro w _; split <;> first | exact weight_nonneg _ (fun _ => p0.le) (fun _ => p1) _ | exact le_rfl
  have bound := cyclic_square_bound n0 p p0.le p1 a b a0
  change P*_ ≤ _ at bound
  push_cast at bound
  have cap : (64*(2*(n:ℝ)+1)^3)^2 ≤ (64*(3*(n:ℝ))^3)^2 := by
    have one : (1:ℝ) ≤ n := by exact_mod_cast n0
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by norm_num)
  have coef : D*(n:ℝ)^2 ≤ (b:ℝ)*(p/2)^2*a := by
    calc
      _ = ((β*n)*(p/2)^2)*(α*n) := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right bL (sq_nonneg _)) aL (by positivity) (by positivity)
  have summary : P*D^4*(n:ℝ)^2 ≤ 1728^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^6 by positivity)
    calc
      _ = P*(D*(n:ℝ)^2)^4 := by ring
      _ ≤ P*((b:ℝ)*(p/2)^2*a)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) coef _) P0
      _ ≤ _ := (bound.trans cap).trans_eq (by ring)
  have large : 1728^2 < ε*D^4*n := by
    have e := big.trans_le (Nat.cast_le.mpr hn)
    simpa [mul_comm] using (div_lt_iff₀ (show 0 < ε*D^4 by positivity)).mp e
  by_contra! low
  apply (not_le_of_gt large)
  calc
    _ ≤ ((n:ℝ)*P)*D^4*n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right low (by positivity)) nr.le
    _ = P*D^4*n^2 := by ring
    _ ≤ _ := summary

end KotzigAmplification
