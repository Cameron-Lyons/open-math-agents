import research.KotzigBoundedDifferences
import research.KotzigCyclicPrescribed

/-! # Simultaneous splitting of replete pairs
One vertex sample controls every colour class as well as its own size.
The event is used for deterministic existence separately for each input pair. -/
namespace KotzigRepleteSampling
open Finset Filter KotzigReservoir KotzigBoundedDifferences KotzigFinishingLaw KotzigCyclicPrescribed

private noncomputable def score {m : ℕ} (a : Fin m → ℕ) (w : Fin m → Bool) : ℝ :=
  ∑ i, if w i then (a i : ℝ) else 0

private theorem expectation {m : ℕ} (a : Fin m → ℕ) (p : ℝ) :
    mean p (score a) = p * ∑ i, (a i : ℝ) := by
  classical
  unfold mean score
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have law := bit_cylinders (A := Fin m) p {i}
  simp [bitSet] at law
  calc
    _ = (∑ w : Fin m → Bool, if w i then bitMass p w else 0) * a i := by
      rw [sum_mul]
      apply sum_congr rfl
      intro w _
      cases w i <;> simp
    _ = _ := by rw [law]

private theorem bounded {m : ℕ} (a : Fin m → ℕ) (cap : ∀ i, a i ≤ 4) : Bounded (score a) 4 := by
  intro i u v agree
  unfold score
  rw [← sum_sub_distrib, sum_eq_single i]
  · cases u i <;> cases v i <;> simp [abs_of_nonneg,cap]
  · intro j _ ne
    rw [agree j ne,sub_self]
  · simp

/-- Quantitative tail for a weighted sample at arbitrary finite size. This
also applies when the deviation and sampling rate depend on the host size. -/
theorem weighted_tail {m : ℕ} (a : Fin m → ℕ) (cap : ∀ i, a i ≤ 4)
    (p t x : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (t0 : 0 ≤ t) (t4 : t*4 ≤ 1) :
    prob (bitMass p) (fun w => x ≤ |((∑ i ∈ bitSet w, a i : ℕ) : ℝ)-p*(∑ i, a i : ℕ)|)
      ≤ 2*Real.exp (m*(t*4)^2-t*x) := by
  simpa [expectation,score,bitSet,sum_filter] using
    (tail p 4 t x p0 p1 (by norm_num) t0 t4 _ (bounded a cap))

/-- Simultaneously approximate n+1 counts with individual vertex weights at most
four. The weights can be chosen afresh for each input after all reservoirs are known. -/
theorem sample (p δ : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (δ0 : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Option (Fin n) → Host n → ℕ, (∀ j i, a j i ≤ 4) →
      ∃ U : Finset (Host n), ∀ j,
        |((∑ i ∈ U, a j i : ℕ) : ℝ) - p * (∑ i, a j i : ℕ)| < δ*n := by
  let t := min (1/4 : ℝ) (δ/96)
  have t0 : 0 < t := lt_min (by norm_num) (by positivity)
  have t4 : t*4 ≤ 1 := by have := min_le_left (1/4 : ℝ) (δ/96); dsimp [t]; linarith
  have ts : 96*t ≤ δ := by have := min_le_right (1/4 : ℝ) (δ/96); dsimp [t]; linarith
  let q := Real.exp (-t*δ/2)
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos t0 δ0])
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 1 q0 q1).const_mul (4:ℝ)
  simp only [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const (show (0:ℝ) < 1 by norm_num),eventually_ge_atTop 1] with n small hn
  intro a cap
  classical
  let bad (j : Option (Fin n)) (w : Host n → Bool) := δ*n ≤ |score (a j) w-mean p (score (a j))|
  have expEq : Real.exp ((-t*δ/2)*n) = q^n := by rw [mul_comm,Real.exp_nat_mul]
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have one (j) : prob (bitMass p) (bad j) ≤ 2*q^n := by
    apply (tail p 4 t (δ*n) p0 p1 (by norm_num) t0.le t4 _ (bounded (a j) (cap j))).trans
    rw [← expEq]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (sq_nonneg t),
      mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr ts)) (show 0 ≤ (n:ℝ) by positivity)]
  have union := union_bound univ (bitMass p) (fun w _ => bitMass_nonneg p0 p1 w)
    (univ : Finset (Option (Fin n))) bad (2*q^n) (fun j _ => one j)
  have existsGood : ∃ w, ∀ j, ¬bad j w := by
    by_contra! no
    simp [no] at union
    have norm := bit_cylinders (A := Host n) p ∅
    simp at norm
    rw [norm] at union
    simp only [pow_one] at small
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (pow_nonneg q0 n)]
  obtain ⟨w,good⟩ := existsGood
  refine ⟨bitSet w,fun j => ?_⟩
  have ok := lt_of_not_ge (good j)
  change |score (a j) w - mean p (score (a j))| < _ at ok
  simpa [expectation,score,bitSet,sum_filter] using ok

end KotzigRepleteSampling
