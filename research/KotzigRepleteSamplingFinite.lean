import research.KotzigRepleteSampling

/-! # Finite simultaneous sampling for the exact-finishing partitions -/
namespace KotzigRepleteSamplingFinite
open Finset KotzigReservoir KotzigBoundedDifferences KotzigFinishingLaw KotzigCyclicPrescribed

/-- The explicit union-bound gate permits densities varying with n. -/
theorem sample (n : ℕ) (hn : 0 < n) (p δ : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (δ0 : 0 < δ)
    (gate : 4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (δ/96))*δ*n/2) < 1)
    (a : Option (Fin n) → Host n → ℕ) (cap : ∀ j i, a j i ≤ 4) :
    ∃ U : Finset (Host n), ∀ j,
      |((∑ i ∈ U, a j i : ℕ) : ℝ)-p*(∑ i, a j i : ℕ)| < δ*n := by
  classical
  let t := min (1/4:ℝ) (δ/96)
  have t0 : 0 < t := lt_min (by norm_num) (by positivity)
  have t4 : t*4 ≤ 1 := by have := min_le_left (1/4:ℝ) (δ/96); dsimp [t]; linarith only [this]
  have ts : 96*t ≤ δ := by have := min_le_right (1/4:ℝ) (δ/96); dsimp [t]; linarith only [this]
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  let E := Real.exp (-t*δ*n/2)
  let bad (j : Option (Fin n)) (w : Host n → Bool) :=
    δ*n ≤ |((∑ i ∈ bitSet w, a j i : ℕ):ℝ)-p*(∑ i, a j i : ℕ)|
  have one (j) : prob (bitMass p) (bad j) ≤ 2*E := by
    apply (KotzigRepleteSampling.weighted_tail (a j) (cap j) p t (δ*n) p0 p1 t0.le t4).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    push_cast
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith only [nn]) (sq_nonneg t),
      mul_nonneg (mul_nonneg t0.le (sub_nonneg.mpr ts)) (Nat.cast_nonneg (α:=ℝ) n)]
  have union := union_bound univ (bitMass p) (fun w _ => bitMass_nonneg p0 p1 w)
    (univ : Finset (Option (Fin n))) bad (2*E) (fun j _ => one j)
  have good : ∃ w, ∀ j, ¬bad j w := by
    by_contra! no
    simp [no] at union
    have norm := bit_cylinders (A:=Host n) p ∅
    simp at norm
    rw [norm] at union
    have en : 0 ≤ E := (Real.exp_pos _).le
    change 4*(n:ℝ)*E < 1 at gate
    nlinarith only [union,gate,mul_nonneg (sub_nonneg.mpr nn) en]
  obtain ⟨w,ok⟩ := good
  exact ⟨bitSet w,fun j => lt_of_not_ge (ok j)⟩

end KotzigRepleteSamplingFinite
