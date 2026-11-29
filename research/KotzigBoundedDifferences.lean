import research.KotzigFinishingLaw

/-! # Bounded differences on a finite Bernoulli cube

A direct exponential-moment proof for a product of Boolean coins. This
will also apply to symmetrically repeated colour indicators by bounding the
effect of changing the underlying colour coin.
-/
namespace KotzigBoundedDifferences
open Finset KotzigReservoir KotzigFinishingLaw

noncomputable def mean {m : ℕ} (p : ℝ) (f : (Fin m → Bool) → ℝ) :=
  ∑ w, bitMass p w * f w

def Bounded {m : ℕ} (f : (Fin m → Bool) → ℝ) (L : ℝ) : Prop :=
  ∀ (i : Fin m) (w v : Fin m → Bool), (∀ j, j ≠ i → w j = v j) → |f w-f v| ≤ L

private theorem split {m : ℕ} (p : ℝ) (f : (Fin (m+1) → Bool) → ℝ) :
    mean p f = mean p (fun w => (1-p)*f (Fin.cons false w)+p*f (Fin.cons true w)) := by
  classical
  unfold mean
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp (fun w => bitMass p w * f w)]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  have wt (b : Bool) : bitMass p (Fin.cons b w) = (if b then p else 1-p)*bitMass p w := by
    unfold bitMass
    rw [Fin.prod_univ_succ]
    simp
  change bitMass p (Fin.cons true w)*f (Fin.cons true w) + bitMass p (Fin.cons false w)*f (Fin.cons false w) = _
  rw [wt,wt]; simp; ring

private theorem shrink {m : ℕ} (p L : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (f : (Fin (m+1) → Bool) → ℝ) (lip : Bounded f L) :
    Bounded (fun w => (1-p)*f (Fin.cons false w)+p*f (Fin.cons true w)) L := by
  intro i w v agree
  have h (b : Bool) := lip i.succ (Fin.cons b w) (Fin.cons b v) (by
    intro j ne
    induction j using Fin.cases with
    | zero => simp
    | succ j => simpa using agree j (fun eq => ne (congrArg Fin.succ eq)))
  rcases abs_le.mp (h false) with ⟨lo₀,hi₀⟩
  rcases abs_le.mp (h true) with ⟨lo₁,hi₁⟩
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left lo₀ (sub_nonneg.mpr p1),mul_le_mul_of_nonneg_left lo₁ p0]
  · linarith [mul_le_mul_of_nonneg_left hi₀ (sub_nonneg.mpr p1),mul_le_mul_of_nonneg_left hi₁ p0]

private theorem two_point (p L t x y : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (L0 : 0 ≤ L)
    (tt : |t| *L ≤ 1) (gap : |x-y| ≤ L) :
    let g := (1-p)*x+p*y
    (1-p)*Real.exp (t*(x-g))+p*Real.exp (t*(y-g)) ≤ Real.exp ((t*L)^2) := by
  intro g
  have dx : |x-g| ≤ L := by
    rw [show x-g = p*(x-y) by dsimp [g]; ring,abs_mul,abs_of_nonneg p0]
    exact (mul_le_mul_of_nonneg_left gap p0).trans ((mul_le_mul_of_nonneg_right p1 L0).trans_eq (one_mul _))
  have dy : |y-g| ≤ L := by
    rw [show y-g = (1-p)*(y-x) by dsimp [g]; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr p1),abs_sub_comm y x]
    exact (mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr p1)).trans
      ((mul_le_mul_of_nonneg_right (show 1-p ≤ 1 by linarith) L0).trans_eq (one_mul _))
  have bound (a : ℝ) (ha : |a| ≤ L) : Real.exp (t*a) ≤ 1+t*a+(t*L)^2 := by
    have ab : |t*a| ≤ |t| *L := by rw [abs_mul]; gcongr
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (ab.trans tt))).2
    have sq := pow_le_pow_left₀ (abs_nonneg _) ab 2
    simp only [sq_abs,mul_pow] at sq
    nlinarith
  have l := mul_le_mul_of_nonneg_left (bound _ dx) (sub_nonneg.mpr p1)
  have r := mul_le_mul_of_nonneg_left (bound _ dy) p0
  have ez := Real.add_one_le_exp ((t*L)^2)
  dsimp only [g] at *
  linarith

/-- Exponential moment for the centered observable f. -/
theorem mgf {m : ℕ} (p L t : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (L0 : 0 ≤ L)
    (tt : |t| *L ≤ 1) (f : (Fin m → Bool) → ℝ) (lip : Bounded f L) :
    mean p (fun w => Real.exp (t*(f w-mean p f))) ≤ Real.exp (m*(t*L)^2) := by
  induction m with
  | zero => simp [mean,bitMass]
  | succ m ih =>
    let g (w : Fin m → Bool) := (1-p)*f (Fin.cons false w)+p*f (Fin.cons true w)
    have avg : mean p f = mean p g := split p f
    have sub := ih g (shrink p L p0 p1 f lip)
    have factor (w : Fin m → Bool) (b : Bool) :
        Real.exp (t*(f (Fin.cons b w)-mean p g)) =
        Real.exp (t*(g w-mean p g))*Real.exp (t*(f (Fin.cons b w)-g w)) := by
      rw [← Real.exp_add]; congr 1; ring
    have one (w : Fin m → Bool) := two_point p L t (f (Fin.cons false w)) (f (Fin.cons true w))
      p0 p1 L0 tt (lip 0 _ _ (by intro j ne; induction j using Fin.cases <;> simp_all))
    rw [avg,split]
    calc
      _ ≤ mean p (fun w => Real.exp (t*(g w-mean p g))*Real.exp ((t*L)^2)) := by
        apply sum_le_sum
        intro w _
        apply mul_le_mul_of_nonneg_left _ (bitMass_nonneg p0 p1 w)
        dsimp only
        rw [factor,factor]
        have := mul_le_mul_of_nonneg_left (one w) (Real.exp_pos (t*(g w-mean p g))).le
        dsimp only [g] at *; linarith
      _ = mean p (fun w => Real.exp (t*(g w-mean p g)))*Real.exp ((t*L)^2) := by
        simp only [mean,sum_mul,mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_right sub (Real.exp_pos _).le).trans_eq (by
        rw [← Real.exp_add,Nat.cast_succ]; congr 1; ring)

/-- A two-sided additive tail, with a free exponential parameter.
Choosing t proportional to x/(m L²) gives Gaussian decay. -/
theorem tail {m : ℕ} (p L t x : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (L0 : 0 ≤ L)
    (t0 : 0 ≤ t) (tt : t*L ≤ 1) (f : (Fin m → Bool) → ℝ) (lip : Bounded f L) :
    prob (bitMass p) (fun w => x ≤ |f w-mean p f|) ≤ 2*Real.exp (m*(t*L)^2-t*x) := by
  classical
  let F (w : Fin m → Bool) := f w-mean p f
  have side (u : ℝ) (h : |u| *L ≤ 1) (E : (Fin m → Bool) → Prop)
      (win : ∀ w, E w → t*x ≤ u*F w) :
      prob (bitMass p) E ≤ Real.exp (m*(u*L)^2-t*x) := by
    rw [Real.exp_sub]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    apply le_trans _ (mgf p L u p0 p1 L0 h f lip)
    unfold prob mean
    rw [sum_mul]
    apply sum_le_sum
    intro w _
    split
    · rename_i e
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (win w e)) (bitMass_nonneg p0 p1 w)
    · rw [zero_mul]; exact mul_nonneg (bitMass_nonneg p0 p1 w) (Real.exp_pos _).le
  have up := side t (by simpa [abs_of_nonneg t0] using tt) (fun w => x ≤ F w)
    (fun _ gt => mul_le_mul_of_nonneg_left gt t0)
  have low := side (-t) (by simpa [abs_of_nonneg t0] using tt) (fun w => x ≤ -F w)
    (fun _ gt => by linarith [mul_le_mul_of_nonneg_left gt t0])
  have add : prob (bitMass p) (fun w => x ≤ |F w|) ≤ prob (bitMass p) (fun w => x ≤ F w)+
      prob (bitMass p) (fun w => x ≤ -F w) := by
    unfold prob
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro w _
    by_cases l : x ≤ F w <;> by_cases r : x ≤ -F w <;> simp [le_abs,l,r,bitMass_nonneg p0 p1]
  simp only [neg_mul,even_two.neg_pow] at low
  linarith

end KotzigBoundedDifferences
