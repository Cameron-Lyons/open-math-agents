import research.KotzigSmallTreeReservoirs

/-! # Finite degree and occupancy estimates for the small-tree start -/
namespace KotzigSmallTreeReservoirsFinite
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigThinning KotzigCyclicPrescribed
  KotzigRandomSwitcher KotzigExactRequest KotzigSmallTreeOccupancy KotzigSmallTreeReservoirs

theorem prepared (q p b ν : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (p0 : 0 < p) (p1 : p ≤ 1)
    (b0 : 0 < b) (b1 : b < 1) (ν0 : 0 < ν) (ν1 : ν ≤ 1) (room : 6*b*p^2 ≤ ν/4)
    {n : ℕ} (hn : 0 < n) {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (norm : (∑ w, ρ w) = 1) (A : Ω → Field n) (law : HasLaw ρ A (rates (q/2) p)) :
    prob (extend ρ (rates (1/2) b)) (fun w => ¬Prepared hn (A w.1) (masked false (A w.1) w.2)
      (masked true (A w.1) w.2) q p b ν) ≤
      (2*(n:ℝ)+1)*(2*Real.exp (-((q/4)*(p*(1-b))*n)/8))+
      (2*(n:ℝ)+1)*(2*Real.exp (-((q/4)*(p*b)*n)/8))+4*n*Real.exp (-ν^2*n/12288) := by
  let δ := ν/8
  let t := ν/768
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  have t0 : 0 < t := by dsimp [t]; positivity
  have t4 : t*4 ≤ 1 := by dsimp [t]; linarith
  have ts : 96*t ≤ δ := by dsimp [t,δ]; linarith
  let z := Real.exp (-t*δ/2)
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
  have lb := degree hn ρ' B _ _ (by positivity) (by linarith)
    (by positivity) ((mul_le_mul_of_nonneg_left (show 1-b ≤ 1 by linarith) p0.le).trans (by simpa using p1)) bl
  have ld := degree hn ρ' D _ _ (by positivity) (by linarith)
    (by positivity) ((mul_le_mul_of_nonneg_left b1.le p0.le).trans (by simpa using p1)) dl
  let heavy (d : Fin n) (w : Ω × Field n) := ν*n/2 < ((edges (nd n hn) (verts (D w)) (verts (A w.1)) d).card:ℝ)
  have nn' (w : Ω × Field n) : 0 ≤ ρ' w := mul_nonneg (nn _) (weight_nonneg mask
    (fun i => by cases i <;> first | exact b0.le | norm_num [mask,rates])
    (fun i => by cases i <;> first | exact b1.le | norm_num [mask,rates]) _)
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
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
  have hv : prob ρ' (fun w => ∃ d, heavy d w) ≤ (n:ℝ)*(4*z^n) := by
    simp only [card_univ,Fintype.card_fin] at uni
    apply le_trans _ uni
    unfold prob
    apply sum_le_sum
    intro w _
    by_cases h : ∃ d, heavy d w <;> simp [h]
  apply le_trans (three ρ' nn' (Low B (p*(1-b))) (Low D (p*b)) (fun w => ∃ d, heavy d w) _ ?_) _
  · intro w fail
    by_contra! no
    exact fail ⟨fun v => le_of_not_gt (fun h => no.1 ⟨v,h⟩),
      fun v => le_of_not_gt (fun h => no.2.1 ⟨v,h⟩),fun d => le_of_not_gt (fun h => no.2.2 d h)⟩
  · have zpow : z^n = Real.exp (-ν^2*n/12288) := by
      rw [show z^n = Real.exp (n*(-t*δ/2)) by rw [Real.exp_nat_mul]]
      congr 1
      dsimp [t,δ]
      ring
    rw [zpow] at hv
    linarith

end KotzigSmallTreeReservoirsFinite
