import research.KotzigNibblePolynomialTime

/-! # An explicit polynomial degree margin for the nibble -/
namespace KotzigNibblePolynomialMargin

noncomputable def tolerance (c ε : ℝ) : ℝ := Real.exp (-2)*c*ε^7/1073741824

theorem parameters (k : ℕ) (c ε : ℝ) (c0 : 0 < c) (c1 : c ≤ 1)
    (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    ∃ (m : ℕ) (δ ζ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ 0 < ζ ∧ ζ ≤ 1 ∧
      ((k:ℝ)+4)*ζ = tolerance c ε ∧
      (Real.exp (-δ))^m+32*m*δ^2 < ε ∧
      4*((m:ℝ)+1)*((k:ℝ)+4)*ζ ≤
        min 1 (min (c*(Real.exp (-2*δ))^m)
          (min (δ*(c*(Real.exp (-2*δ))^m))
            (ε-((Real.exp (-δ))^m+32*m*δ^2)))) := by
  obtain ⟨m,δ,δ0,δ1,loss,decay,rounds,step⟩ := KotzigNibblePolynomialTime.controlled ε ε0 ε1
  let a : ℝ := Real.exp (-2)/16
  let B : ℝ := 67108864
  let K : ℝ := k+4
  let ζ : ℝ := a*c*ε^7/(B*K)
  have a0 : 0 < a := by dsimp [a]; positivity
  have a1 : a ≤ 1 := by
    have h : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    dsimp [a]; linarith
  have K4 : 4 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have K0 : 0 < K := by linarith
  have ζ0 : 0 < ζ := by dsimp [ζ,B]; positivity
  have epow (i : ℕ) : ε^i ≤ 1 := pow_le_one₀ ε0.le ε1
  have epow42 : ε^4 ≤ ε^2 := pow_le_pow_of_le_one ε0.le ε1 (by norm_num)
  have epow41 : ε^4 ≤ ε := by simpa using pow_le_pow_of_le_one ε0.le ε1 (show 1 ≤ 4 by norm_num)
  have ac : a*c ≤ 1 := (mul_le_mul a1 c1 c0.le (by norm_num)).trans (by norm_num)
  have ae : a*c*ε^4 ≤ ε := (mul_le_mul_of_nonneg_right ac (by positivity)).trans (by simpa using epow41)
  have zeq : K*ζ = a*c*ε^7/B := by dsimp [ζ]; field_simp
  have ζ1 : ζ ≤ 1 := by
    have h : a*c*ε^7 ≤ 1 := (mul_le_mul_of_nonneg_right ac (by positivity)).trans (by simpa using epow 7)
    have h' : K*ζ ≤ 1 := by rw [zeq]; dsimp [B]; linarith
    nlinarith only [h',K4,ζ0]
  let bound : ℝ := a*c*ε^4/1024
  have budget : 4*((m:ℝ)+1)*K*ζ ≤ bound := by
    have total : (m:ℝ)*ε^3+ε^3 ≤ 4097 := by linarith [epow 3]
    have h := mul_le_mul_of_nonneg_right total (show 0 ≤ 4*a*c*ε^4/B by dsimp [B]; positivity)
    have eq : 4*((m:ℝ)+1)*K*ζ = ((m:ℝ)*ε^3+ε^3)*(4*a*c*ε^4/B) := by
      rw [show 4*((m:ℝ)+1)*K*ζ = 4*((m:ℝ)+1)*(K*ζ) by ring,zeq]
      ring
    rw [eq]
    apply h.trans
    dsimp [bound,B]
    nlinarith only [show 0 ≤ a*c*ε^4 by positivity]
  let C := c*(Real.exp (-2*δ))^m
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have core : a*c*ε^2 ≤ C := by
    have h := mul_le_mul_of_nonneg_left decay c0.le
    dsimp [a,C]
    nlinarith only [h]
  have core' : bound ≤ C := calc
    _ ≤ a*c*ε^4 := by dsimp [bound]; nlinarith only [show 0 ≤ a*c*ε^4 by positivity]
    _ ≤ a*c*ε^2 := mul_le_mul_of_nonneg_left epow42 (by positivity)
    _ ≤ C := core
  have drift : bound ≤ δ*C := by
    have h := mul_le_mul step core (by positivity) δ0.le
    dsimp [bound]
    nlinarith only [h]
  have small : bound ≤ ε/2 := by dsimp [bound]; linarith
  refine ⟨m,δ,ζ,δ0,δ1,ζ0,ζ1,?_,by linarith,?_⟩
  · change K*ζ = tolerance c ε
    rw [zeq]
    dsimp [a,B,tolerance]
    ring
  · apply le_min (budget.trans (small.trans (by linarith)))
    apply le_min (budget.trans core')
    exact le_min (budget.trans drift) (by linarith)

end KotzigNibblePolynomialMargin
