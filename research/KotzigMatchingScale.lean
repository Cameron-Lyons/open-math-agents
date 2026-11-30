import research.KotzigNibblePolynomialMargin

/-! # A polynomial regularity scale for the finite matching law -/
namespace KotzigMatchingScale
open KotzigNibblePolynomialMargin

noncomputable def scale (γ : ℝ) : ℝ := tolerance ((γ^2/16)^2/5) ((γ^2/16)/20)/20

theorem formula (γ : ℝ) :
    scale γ = Real.exp (-2)*γ^18/(5*20^8*1073741824*16^9) := by
  dsimp [scale,tolerance]
  ring

theorem bounds (γ : ℝ) (γ0 : 0 < γ) (γ1 : γ ≤ 1) :
    0 < scale γ ∧ scale γ ≤ 1/8 ∧ scale γ ≤ (γ^2/16)/10 := by
  let δ := γ^2/16
  have δ0 : 0 < δ := by dsimp [δ]; positivity
  have δ1 : δ ≤ 1 := by dsimp [δ]; linarith [pow_le_one₀ γ0.le γ1 (n:=2)]
  have eps0 : 0 ≤ δ/20 := by positivity
  have eps1 : δ/20 ≤ 1 := by linarith
  have expBound : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have product : Real.exp (-2)*(δ^2/5)*(δ/20)^7 ≤ δ^2/5 := calc
    _ ≤ 1*(δ^2/5)*1 := mul_le_mul
      (mul_le_mul_of_nonneg_right expBound (by positivity)) (pow_le_one₀ eps0 eps1)
      (by positivity) (by positivity)
    _ = _ := by ring
  have sq : δ^2 ≤ δ := by simpa using pow_le_pow_of_le_one δ0.le δ1 (show 1 ≤ 2 by norm_num)
  have small : scale γ ≤ δ/10 := by
    change tolerance (δ^2/5) (δ/20)/20 ≤ δ/10
    dsimp [tolerance]
    linarith
  refine ⟨by dsimp [scale,tolerance]; positivity,?_,small⟩
  linarith

theorem gates (γ : ℝ) (γ0 : 0 < γ) (γ1 : γ ≤ 1) (n : ℕ)
    (cubic : 18 ≤ (scale γ)^3*n) :
    10 ≤ scale γ*n ∧
      72*(6:ℝ)^4 ≤ (tolerance ((γ^2/16)^2/5) ((γ^2/16)/20))^3*(5*n+2) := by
  obtain ⟨pos,small,_⟩ := bounds γ γ0 γ1
  have η1 : scale γ ≤ 1 := by linarith
  have powers : (scale γ)^3 ≤ scale γ := by
    simpa using pow_le_pow_of_le_one pos.le η1 (show 1 ≤ 3 by norm_num)
  constructor
  · have h := mul_le_mul_of_nonneg_right powers (Nat.cast_nonneg n)
    linarith
  · have same : tolerance ((γ^2/16)^2/5) ((γ^2/16)/20) = 20*scale γ := by
      dsimp [scale]; ring
    rw [same]
    nlinarith only [cubic,pow_nonneg pos.le 3]

end KotzigMatchingScale
