import Mathlib.Tactic

/-! # A logarithmic total time for the matching nibble
Keeping total time logarithmic in the inverse loss tolerance prevents
the surviving degree density from becoming exponentially small in 1/ε. -/
namespace KotzigNibbleTime

theorem controlled (ε : ℝ) (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧
      (m:ℝ)*δ ≤ Real.log (4/ε)+1 ∧
      (Real.exp (-δ))^m+32*m*δ^2 ≤ ε/2 ∧
      Real.exp (-2)*ε^2/16 ≤ (Real.exp (-2*δ))^m ∧
      (m:ℝ) ≤ (Real.log (4/ε)+1)*(128*(Real.log (4/ε)+2)/ε+1) ∧
      ε/(128*(Real.log (4/ε)+2)+ε) ≤ δ := by
  let t := Real.log (4/ε)
  have ratio : 1 < 4/ε := (one_lt_div ε0).mpr (by linarith)
  have t0 : 0 < t := Real.log_pos ratio
  let K := ⌈t⌉₊
  have kl : t ≤ (K:ℝ) := Nat.le_ceil _
  have ku : (K:ℝ) ≤ t+1 := (Nat.ceil_lt_add_one t0.le).le
  have kp : (0:ℝ) < K := t0.trans_le kl
  let L := ⌈128*((K:ℝ)+1)/ε⌉₊
  have lp : (0:ℝ) < L := lt_of_lt_of_le (by positivity) (Nat.le_ceil (128*((K:ℝ)+1)/ε))
  have ll : 128*((K:ℝ)+1)/ε ≤ L := Nat.le_ceil _
  have lu : (L:ℝ) ≤ 128*((K:ℝ)+1)/ε+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 128*((K:ℝ)+1)/ε)).le
  let m := K*L
  let δ := 1/(L:ℝ)
  have elapsed : (m:ℝ)*δ = K := by dsimp [m,δ]; push_cast; field_simp
  have decay : (Real.exp (-δ))^m = Real.exp (-(K:ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    nlinarith [elapsed]
  have drift : (Real.exp (-2*δ))^m = Real.exp (-2*(K:ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    nlinarith [elapsed]
  have exp_t : Real.exp (-t) = ε/4 := by
    rw [Real.exp_neg]
    dsimp [t]
    rw [Real.exp_log (by positivity)]
    field_simp
  have loss : 32*(m:ℝ)*δ^2 ≤ ε/4 := by
    have product := (div_le_iff₀ ε0).mp ll
    have same : 32*(m:ℝ)*δ^2 = 32*K/L := by dsimp [m,δ]; push_cast; field_simp
    rw [same]
    apply (div_le_iff₀ lp).mpr
    linarith
  have Lbound : (L:ℝ) ≤ 128*(t+2)/ε+1 := by
    have inner : (K:ℝ)+1 ≤ t+2 := by linarith
    have scaled := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left inner (by norm_num : (0:ℝ) ≤ 128)) ε0.le
    linarith
  refine ⟨m,δ,by dsimp [δ]; positivity,by rw [elapsed]; exact ku,?_,?_,?_,?_⟩
  · rw [decay]
    have bound : Real.exp (-(K:ℝ)) ≤ ε/4 := by rw [← exp_t]; exact Real.exp_le_exp.mpr (by linarith)
    linarith
  · rw [drift]
    have bound : Real.exp (-2*(t+1)) ≤ Real.exp (-2*(K:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have same : Real.exp (-2*(t+1)) = Real.exp (-2)*ε^2/16 := by
      rw [show -2*(t+1)=(-2)+2*(-t) by ring,Real.exp_add]
      rw [show Real.exp (2*(-t))=(Real.exp (-t))^2 from by simpa using Real.exp_nat_mul (-t) 2]
      rw [exp_t]
      ring
    rwa [same] at bound
  · dsimp only [m]
    rw [Nat.cast_mul]
    exact mul_le_mul ku Lbound (Nat.cast_nonneg _) (by linarith)
  · change ε/(128*(t+2)+ε) ≤ 1/(L:ℝ)
    apply (div_le_div_iff₀ (by positivity : 0 < 128*(t+2)+ε) lp).mpr
    have product := mul_le_mul_of_nonneg_right Lbound ε0.le
    rw [add_mul,div_mul_cancel₀ _ ε0.ne'] at product
    nlinarith

end KotzigNibbleTime
