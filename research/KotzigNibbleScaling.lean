import research.KotzigNibbleSchedule

/-! # Realizing normalized nibble schedules in large finite hosts

Round the maximum degree up and the source minimum degree down. The
scale-dependent conditions are elementary lower bounds on the host order.
-/
namespace KotzigNibbleScaling
open KotzigNibbleIteration KotzigNibbleSchedule

noncomputable def scaled (N : ℕ) (d l H : ℝ) : State :=
  ⟨⌈d*N⌉₊,⌊l*N⌋₊,H*N⟩

theorem transition (N k : ℕ) (d l H d' l' H' δ z a b t : ℝ)
    (d0 : 0 < d) (l0 : 0 ≤ l) (l'0 : 0 ≤ l') (ld : l ≤ d) (H0 : 0 ≤ H)
    (δ0 : 0 < δ) (z0 : 0 < z) (a0 : 0 < a) (b0 : 0 < b) (t0 : 0 < t)
    (gap : d-l ≤ δ*d/2) (waste : 16*H*δ^2 ≤ a)
    (upper : d*Real.exp (-2*δ)+2*z ≤ d')
    (lower : l'+2*z+b*k ≤ l*Real.exp (-2*δ))
    (size : H*Real.exp (-δ)+t ≤ H')
    (N0 : 0 < N) (rounding : 4 ≤ δ*d*N)
    (room : 1+3*k*δ ≤ z*N)
    (var₁ : 24*k*δ*(d+1) ≤ z^2*b*N)
    (var₂ : 12*δ*H ≤ t^2*N) :
    Admissible N k (scaled N d l H) (scaled N d' l' H')
      (rates (scaled N d l H).cap δ (z*N) (a*N) (b*N) (t*N)) := by
  let D : ℝ := ⌈d*N⌉₊
  let L : ℝ := ⌊l*N⌋₊
  have n0 : 0 < (N:ℝ) := by exact_mod_cast N0
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast N0
  have dL : d*N ≤ D := Nat.le_ceil _
  have dU : D ≤ d*N+1 := (Nat.ceil_lt_add_one (mul_nonneg d0.le n0.le)).le
  have lL : l*N ≤ L+1 := (Nat.lt_floor_add_one _).le
  have lU : L ≤ l*N := Nat.floor_le (mul_nonneg l0 n0.le)
  have D0 : 0 < D := lt_of_lt_of_le (mul_pos d0 n0) dL
  have nD : 0 < (scaled N d l H).cap := by
    dsimp [D] at D0; dsimp [scaled]; exact_mod_cast D0
  have ordered : (scaled N d l H).low ≤ (scaled N d l H).cap := by
    have cmp := lU.trans ((mul_le_mul_of_nonneg_right ld n0.le).trans dL)
    dsimp [D,L] at cmp; dsimp [scaled]; exact_mod_cast cmp
  have frac : (D-L)*(δ/D) ≤ δ^2 := by
    rw [← mul_div_assoc,div_le_iff₀ D0]
    have e : D-L ≤ δ*D := by
      linarith [mul_le_mul_of_nonneg_right gap n0.le,mul_le_mul_of_nonneg_left dL δ0.le]
    nlinarith only [mul_le_mul_of_nonneg_right e δ0.le]
  have ev : Real.exp (-2*δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ev0 := (Real.exp_pos (-2*δ)).le
  apply admissible N k _ _ nD δ _ _ _ _ δ0.le (mul_pos z0 n0) (mul_pos a0 n0) (mul_pos b0 n0)
    (mul_pos t0 n0) ordered (mul_nonneg H0 n0.le)
  · change H*N*((D-L)*(δ/D)+3*δ^2)/(a*N) +
      N*(6*k*δ*D/(z*N)^2)/(b*N) + 3*δ*(H*N)/(t*N)^2 < 1
    have first : H*N*((D-L)*(δ/D)+3*δ^2)/(a*N) ≤ 1/4 := by
      apply (div_le_iff₀ (mul_pos a0 n0)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left frac (mul_nonneg H0 n0.le),mul_le_mul_of_nonneg_right waste n0.le]
    have second : N*(6*k*δ*D/(z*N)^2)/(b*N) ≤ 1/4 := by
      have dB : D ≤ (d+1)*N := by linarith
      have bb := mul_le_mul_of_nonneg_left dB (show 0 ≤ 24*(k:ℝ)*δ by positivity)
      apply (div_le_iff₀ (mul_pos b0 n0)).mpr
      rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (mul_pos z0 n0))]
      nlinarith only [mul_le_mul_of_nonneg_right bb n0.le,
        mul_le_mul_of_nonneg_right var₁ (sq_nonneg (N:ℝ))]
    have third : 3*δ*(H*N)/(t*N)^2 ≤ 1/4 := by
      apply (div_le_iff₀ (sq_pos_of_pos (mul_pos t0 n0))).mpr
      nlinarith only [mul_le_mul_of_nonneg_right var₂ n0.le]
    linarith
  · change D*Real.exp (-2*δ)+(z*N+3*k*δ) ≤ (⌈d'*N⌉₊:ℝ)
    apply le_trans _ (Nat.le_ceil _)
    linarith [mul_le_mul_of_nonneg_right dU ev0,mul_le_mul_of_nonneg_right upper n0.le]
  · change (⌊l'*N⌋₊:ℝ)+(z*N+3*k*δ)+b*N*k ≤ L*Real.exp (-2*δ)
    have fl := Nat.floor_le (mul_nonneg l'0 n0.le)
    linarith [mul_le_mul_of_nonneg_right lL ev0,mul_le_mul_of_nonneg_right lower n0.le]
  · change H*N*Real.exp (-δ)+t*N ≤ H'*N
    linarith [mul_le_mul_of_nonneg_right size n0.le]

open Filter
private theorem eventually_linear (c y : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, y ≤ c*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (y/c)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (div_le_iff₀' hc).mp (hN.le.trans (Nat.cast_le.mpr hn))

theorem transition_eventually (k : ℕ) (d l H d' l' H' δ z a b t : ℝ)
    (d0 : 0 < d) (l0 : 0 ≤ l) (l'0 : 0 ≤ l') (ld : l ≤ d) (H0 : 0 ≤ H)
    (δ0 : 0 < δ) (z0 : 0 < z) (a0 : 0 < a) (b0 : 0 < b) (t0 : 0 < t)
    (gap : d-l ≤ δ*d/2) (waste : 16*H*δ^2 ≤ a)
    (upper : d*Real.exp (-2*δ)+2*z ≤ d') (lower : l'+2*z+b*k ≤ l*Real.exp (-2*δ))
    (size : H*Real.exp (-δ)+t ≤ H') :
    ∀ᶠ N : ℕ in atTop, Admissible N k (scaled N d l H) (scaled N d' l' H')
      (rates (scaled N d l H).cap δ (z*N) (a*N) (b*N) (t*N)) := by
  filter_upwards [eventually_ge_atTop 1,eventually_linear (δ*d) 4 (mul_pos δ0 d0),
    eventually_linear z (1+3*k*δ) z0,eventually_linear (z^2*b) (24*k*δ*(d+1)) (by positivity),
    eventually_linear (t^2) (12*δ*H) (sq_pos_of_pos t0)] with N n0 h₁ h₂ h₃ h₄
  exact transition N k d l H d' l' H' δ z a b t d0 l0 l'0 ld H0 δ0 z0 a0 b0 t0 gap waste upper lower size n0 h₁ h₂ h₃ h₄

end KotzigNibbleScaling
