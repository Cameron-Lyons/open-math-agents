import research.KotzigThreshold

/-! # Exponential error bounds at the catalogue scale -/
namespace KotzigThresholdDecay
open Filter Topology KotzigThreshold

/-- A finite inverse-power envelope for an exponential tail. -/
theorem exp_inverse (x : ℝ) (x0 : 0 < x) (L : ℕ) :
    Real.exp (-x) ≤ (L.factorial:ℝ)/x^L := by
  have fact : (0:ℝ) < L.factorial := by exact_mod_cast Nat.factorial_pos L
  have h := (div_le_iff₀ fact).mp (Real.pow_div_factorial_le_exp x x0.le L)
  apply (le_div_iff₀ (pow_pos x0 L)).mpr
  calc
    _ ≤ Real.exp (-x)*(Real.exp x*(L.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = L.factorial := by rw [Real.exp_neg]; field_simp

/-- Every polynomial-in-n prefactor is absorbed by exp(-c*n/D^C). -/
theorem concentration (C k : ℕ) (c : ℝ) (c0 : 0 < c) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*Real.exp (-c*n/(scale n:ℝ)^C)) atTop (𝓝 0) := by
  let L := k+2
  let K : ℝ := (L.factorial:ℝ)/c^L
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have lim : Tendsto (fun n : ℕ => K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ lim
  filter_upwards [power_le (C*L),eventually_ge_atTop 1] with n bound hn
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have h := exp_inverse (c*n/(scale n:ℝ)^C) (by positivity) L
  have h' : Real.exp (-c*n/(scale n:ℝ)^C) ≤ (L.factorial:ℝ)/(c*n/(scale n:ℝ)^C)^L := by
    simpa only [neg_div,neg_mul] using h
  have bound' : (scale n:ℝ)^(C*L) ≤ n := by exact_mod_cast bound
  calc
    _ ≤ (n:ℝ)^k*((L.factorial:ℝ)/(c*n/(scale n:ℝ)^C)^L) :=
      mul_le_mul_of_nonneg_left h' (pow_nonneg n0.le k)
    _ = K*(scale n:ℝ)^(C*L)/(n:ℝ)^2 := by
      dsimp [K,L]
      rw [pow_mul]
      simp only [div_pow,mul_pow,pow_add]
      field_simp
      <;> ring
    _ ≤ K*n/(n:ℝ)^2 := by gcongr
    _ = K/(n:ℝ) := by field_simp

/-- D grows faster than the quadratic upper bound for log n in the
integer square-root logarithm parameter. -/
theorem quadratic_div_scale :
    Tendsto (fun n => ((root n:ℝ)+1)^2/(scale n:ℝ)) atTop (𝓝 0) := by
  have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 0 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  have base : Tendsto (fun j : ℕ => ((j:ℝ)+1)^2/(2:ℝ)^j) atTop (𝓝 0) := by
    have h := (h2.add (h1.const_mul 2)).add h0
    simp only [mul_zero,add_zero] at h
    apply h.congr
    intro j
    simp only [pow_zero,pow_one,one_mul,div_pow,one_pow]
    ring
  simpa [scale,Function.comp_def] using base.comp root_tendsto

/-- The star tail also vanishes despite its polynomial-in-n prefactor. -/
theorem stars (k : ℕ) (c : ℝ) (c0 : 0 < c) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*Real.exp (-c*(scale n:ℝ))) atTop (𝓝 0) := by
  let B : ℝ := ((k:ℝ)+1)*Real.log 2
  have log0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have B0 : 0 < B := by dsimp [B]; positivity
  have lim : Tendsto (fun n => (1:ℝ)/(scale n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop scale_real_tendsto
  have poweq (j : ℕ) : (2:ℝ)^j=Real.exp ((j:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ lim
  filter_upwards [quadratic_div_scale.eventually_lt_const (show 0 < c/B by positivity),
    eventually_ge_atTop 1] with n small hn
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have h := (div_lt_iff₀ D0).mp small
  have hb : B*((root n:ℝ)+1)^2 < c*(scale n:ℝ) := by
    have hh := mul_lt_mul_of_pos_left h B0
    have eq : B*(c/B*(scale n:ℝ))=c*(scale n:ℝ) := by field_simp
    rwa [eq] at hh
  have nu : (n:ℝ) ≤ (2:ℝ)^((root n+1)^2) := by
    exact_mod_cast (window n (by omega)).2.le
  have nq : (root n:ℝ) ≤ ((root n:ℝ)+1)^2 := by
    nlinarith only [Nat.cast_nonneg (α:=ℝ) (root n),sq_nonneg (root n:ℝ)]
  have quad := mul_le_mul_of_nonneg_left nq log0.le
  calc
    _ ≤ ((2:ℝ)^((root n+1)^2))^k*Real.exp (-c*(scale n:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) nu k) (Real.exp_pos _).le
    _ = Real.exp ((((root n+1)^2*k:ℕ):ℝ)*Real.log 2-c*(scale n:ℝ)) := by
      rw [← pow_mul,poweq,← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-(root n:ℝ)*Real.log 2) := by
      apply Real.exp_le_exp.mpr
      push_cast
      dsimp [B] at hb
      nlinarith only [hb,quad]
    _ = 1/(scale n:ℝ) := by
      rw [neg_mul,Real.exp_neg,← poweq]
      simp [scale,one_div]

end KotzigThresholdDecay
