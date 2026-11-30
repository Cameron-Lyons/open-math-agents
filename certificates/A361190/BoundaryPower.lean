import BoundaryDecay

/-! An explicit 1/4 power gain for the registered A361190 killed kernel,
uniform over terminal sites, obtained by optimizing the strip cutoff. -/
namespace A361190Block
open Filter Topology
noncomputable section

private theorem diag_limit : Tendsto (fun n : ℕ => Real.sqrt n * nb n n) atTop
    (𝓝 (1/Real.sqrt Real.pi/2)) := by
  apply (central_limit.div_const 2).congr'
  filter_upwards with n
  unfold scaledCentral nb
  rw [Nat.centralBinom_eq_two_mul_choose,←two_mul n,pow_succ,pow_mul,
    show (1/2:ℝ)^2=1/4 by norm_num,one_div_pow]; ring

theorem polynomial_upper : ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ x y : Site,
    (n:ℝ)^(5/4:ℝ)*killed n x y ≤ D*((x.1:ℝ)+1) := by
  let A : ℝ := 1/Real.sqrt Real.pi/2 + 1
  let C : ℝ := 1/(4*Real.sqrt 2*Real.pi)+1
  have a0 : 0<A := by dsimp [A]; positivity
  have c0 : 0<C := by dsimp [C]; positivity
  refine ⟨2*C*(2*A+1),by positivity,?_⟩
  obtain ⟨N₁,hA⟩ := eventually_atTop.mp <| diag_limit.eventually_lt_const
      (by dsimp [A]; linarith : 1/Real.sqrt Real.pi/2<A)
  obtain ⟨N₂,hC⟩ := eventually_atTop.mp <| (plane_limit (-2) 3).eventually_lt_const
      (by dsimp [C]; linarith : 1/(4*Real.sqrt 2*Real.pi)<C)
  filter_upwards [eventually_ge_atTop (4*(N₁+N₂+2))] with n hn
  intro x y
  let s := n/2-1
  let t := n-n/2
  let r := Real.sqrt (Real.sqrt n)
  let M := ⌊r⌋₊
  have sp : 0<s := by dsimp [s]; omega
  have tp : 2≤t := by dsimp [t]; omega
  have ns : (n:ℝ)≤4*(s:ℝ) := by exact_mod_cast (show n≤4*s by dsimp [s]; omega)
  have nt : (n:ℝ)≤2*(t:ℝ) := by exact_mod_cast (show n≤2*t by dsimp [t]; omega)
  have h1 := hA s (by dsimp [s]; omega)
  have h2 := hC t (by dsimp [t]; omega)
  change Real.sqrt (s:ℝ)*nb s s < A at h1
  change (t:ℝ)*plane t (-2) 3 < C at h2
  have rn : 0≤r := Real.sqrt_nonneg _
  have floor_le : (M:ℝ)≤r := Nat.floor_le rn
  have floor_gt : r < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have sqr : r^2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have sqbound : Real.sqrt n ≤ 2*Real.sqrt s := by
    have h := Real.sqrt_le_sqrt ns
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at h
  have strip : r*((M:ℝ)*nb s s) ≤ 2*A := by
    calc
      _ ≤ r*(r*nb s s) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right floor_le (nb_nonneg _ _)) rn
      _ = Real.sqrt n * nb s s := by rw [←sqr]; ring
      _ ≤ (2*Real.sqrt s)*nb s s := mul_le_mul_of_nonneg_right sqbound (nb_nonneg _ _)
      _ ≤ 2*A := by linarith
  have tail : r*(((x.1:ℝ)+1)/(M+1)) ≤ (x.1:ℝ)+1 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right floor_gt.le
      (by positivity : 0≤(x.1:ℝ)+1)
  have survival : r*((M:ℝ)*nb s s+((x.1:ℝ)+1)/(M+1)) ≤ 2*A+((x.1:ℝ)+1) := by
    rw [mul_add]; linarith
  have p0 : 0≤plane t (-2) 3 := by unfold plane; dsimp only; split; exact free_nonneg _ _ _; rfl
  have main := two_time s t M tp x y
  rw [show s+1+t=n by dsimp [s,t]; omega] at main
  have nr : (n:ℝ)^(5/4:ℝ) = r*(n:ℝ) := by
    dsimp only [r]; rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg _)]
    rw [show (5/4:ℝ)=(1/2)*(1/2)+1 by norm_num,Real.rpow_add_one (by exact_mod_cast (show n ≠ 0 by omega) : (n:ℝ) ≠ 0)]
  calc
    _ = r*(n:ℝ)*killed n x y := by rw [nr]
    _ ≤ r*(n:ℝ)*(((M:ℝ)*nb s s+((x.1:ℝ)+1)/(M+1))*plane t (-2) 3) :=
      mul_le_mul_of_nonneg_left main (by positivity)
    _ = (r*((M:ℝ)*nb s s+((x.1:ℝ)+1)/(M+1)))*((n:ℝ)*plane t (-2) 3) := by ring
    _ ≤ (2*A+((x.1:ℝ)+1))*(2*C) := by
      apply mul_le_mul survival _ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right nt p0).trans (by linarith)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_pos a0 c0).le (Nat.cast_nonneg x.1 : (0:ℝ)≤x.1)]

#print axioms polynomial_upper
end
end A361190Block
