import HorizontalSurvival

/-! Killing at the quadrant boundary gives an additional decay factor beyond
the unrestricted local limit. Estimates are uniform in the terminal point. -/
namespace A361190Block
open Finset Filter Topology
noncomputable section

theorem two_time (s t M : ℕ) (ht : 2≤t) (x y : Site) :
    killed (s+1+t) x y ≤
      ((M:ℝ)*nb s s + ((x.1:ℝ)+1)/(M+1)) * plane t (-2) 3 := by
  let S := insert x (A361190.box (y.1+(s+1+t)+1) (x.2+2*(s+1+t)+1))
  have agree : A361190.partialKernel S (s+1+t) x y = killed (s+1+t) x y :=
    (A361190.partial_agrees S (subset_insert ..)).trans (peer_kernel _ _ _)
  have P : 0 ≤ plane t (-2) 3 := by unfold plane; dsimp only; split; exact free_nonneg _ _ _; rfl
  rw [←agree,A361190.partial_add S (mem_insert_self ..)]
  calc
    _ ≤ ∑ z ∈ S, A361190.partialKernel S (s+1) x z * plane t (-2) 3 := by
      apply sum_le_sum; intro z _
      apply mul_le_mul_of_nonneg_left _ (A361190.partial_nonneg _ _ _ _)
      exact (partial_le S t z y).trans ((between_plane t z y).le.trans (global_mode _ ht _ _))
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (survival_bound S s M x) P

private theorem diagonal_vanishes : Tendsto (fun n => nb n n) atTop (𝓝 0) := by
  have a := central_limit.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h := a.div_const 2
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have pos : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  change scaledCentral n/Real.sqrt n/2=nb n n
  unfold scaledCentral nb
  rw [Nat.centralBinom_eq_two_mul_choose,←two_mul n,pow_succ,pow_mul,
    show (1/2:ℝ)^2=1/4 by norm_num,one_div_pow]
  field_simp

/-- For any fixed starting site, the bound n K_n(x,y) tends to zero
uniformly over all ending sites y. -/
theorem uniform_from_start (x : Site) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Site, (n:ℝ)*killed n x y < ε := by
  let C : ℝ := 1/(4*Real.sqrt 2*Real.pi)+1
  have hC : 0<C := by dsimp [C]; positivity
  let δ := ε/(2*C)
  have hd : 0<δ := div_pos hε (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (((x.1:ℝ)+1)/(δ/2))
  have small : ((x.1:ℝ)+1)/(M+1) < δ/2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have e := (div_lt_iff₀ (show 0<δ/2 by positivity)).mp hM
    nlinarith
  have v := diagonal_vanishes.const_mul (M:ℝ)
  rw [mul_zero] at v
  obtain ⟨s,hs⟩ := (v.eventually_lt_const (show 0<δ/2 by positivity)).exists
  have survive : (M:ℝ)*nb s s + ((x.1:ℝ)+1)/(M+1) < δ := by
    change (M:ℝ)*nb s s<δ/2 at hs; linarith
  have unif := (plane_limit (-2) 3).eventually_lt_const (show 1/(4*Real.sqrt 2*Real.pi)<C by dsimp [C]; linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp unif
  filter_upwards [eventually_ge_atTop (2*(s+1)+N+2)] with n hn
  intro y
  let t := n-(s+1)
  have ht : 2≤t := by dsimp [t]; omega
  have hNt : N≤t := by dsimp [t]; omega
  have hspl : s+1+t=n := by dsimp [t]; omega
  have nle : (n:ℝ)≤2*(t:ℝ) := by exact_mod_cast (show n≤2*t by dsimp [t]; omega)
  have p := plane t (-2) 3
  have p0 : 0≤plane t (-2) 3 := by unfold plane; dsimp only; split; exact free_nonneg _ _ _; rfl
  have bound := two_time s t M ht x y
  rw [hspl] at bound
  calc
    _ ≤ (n:ℝ)*(((M:ℝ)*nb s s + ((x.1:ℝ)+1)/(M+1)) * plane t (-2) 3) :=
      mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
    _ ≤ (2*t)*(δ*plane t (-2) 3) := mul_le_mul nle
      (mul_le_mul_of_nonneg_right survive.le p0) (by positivity [nb_nonneg s s]) (by positivity)
    _ = 2*δ*((t:ℝ)*plane t (-2) 3) := by ring
    _ < 2*δ*C := mul_lt_mul_of_pos_left (hN t hNt) (by positivity)
    _ = ε := by dsimp [δ]; field_simp

#print axioms two_time
#print axioms uniform_from_start
end
end A361190Block
