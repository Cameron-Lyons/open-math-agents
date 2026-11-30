import research.KotzigCaseANearScales
import research.KotzigCaseACapacity

/-! # The size and density gates for deleting matching leaves -/
namespace KotzigCaseACoreScales
open Filter Topology KotzigThreshold KotzigThresholdFractions KotzigCaseANearScales

def leaves (n : ℕ) : ℕ := n/(scale n)^6
def core (n : ℕ) : ℕ := n+1-leaves n
noncomputable def density (n : ℕ) : ℝ := leaves n/(n:ℝ)
noncomputable def missing (n : ℕ) : ℝ := ((leaves n:ℝ)-1)/(n:ℝ)

theorem sizes : ∀ᶠ n in atTop,
    2 ≤ leaves n ∧ core n + leaves n = n+1 ∧
    (n:ℝ)/2 ≤ core n ∧ core n ≤ n ∧
    4*(d n)^2 ≤ core n ∧ core n ≤ (d n)^3*leaves n := by
  filter_upwards [(quotient 6).eventually_ge_atTop 2,eventually_ge_atTop 1,
    (fraction_tendsto 6 (by decide)).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    (n_div_power 256).eventually_ge_atTop 8,scale_tendsto.eventually_ge_atTop 2] with n hm hn hf hg hD
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have m2 : 2 ≤ leaves n := hm
  have mn : leaves n ≤ n := Nat.div_le_self _ _
  have sum : core n+leaves n=n+1 := Nat.sub_add_cancel (by omega)
  have sumr : (core n:ℝ)+(leaves n:ℝ)=(n:ℝ)+1 := by exact_mod_cast sum
  have half : (leaves n:ℝ) ≤ (n:ℝ)/2 := by
    have h := (div_le_iff₀ n0).mp hf
    change (leaves n:ℝ) ≤ (1/2:ℝ)*n at h
    linarith only [h]
  have corehalf : (n:ℝ)/2 ≤ core n := by linarith only [half,sumr]
  have order : 4*(d n)^2 ≤ core n := by
    have h := (le_div_iff₀ (pow_pos D0 256)).mp hg
    have eq : (d n:ℝ)^2=(scale n:ℝ)^256 := by simp only [d,Nat.cast_pow,← pow_mul]
    have bound : 4*(d n:ℝ)^2 ≤ core n := by rw [eq]; linarith only [h,corehalf]
    exact_mod_cast bound
  have natlo : n < (leaves n+1)*(scale n)^6 := by
    have h := Nat.div_add_mod n ((scale n)^6)
    have rem := Nat.mod_lt n (pow_pos (scale_pos n) 6)
    dsimp [leaves]
    nlinarith only [h,rem]
  have power : 2*(scale n)^6 ≤ (d n)^3 := by
    have h : 2 ≤ (scale n)^378 := hD.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right (scale_pos n) (by decide : 1 ≤ 378))
    have prod := Nat.mul_le_mul_right ((scale n)^6) h
    simpa only [d,← pow_mul,← pow_add] using prod
  have marked : core n ≤ (d n)^3*leaves n := by
    have m1 : leaves n+1 ≤ 2*leaves n := by omega
    have a := Nat.mul_le_mul_right ((scale n)^6) m1
    have b := Nat.mul_le_mul_right (leaves n) power
    nlinarith only [natlo,a,b,sum]
  exact ⟨m2,sum,corehalf,by omega,order,marked⟩

theorem density_bounds : ∀ᶠ n in atTop,
    1/(2*(scale n:ℝ)^6) ≤ density n ∧ density n ≤ 1/(scale n:ℝ)^6 ∧
    density n/2 ≤ missing n ∧ missing n ≤ density n ∧
    (core n:ℝ) = (1-missing n)*n := by
  filter_upwards [fraction_bounds 6,sizes,eventually_ge_atTop 1] with n bounds size hn
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have mr : (2:ℝ) ≤ leaves n := by exact_mod_cast size.1
  have sr : (core n:ℝ)+(leaves n:ℝ)=(n:ℝ)+1 := by exact_mod_cast size.2.1
  refine ⟨bounds.1,bounds.2,?_,?_,?_⟩
  · dsimp [density,missing]
    rw [div_right_comm]
    exact (div_le_div_iff_of_pos_right nr).mpr (by linarith only [mr])
  · exact div_le_div_of_nonneg_right (by linarith : (leaves n:ℝ)-1 ≤ leaves n) nr.le
  · dsimp [missing]
    field_simp
    nlinarith only [sr]

theorem density_tendsto : Tendsto density atTop (𝓝 0) := fraction_tendsto 6 (by decide)

/-- The near-embedding density accounts for the extra vertex of the
original tree. Any fixed positive loss parameter satisfies the gates. -/
theorem density_gates (η : ℝ) (η0 : 0 < η) : ∀ᶠ n in atTop,
    0 < missing n ∧ beta n ≤ missing n/2 ∧ beta n ≤ η*missing n ∧
    1 ≤ η*(leaves n:ℝ) ∧ density n ≤ 1/9600 := by
  have mgrow : Tendsto (fun n : ℕ => η*(leaves n:ℝ)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp (quotient 6))).const_mul_atTop η0
  filter_upwards [density_bounds,separated 6 8 (by decide) 1 (1/8) (by norm_num),
    separated 6 8 (by decide) 1 (η/4) (by positivity),
    mgrow.eventually_ge_atTop 1,density_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1/9600)]
    with n bounds bhalf betaη rounding small
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have lower : 1/(4*(scale n:ℝ)^6) ≤ missing n := by
    calc
      _ = (1/(2*(scale n:ℝ)^6))/2 := by ring
      _ ≤ density n/2 := div_le_div_of_nonneg_right bounds.1 (by norm_num)
      _ ≤ missing n := bounds.2.2.1
  have e0 : 0 < missing n := lt_of_lt_of_le (by positivity) lower
  have bh : beta n ≤ missing n/2 := by
    change 1/(scale n:ℝ)^8 ≤ missing n/2
    have eq : (1/8:ℝ)/(scale n:ℝ)^6 = (1/(4*(scale n:ℝ)^6))/2 := by ring
    rw [eq] at bhalf
    linarith only [bhalf,lower]
  have be : beta n ≤ η*missing n := by
    have h := mul_le_mul_of_nonneg_left lower η0.le
    have eq : (η/4)/(scale n:ℝ)^6 = η*(1/(4*(scale n:ℝ)^6)) := by ring
    rw [eq] at betaη
    exact betaη.le.trans h
  exact ⟨e0,bh,be,rounding,small⟩

theorem pruning_gates : ∀ᶠ n in atTop,
    ((scale n:ℝ)^4+2) ≤ (1/200:ℝ)*(d n)/4 ∧ 2 ≤ (1/200:ℝ)*n/4 := by
  have ratio := (inverse_power 124 (by decide) 1).add (inverse_power 128 (by decide) 2)
  simp only [add_zero] at ratio
  filter_upwards [ratio.eventually_le_const (by norm_num : (0:ℝ) < 1/800),
    eventually_ge_atTop 1600] with n bound hn
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have eq : 1/(scale n:ℝ)^124+2/(scale n:ℝ)^128 = ((scale n:ℝ)^4+2)/(scale n:ℝ)^128 := by
    field_simp
    <;> ring
  rw [eq] at bound
  have h := (div_le_iff₀ (pow_pos D0 128)).mp bound
  constructor
  · simpa only [d,Nat.cast_pow] using (show (scale n:ℝ)^4+2 ≤ (1/200:ℝ)*(scale n:ℝ)^128/4 by linarith only [h])
  · have nr : (1600:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [nr]

theorem retained_bound (n c : ℕ) (h : n/100 < c) : (1/200:ℝ)*n ≤ c := by
  have q : n < (n/100+1)*100 := by omega
  have h' : n < c*100 := lt_of_lt_of_le q (Nat.mul_le_mul_right 100 h)
  have hr : (n:ℝ) < (c:ℝ)*100 := by exact_mod_cast h'
  linarith [Nat.cast_nonneg (α := ℝ) n]

end KotzigCaseACoreScales
