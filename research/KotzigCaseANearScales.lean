import research.KotzigThresholdFractions
import research.KotzigMatchingScale

/-! # Concrete near-embedding rates at the catalogue threshold -/
namespace KotzigCaseANearScales
open Filter Topology KotzigThreshold KotzigThresholdFractions

def d (n : ℕ) : ℕ := (scale n)^128
noncomputable def q (n : ℕ) : ℝ := 1/(scale n:ℝ)^20
noncomputable def beta (n : ℕ) : ℝ := 1/(scale n:ℝ)^8
noncomputable def coefficient : ℝ := Real.exp (-2)/(5*20^8*1073741824*16^9)

theorem identities (n : ℕ) :
    (d n:ℝ)*(q n)^2=(scale n:ℝ)^88 ∧
    (beta n)^2*n=(n:ℝ)/(scale n:ℝ)^16 ∧
    q n/((d n)^8:ℕ)=1/(scale n:ℝ)^1044 ∧
    (d n:ℝ)*(q n)^5=(scale n:ℝ)^28 := by
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  dsimp [d,q,beta]
  push_cast
  simp only [div_pow,one_pow,← pow_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem matching_scale (n : ℕ) :
    KotzigMatchingScale.scale (q n/((d n)^8:ℕ))=coefficient/(scale n:ℝ)^18792 := by
  rw [(identities n).2.2.1,KotzigMatchingScale.formula]
  dsimp [coefficient]
  simp only [div_pow,one_pow,← pow_mul]
  ring

/-- These are all near-embedding reservoir gates independent of the
selected leaf core and its missing-vertex density. -/
theorem gates : ∀ᶠ n in atTop,
    16 ≤ n ∧ 16 ≤ d n ∧ 0 < q n ∧ 6*q n ≤ 1 ∧ 0 < beta n ∧ beta n < 1/800 ∧
    65536 ≤ (d n:ℝ)*(q n)^2 ∧ 65536 ≤ (beta n)^2*n ∧
    6*q n ≤ (beta n)^2/1048576 ∧
    18 ≤ (KotzigMatchingScale.scale (q n/((d n)^8:ℕ)))^3*n ∧
    896 ≤ (d n:ℝ)*(q n)^5 := by
  have c0 : 0 < coefficient := by dsimp [coefficient]; positivity
  have grow88 : Tendsto (fun n => (scale n:ℝ)^88) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp scale_real_tendsto
  have grow28 : Tendsto (fun n => (scale n:ℝ)^28) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp scale_real_tendsto
  have growMatching : Tendsto (fun n : ℕ => coefficient^3*((n:ℝ)/(scale n:ℝ)^56376)) atTop atTop :=
    (n_div_power 56376).const_mul_atTop (pow_pos c0 3)
  filter_upwards [eventually_ge_atTop 16,scale_tendsto.eventually_ge_atTop 16,
    (inverse_power 20 (by decide) 1).eventually_le_const (by norm_num : (0:ℝ) < 1/6),
    (inverse_power 8 (by decide) 1).eventually_lt_const (by norm_num : (0:ℝ) < 1/800),
    grow88.eventually_ge_atTop 65536,(n_div_power 16).eventually_ge_atTop 65536,
    separated 16 20 (by decide) 6 (1/1048576) (by norm_num),
    growMatching.eventually_ge_atTop 18,grow28.eventually_ge_atTop 896] with n hn hd hq hb small star initial matching path
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have dlarge : 16 ≤ d n := hd.trans (by
    change scale n ≤ (scale n)^128
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < scale n) (by decide : 1 ≤ 128))
  refine ⟨hn,dlarge,by dsimp [q]; positivity,?_,by dsimp [beta]; positivity,hb,?_,?_,?_,?_,?_⟩
  · change 6*(1/(scale n:ℝ)^20) ≤ 1
    linarith only [hq]
  · rwa [(identities n).1]
  · rwa [(identities n).2.1]
  · dsimp [q,beta]
    calc
      6*(1/(scale n:ℝ)^20) = 6/(scale n:ℝ)^20 := by ring
      _ ≤ (1/1048576)/(scale n:ℝ)^16 := initial.le
      _ = (1/(scale n:ℝ)^8)^2/1048576 := by
        simp only [div_pow,one_pow,← pow_mul]
        ring
  · rw [matching_scale]
    have eq : (coefficient/(scale n:ℝ)^18792)^3*n=coefficient^3*((n:ℝ)/(scale n:ℝ)^56376) := by
      simp only [div_pow,← pow_mul]
      ring
    rwa [eq]
  · rwa [(identities n).2.2.2]

end KotzigCaseANearScales
