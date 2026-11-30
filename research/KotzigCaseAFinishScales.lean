import research.KotzigCaseACoreScales
import research.KotzigExactRates
import research.KotzigThresholdVariable

/-! # Polynomial lower bounds for the actual finishing reservoirs -/
namespace KotzigCaseAFinishScales
open Filter Topology KotzigThreshold KotzigThresholdFractions KotzigCaseANearScales
open KotzigCaseACoreScales KotzigExactParameters

noncomputable def mu (n : ℕ) : ℝ := q n/4
noncomputable def u (n : ℕ) : ℝ := mu n/3
noncomputable def xi (n : ℕ) : ℝ := q n/(64*(d n:ℝ)^6)
noncomputable def auxiliary (n : ℕ) : Rates := KotzigExactRates.chosen (mu n) (u n) (xi n) (density n)

theorem identities (n : ℕ) :
    mu n=(1/4:ℝ)/(scale n:ℝ)^20 ∧ u n=(1/12:ℝ)/(scale n:ℝ)^20 ∧
    xi n=(1/64:ℝ)/(scale n:ℝ)^788 := by
  dsimp [mu,u,xi,q,d]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> ring

theorem inputs : ∀ᶠ n in atTop,
    1/(scale n:ℝ)^800 ≤ mu n ∧ 1/(scale n:ℝ)^800 ≤ u n ∧
    1/(scale n:ℝ)^800 ≤ xi n ∧ 1/(scale n:ℝ)^800 ≤ density n ∧
    mu n ≤ 1 ∧ u n ≤ 1 ∧ xi n ≤ 1 ∧ 0 < density n ∧ density n ≤ 1 := by
  filter_upwards [separated 20 800 (by decide) 1 (1/4) (by norm_num),
    separated 20 800 (by decide) 1 (1/12) (by norm_num),
    separated 788 800 (by decide) 1 (1/64) (by norm_num),
    separated 6 800 (by decide) 1 (1/2) (by norm_num),density_bounds,
    (inverse_power 20 (by decide) (1/4)).eventually_le_const (by norm_num : (0:ℝ) < 1),
    (inverse_power 788 (by decide) (1/64)).eventually_le_const (by norm_num : (0:ℝ) < 1),
    density_tendsto.eventually_le_const (by norm_num : (0:ℝ) < 1)] with n hm hu hx he bounds m1 x1 e1
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have mlo : 1/(scale n:ℝ)^800 ≤ mu n := by rw [(identities n).1]; exact hm.le
  have ulo : 1/(scale n:ℝ)^800 ≤ u n := by rw [(identities n).2.1]; exact hu.le
  have xlo : 1/(scale n:ℝ)^800 ≤ xi n := by rw [(identities n).2.2]; exact hx.le
  have elo : 1/(scale n:ℝ)^800 ≤ density n := by
    have eq : (1/2:ℝ)/(scale n:ℝ)^6=1/(2*(scale n:ℝ)^6) := by ring
    rw [eq] at he
    exact he.le.trans bounds.1
  have mhi : mu n ≤ 1 := by rw [(identities n).1]; exact m1
  have uhi : u n ≤ 1 := by dsimp [u]; linarith only [mhi]
  have xhi : xi n ≤ 1 := by rw [(identities n).2.2]; exact x1
  exact ⟨mlo,ulo,xlo,elo,mhi,uhi,xhi,lt_of_lt_of_le (by positivity) elo,e1⟩

theorem valid : ∀ᶠ n in atTop, Valid (auxiliary n) (mu n) (u n) (xi n) := by
  filter_upwards [inputs] with n h
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have pos : (0:ℝ) < 1/(scale n:ℝ)^800 := by positivity
  exact (KotzigExactRates.valid _ _ _ _ (pos.trans_le h.1) (pos.trans_le h.2.1)
    h.2.2.2.2.2.1 (pos.trans_le h.2.2.1) h.2.2.2.2.2.2.2.1).1

/-- A common deliberately coarse exponent suffices for every auxiliary
rate. It avoids any fixed-density assumption as n varies. -/
theorem lower_bounds : ∀ᶠ n in atTop,
    1/(scale n:ℝ)^5000 ≤ (auxiliary n).absorber ∧
    1/(scale n:ℝ)^5000 ≤ (auxiliary n).middle ∧
    1/(scale n:ℝ)^5000 ≤ (auxiliary n).remainder ∧
    1/(scale n:ℝ)^5000 ≤ (auxiliary n).sample ∧
    1/(scale n:ℝ)^5000 ≤ (auxiliary n).error ∧
    1/(scale n:ℝ)^5000 ≤ (auxiliary n).surplus := by
  filter_upwards [inputs,
    separated 800 5000 (by decide) 1 (1/512) (by norm_num),
    separated 2400 5000 (by decide) 1 (1/(512^3*480000)) (by norm_num),
    separated 3200 5000 (by decide) 1 (1/(512^3*480000*12)) (by norm_num),
    separated 3200 5000 (by decide) 1 (1/(512^3*480000*96)) (by norm_num),
    separated 4000 5000 (by decide) 1 (1/(512^3*480000*96*48)) (by norm_num),
    separated 4000 5000 (by decide) 1 (1/(512^3*480000*96*384)) (by norm_num)]
    with n inputs ha hb hl hp he hs
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have D1 : (1:ℝ) ≤ scale n := by exact_mod_cast scale_pos n
  have s1 : (1:ℝ)/(scale n:ℝ)^800 ≤ 1 := by
    exact (div_le_one (pow_pos D0 800)).mpr (one_le_pow₀ D1)
  have bounds := KotzigExactRates.lower_bounds (mu n) (u n) (xi n) (density n)
    (1/(scale n:ℝ)^800) (by positivity) s1 inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1
  have a : 1/(scale n:ℝ)^5000 ≤ (1/(scale n:ℝ)^800)/512 := by
    calc _ ≤ (1/512:ℝ)/(scale n:ℝ)^800 := ha.le
         _ = _ := by ring
  have b : 1/(scale n:ℝ)^5000 ≤ (1/(scale n:ℝ)^800)^3/(512^3*480000) := by
    calc _ ≤ (1/(512^3*480000):ℝ)/(scale n:ℝ)^2400 := hb.le
         _ = _ := by simp only [div_pow,one_pow,← pow_mul]; ring
  have l : 1/(scale n:ℝ)^5000 ≤ (1/(scale n:ℝ)^800)^4/(512^3*480000*12) := by
    calc _ ≤ (1/(512^3*480000*12):ℝ)/(scale n:ℝ)^3200 := hl.le
         _ = _ := by simp only [div_pow,one_pow,← pow_mul]; ring
  have p : 1/(scale n:ℝ)^5000 ≤ (1/(scale n:ℝ)^800)^4/(512^3*480000*96) := by
    calc _ ≤ (1/(512^3*480000*96):ℝ)/(scale n:ℝ)^3200 := hp.le
         _ = _ := by simp only [div_pow,one_pow,← pow_mul]; ring
  have e : 1/(scale n:ℝ)^5000 ≤ (1/(scale n:ℝ)^800)^5/(512^3*480000*96*48) := by
    calc _ ≤ (1/(512^3*480000*96*48):ℝ)/(scale n:ℝ)^4000 := he.le
         _ = _ := by simp only [div_pow,one_pow,← pow_mul]; ring
  have s : 1/(scale n:ℝ)^5000 ≤ (1/(scale n:ℝ)^800)^5/(512^3*480000*96*384) := by
    calc _ ≤ (1/(512^3*480000*96*384):ℝ)/(scale n:ℝ)^4000 := hs.le
         _ = _ := by simp only [div_pow,one_pow,← pow_mul]; ring
  exact ⟨a.trans bounds.1,b.trans bounds.2.1,l.trans bounds.2.2.1,
    p.trans bounds.2.2.2.1,e.trans bounds.2.2.2.2.1,s.trans bounds.2.2.2.2.2⟩

theorem margins : ∀ᶠ n in atTop,
    1/(scale n:ℝ)^900 ≤ mu n-(auxiliary n).absorber-(auxiliary n).middle ∧
    1/(scale n:ℝ)^6000 ≤ density n/2-((auxiliary n).surplus+2*((auxiliary n).absorber+(auxiliary n).middle)) ∧
    1/(scale n:ℝ)^6000 ≤ xi n/3-(9600*(auxiliary n).middle+16*(auxiliary n).absorber) ∧
    1/(scale n:ℝ)^6000 ≤ (auxiliary n).remainder-((auxiliary n).sample+(auxiliary n).error) ∧
    1/(scale n:ℝ)^6000 ≤ (auxiliary n).sample*xi n/6-(auxiliary n).error-8*(auxiliary n).surplus := by
  filter_upwards [inputs,lower_bounds,
    separated 800 900 (by decide) 1 (1/2) (by norm_num),
    separated 800 6000 (by decide) 1 (1/4) (by norm_num),
    separated 5000 6000 (by decide) 1 (1/2) (by norm_num),
    separated 5800 6000 (by decide) 1 (1/8) (by norm_num)] with n inp lower free quarter half product
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have pos : (0:ℝ) < 1/(scale n:ℝ)^800 := by positivity
  have μ0 := pos.trans_le inp.1
  have u0 := pos.trans_le inp.2.1
  have ξ0 := pos.trans_le inp.2.2.1
  have e0 := pos.trans_le inp.2.2.2.1
  have slack := KotzigExactRates.margins (mu n) (u n) (xi n) (density n) μ0.le u0.le ξ0.le e0.le
  have free' : 1/(scale n:ℝ)^900 ≤ mu n/2 := by
    have eq : (1/2:ℝ)/(scale n:ℝ)^800=(1/(scale n:ℝ)^800)/2 := by ring
    rw [eq] at free
    linarith only [free,inp.1]
  have quarter' : 1/(scale n:ℝ)^6000 ≤ (1/(scale n:ℝ)^800)/4 := by
    simpa only [div_div,mul_comm] using quarter.le
  have half' : 1/(scale n:ℝ)^6000 ≤ (auxiliary n).remainder/2 := by
    have eq : (1/2:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/2 := by ring
    rw [eq] at half
    linarith only [half,lower.2.2.1]
  have prod : 1/(scale n:ℝ)^5800 ≤ (auxiliary n).sample*xi n := by
    have h := mul_le_mul lower.2.2.2.1 inp.2.2.1 pos.le
      ((by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^5000).trans lower.2.2.2.1)
    have eq : (1/(scale n:ℝ)^5000)*(1/(scale n:ℝ)^800)=1/(scale n:ℝ)^5800 := by ring
    rwa [eq] at h
  have prod' : 1/(scale n:ℝ)^6000 ≤ (auxiliary n).sample*xi n/8 := by
    have eq : (1/8:ℝ)/(scale n:ℝ)^5800=(1/(scale n:ℝ)^5800)/8 := by ring
    rw [eq] at product
    linarith only [product,prod]
  exact ⟨free'.trans slack.1,
    (show 1/(scale n:ℝ)^6000 ≤ density n/4 by linarith only [quarter',inp.2.2.2.1]).trans slack.2.1,
    (show 1/(scale n:ℝ)^6000 ≤ xi n/4 by linarith only [quarter',inp.2.2.1]).trans slack.2.2.1,
    half'.trans slack.2.2.2.1,prod'.trans slack.2.2.2.2⟩

theorem rounding_gates : ∀ᶠ n in atTop,
    1000 < (density n/2-((auxiliary n).surplus+2*((auxiliary n).absorber+(auxiliary n).middle)))*n ∧
    1000 < (xi n/3-(9600*(auxiliary n).middle+16*(auxiliary n).absorber))*n ∧
    1000 < ((auxiliary n).remainder-((auxiliary n).sample+(auxiliary n).error))*n ∧
    1000 < ((auxiliary n).sample*xi n/6-(auxiliary n).error-8*(auxiliary n).surplus)*n := by
  filter_upwards [margins,(n_div_power 6000).eventually_gt_atTop 1000] with n slack large
  have h : 1000 < (1/(scale n:ℝ)^6000)*n := by
    calc
      _ < (n:ℝ)/(scale n:ℝ)^6000 := large
      _ = _ := by ring
  have mul {x : ℝ} (bound : 1/(scale n:ℝ)^6000 ≤ x) : 1000 < x*n :=
    h.trans_le (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg n))
  exact ⟨mul slack.2.1,mul slack.2.2.1,mul slack.2.2.2.1,mul slack.2.2.2.2⟩

theorem sampling_coefficients : ∀ᶠ n in atTop,
    1/(scale n:ℝ)^11000 ≤ (min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)/2 ∧
    1/(scale n:ℝ)^11000 ≤ (min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error/2 ∧
    1/(scale n:ℝ)^15000 ≤ (min (auxiliary n).absorber (u n))^3 := by
  filter_upwards [inputs,lower_bounds,separated 800 5000 (by decide) 1 1 (by norm_num),
    separated 10000 11000 (by decide) 1 (1/6912) (by norm_num)] with n inp lower gap absorb
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have D1 : (1:ℝ) ≤ scale n := by exact_mod_cast scale_pos n
  let z : ℝ := 1/(scale n:ℝ)^5000
  have z0 : 0 ≤ z := by dsimp [z]; positivity
  have z1 : z ≤ 1 := (div_le_one (pow_pos D0 5000)).mpr (one_le_pow₀ D1)
  have xlo : z ≤ xi n := gap.le.trans inp.2.2.1
  have ulo : z ≤ u n := gap.le.trans inp.2.1
  have elo : z ≤ (auxiliary n).error := lower.2.2.2.2.1
  have minx : z/576 ≤ min (1/4:ℝ) ((xi n/6)/96) :=
    le_min (by linarith only [z1]) (by linarith only [xlo])
  have mine : z/96 ≤ min (1/4:ℝ) ((auxiliary n).error/96) :=
    le_min (by linarith only [z1]) (by linarith only [elo])
  have prodx := mul_le_mul minx xlo z0 ((by positivity : 0 ≤ z/576).trans minx)
  have prode := mul_le_mul mine elo z0 ((by positivity : 0 ≤ z/96).trans mine)
  have eq : z^2/6912=(1/6912:ℝ)/(scale n:ℝ)^10000 := by
    dsimp [z]
    simp only [div_pow,one_pow,← pow_mul]
    ring
  have small : 1/(scale n:ℝ)^11000 ≤ z^2/6912 := by rw [eq]; exact absorb.le
  have minlo : z ≤ min (auxiliary n).absorber (u n) := le_min lower.1 ulo
  have cube := pow_le_pow_left₀ z0 minlo 3
  have eq3 : z^3=1/(scale n:ℝ)^15000 := by dsimp [z]; simp only [div_pow,one_pow,← pow_mul]
  rw [eq3] at cube
  refine ⟨?_,?_,cube⟩
  · nlinarith only [small,prodx]
  · nlinarith only [small,prode,sq_nonneg z]

theorem sampling_gates : ∀ᶠ n : ℕ in atTop,
    4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)*n/2) < 1 ∧
    4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error*n/2) < 1 ∧
    24000 ≤ (min (auxiliary n).absorber (u n))^3*n := by
  have split := (KotzigThresholdVariable.concentration 11000 1 1 (by norm_num)
    (fun n => (min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)/2)
    (sampling_coefficients.mono (fun _ h => h.1))).const_mul 4
  have thin := (KotzigThresholdVariable.concentration 11000 1 1 (by norm_num)
    (fun n => (min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error/2)
    (sampling_coefficients.mono (fun _ h => h.2.1))).const_mul 4
  have grow := KotzigThresholdVariable.grow 15000 1 (by norm_num)
    (fun n => (min (auxiliary n).absorber (u n))^3)
    (sampling_coefficients.mono (fun _ h => h.2.2))
  simp only [mul_zero] at split thin
  filter_upwards [split.eventually_lt_const (by norm_num : (0:ℝ) < 1),
    thin.eventually_lt_const (by norm_num : (0:ℝ) < 1),grow.eventually_ge_atTop 24000] with n hs ht hg
  refine ⟨?_,?_,hg⟩
  · have eq : 4*((n:ℝ)^1*Real.exp (-((min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)/2)*n)) =
        4*n*Real.exp (-(min (1/4:ℝ) ((xi n/6)/96))*(xi n/6)*n/2) := by
      ring
    rwa [eq] at hs
  · have eq : 4*((n:ℝ)^1*Real.exp (-((min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error/2)*n)) =
        4*n*Real.exp (-(min (1/4:ℝ) ((auxiliary n).error/96))*(auxiliary n).error*n/2) := by
      ring
    rwa [eq] at ht

end KotzigCaseAFinishScales
