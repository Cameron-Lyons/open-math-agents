import research.KotzigCaseAFinishScales

/-! # Palette capacity and the almost-cover parameters at the catalogue scale -/
namespace KotzigCaseAFinishGeometry
open Filter Topology KotzigThreshold KotzigThresholdFractions KotzigCaseACoreScales
open KotzigCaseAFinishScales

noncomputable def loss : ℝ := 1/(4800*16384)
noncomputable def palette (n : ℕ) : ℝ := (1-loss)*missing n
noncomputable def p (n : ℕ) : ℝ := 1/4800-palette n/2
noncomputable def extra (n : ℕ) : ℝ := p n*palette n/256
noncomputable def eta (n : ℕ) : ℝ := min ((mu n-(auxiliary n).absorber-(auxiliary n).middle)/2) ((auxiliary n).surplus/4)
noncomputable def beta (n : ℕ) : ℝ := min (eta n*u n/6) (min (extra n/4) ((auxiliary n).surplus/8))
noncomputable def t (n : ℕ) : ℝ := min (1/2:ℝ) ((auxiliary n).surplus/16)
noncomputable def zeta (n : ℕ) : ℝ := 1/(scale n:ℝ)^60000

theorem capacity : ∀ᶠ n : ℕ in atTop,
    0 < palette n ∧ palette n < 1 ∧ palette n/2 < 1/4800 ∧
    density n ≤ palette n+extra n ∧ density n ≤ 1 ∧
    1/(scale n:ℝ)^7 ≤ palette n ∧ (1/9600:ℝ) ≤ p n ∧
    1/(scale n:ℝ)^8 ≤ extra n ∧ palette n ≤ 1/9600 := by
  filter_upwards [density_gates loss (by norm_num [loss]),density_bounds,sizes,
    separated 6 7 (by decide) 1 (1/8) (by norm_num),
    separated 7 8 (by decide) 1 (1/2457600) (by norm_num),eventually_ge_atTop 1]
    with n gates bounds size rlo xlo hn
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have mr : (1:ℝ) ≤ leaves n := by exact_mod_cast (show 1 ≤ leaves n by omega)
  have e0 : 0 < density n := lt_of_lt_of_le (by positivity) bounds.1
  have corrected := KotzigCaseACapacity.corrected_density (n:ℝ) (leaves n:ℝ) (2*loss) nr mr
    (by norm_num [loss]) (by norm_num [loss]) (by nlinarith only [gates.2.2.2.1])
  have corrected' : (1-2*loss)*density n ≤ palette n ∧ palette n ≤ density n := by
    rw [show 2*loss/2=loss by ring] at corrected
    exact corrected
  have cap := KotzigCaseACapacity.capacity (1/4800) (density n) (2*loss) (palette n)
    (by norm_num) e0 (by linarith only [gates.2.2.2.2])
    (by norm_num [loss]) (by norm_num [loss]) corrected'.1 corrected'.2
  have lower : (1/(8*(scale n:ℝ)^6)) ≤ palette n := by
    calc
      _ = (1/(2*(scale n:ℝ)^6))/4 := by ring
      _ ≤ density n/4 := div_le_div_of_nonneg_right bounds.1 (by norm_num)
      _ ≤ missing n/2 := by linarith only [bounds.2.2.1]
      _ ≤ (1-loss)*missing n := by
        have h := mul_nonneg (show 0 ≤ 1/2-loss by norm_num [loss]) gates.1.le
        nlinarith only [h]
  have rpow : 1/(scale n:ℝ)^7 ≤ palette n := by
    have eq : (1/8:ℝ)/(scale n:ℝ)^6=1/(8*(scale n:ℝ)^6) := by ring
    rw [eq] at rlo
    exact rlo.le.trans lower
  have phi : (1/9600:ℝ) ≤ p n := by dsimp [p]; linarith only [corrected'.2,gates.2.2.2.2]
  have prod := mul_le_mul phi rpow (by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^7)
    ((by norm_num : (0:ℝ) ≤ 1/9600).trans phi)
  have xpow : 1/(scale n:ℝ)^8 ≤ extra n := by
    have eq : (1/2457600:ℝ)/(scale n:ℝ)^7=((1/9600:ℝ)*(1/(scale n:ℝ)^7))/256 := by ring
    rw [eq] at xlo
    dsimp [extra]
    linarith only [xlo,prod]
  exact ⟨cap.1,cap.2.1,cap.2.2.1,cap.2.2.2,
    by linarith only [gates.2.2.2.2],rpow,phi,xpow,corrected'.2.trans gates.2.2.2.2⟩

theorem lower_bounds : ∀ᶠ n in atTop,
    1/(scale n:ℝ)^6000 ≤ eta n ∧ 1/(scale n:ℝ)^7000 ≤ beta n ∧
    1/(scale n:ℝ)^6000 ≤ t n := by
  filter_upwards [capacity,KotzigCaseAFinishScales.inputs,KotzigCaseAFinishScales.lower_bounds,
    KotzigCaseAFinishScales.margins,
    separated 900 6000 (by decide) 1 (1/2) (by norm_num),
    separated 5000 6000 (by decide) 1 (1/4) (by norm_num),
    separated 6800 7000 (by decide) 1 (1/6) (by norm_num),
    separated 8 7000 (by decide) 1 (1/4) (by norm_num),
    separated 5000 7000 (by decide) 1 (1/8) (by norm_num),
    separated 5000 6000 (by decide) 1 (1/16) (by norm_num),
    (inverse_power 6000 (by decide) 1).eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with n cap inp aux margin aη bη product extra surplus time half
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have ηlo : 1/(scale n:ℝ)^6000 ≤ eta n := by
    apply le_min
    · have eq : (1/2:ℝ)/(scale n:ℝ)^900=(1/(scale n:ℝ)^900)/2 := by ring
      rw [eq] at aη
      linarith only [aη,margin.1]
    · have eq : (1/4:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/4 := by ring
      rw [eq] at bη
      linarith only [bη,aux.2.2.2.2.2]
  have prod : 1/(scale n:ℝ)^6800 ≤ eta n*u n := by
    have h := mul_le_mul ηlo inp.2.1 (by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^800)
      ((by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^6000).trans ηlo)
    have eq : (1/(scale n:ℝ)^6000)*(1/(scale n:ℝ)^800)=1/(scale n:ℝ)^6800 := by ring
    rwa [eq] at h
  have βlo : 1/(scale n:ℝ)^7000 ≤ beta n := by
    apply le_min
    · have eq : (1/6:ℝ)/(scale n:ℝ)^6800=(1/(scale n:ℝ)^6800)/6 := by ring
      rw [eq] at product
      linarith only [product,prod]
    · apply le_min
      · have eq : (1/4:ℝ)/(scale n:ℝ)^8=(1/(scale n:ℝ)^8)/4 := by ring
        rw [eq] at extra
        linarith only [extra,cap.2.2.2.2.2.2.2.1]
      · have eq : (1/8:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/8 := by ring
        rw [eq] at surplus
        linarith only [surplus,aux.2.2.2.2.2]
  have tlo : 1/(scale n:ℝ)^6000 ≤ t n := by
    apply le_min half
    have eq : (1/16:ℝ)/(scale n:ℝ)^5000=(1/(scale n:ℝ)^5000)/16 := by ring
    rw [eq] at time
    linarith only [time,aux.2.2.2.2.2]
  exact ⟨ηlo,βlo,tlo⟩

noncomputable def tolerance (n : ℕ) : ℝ :=
  KotzigNibblePolynomialMargin.tolerance ((palette n)^2/5) (beta n/20)

theorem tolerance_lower : ∀ᶠ n in atTop,
    1/(scale n:ℝ)^50000 ≤ tolerance n := by
  let c : ℝ := Real.exp (-2)/(5*20^7*1073741824)
  have c0 : 0 < c := by dsimp [c]; positivity
  filter_upwards [capacity,lower_bounds,separated 49014 50000 (by decide) 1 c c0]
    with n cap lower gap
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have r2 := pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^7) cap.2.2.2.2.2.1 2
  have b7 := pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^7000) lower.2.1 7
  have prod := mul_le_mul r2 b7 (by positivity : 0 ≤ ((1:ℝ)/(scale n:ℝ)^7000)^7)
    (sq_nonneg (palette n))
  have bound := mul_le_mul_of_nonneg_left prod c0.le
  have eq : c*((1/(scale n:ℝ)^7)^2*(1/(scale n:ℝ)^7000)^7)=c/(scale n:ℝ)^49014 := by
    simp only [div_pow,one_pow,← pow_mul]
    ring
  have eq' : c*((palette n)^2*(beta n)^7)=tolerance n := by
    dsimp [c,tolerance,KotzigNibblePolynomialMargin.tolerance]
    ring
  rw [eq,eq'] at bound
  exact gap.le.trans bound

theorem gates : ∀ᶠ n : ℕ in atTop,
    0 < zeta n ∧ zeta n ≤ 1/8 ∧ zeta n ≤ tolerance n/20 ∧
    zeta n ≤ beta n/10 ∧ zeta n ≤ (1-palette n)/2 ∧
    2 ≤ beta n*n ∧ 10 ≤ zeta n*n ∧ 18 ≤ (zeta n)^3*n ∧
    72*(6:ℝ)^4 ≤ (tolerance n)^3*(5*n+2) ∧
    8 ≤ extra n*n ∧ 8 ≤ (auxiliary n).surplus*n := by
  have growBeta := KotzigThresholdVariable.grow 7000 1 (by norm_num) beta
    (lower_bounds.mono (fun _ h => h.2.1))
  have growZeta : Tendsto (fun n : ℕ => zeta n*n) atTop atTop :=
    KotzigThresholdVariable.grow 60000 1 (by norm_num) zeta (Eventually.of_forall (fun _ => le_rfl))
  have growExtra := KotzigThresholdVariable.grow 8 1 (by norm_num) extra
    (capacity.mono (fun _ h => h.2.2.2.2.2.2.2.1))
  have growSurplus := KotzigThresholdVariable.grow 5000 1 (by norm_num)
    (fun n => (auxiliary n).surplus) (KotzigCaseAFinishScales.lower_bounds.mono (fun _ h => h.2.2.2.2.2))
  filter_upwards [capacity,lower_bounds,tolerance_lower,
    (inverse_power 60000 (by decide) 1).eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    separated 50000 60000 (by decide) 1 (1/20) (by norm_num),
    separated 7000 60000 (by decide) 1 (1/10) (by norm_num),
    growBeta.eventually_ge_atTop 2,growZeta.eventually_ge_atTop 10,
    (n_div_power 180000).eventually_ge_atTop 18,
    (n_div_power 150000).eventually_ge_atTop (72*(6:ℝ)^4),
    growExtra.eventually_ge_atTop 8,growSurplus.eventually_ge_atTop 8]
    with n cap lower tol small reg betaGate betaLarge zetaLarge cubic large extraLarge surplusLarge
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have z0 : 0 < zeta n := by dsimp [zeta]; positivity
  have ztol : zeta n ≤ tolerance n/20 := by
    have eq : (1/20:ℝ)/(scale n:ℝ)^50000=(1/(scale n:ℝ)^50000)/20 := by ring
    rw [eq] at reg
    change 1/(scale n:ℝ)^60000 ≤ _
    linarith only [reg,tol]
  have zb : zeta n ≤ beta n/10 := by
    have eq : (1/10:ℝ)/(scale n:ℝ)^7000=(1/(scale n:ℝ)^7000)/10 := by ring
    rw [eq] at betaGate
    change 1/(scale n:ℝ)^60000 ≤ _
    linarith only [betaGate,lower.2.1]
  have zr : zeta n ≤ (1-palette n)/2 := by
    change zeta n ≤ 1/8 at small
    linarith only [small,cap.2.2.2.2.2.2.2.2]
  have zcube : 18 ≤ (zeta n)^3*n := by
    have eq : (zeta n)^3*n=(n:ℝ)/(scale n:ℝ)^180000 := by
      dsimp [zeta]
      simp only [div_pow,one_pow,← pow_mul]
      ring
    rwa [eq]
  have regularity : 72*(6:ℝ)^4 ≤ (tolerance n)^3*(5*n+2) := by
    have c := pow_le_pow_left₀ (by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^50000) tol 3
    have h := mul_le_mul c (show (n:ℝ) ≤ 5*n+2 by linarith [Nat.cast_nonneg (α := ℝ) n])
      (Nat.cast_nonneg n) (pow_nonneg ((by positivity : 0 ≤ (1:ℝ)/(scale n:ℝ)^50000).trans tol) 3)
    have eq : (1/(scale n:ℝ)^50000)^3*n=(n:ℝ)/(scale n:ℝ)^150000 := by
      simp only [div_pow,one_pow,← pow_mul]
      ring
    rw [eq] at h
    exact large.trans h
  exact ⟨z0,small,ztol,zb,zr,betaLarge,zetaLarge,zcube,regularity,extraLarge,surplusLarge⟩

end KotzigCaseAFinishGeometry
