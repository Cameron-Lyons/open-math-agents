import MellinTail

/-! A geometric envelope for the terms with index at least 129. -/
namespace Coefficients34
open Real Set MeasureTheory

theorem geometric_ratio : exp (-(1/22:ℝ)) ≤ 22/23 := by
  rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
  have h := add_one_le_exp (1/22:ℝ)
  linarith

theorem geometric_envelope :
    (∑' k : ℕ, (4*22^3/129^2:ℝ) * exp (-(1/22:ℝ))^(k+129)) < 1.84 := by
  let r := exp (-(1/22:ℝ))
  have hr : 0 < r := exp_pos _
  have hub : r ≤ 22/23 := geometric_ratio
  have hlt : r<1 := lt_of_le_of_lt hub (by norm_num)
  have hp : r^129 ≤ 1/32 := calc
    _ ≤ (22/23:ℝ)^129 := pow_le_pow_left₀ hr.le hub _
    _ ≤ _ := by norm_num
  have hc : (1-r)⁻¹ ≤ 23 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  change (∑' k : ℕ, (4*22^3/129^2:ℝ)*r^(k+129)) < _
  simp_rw [pow_add,show ∀ k : ℕ, (4*22^3/129^2:ℝ)*(r^k*r^129) = ((4*22^3/129^2:ℝ)*r^129)*r^k from fun _ => by ring]
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr.le hlt]
  calc
    _ ≤ (4*22^3/129^2:ℝ)*(1/32)*23 := by gcongr
    _ < _ := by norm_num

noncomputable def moment (c : ℝ) :=
  ∫ t in Ioi (0:ℝ), exp (-c*(1+t)) * (log (1+t))^2

/-- Sum of the absolute values of the omitted registered coefficient
contributions to the translated second Mellin moment. -/
theorem absolute_tail_summable_and_lt (q : ℕ) (hq : Squarefree q) {lam : ℝ} (hl : 1/22 ≤ lam) :
    Summable (fun k : ℕ => |(((BSDTwistPointTrace.curve (q:ℚ)).LFunction (k+129) : ℤ):ℝ) *
      moment (lam*(k+129))|) ∧
    ∑' k : ℕ, |(((BSDTwistPointTrace.curve (q:ℚ)).LFunction (k+129) : ℤ):ℝ) *
      moment (lam*(k+129))| < 1.84 := by
  let r := exp (-(1/22:ℝ))
  have hr : 0<r := exp_pos _
  have hr1 : r<1 := geometric_ratio.trans_lt (by norm_num)
  let g (k : ℕ) := (4*22^3/129^2:ℝ) * r^(k+129)
  have hg : Summable g := by
    apply ((summable_geometric_of_lt_one hr.le hr1).mul_left ((4*22^3/129^2:ℝ)*r^129)).congr
    intro k
    dsimp [g]
    rw [pow_add]
    ring
  let w (k : ℕ) := |(((BSDTwistPointTrace.curve (q:ℚ)).LFunction (k+129):ℤ):ℝ) * moment (lam*(k+129))|
  have hlp : 0 < lam := by linarith
  have bound (k : ℕ) : w k ≤ g k := by
    let n := k+129
    have hlow : (129:ℝ) ≤ n := by exact_mod_cast (show 129≤n by dsimp [n]; omega)
    have hn : (0:ℝ)<n := by linarith
    let c := lam*(n:ℝ)
    have hc : 0<c := mul_pos hlp hn
    have a := all_twist_bound q n hq
    have ha : |(((BSDTwistPointTrace.curve (q:ℚ)).LFunction n:ℤ):ℝ)| ≤ 2*(n:ℝ) := by exact_mod_cast a
    have hpos : 0 ≤ moment c := integral_nonneg (fun t => by positivity)
    have he : exp (-c) ≤ r^n := by
      dsimp [r,c]
      rw [← exp_nat_mul]
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) hn.le]
    have hcoeff : 4/(lam^3*(n:ℝ)^2) ≤ 4*22^3/129^2 := calc
      _ ≤ 4/((1/22:ℝ)^3*129^2) := by gcongr
      _ = _ := by norm_num
    change w k ≤ (4*22^3/129^2:ℝ) * r^n
    have hw : w k = |(((BSDTwistPointTrace.curve (q:ℚ)).LFunction n:ℤ):ℝ)| * moment c := by
      dsimp [w,c,n]
      dsimp [c,n] at hpos
      push_cast at hpos ⊢
      rw [abs_mul,abs_of_nonneg hpos]
    rw [hw]
    calc
      _ ≤ (2*(n:ℝ))*(exp (-c)*(2/c^3)) := mul_le_mul ha (log_second_moment_le hc) hpos (by positivity)
      _ = (4/(lam^3*(n:ℝ)^2))*exp (-c) := by dsimp [c]; field_simp; ring
      _ ≤ _ := mul_le_mul hcoeff he (exp_pos _).le (by norm_num)
  have hw := Summable.of_nonneg_of_le (fun k => abs_nonneg _) bound hg
  exact ⟨hw,(hw.tsum_le_tsum bound hg).trans_lt geometric_envelope⟩

theorem absolute_moment_tail (q : ℕ) (hq : Squarefree q) {lam : ℝ} (hl : 1/22 ≤ lam) :
    ∑' k : ℕ, |(((BSDTwistPointTrace.curve (q:ℚ)).LFunction (k+129) : ℤ):ℝ) *
      moment (lam*(k+129))| < 1.84 :=
  (absolute_tail_summable_and_lt q hq hl).2

theorem curve34_absolute_tail :
    ∑' k : ℕ, |(((BSDTwistPointTrace.curve (34:ℚ)).LFunction (k+129) : ℤ):ℝ) *
      moment ((2*π/136)*(k+129))| < 1.84 :=
  absolute_moment_tail 34 (by decide +kernel) (by linarith [Real.pi_gt_d2])

#print axioms absolute_tail_summable_and_lt
#print axioms curve34_absolute_tail
#print axioms geometric_envelope
end Coefficients34
