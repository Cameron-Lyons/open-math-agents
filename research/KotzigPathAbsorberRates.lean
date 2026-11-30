import research.KotzigPathAbsorberSurvival
import research.KotzigCoupling

/-! High-probability path absorption at distinct vertex and colour densities,
using the disjoint path families and the finite monotone coupling of nickLayman. -/
namespace KotzigPathAbsorberRates
open Finset KotzigReservoir KotzigPathAbsorberSurvival
open Filter Topology

private theorem increasing {n : ℕ} {hn : 0 < n} {a b : Finset (Fin n ⊕ Fin (2*n+1))}
    (sub : a ⊆ b) {h : ℕ} (good : AllRobust hn a h) : AllRobust hn b h := by
  intro u v uv c bad hb
  obtain ⟨U,C,works,inside,clean⟩ := good u v uv c bad hb
  exact ⟨U,C,works,inside.trans sub,clean⟩

/-- Failure probability in independent colour and vertex pools of rates q and p. -/
noncomputable def failureMass {n : ℕ} (hn : 0 < n) (q p : ℝ) (h : ℕ) : ℝ :=
  KotzigCoupling.mass (KotzigCoupling.rates q p)
    (fun w => ¬AllRobust hn (bitSet w) h)

/-- The smaller sampling rate controls all the simultaneous requests. -/
theorem different_rates {n : ℕ} (hn : 0 < n) {q p : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    failureMass hn q p h ≤ ((2*n+1 : ℕ) : ℝ)^2 * (n:ℝ)^100 *
      (2^h * (1-(min q p)^2194/2)^(n/10000000)) := by
  classical
  let r := min q p
  have hr : 0 ≤ r := le_min hq hp
  have hr1 : r ≤ 1 := (min_le_left _ _).trans hq1
  have dom := KotzigCoupling.decreasing_mass (fun _ : Fin n ⊕ Fin (2*n+1) => r)
    (KotzigCoupling.rates q p) (fun _ => hr) (fun j => by cases j <;> simp [r,KotzigCoupling.rates])
    (fun j => by cases j <;> simp [KotzigCoupling.rates,hq1,hp1])
    (fun w => ¬AllRobust hn (bitSet w) h) (fun _ _ sub no yes => no (increasing sub yes))
  apply dom.trans
  have b := simultaneous_failure hn univ (bitMass r) bitSet r (fun w _ => bitMass_nonneg hr hr1 w)
    hr hr1 (bit_cylinders r) h
  refine le_trans ?_ b
  unfold KotzigCoupling.mass
  apply sum_le_sum
  intro w _
  by_cases e : AllRobust hn (bitSet w) h <;> simp [e,KotzigCoupling.weight,bitMass]

/-- At most about r^2194 n / (4·10⁷) adaptively deleted coordinates cost an
exponentially small failure probability for each request. -/
theorem finite_rate {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (n h : ℕ)
    (budget : (h:ℝ) ≤ s*n/40000000) :
    (2:ℝ)^h * (1-s/2)^(n/10000000) ≤ Real.exp (1-s*n/40000000) := by
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have nn : 0 ≤ 1-s/2 := by linarith
  have one : 1-s/2 ≤ Real.exp (-(s/2)) := by linarith [Real.add_one_le_exp (-(s/2))]
  have div : n ≤ 10000000*(n/10000000)+9999999 := by omega
  have div' : (n:ℝ) ≤ 10000000*(↑(n/10000000):ℝ)+9999999 := by exact_mod_cast div
  calc _ ≤ (Real.exp 1)^h * (Real.exp (-(s/2)))^(n/10000000) :=
         mul_le_mul (pow_le_pow_left₀ (by norm_num) two _) (pow_le_pow_left₀ nn one _)
           (pow_nonneg nn _) (by positivity)
       _ = Real.exp ((h:ℝ)+(↑(n/10000000):ℝ)*(-(s/2))) := by
         rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,mul_one]
       _ ≤ _ := by
         apply Real.exp_le_exp.mpr
         nlinarith only [budget,hs1,mul_le_mul_of_nonneg_left div' hs]

theorem envelope_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (2*(n:ℝ)+1)^2*(n:ℝ)^100 * Real.exp (1-s*n/40000000))
      atTop (𝓝 0) := by
  let q := Real.exp (-(s/40000000))
  have qlt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have lim (k : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one k (Real.exp_pos _).le qlt
  have ht := ((((lim 102).const_mul 4).add ((lim 101).const_mul 4)).add (lim 100)).const_mul (Real.exp 1)
  simp only [mul_zero,add_zero] at ht
  apply ht.congr
  intro n
  change Real.exp 1 * ((4*((n:ℝ)^102*q^n)+4*((n:ℝ)^101*q^n))+(n:ℝ)^100*q^n) = _
  have e : Real.exp (1-s*n/40000000) = Real.exp 1*q^n := by
    rw [show 1-s*n/40000000 = 1+(n:ℝ)*(-(s/40000000)) by ring,Real.exp_add,Real.exp_nat_mul]
  rw [e]
  ring

/-- For any fixed positive densities, all requests survive simultaneously
with probability tending to one, even with the stated linear deletion budget. -/
theorem high_probability {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (h : ℕ → ℕ) (budget : ∀ᶠ n in atTop, (h n:ℝ) ≤ (min q p)^2194*n/40000000) :
    Tendsto (fun n : ℕ => if hn : 0 < n then failureMass hn q p (h n) else 0) atTop (𝓝 0) := by
  classical
  let s := (min q p)^2194
  have hs : 0 < s := pow_pos (lt_min hq hp) _
  have hs1 : s ≤ 1 := pow_le_one₀ (le_min hq.le hp.le) ((min_le_left _ _).trans hq1)
  apply squeeze_zero' _ _ (envelope_tendsto hs)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [dif_pos hn]
    unfold failureMass KotzigCoupling.mass
    apply sum_nonneg
    intro w _
    split
    · apply KotzigCoupling.weight_nonneg
      · intro i; cases i <;> simp [KotzigCoupling.rates,hq.le,hp.le]
      · intro i; cases i <;> simp [KotzigCoupling.rates,hq1,hp1]
    · exact le_rfl
  · filter_upwards [eventually_gt_atTop 0,budget] with n hn hb
    rw [dif_pos hn]
    have b := (different_rates hn hq.le hq1 hp.le hp1 (h n)).trans
      (mul_le_mul_of_nonneg_left (finite_rate hs.le hs1 n (h n) hb) (by positivity))
    push_cast at b
    exact b

#print axioms different_rates
#print axioms high_probability
end KotzigPathAbsorberRates
