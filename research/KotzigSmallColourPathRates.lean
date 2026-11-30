import research.KotzigSmallColourPaths

/-! The simultaneous high-probability form of MPS Lemma 5.8 for independent
vertex and colour pools of possibly different fixed positive densities. -/
namespace KotzigSmallColourPathRates
open Finset Filter Topology KotzigReservoir KotzigPathAbsorberSurvival KotzigPathAbsorberRates
open KotzigSmallColourPaths

private theorem short_mono {n h : ℕ} {hn : 0 < n}
    {a b : Finset (Fin n ⊕ Fin (2*n+1))} (sub : a ⊆ b)
    (ok : KotzigShortConnections.Robust hn a h) : KotzigShortConnections.Robust hn b h := by
  intro u v ne X cap
  obtain ⟨P,l,r,val,inside,clean⟩ := ok u v ne X cap
  exact ⟨P,l,r,val,inside.trans sub,clean⟩

private noncomputable def shortMass {n : ℕ} (hn : 0 < n) (q p : ℝ) (h : ℕ) :=
  KotzigCoupling.mass (KotzigCoupling.rates q p) (fun w => ¬KotzigShortConnections.Robust hn (bitSet w) h)

private theorem short_tail {q p : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (h : ℕ → ℕ) (budget : ∀ᶠ n in atTop, (h n:ℝ) ≤ (min q p)^2194*n/40000000) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, shortMass hn q p (h n) < ε := by
  classical
  let r := min q p
  have r0 : 0 < r := lt_min hq hp
  have r1 : r ≤ 1 := (min_le_left _ _).trans hq1
  have powBound : r^2194 ≤ r^5 := pow_le_pow_of_le_one r0.le r1 (by decide)
  filter_upwards [budget,KotzigShortPathRate.whp r ε r0 r1 pos] with n hb bound
  intro hn
  let rate := KotzigCoupling.rates (K:=Fin n) (V:=Fin (2*n+1)) r r
  let bad (w : Fin n ⊕ Fin (2*n+1) → Bool) := ¬KotzigShortConnections.Robust hn (bitSet w) (h n)
  have law : KotzigFinishingLaw.HasLaw (KotzigCoupling.weight rate) id rate := fun _ => rfl
  have cap : (h n:ℝ) ≤ r^5*n/128 := by
    change (h n:ℝ) ≤ r^2194*n/40000000 at hb
    have hh := mul_le_mul_of_nonneg_right powBound (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith [mul_nonneg (pow_nonneg r0.le 5) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have small := bound hn _ id law (h n) cap
  change KotzigCoupling.mass rate bad < ε at small
  let big := KotzigCoupling.rates (K:=Fin n) (V:=Fin (2*n+1)) q p
  have dom := KotzigCoupling.decreasing_mass rate big
    (fun a => by cases a <;> exact r0.le)
    (fun a => by cases a <;> simp [rate,big,r,KotzigCoupling.rates])
    (fun a => by cases a <;> first | exact hq1 | exact hp1) bad
    (fun _ _ sub no yes => no (short_mono sub yes))
  exact dom.trans_lt small

/-- No independence between the two robust-path events is needed; both are
properties of the same sampled pools. -/
theorem whp {q p : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (h : ℕ → ℕ) (budget : ∀ᶠ n in atTop, (h n:ℝ) ≤ (min q p)^2194*n/40000000) :
    Tendsto (fun n : ℕ => if hn : 0 < n then KotzigCoupling.mass (KotzigCoupling.rates q p)
      (fun w => ¬Covers hn (bitSet w) (h n)) else 0) atTop (𝓝 0) := by
  classical
  have nn {n} (w : Fin n ⊕ Fin (2*n+1) → Bool) : 0 ≤ KotzigCoupling.weight (KotzigCoupling.rates q p) w :=
    KotzigCoupling.weight_nonneg _ (fun a => by cases a <;> first | exact hq.le | exact hp.le)
      (fun a => by cases a <;> first | exact hq1 | exact hp1) w
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [dif_pos hn]
    apply hx.trans_le
    unfold KotzigCoupling.mass
    exact sum_nonneg (fun w _ => by split <;> first | exact nn w | exact le_rfl)
  · intro ε he
    have he2 := half_pos he
    have long := (high_probability hp hp1 hq hq1 h budget).eventually_lt_const he2
    filter_upwards [eventually_ge_atTop 100,long,short_tail hq hq1 hp hp1 h budget (ε/2) he2] with n h100 lb sb
    have hn : 0 < n := by omega
    rw [dif_pos hn] at lb ⊢
    have sb' := sb hn
    have bound : KotzigCoupling.mass (KotzigCoupling.rates q p) (fun w => ¬Covers hn (bitSet w) (h n)) ≤
        failureMass hn q p (h n) + shortMass hn q p (h n) := by
      unfold failureMass shortMass KotzigCoupling.mass
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro w _
      by_cases l : AllRobust hn (bitSet w) (h n)
      · by_cases s : KotzigShortConnections.Robust hn (bitSet w) (h n)
        · have done' : Covers hn (bitSet w) (h n) := fun _ _ ends F f cap => paths hn h100 _ l s ends F f cap
          simp [l,s,done']
        · simp [l,s]; split <;> simp [nn]
      · simp [l]; split <;> split <;> simp [nn]
    exact bound.trans_lt (by linarith)

#print axioms whp
end KotzigSmallColourPathRates
