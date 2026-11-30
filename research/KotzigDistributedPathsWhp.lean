import research.KotzigPathSystem
import research.KotzigPathAbsorberRates

/-! High-probability flexible path systems for MPS Lemma 5.6 at fixed pool
densities. The same event works simultaneously over sizes, terminals and palettes. -/
namespace KotzigDistributedPathsWhp
open Finset Filter Topology KotzigReservoir KotzigPathAbsorberSurvival KotzigPathAbsorberRates

/-- The ready event mentions only the sampled pools and their deletion capacity. -/
def Ready {n : ℕ} (hn : 0 < n) (sample : Finset (Fin n ⊕ Fin (2*n+1))) (q : ℝ) (h : ℕ) : Prop :=
  AllRobust hn sample h ∧ q*n/4 ≤ (sample.toLeft.card : ℝ)

private theorem left_pool {n : ℕ} (w : (Fin n ⊕ Fin (2*n+1)) → Bool) :
    (bitSet w).toLeft = KotzigCoupling.rainbowPool w := by
  ext a
  simp [bitSet,KotzigCoupling.rainbowPool]

/-- The failure probability is at most the sum of the robust-path failure
probability and the elementary lower tail for the number of available colours. -/
theorem failure_bound {n : ℕ} (hn : 0 < n) {p q : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (h : ℕ) :
    KotzigCoupling.mass (KotzigCoupling.rates q p) (fun w => ¬Ready hn (bitSet w) q h) ≤
      failureMass hn q p h + Real.exp (-q*n/4) := by
  classical
  have tail := (KotzigCoupling.size_tails (K:=Fin n) (V:=Fin (2*n+1)) q p hq hp hq1 hp1).1
  simp only [Fintype.card_fin] at tail
  refine le_trans ?_ (add_le_add (le_refl (failureMass hn q p h)) tail)
  unfold failureMass KotzigCoupling.mass
  rw [← Finset.sum_add_distrib]
  apply sum_le_sum
  intro w _
  have nn := KotzigCoupling.weight_nonneg (KotzigCoupling.rates (K:=Fin n) (V:=Fin (2*n+1)) q p)
    (fun i => by cases i <;> assumption) (fun i => by cases i <;> assumption) w
  by_cases a : AllRobust hn (bitSet w) h <;>
    by_cases b : ((KotzigCoupling.rainbowPool w).card:ℝ) < q*n/4 <;>
    simp [Ready,left_pool,a,b,not_le,nn]

/-- For fixed vertex and colour densities and the linear deletion budget of
Lemma 5.5, almost every sample is ready for every feasible system of paths. -/
theorem ready_whp {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (h : ℕ → ℕ) (budget : ∀ᶠ n in atTop, (h n:ℝ) ≤ (min q p)^2194*n/40000000) :
    Tendsto (fun n : ℕ => if hn : 0 < n then KotzigCoupling.mass (KotzigCoupling.rates q p)
      (fun w => ¬Ready hn (bitSet w) q (h n)) else 0) atTop (𝓝 0) := by
  classical
  have qt : Real.exp (-(q/4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have tail := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le qt
  have ht : Tendsto (fun n : ℕ => Real.exp (-q*n/4)) atTop (𝓝 0) := tail.congr (fun n => by
    rw [← Real.exp_nat_mul]
    congr 1
    ring)
  have total := (high_probability hp hp1 hq hq1 h budget).add ht
  simp only [add_zero] at total
  apply squeeze_zero' _ _ total
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [dif_pos hn]
    unfold KotzigCoupling.mass
    apply sum_nonneg
    intro w _
    split
    · exact KotzigCoupling.weight_nonneg _ (fun i => by cases i <;> first | exact hp.le | exact hq.le)
        (fun i => by cases i <;> first | exact hp1 | exact hq1) w
    · exact le_rfl
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [hn] using failure_bound hn hp.le hp1 hq.le hq1 (h n)

/-- Every ready sample gives one fixed sampled palette for all k-subsets of
F. The full vertex and edge-colour maps, including their indices across paths,
are injective. -/
theorem paths {n t h k : ℕ} (hn : 0 < n) (h100 : 100 ≤ n) (ht : 0 < t)
    {q : ℝ} (sample : Finset (Fin n ⊕ Fin (2*n+1))) (ready : Ready hn sample q h)
    (E : (Fin (3*t) × Bool) ↪ Fin (2*n+1)) (F : Finset (Fin n))
    (outside : Disjoint sample.toLeft F) (ks : k ≤ F.card) (fs : F.card ≤ t)
    (colours : (3*t : ℕ) ≤ q*n/4) (budget : 2200*(3*t) ≤ h) :
    ∃ base ⊆ sample.toLeft, base.card + k = 695*(3*t) ∧
      ∀ S ⊆ F, S.card = k → ∃ P : Fin (3*t) → Fin 696 → Fin (2*n+1),
        Function.Injective (fun ij : Fin (3*t) × Fin 696 => P ij.1 ij.2) ∧
        (∀ i, P i 0 = E (i,false) ∧ P i 695 = E (i,true) ∧
          ∀ j : Fin 694, P i j.castSucc.succ ∈ sample.toRight) ∧
        Function.Injective (fun ij : Fin (3*t) × Fin 695 =>
          KotzigRandomSwitcher.nd n hn (P ij.1 ij.2.castSucc) (P ij.1 ij.2.succ)) ∧
        (univ.image (fun ij : Fin (3*t) × Fin 695 =>
          KotzigRandomSwitcher.nd n hn (P ij.1 ij.2.castSucc) (P ij.1 ij.2.succ))) = base ∪ S := by
  have hc : 3*t ≤ sample.toLeft.card := by exact_mod_cast colours.trans ready.2
  exact KotzigPathSystem.path_absorption hn h100 ht sample ready.1 E F outside ks fs (by omega) (by omega)

#print axioms ready_whp
#print axioms paths
end KotzigDistributedPathsWhp
