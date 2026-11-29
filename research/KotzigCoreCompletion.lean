import research.KotzigCaseAFinishing
import research.KotzigConditionalRepletion

/-! # The Case A matching after a random core embedding
The core, its anchors, and its unused colours may all depend on the entire
original sample. A fresh mask splits the small vertex pool so the repletion
and exact-palette requirements can hold on the same outcome. -/
namespace KotzigCoreCompletion
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigExactRequest KotzigThinning KotzigConditionalRepletion KotzigDistributive KotzigRandomSwitcher

structure Ready {n : ℕ} (hn : 0 < n) (V X : Finset (Host n)) (C G : Finset (Fin n))
    (W : Field n) (e ξ : ℝ) : Prop where
  clean : Disjoint X (V ∪ verts W)
  reserve : C ∪ rainbowPool W ⊆ G
  size : X.card = G.card
  low : e*n/2 ≤ (X.card:ℝ)
  high : (X.card:ℝ) ≤ e*n
  rich : Replete hn X (verts W) (ξ*n)

private theorem union {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (A B C : Ω → Prop) (imp : ∀ w, A w → B w ∨ C w) : prob ρ A ≤ prob ρ B+prob ρ C := by
  classical
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have point := imp w
  by_cases a : A w <;> by_cases b : B w <;> by_cases c : C w <;> simp_all

/-- The probability of having a ready core and nevertheless being unable to
match its prescribed anchors to the remaining colours tends to zero. This
does not assume that the core or its unused colours are independent of W. -/
theorem completion (P e η μ ξ ε : ℝ) (p1 : P ≤ 1) (e0 : 0 < e) (ep : e ≤ P/2)
    (η0 : 0 < η) (ηp : η ≤ P/4096) (μ0 : 0 < μ) (μ1 : μ ≤ 1) (ξ0 : 0 < ξ) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (C : Ω → Fin n → Bool) (W : Ω → Field n),
      HasLaw ρ V (fun _ => P) → HasLaw ρ C (fun _ => (1-η)*e) → HasLaw ρ W (rates μ μ) →
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) →
      (∀ w, Disjoint (bitSet (C w)) (rainbowPool (W w))) →
      ∀ (X : Ω → Finset (Host n)) (G : Ω → Finset (Fin n)),
      prob ρ (fun w => Ready hn (bitSet (V w)) (X w) (bitSet (C w)) (G w) (W w) e ξ ∧
        ¬∃ M, Covers (nd n hn) M (X w) (bitSet (V w) ∪ verts (W w)) (G w)) < ε := by
  have hε : 0 < ε/3 := by positivity
  filter_upwards [KotzigCaseAFinishing.lemma_2_6 P e η (μ/2) (ξ/4) (ε/3) p1 e0 ep η0 ηp
    (by positivity) (by linarith) (by positivity) hε,half ξ (ε/3) ξ0 hε] with n finish retain
  intro hn Ω _ ρ nn V C W vl cl wl vd cd X G
  classical
  let rate (_ : Fin n ⊕ Host n) := (1/2:ℝ)
  let ρ' := extend ρ rate
  let S (w : Ω × Field n) := masked false (W w.1) w.2
  let Z (w : Ω × Field n) := verts (W w.1) ∩ bitSet (fun i => w.2 (.inr i))
  have nn' (w) : 0 ≤ ρ' w := mul_nonneg (nn _) (weight_nonneg rate (by intro; norm_num [rate]) (by intro; norm_num [rate]) _)
  have law : HasLaw ρ' S (rates (μ/2) (μ/2)) := by
    have h := thin_law ρ W (rates μ μ) rate wl false
    have eq : (fun i : Fin n ⊕ Host n => rates μ μ i * (1-rate i)) = rates (μ/2) (μ/2) := by
      funext i; cases i <;> simp [rates,rate] <;> ring
    simpa only [Bool.false_eq_true,↓reduceIte,eq] using h
  have sv (w : Ω × Field n) : verts (S w) ⊆ verts (W w.1) := by
    intro i hi; exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩
  have sc (w : Ω × Field n) : rainbowPool (S w) ⊆ rainbowPool (W w.1) := by
    intro i hi; exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩
  have sep (w : Ω × Field n) : Disjoint (Z w) (verts (S w)) := by
    apply disjoint_left.mpr
    intro i z s
    have m := (mem_filter.mp (mem_inter.mp z).2).2
    have neg := (Bool.and_eq_true_iff.mp (mem_filter.mp s).2).2
    change w.2 (.inr i) = true at m
    simp [m] at neg
  let Bad (w : Ω × Field n) := ¬Exact hn (bitSet (V w.1) ∪ verts (S w)) (bitSet (C w.1) ∪ rainbowPool (S w)) e (ξ/4)
  have bf : prob ρ' Bad < ε/3 := finish hn ρ' nn' _ _ S (lift_law ρ rate V _ vl) (lift_law ρ rate C _ cl)
    law (fun w => (vd _).mono_right (sv w)) (fun w => (cd _).mono_right (sc w))
  let R (w : Ω) := Ready hn (bitSet (V w)) (X w) (bitSet (C w)) (G w) (W w) e ξ
  let Lost (w : Ω × Field n) := R w.1 ∧ ¬Replete hn (X w.1) (Z w) ((ξ/4)*n)
  have norm : ∑ w, ρ w = 1 := by
    have eq := vl (fun _ => True)
    have norm' : (∑ z : Host n → Bool, bitMass P z) = 1 := by
      simpa using bit_cylinders (A:=Host n) P ∅
    exact (by simpa [prob,mass,weight,bitMass] using eq : (∑ w, ρ w) = ∑ z : Host n → Bool, bitMass P z).trans norm'
  have badLoss : prob ρ' Lost ≤ ε/3 := by
    apply average ρ nn norm (1/2) (fun w m => Lost (w,m)) (ε/3)
    intro w
    by_cases ok : R w
    · change prob (bitMass (1/2)) (fun m : Field n => R w ∧
        ¬Replete hn (X w) (verts (W w) ∩ bitSet (fun i => m (.inr i))) ((ξ/4)*n)) ≤ _
      simp only [ok,true_and]
      exact (project_mask (K:=Fin n) (1/2) (fun z => ¬Replete hn (X w) (verts (W w) ∩ bitSet z) ((ξ/4)*n))).le.trans
        (retain hn _ _ ok.rich).le
    · simpa [prob,Lost,ok] using hε.le
  let Fail (w : Ω) := R w ∧ ¬∃ M, Covers (nd n hn) M (X w) (bitSet (V w) ∪ verts (W w)) (G w)
  change prob ρ Fail < ε
  rw [← marginal ρ rate Fail]
  have inclusion (w : Ω × Field n) (bad : Fail w.1) : Bad w ∨ Lost w := by
    by_contra! no
    have good : Exact hn _ _ e (ξ/4) := not_not.mp no.1
    have rich : Replete hn (X w.1) (Z w) ((ξ/4)*n) := by
      by_contra h; exact no.2 ⟨bad.1,h⟩
    have zsub : Z w ⊆ verts (W w.1) := inter_subset_left
    have small : bitSet (V w.1) ∪ verts (S w) ⊆ bitSet (V w.1) ∪ verts (W w.1) := union_subset_union Subset.rfl (sv w)
    obtain ⟨M,h⟩ := good (X w.1) (Z w) (G w.1) (bad.1.clean.mono_right small)
      (disjoint_union_right.mpr ⟨(vd _).symm.mono_left zsub,sep w⟩)
      (bad.1.clean.mono_right (zsub.trans subset_union_right))
      ((union_subset_union Subset.rfl (sc w)).trans bad.1.reserve) bad.1.size bad.1.low bad.1.high rich
    exact bad.2 ⟨M,{h with targets := h.targets.trans (union_subset small (zsub.trans subset_union_right))}⟩
  exact (union ρ' nn' _ Bad Lost inclusion).trans_lt (by linarith)

end KotzigCoreCompletion
