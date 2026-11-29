import research.KotzigCategoricalReservoir
import research.KotzigUniformPerfect

/-! # Simultaneous disjoint matching reservoirs for MPS 6.5 -/
namespace KotzigMatchingLayers
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigExactRequest KotzigPerfectMatching KotzigCategoricalReservoir KotzigThinning

/-- All layers are available at once, including for adaptively chosen anchor sets. -/
def Ready {n l : ℕ} (hn : 0 < n) (V : Finset (Host n)) (D : Finset (Fin n)) (cap : Fin l → ℕ) :=
  ∃ (T : Fin l → Finset (Host n)) (G : Fin l → Finset (Fin n)),
    (∀ i, T i ⊆ V) ∧ (∀ i, G i ⊆ D) ∧ Pairwise (fun i j => Disjoint (T i) (T j)) ∧
    Pairwise (fun i j => Disjoint (G i) (G j)) ∧ ∀ i, Perfect hn (T i) (G i) (cap i)

private theorem any_bound {Ω J : Type*} [Fintype Ω] [Fintype J] (ρ : Ω → ℝ)
    (nn : ∀ w, 0 ≤ ρ w) (E : J → Ω → Prop) :
    prob ρ (fun w => ∃ j, E j w) ≤ ∑ j, prob ρ (E j) := by
  classical
  unfold prob; rw [sum_comm]; apply sum_le_sum; intro w _
  by_cases h : ∃ j, E j w
  · obtain ⟨j,hj⟩ := h
    rw [if_pos ⟨j,hj⟩]
    exact (by simpa [hj] using (single_le_sum (s:=univ) (f:=fun i => if E i w then ρ w else 0)
      (fun i _ => by split <;> simp [nn]) (mem_univ j)))
  · simp_all

private theorem collect {A J : Type*} [DecidableEq A] (X Y : Finset A) (xy : Disjoint X Y)
    (S T : J → Finset A) (sx : ∀ i, S i ⊆ X) (ty : ∀ i, T i ⊆ Y)
    (ss : Pairwise (fun i j => Disjoint (S i) (S j))) (tt : Pairwise (fun i j => Disjoint (T i) (T j))) :
    Pairwise (fun i j => Disjoint (S i ∪ T i) (S j ∪ T j)) := by
  intro i j neq
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ss neq,xy.mono (sx i) (ty j)⟩,
    disjoint_union_right.mpr ⟨xy.symm.mono (ty i) (sx j),tt neq⟩⟩

private theorem in_v {n : ℕ} (w : Field n) (x : Host n) : Sum.inr x ∈ bitSet w ↔ x ∈ verts w := by
  simp [verts,bitSet]
private theorem in_c {n : ℕ} (w : Field n) (x : Fin n) : Sum.inl x ∈ bitSet w ↔ x ∈ rainbowPool w := by
  simp [rainbowPool,bitSet]

/-- Fixed layer count and reserve density. The layer sizes can vary with n
and include zero. The bound is on the original caller's probability space. -/
theorem simultaneous (l : ℕ) (l0 : 0 < l) (q ε : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ (p : ℝ) (s : Fin l → ℝ), p ≤ 1 → (∀ i, 0 ≤ s i) → ∑ i, s i ≤ p →
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Field n),
      HasLaw ρ V (fun _ => p/2) → HasLaw ρ D (fun _ => p) → HasLaw ρ W (rates q q) →
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) → (∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) →
      (n:ℝ)*prob ρ (fun w => ¬Ready hn (bitSet (V w) ∪ verts (W w)) (bitSet (D w) ∪ rainbowPool (W w))
        (fun i => ⌊s i*n⌋₊)) < ε := by
  classical
  let γ := q/l
  have lp : (0:ℝ) < l := by exact_mod_cast l0
  have lo : (1:ℝ) ≤ l := by exact_mod_cast l0
  have γ0 : 0 < γ := div_pos q0 lp
  have γ1 : γ ≤ 1 := (div_le_one lp).mpr (q1.trans lo)
  have err := div_pos ε0 lp
  filter_upwards [KotzigUniformPerfect.lemma_3_20 γ (ε/l) γ0 γ1 err] with n perfect
  intro hn p s p1 s0 budget Ω _ ρ nn V D W vl dl wl dv dc
  obtain ⟨a,A,an,al,ap,asub,adis⟩ := split ρ nn V (fun _ => p/2) (fun j _ => s j/2)
    (fun _ => by linarith) (fun j _ => div_nonneg (s0 j) (by norm_num)) (fun _ => by simp_rw [div_eq_mul_inv,← sum_mul]; exact mul_le_mul_of_nonneg_right budget (by norm_num)) vl
  obtain ⟨b,B,bn,bl,bp,bsub,bdis⟩ := split a an (fun w => D w.1) (fun _ => p) (fun j _ => s j)
    (fun _ => p1) (fun j _ => s0 j) (fun _ => budget) (fun E => (al _).trans (dl E))
  obtain ⟨c,C,cn,cl,cp,csub,cdis⟩ := split b bn (fun w => W w.1.1) (rates q q)
    (fun _ : Fin l => rates γ γ) (fun i => by cases i <;> exact q1)
    (fun _ i => by cases i <;> exact γ0.le) (fun i => by cases i <;> simp [rates,γ,mul_div_cancel₀,lp.ne'])
    (fun E => (bl _).trans ((al _).trans (wl E)))
  let T j w := bitSet (A j w.1.1) ∪ verts (C j w)
  let G j w := bitSet (B j w.1) ∪ rainbowPool (C j w)
  let E j w := ¬Perfect hn (T j w) (G j w) ⌊s j*n⌋₊
  have sv (j) (w) : verts (C j w) ⊆ verts (W w.1.1.1) := by
    intro x h; exact (in_v _ _).mp (csub j w ((in_v _ _).mpr h))
  have sc (j) (w) : rainbowPool (C j w) ⊆ rainbowPool (W w.1.1.1) := by
    intro x h; exact (in_c _ _).mp (csub j w ((in_c _ _).mpr h))
  have per (j) : (n:ℝ)*prob c (E j) < ε/l :=
    perfect hn (s j) (s0 j) ((single_le_sum (fun i _ => s0 i) (mem_univ j)).trans (budget.trans p1)) c cn
      (fun w => A j w.1.1) (fun w => B j w.1) (C j)
      (fun e => (cl _).trans ((bl _).trans (ap j e))) (fun e => (cl _).trans (bp j e)) (cp j)
      (fun w => (dv _).mono (asub j w.1.1) (sv j w)) (fun w => (dc _).mono (bsub j w.1) (sc j w))
  have bound := any_bound c cn E
  have total := sum_lt_sum_of_nonempty (s:=univ) (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp l0))
    (fun j _ => per j)
  rw [← mul_sum] at total
  have total' : (n:ℝ)*(∑ j, prob c (E j)) < ε := by simpa [mul_div_cancel₀,lp.ne'] using total
  apply lt_of_le_of_lt _ total'
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans _ bound
  rw [← al,← bl,← cl]
  apply prob_mono c cn
  intro w fail
  by_contra! all
  apply fail
  refine ⟨fun j => T j w,fun j => G j w,fun j => union_subset_union (asub j w.1.1) (sv j w),
    fun j => union_subset_union (bsub j w.1) (sc j w),?_,?_,fun j => not_not.mp (all j)⟩
  · apply collect _ _ (dv _) _ _ (fun j => asub j w.1.1) (fun j => sv j w) (adis w.1.1)
    intro i j ne; apply disjoint_left.mpr; intro x h k
    exact disjoint_left.mp (cdis w ne) ((in_v _ _).mpr h) ((in_v _ _).mpr k)
  · apply collect _ _ (dc _) _ _ (fun j => bsub j w.1) (fun j => sc j w) (bdis w.1)
    intro i j ne; apply disjoint_left.mpr; intro x h k
    exact disjoint_left.mp (cdis w ne) ((in_c _ _).mpr h) ((in_c _ _).mpr k)

end KotzigMatchingLayers

