import research.KotzigInducedEmbedding

/-! # Actual induced stages and exact capacities of a leaf-matching chain -/
namespace KotzigMatchingSchedule
open Finset SimpleGraph KotzigLeafPeeling
variable {A : Type*} [DecidableEq A] (G : SimpleGraph A)

theorem stages {K R S : Finset A} {l : ℕ} (chain : Restores G K l R S) :
    ∃ T : ℕ → Finset A, T 0=R ∧ T l=S ∧
      ∀ i < l, T i ⊆ T (i+1) ∧ Batch G (T (i+1)) (T (i+1) \ T i) := by
  classical
  induction chain with
  | nil S => exact ⟨fun _ => S,rfl,rfl,by simp⟩
  | @step k R S Q previous batch clean ih =>
    obtain ⟨T,first,last,steps⟩ := ih
    let U (i : ℕ) := if i ≤ k then T i else S
    refine ⟨U,by simpa [U] using first,by simp [U],?_⟩
    intro i hi
    by_cases earlier : i < k
    · simpa [U,show i ≤ k by omega,show i+1 ≤ k by omega] using steps i earlier
    · have same : i=k := by omega
      subst i
      have eq : S \ (S \ Q) = Q := by
        ext x
        simp only [mem_sdiff]
        have sub := batch.1
        constructor
        · intro h; by_contra no; exact h.2 ⟨h.1,no⟩
        · intro h; exact ⟨sub h,fun t => t.2 h⟩
      simpa [U,last,eq] using (show S \ Q ⊆ S ∧ Batch G S Q from ⟨sdiff_subset,batch⟩)

theorem counts (T : ℕ → Finset A) (l : ℕ)
    (nested : ∀ i < l, T i ⊆ T (i+1)) :
    (∑ i ∈ range l, (T (i+1) \ T i).card) + (T 0).card = (T l).card := by
  have cumulative (k : ℕ) (kl : k ≤ l) :
      (∑ i ∈ range k, (T (i+1) \ T i).card) + (T 0).card = (T k).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have before := ih (by omega)
      have step := card_sdiff_add_card_eq_card (nested k (by omega))
      omega
  exact cumulative l le_rfl

theorem schedule {K R S : Finset A} {l : ℕ} (chain : Restores G K l R S) :
    ∃ T : ℕ → Finset A, ∃ cap : Fin l → ℕ,
      T 0=R ∧ T l=S ∧
      (∀ i : Fin l, T i.val ⊆ T (i.val+1) ∧
        Batch G (T (i.val+1)) (T (i.val+1) \ T i.val) ∧
        cap i = (T (i.val+1) \ T i.val).card) ∧
      (∑ i, cap i) + R.card = S.card := by
  obtain ⟨T,first,last,steps⟩ := stages G chain
  refine ⟨T,fun i => (T (i.val+1) \ T i.val).card,first,last,
    fun i => ⟨(steps i i.isLt).1,(steps i i.isLt).2,rfl⟩,?_⟩
  have total := counts T l (fun i hi => (steps i hi).1)
  simpa only [← Fin.sum_univ_eq_sum_range,first,last] using total

end KotzigMatchingSchedule
