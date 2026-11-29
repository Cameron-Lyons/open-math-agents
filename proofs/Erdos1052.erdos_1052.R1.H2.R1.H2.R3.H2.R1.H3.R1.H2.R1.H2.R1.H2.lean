import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1

open Finset

/-- Choose a uniform bound by induction on the number of exceptions still available.
Each current witness has finitely many elements that can defeat it. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro k allowed G localWitness
  classical
  have extend (d : ℕ) : ∀ D : Finset ℕ, D.card + d = k → (∀ p ∈ D, allowed p) →
      ∃ B : ℕ, ∀ S : Finset ℕ, D ⊆ S → S.card ≤ k → (∀ p ∈ S, allowed p) →
        ∃ j ≤ B, ∃ C, G j C ∧ Disjoint C S := by
    induction d with
    | zero =>
      intro D hk good
      obtain ⟨j,C,hG,hCD⟩ := localWitness D (by omega) good
      refine ⟨j, fun S hDS hcard _ => ?_⟩
      have eq := Finset.eq_of_subset_of_card_le hDS (by omega)
      exact ⟨j,le_rfl,C,hG,eq ▸ hCD⟩
    | succ d ih =>
      intro D hk good
      obtain ⟨j,C,hG,hCD⟩ := localWitness D (by omega) good
      let options := C.filter allowed
      have branches (p : ℕ) (hp : p ∈ options) :
          ∃ B : ℕ, ∀ S : Finset ℕ, insert p D ⊆ S → S.card ≤ k → (∀ r ∈ S, allowed r) →
            ∃ i ≤ B, ∃ T, G i T ∧ Disjoint T S := by
        obtain ⟨hC,ok⟩ := mem_filter.mp hp
        have fresh : p ∉ D := disjoint_left.mp hCD hC
        apply ih (insert p D) (by rw [card_insert_of_notMem fresh]; omega)
        exact fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ ok) (good r)
      choose bound proof using branches
      refine ⟨max j (options.attach.sup fun p => bound p.1 p.2), ?_⟩
      intro S hDS hcard ok
      by_cases done : Disjoint C S
      · exact ⟨j,le_max_left ..,C,hG,done⟩
      · obtain ⟨p,hC,hS⟩ := Finset.not_disjoint_iff.mp done
        have hp : p ∈ options := mem_filter.mpr ⟨hC,ok p hS⟩
        obtain ⟨i,hi,T,hT,dis⟩ := proof p hp S (insert_subset hS hDS) hcard ok
        have limb := Finset.le_sup (s := options.attach) (f := fun p => bound p.1 p.2)
          (mem_attach options ⟨p,hp⟩)
        exact ⟨i,hi.trans (limb.trans (le_max_right ..)),T,hT,dis⟩
  obtain ⟨B,hB⟩ := extend k ∅ (by simp) (by simp)
  exact ⟨B,fun D => hB D (empty_subset _)⟩
