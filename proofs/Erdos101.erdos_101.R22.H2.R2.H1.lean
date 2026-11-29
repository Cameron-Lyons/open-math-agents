import OMAReductions.R_Erdos101_erdos_101_R22_H2_R2

namespace OMA.P_Erdos101_erdos_101_R22_H2_R2_H1

open EuclideanGeometry
open scoped Classical Finset BigOperators

private lemma prune_hypergraph (t : ℝ) :
    ∀ k : ℕ, ∀ (W : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      W.card = k → (∀ e ∈ Q, e ⊆ W) →
      ∃ (W' : Finset ℝ²) (Q' : Finset (Finset ℝ²)),
        W' ⊆ W ∧ Q' ⊆ Q ∧ (∀ e ∈ Q', e ⊆ W') ∧
        (Q.card : ℝ) ≤ (Q'.card : ℝ) + ((W.card - W'.card : ℕ) : ℝ) * t ∧
        ∀ p ∈ W', t ≤ ((Q'.filter (fun e => p ∈ e)).card : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W Q hW hQW
    by_cases hall : ∀ p ∈ W, t ≤ ((Q.filter (fun e => p ∈ e)).card : ℝ)
    · refine ⟨W, Q, Finset.Subset.refl _, Finset.Subset.refl _, hQW, ?_, hall⟩; simp
    · have hex : ∃ p ∈ W, ((Q.filter (fun e => p ∈ e)).card : ℝ) < t := by
        by_contra hno
        exact hall fun p hp => not_lt.mp fun hlt => hno ⟨p, hp, hlt⟩
      obtain ⟨p, hpW, hpdeg⟩ := hex
      let W1 := W.erase p
      let Q1 := Q.filter (fun e => p ∉ e)
      have hW1_card : W1.card + 1 = W.card := by
        dsimp only [W1]; rw [Finset.card_erase_of_mem hpW]
        have := Finset.one_le_card.mpr ⟨p, hpW⟩; omega
      have hQ1W1 : ∀ e ∈ Q1, e ⊆ W1 := by
        intro e he x hx
        obtain ⟨heQ, hpnote⟩ := Finset.mem_filter.mp he
        exact Finset.mem_erase.mpr ⟨fun h => hpnote (h ▸ hx), hQW e heQ hx⟩
      obtain ⟨W', Q', hW', hQ', hQ'W', hQprune, hdeg'⟩ := ih W1.card (by omega) W1 Q1 rfl hQ1W1
      refine ⟨W', Q', hW'.trans (Finset.erase_subset p W), hQ'.trans (Finset.filter_subset _ _),
        hQ'W', ?_, hdeg'⟩
      have hsplit : (Q.filter (fun e => p ∈ e)).card + Q1.card = Q.card :=
        Finset.card_filter_add_card_filter_not (s := Q) (p := fun e => p ∈ e)
      have hQR : ((Q.filter (fun e => p ∈ e)).card : ℝ) + (Q1.card : ℝ) = (Q.card : ℝ) := by
        exact_mod_cast hsplit
      have hW'le : W'.card ≤ W1.card := Finset.card_le_card hW'
      have hdiff : ((W.card - W'.card : ℕ) : ℝ) = ((W1.card - W'.card : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show W.card - W'.card = (W1.card - W'.card) + 1 by omega)
      rw [hdiff]; linarith

private theorem h1_86837 :
    ∀ ε : ℝ, 0 < ε → ∀ (S : Finset ℝ²) (F : Finset (Finset ℝ²)),
      F ⊆ S.powersetCard 4 → ε * (S.card : ℝ) ^ 2 ≤ (F.card : ℝ) →
      ∃ (W : Finset ℝ²) (Q : Finset (Finset ℝ²)),
        W ⊆ S ∧ Q ⊆ F ∧ (∀ e ∈ Q, e ⊆ W) ∧
        (ε / 2) * (S.card : ℝ) ^ 2 ≤ (Q.card : ℝ) ∧
        ∀ p ∈ W, (ε / 2) * (S.card : ℝ) ≤ ((Q.filter (fun e => p ∈ e)).card : ℝ) := by
  intro ε hε S F hFS hFcard
  have hFW : ∀ e ∈ F, e ⊆ S := fun e he => (Finset.mem_powersetCard.mp (hFS he)).1
  set t : ℝ := (ε / 2) * (S.card : ℝ)
  have ht : 0 ≤ t := by positivity
  obtain ⟨W, Q, hWS, hQF, hQW, hprune, hdeg⟩ := prune_hypergraph t S.card S F rfl hFW
  have hdiff : ((S.card - W.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (show S.card - W.card ≤ S.card by omega)
  have hmul : ((S.card - W.card : ℕ) : ℝ) * t ≤ (S.card : ℝ) * t :=
    mul_le_mul_of_nonneg_right hdiff ht
  have hSt : (S.card : ℝ) * t = (ε / 2) * (S.card : ℝ) ^ 2 := by dsimp [t]; ring
  exact ⟨W, Q, hWS, hQF, hQW, by linarith, hdeg⟩

end OMA.P_Erdos101_erdos_101_R22_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R2.H1 :=
  OMA.P_Erdos101_erdos_101_R22_H2_R2_H1.h1_86837
