import research.KotzigDistributive
import research.KotzigCoupling

/-! # Random distributive absorption for a matching
A quantitative uniform version of MPS Lemma 4.3. Vertex and colour reservoirs
have independent, potentially different, inclusion probabilities. -/
namespace KotzigRandomAbsorber
open Finset KotzigReservoir KotzigRandomSwitcher KotzigDistributive KotzigCoupling

variable {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]

/-- All admissible replete pairs and flexible colour palettes work after one sample.
The repletion threshold uses the density, not the observed reservoir size. -/
def Good (colour : V → V → K) (η : ℝ) (Q : ℕ) (w : K ⊕ V → Bool) : Prop :=
  let D := rainbowPool w
  ((D.card:ℝ) ≤ 2*η*Fintype.card K) ∧
  ∀ q k : ℕ, 0 < q → q ≤ Q → ∀ (X Z : Finset V) (C : Finset K),
    Disjoint D C → k ≤ C.card → C.card ≤ q →
    (∀ d ∈ D ∪ C, ((1200:ℝ)*Q + 2*(99+2*η*Fintype.card K))*4 < (edges colour X Z d).card) →
    ∃ S T : Finset V, S ⊆ X ∧ T ⊆ univ.filter (fun v => w (Sum.inr v)) ∪ Z ∧
      Disjoint S T ∧ S.card = D.card+k ∧
      ∀ F ⊆ C, F.card = k → ∃ M, Covers colour M S T (D ∪ F)

private theorem from_reservoir (colour : V → V → K) (sym : ∀ u v, colour u v = colour v u)
    (two : ∀ u d, (neighbours colour u d).card = 2) (η : ℝ) (Q : ℕ) (w : K ⊕ V → Bool)
    (budget : 12*(Q:ℝ) ≤ η*Fintype.card K)
    (lo : η*Fintype.card K/4 ≤ ((rainbowPool w).card:ℝ))
    (hi : ((rainbowPool w).card:ℝ) ≤ 2*η*Fintype.card K)
    (sw : Supports colour (bitSet w) 99 (1200*Q) (301*Q)) : Good colour η Q w := by
  refine ⟨hi,?_⟩
  intro q k pq qQ X Z C dis ks cs rep
  have cap : 3*Q ≤ (rainbowPool w).card := by
    exact_mod_cast (show 3*(Q:ℝ) ≤ ((rainbowPool w).card:ℝ) by linarith)
  have room (d) (hd : d ∈ rainbowPool w ∪ C) :
      (1200*Q + 2*(99+(rainbowPool w).card))*4 < (edges colour X Z d).card := by
    have bound := rep d hd
    exact_mod_cast (show ((1200:ℝ)*Q + 2*(99+((rainbowPool w).card:ℝ)))*4 < (edges colour X Z d).card by linarith)
  have a := absorber colour sym two (bitSet w) (rainbowPool w) (by ext; simp [rainbowPool,bitSet])
    q k (1200*Q) (301*Q) pq sw X Z C dis ks cs (by omega) (by omega) (by omega) room
  simpa [bitSet] using a

private theorem three_events {A : Type*} [Fintype A] [DecidableEq A] (p : A → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (E L R S : (A → Bool) → Prop)
    (cover : ∀ w, E w → L w ∨ R w ∨ S w) :
    mass p E ≤ mass p L + mass p R + mass p S := by
  classical
  unfold mass
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hw := weight_nonneg p hp hp' w
  by_cases e : E w
  · rcases cover _ e with l|r|s
    all_goals split_ifs <;> first | contradiction | linarith
  · rw [if_neg e]
    split_ifs <;> linarith

/-- The finite bound holds also when both sampling rates vary with n. -/
theorem failure_estimate (colour : V → V → K) (sym : ∀ u v, colour u v = colour v u)
    (two : ∀ u d, (neighbours colour u d).card = 2) (η μ : ℝ)
    (hη : 0 ≤ η) (hμ : 0 ≤ μ) (η1 : η ≤ 1) (μ1 : μ ≤ 1) (Q : ℕ)
    (budget : 12*(Q:ℝ) ≤ η*Fintype.card K) :
    mass (rates η μ) (fun w => ¬ Good colour η Q w) ≤
      failure colour (min η μ) 99 (1200*Q) (301*Q) + 2*Real.exp (-η*Fintype.card K/4) := by
  classical
  let n : ℝ := Fintype.card K
  have h := three_events (rates (K:=K) (V:=V) η μ) (fun j => by cases j <;> assumption)
    (fun j => by cases j <;> assumption) (fun w => ¬ Good colour η Q w)
    (fun w => ((rainbowPool w).card:ℝ) < η*n/4) (fun w => 2*η*n < ((rainbowPool w).card:ℝ))
    (fun w => ¬ Supports colour (bitSet w) 99 (1200*Q) (301*Q)) (by
      intro w bad
      by_contra! all
      exact bad (from_reservoir colour sym two η Q w budget all.1 all.2.1 all.2.2))
  have s := size_tails (K:=K) (V:=V) η μ hη hμ η1 μ1
  have c := unequal_failure colour η μ hη hμ η1 μ1 99 (1200*Q) (301*Q)
  change mass (rates η μ) _ ≤ _ at c
  dsimp only [n] at h
  linarith [s.1,s.2]

open Filter Topology in
/-- Every sufficiently large two-factorized K_(2n+1) has the distributive
absorber with high probability, uniformly over all the permitted requests. -/
theorem absorber_whp {η μ ε : ℝ} (hη : 0 < η) (hμ : 0 < μ) (η1 : η ≤ 1) (μ1 : μ ≤ 1)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ colour : Fin (2*n+1) → Fin (2*n+1) → Fin n,
      (∀ u v, colour u v = colour v u) → (∀ u d, (neighbours colour u d).card = 2) →
      ∀ Q : ℕ, 120000*(Q:ℝ) ≤ (min η μ)^3*n →
        mass (rates η μ) (fun w => ¬ Good colour η Q w) < ε := by
  let p := min η μ
  have pp : 0 < p := lt_min hη hμ
  have p1 : p ≤ 1 := (min_le_left _ _).trans η1
  have pe : p^3 ≤ η := (by simpa using (pow_le_pow_of_le_one pp.le p1 (by decide : 1 ≤ 3)) : p^3 ≤ p).trans (min_le_left _ _)
  have lim : Tendsto (fun n : ℕ => Real.exp (-η*(n:ℝ)/4)) atTop (𝓝 0) := by
    have e : Real.exp (-(η/4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hg := tendsto_pow_const_mul_const_pow_of_lt_one 0 (Real.exp_pos _).le e
    apply hg.congr
    intro n
    simp only [pow_zero,one_mul,← Real.exp_nat_mul]
    congr 1; ring
  filter_upwards [switcher_whp pp p1 (show 0 < ε/2 by linarith),
    lim.eventually_lt_const (show 0 < ε/4 by linarith)] with n sw sm
  intro colour sym two Q hQ
  change 120000*(Q:ℝ) ≤ p^3*n at hQ
  have room : 12*(Q:ℝ) ≤ η*n := by
    have q0 := (show 0 ≤ (Q:ℝ) by positivity)
    linarith [mul_le_mul_of_nonneg_right pe ((show 0 ≤ (n:ℝ) by positivity))]
  have f := failure_estimate colour sym two η μ hη.le hμ.le η1 μ1 Q (by simpa using room)
  simp only [Fintype.card_fin] at f
  have b := sw colour sym two (1200*Q) (301*Q) (by push_cast; linarith) (by push_cast; linarith [(show 0 ≤ (Q:ℝ) by positivity)])
  change failure colour p _ _ _ < ε/2 at b
  change _ ≤ failure colour p _ _ _ + _ at f
  linarith

open Filter in
/-- The same simultaneous absorption statement for the near-distance colouring. -/
theorem cyclic_absorber_whp {η μ ε : ℝ} (hη : 0 < η) (hμ : 0 < μ) (η1 : η ≤ 1)
    (μ1 : μ ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ Q : ℕ, 120000*(Q:ℝ) ≤ (min η μ)^3*n →
      mass (rates η μ) (fun w => ¬ Good (nd n hn) η Q w) < ε := by
  filter_upwards [absorber_whp hη hμ η1 μ1 hε] with n h
  intro hn
  exact h (nd n hn) (nd_symm hn) (nd_two hn)

end KotzigRandomAbsorber
