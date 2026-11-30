import research.KotzigCaseANearCatalogue
import research.KotzigCaseAFinishError
import research.KotzigLeafCompletionFinite

/-! # Catalogue Case A: the complete varying-density construction -/
namespace KotzigCaseACatalogue
open Filter Topology Finset SimpleGraph KotzigReservoir KotzigCoupling KotzigFinishingLaw
open KotzigCyclicPrescribed KotzigExactRequest KotzigThreshold KotzigCaseACoreScales
open KotzigCaseANearScales KotzigCaseAFinishScales KotzigCaseAFinishGeometry
open KotzigDistributive KotzigRandomSwitcher

noncomputable def richness (n : ℕ) : ℝ := q n/(16*(d n:ℝ)^6)
noncomputable def maskError (n : ℕ) : ℝ := 2*n*Real.exp (-(richness n)^2*n/3072)

theorem richness_eq (n : ℕ) : richness n=(1/16:ℝ)/(scale n:ℝ)^788 := by
  dsimp [richness,q,d]
  push_cast
  ring

theorem mask_tendsto : Tendsto maskError atTop (𝓝 0) := by
  have h := (KotzigThresholdDecay.concentration 1576 1 (1/(256*3072)) (by norm_num)).const_mul 2
  simp only [mul_zero] at h
  apply h.congr
  intro n
  unfold maskError
  rw [richness_eq]
  ring

theorem embedding : ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 0 < n) (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj],
      G.IsTree → n/100 < (KotzigStarRemainder.retained G ((scale n)^4)).card →
      (∃ S : Finset (Fin (n+1)), leaves n ≤ S.card ∧
        (∀ x ∈ S, G.degree x=1) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y ∧ ∀ z, ¬(G.Adj x z ∧ G.Adj y z))) →
      ∃ g : Fin (n+1) ↪ Host n, KotzigCoreLeaves.Rainbow (nd n hn) g G.Adj := by
  have total := (KotzigCaseANearError.tendsto_error.add KotzigCaseAFinishError.tendsto_error).add mask_tendsto
  simp only [add_zero] at total
  filter_upwards [KotzigCaseANearCatalogue.embed loss (by norm_num [loss]) (by norm_num [loss]),
    KotzigCaseAFinishCatalogue.finishing,
    total.eventually_lt_const (by norm_num : (0:ℝ) < 1),
    (KotzigThresholdFractions.inverse_power 788 (by decide) (1/16)).eventually_le_const (by norm_num : (0:ℝ) < 1)]
    with n near finish total rich1
  intro hn G _ tree retained enough
  obtain ⟨Q,parent,qcard,leaf,ktree,θ,V,C,W,g,pos,vl,cl,wl,vd,cd,bound⟩ := near hn G tree retained enough
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have D0 : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have ξ0 : 0 < richness n := by rw [richness_eq]; positivity
  have ξ1 : richness n ≤ 1 := by rwa [richness_eq]
  have count : density n*n=(Q.card:ℝ) := by
    rw [qcard]
    dsimp [density]
    field_simp
  have μeq : (q n/2)/2=mu n := by dsimp [mu]; ring
  have ξeq : richness n/4=xi n := by dsimp [richness,xi]; ring
  apply KotzigLeafCompletionFinite.finish G Q parent leaf ktree hn (by simp)
    (1/4800) (palette n) (density n) (q n/2) (richness n)
    (KotzigCaseANearError.error n) (KotzigCaseAFinishCatalogue.error n)
    ξ0 ξ1 (by rw [count]; exact half_le_self (Nat.cast_nonneg Q.card)) count.ge total _
    θ pos V C W g vl cl wl vd cd bound
  intro Θ _ ρ nn V' C' W' vl' cl' wl' vd' cd'
  rw [μeq] at wl'
  rw [ξeq]
  exact finish hn ρ nn V' C' W' vl' cl' wl' vd' cd'

/-- The exact vertex-level Case A conclusion in the catalogue, including
its natural-number logarithm, square-root threshold, and rounded leaf count. -/
theorem caseA : ∀ᶠ (n : ℕ) in atTop,
    ∀ (T : SimpleGraph (Fin (n+1))) [DecidableRel T.Adj], T.IsTree →
      n/100 < (univ.filter (fun w : Fin (n+1) =>
        ¬(T.degree w=1 ∧ ∃ v, T.Adj v w ∧ (2^Nat.sqrt (Nat.log 2 n))^4 ≤
          (univ.filter (fun u => T.Adj v u ∧ T.degree u=1)).card))).card →
      (∃ S : Finset (Fin (n+1)), n/(2^Nat.sqrt (Nat.log 2 n))^6 ≤ S.card ∧
        (∀ x ∈ S, T.degree x=1) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬T.Adj x y ∧ ∀ z, ¬(T.Adj x z ∧ T.Adj y z))) →
      ∃ g : Fin (n+1) ↪ Fin (2*n+1), ∀ u₁ v₁ u₂ v₂,
        T.Adj u₁ v₁ → T.Adj u₂ v₂ →
        (g u₁-g v₁=g u₂-g v₂ ∨ g u₁-g v₁=g v₂-g u₂) →
        (u₁=u₂ ∧ v₁=v₂) ∨ (u₁=v₂ ∧ v₁=u₂) := by
  classical
  filter_upwards [embedding,eventually_ge_atTop 1] with n embed hn
  intro T _ tree core leaves
  have retained : n/100 < (KotzigStarRemainder.retained T ((scale n)^4)).card := by
    simpa only [KotzigStarRemainder.retained,scale,root,← SimpleGraph.card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card] using core
  obtain ⟨g,rainbow⟩ := embed (by omega) T tree retained leaves
  refine ⟨g,?_⟩
  intro u₁ v₁ u₂ v₂ edge₁ edge₂ eq
  exact KotzigCoreLeaves.signed (by omega) g T.Adj (fun _ h => h.ne rfl) rainbow edge₁ edge₂ eq

end KotzigCaseACatalogue
