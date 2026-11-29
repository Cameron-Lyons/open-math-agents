import research.KotzigSmallTreeLaw
import research.KotzigFiniteCoupling

/-! # Starting the forest inside already prescribed independent pools
The extension keeps the full distribution of the original sample, including
any other information carried on that space. This is the setting in which
MPS Theorem 2.5 invokes Lemma 6.6. -/
namespace KotzigPrescribedSmallTree
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigExactRequest KotzigSmallCore KotzigSmallTreeLaw

private theorem support_congr {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (E F : Ω → Prop)
    (eq : ∀ w, ρ w ≠ 0 → (E w ↔ F w)) : prob ρ E = prob ρ F := by
  classical
  unfold prob; apply sum_congr rfl
  intro w _
  by_cases z : ρ w=0
  · simp [z]
  · simp_rw [eq w z]

/-- The independent q-random parent vertex and colour fields can be supplied
on any finite probability space. The new q/2 leftovers have joint product
law and are always contained in those same input fields. -/
theorem prescribed (q ν ε : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (ν0 : 0 < ν) (νq : ν ≤ q^2/65536) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (T : SimpleGraph I), T.IsAcyclic → ∀ label : I → Bool,
      (Fintype.card I:ℝ) ≤ (q^2/65536)*n →
      ν*n/2 ≤ ((designated label).card:ℝ) → ((designated label).card:ℝ) ≤ ν*n →
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) → ∀ U : Ω → Field n,
      HasLaw ρ U (rates q q) →
      ∃ (θ : Ω × Space n → ℝ) (Z : Ω × Space n → Field n),
        (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E w.1) = prob ρ E) ∧
        HasLaw θ Z (rates (q/2) (q/2)) ∧ (∀ w, bitSet (Z w) ⊆ bitSet (U w.1)) ∧
        prob θ (fun w => ¬Success hn T label (U w.1) (Z w) ((q*ν/8)*n)) < ε := by
  filter_upwards [lemma_6_6 q ν ε q0 q1 ν0 νq ε0] with n gen
  intro hn I _ _ T forest label small lo hi Ω _ ρ nn U law
  obtain ⟨σ,P,W,pos,_,pl,wl,sub,ok⟩ := gen hn T forest label small lo hi
  classical
  obtain ⟨θ,θ0,left,right,off⟩ := KotzigFiniteCoupling.glue ρ σ nn pos U P
    (fun a => (law (fun z => z=a)).trans (pl (fun z => z=a)).symm)
  let Z (w : Ω × Space n) : Field n := if U w.1=P w.2 then W w.2 else fun _ => false
  have agree (w : Ω × Space n) (live : θ w ≠ 0) : U w.1=P w.2 := by
    by_contra ne; exact live (off w ne)
  refine ⟨θ,Z,θ0,left,?_,?_,?_⟩
  · intro E
    exact (support_congr θ _ (fun w => E (W w.2)) (fun w live => by simp [Z,agree w live])).trans
      ((right _).trans (wl E))
  · intro w
    by_cases e : U w.1=P w.2
    · simpa [Z,e] using sub w.2
    · simp [Z,e,bitSet]
  · apply lt_of_eq_of_lt _ ok
    apply Eq.trans _ (right (fun z => ¬Success hn T label (P z) (W z) ((q*ν/8)*n)))
    apply support_congr
    intro w live
    simp only [Z,agree w live,if_true]

end KotzigPrescribedSmallTree
