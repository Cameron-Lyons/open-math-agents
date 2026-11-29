import research.KotzigPathExtension

/-! # Extending a random rainbow embedding by length-three paths
Uniform fixed-density MPS 6.4, including adaptively chosen terminals. -/
namespace KotzigConnectingPathsWhp
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigExactRequest KotzigShortConnections KotzigPathExtension KotzigRandomSwitcher KotzigCoreLeaves

def Extends {n m : ℕ} (hn : 0 < n) {I : Type*} (f : I ↪ Host n) (R : I → I → Prop)
    (u v : Fin m → I) (w : Field n) : Prop :=
  ∃ g : I ⊕ (Fin m × Bool) ↪ Host n, (∀ i, g (.inl i)=f i) ∧
    (∀ z, g (.inr z) ∈ verts w) ∧ Rainbow (nd n hn) g (Joined R u v) ∧
    ∀ i s, let a := endpoints u v i s; nd n hn (g a.1) (g a.2) ∈ rainbowPool w

/-- The event of an eligible existing core failing to extend has probability
tending to zero. No independence between that core and the new pools is
required. Only independence within the new vertex/colour field is used. -/
theorem lemma_6_4 (p ε : ℝ) (p0 : 0 < p) (p1 : p ≤ 1) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (W : Ω → Field n), HasLaw ρ W (rates p p) → ∀ m : ℕ, 7*(m:ℝ) ≤ p^5*n/128 →
      ∀ {I : Type*} (f : Ω → I ↪ Host n) (R : I → I → Prop) (u v : Ω → Fin m → I),
      prob ρ (fun w => Rainbow (nd n hn) (f w) R ∧ (∀ i, u w i ≠ v w i) ∧
        (∀ i, f w i ∉ verts (W w)) ∧ (∀ i j, R i j → nd n hn (f w i) (f w j) ∉ rainbowPool (W w)) ∧
        ¬Extends hn (f w) R (u w) (v w) (W w)) < ε := by
  filter_upwards [KotzigShortPathRate.whp p ε p0 p1 ε0] with n good
  intro hn Ω _ ρ nn W law m size I f R u v
  apply lt_of_le_of_lt (prob_mono ρ nn ?_) (good hn ρ W law (7*m) (by simpa using size))
  rintro w ⟨old,ne,fv,fc,fail⟩ ready
  exact fail (KotzigPathExtension.extend hn (f w) R old (u w) (v w) ne (W w) (7*m) ready le_rfl fv fc)

end KotzigConnectingPathsWhp
