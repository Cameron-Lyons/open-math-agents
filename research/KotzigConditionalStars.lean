import research.KotzigStarCore

/-! # Extending a random core conditionally by large stars -/
namespace KotzigConditionalStars
open Filter Finset KotzigCyclicPrescribed KotzigReservoir KotzigCoupling KotzigFinishingLaw
  KotzigStarThinning KotzigAdaptiveSampling KotzigStarCore KotzigThinning KotzigReservoirEnlargement

def Dense {n : ℕ} (γ : ℝ) (x : Host n → Bool) (y : Fin n → Bool) : Prop :=
  (1-γ)*(2*n) ≤ (((univ \ bitSet x).card):ℝ) ∧ (1-γ)*n ≤ (((univ \ bitSet y).card):ℝ)

private theorem used_law {Ω Z A : Type*} [Fintype Ω] [Fintype Z] [Fintype A] [DecidableEq A]
    (ρ : Ω → ℝ) (σ : Z → ℝ) (X : Ω → A → Bool) (U : Ω → Z → A → Bool) (γ r : ℝ)
    (xl : HasLaw ρ X (fun _ => γ)) (ul : ∀ w, HasLaw σ (U w) (fun _ => r)) :
    HasLaw (joint ρ σ) (fun w => used (X w.1) (U w.1 w.2)) (fun _ => 1-(1-γ)*r) := by
  have rest := mask_law ρ σ (fun w => KotzigReservoirEnlargement.flip (X w)) U (fun _ => 1-γ) (fun _ => r)
    (flip_law ρ X _ xl) ul
  exact flip_law _ _ _ rest

/-- Every original event is preserved by projection. Conditional on any
eligible original outcome, the star failure is exponentially small in D. -/
theorem extension (p α : ℝ) (p0 : 0 < p) (p1 : p < 1) (α0 : 0 < α) (α1 : α ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {I J : Type*} [Fintype I] [Fintype J]
      (R : I → I → Prop) (P : J ↪ I) (deg : J → ℕ) (D : ℕ), (∑ j, (deg j:ℝ)) ≤ (1-p)*n → (∀ j, D ≤ deg j) →
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) → ∀ (f : Ω → I ↪ Host n)
      (X : Ω → Host n → Bool) (Y : Ω → Fin n → Bool) (γ : ℝ), HasLaw ρ X (fun _ => γ) → HasLaw ρ Y (fun _ => γ) →
      ∃ (θ : Ω × (Fin n ⊕ Host n → Bool) → ℝ) (V : Ω × (Fin n ⊕ Host n → Bool) → Host n → Bool)
        (C : Ω × (Fin n ⊕ Host n → Bool) → Fin n → Bool),
        (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E w.1)=prob ρ E) ∧
        HasLaw θ V (fun _ => 1-(1-γ)*((1-α)*p)) ∧ HasLaw θ C (fun _ => 1-(1-γ)*((1-α)*p)) ∧
        (∀ w, bitSet (X w.1) ⊆ bitSet (V w)) ∧ (∀ w, bitSet (Y w.1) ⊆ bitSet (C w)) ∧
        prob θ (fun w => (Core hn (f w.1) R (bitSet (X w.1)) (bitSet (Y w.1)) ∧ Dense δ (X w.1) (Y w.1)) ∧
          ¬Extended hn (f w.1) R P deg (bitSet (V w)) (bitSet (C w)) (bitSet (X w.1)) (bitSet (Y w.1))) ≤
          Fintype.card J * Real.exp (-(α*p/8)^2*D) := by
  classical
  obtain ⟨δ,δ0,star⟩ := KotzigRandomStars.lemma_3_24 p α p0 p1 α0 α1
  refine ⟨δ,δ0,?_⟩
  filter_upwards [star] with n build
  intro hn I J _ _ R P deg D size minDeg Ω _ ρ nn f X Y γ xl yl
  let r := (1-α)*p
  have r0 : 0 ≤ r := mul_nonneg (by linarith) p0.le
  have r1 : r ≤ 1 := by dsimp [r]; nlinarith
  let eligible w := Core hn (f w) R (bitSet (X w)) (bitSet (Y w)) ∧ Dense δ (X w) (Y w)
  let localFail w (u : (Fin n ⊕ Host n → Bool) → Host n → Bool) (b : (Fin n ⊕ Host n → Bool) → Fin n → Bool) (z) :=
    ¬Fits hn (P.trans (f w)) deg ((univ \ bitSet (X w)) \ bitSet (u z)) ((univ \ bitSet (Y w)) \ bitSet (b z))
  let limit := (Fintype.card J:ℝ)*Real.exp (-(α*p/8)^2*D)
  have choice (w) : ∃ u b, HasLaw (bitMass r) u (fun _ => r) ∧ HasLaw (bitMass r) b (fun _ => r) ∧
      (eligible w → prob (bitMass r) (localFail w u b) ≤ limit) := by
    by_cases e : eligible w
    · have out (j) : (P.trans (f w)) j ∉ univ \ bitSet (X w) :=
        fun h => (mem_sdiff.mp h).2 (e.1.2.1 (P j))
      obtain ⟨u,b,ul,bl,bound⟩ := build hn (P.trans (f w)) _ _ deg D out e.2.1 e.2.2 size minDeg
      exact ⟨u,b,ul,bl,fun _ => bound⟩
    · exact ⟨fun w v => w (.inr v),fun w c => w (.inl c),by simpa using KotzigProductCoordinates.pull r Function.Embedding.inr true,
        by simpa using KotzigProductCoordinates.pull r Function.Embedding.inl true,fun h => (e h).elim⟩
  choose u b ul bl bound using choice
  let V (w : Ω × (Fin n ⊕ Host n → Bool)) := used (X w.1) (u w.1 w.2)
  let C (w : Ω × (Fin n ⊕ Host n → Bool)) := used (Y w.1) (b w.1 w.2)
  let θ := joint ρ (bitMass r (A:=Fin n ⊕ Host n))
  have sub {A : Type} [Fintype A] (x z : A → Bool) : bitSet x ⊆ bitSet (used x z) := by
    intro a ha; have yes : x a=true := (mem_filter.mp ha).2
    simp [used,KotzigReservoirEnlargement.flip,masked,bitSet,yes]
  refine ⟨θ,V,C,fun w => mul_nonneg (nn _) (bitMass_nonneg r0 r1 _),fun E => marginal ρ (fun _ => r) E,
    used_law ρ _ X u γ r xl ul,used_law ρ _ Y b γ r yl bl,fun _ => sub _ _,fun _ => sub _ _,?_⟩
  apply conditional_bound ρ _ nn (norm ρ X _ xl) eligible _ limit (by dsimp [limit]; positivity)
  intro w yes
  apply (prob_mono _ (bitMass_nonneg r0 r1) _).trans (bound w yes)
  intro z fail star
  exact fail (KotzigStarCore.attach hn (f w) R P deg (X w) (u w z) (Y w) (b w z) yes.1 star)

end KotzigConditionalStars

