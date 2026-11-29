import research.KotzigSmallCore
import research.KotzigReservoirEnlargement

/-! # A random small-forest embedding with repletion in a fresh leftover reservoir -/
namespace KotzigSmallTreeStart
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigThinning KotzigCyclicPrescribed
  KotzigExactRequest KotzigConditionalRepletion KotzigSmallTreeReservoirs KotzigSmallCore KotzigReservoirEnlargement

private theorem union {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w)
    (E A B : Ω → Prop) (sub : ∀ w, E w → A w ∨ B w) : prob ρ E ≤ prob ρ A+prob ρ B := by
  classical
  unfold prob; rw [← sum_add_distrib]; apply sum_le_sum
  intro w _
  have point := sub w
  by_cases a : A w <;> by_cases b : B w <;> by_cases e : E w <;> simp_all

/-- The embedding is chosen from the first two fields. The third, fresh
mask samples previously unused coordinates for the final repletion event.
Its colour and vertex probabilities are allowed to differ. -/
theorem start (q p b ν k l ε : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (p0 : 0 < p) (p1 : p ≤ 1)
    (b0 : 0 < b) (b1 : b < 1) (ν0 : 0 < ν) (k0 : 0 ≤ k) (k1 : k ≤ 1) (l0 : 0 < l) (l1 : l ≤ 1)
    (ε0 : 0 < ε) (room : 6*b*p^2 ≤ ν/4) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (T : SimpleGraph I), T.IsAcyclic → ∀ label : I → Bool,
      3*((univ.filter (fun i => label i=false)).card:ℝ) ≤ (q/4)*(p*(1-b))*n →
      3*((designated label).card:ℝ) ≤ (q/4)*(p*b)*n → ν*n/2 ≤ ((designated label).card:ℝ) →
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ A : Ω → Field n, HasLaw ρ A (rates (q/2) p) →
      let ρ₁ := extend ρ (rates (K:=Fin n) (V:=Host n) (1/2) b)
      let ρ₂ := extend ρ₁ (rates (K:=Fin n) (V:=Host n) k l)
      let W (w : (Ω × Field n) × Field n) := masked true (flip (A w.1.1)) w.2
      prob ρ₂ (fun w => ¬∃ X, Copy hn T label (A w.1.1) X ∧ Replete hn X (verts (W w)) ((l*ν/4)*n)) < ε := by
  have err : 0 < ε/3 := by positivity
  filter_upwards [prepared_whp q p b ν (ε/3) q0 q1 p0 p1 b0 b1 ν0 err room,
    fraction l (ν/2) (ε/3) l0 l1 (by positivity) err] with n prep retain
  intro hn I _ _ T forest label small design enough Ω _ ρ nn A law ρ₁ ρ₂ W
  classical
  let Prep (w : Ω × Field n) := Prepared hn (A w.1) (masked false (A w.1) w.2) (masked true (A w.1) w.2) q p b ν
  have fail : prob ρ₁ (fun w => ¬Prep w) < ε/3 := prep hn ρ nn (norm ρ A _ law) A law
  have select (w : Ω × Field n) : ∃ X, Prep w → Copy hn T label (A w.1) X ∧
      Replete hn X (univ \ verts (A w.1)) (ν*n/2) := by
    by_cases h : Prep w
    · obtain ⟨X,x⟩ := KotzigSmallCore.embed hn T forest label _ _ q p b ν h small design enough
      exact ⟨X,fun _ => x⟩
    · exact ⟨∅,by simp [h]⟩
  choose X ok using select
  let Lost (w : (Ω × Field n) × Field n) := Prep w.1 ∧ ¬Replete hn (X w.1) (verts (W w)) ((l*ν/4)*n)
  have nn₁ (w : Ω × Field n) : 0 ≤ ρ₁ w := mul_nonneg (nn _) (weight_nonneg _
    (fun i => by cases i <;> first | exact b0.le | norm_num [rates])
    (fun i => by cases i <;> first | exact b1.le | norm_num [rates]) _)
  have nn₂ (w : (Ω × Field n) × Field n) : 0 ≤ ρ₂ w := mul_nonneg (nn₁ _) (weight_nonneg _
    (fun i => by cases i <;> first | exact k0 | exact l0.le) (fun i => by cases i <;> first | exact k1 | exact l1) _)
  have remain (w : Ω × Field n) (m : Field n) : verts (W (w,m)) =
      (univ \ verts (A w.1)) ∩ bitSet (fun i => m (.inr i)) := by
    ext i; simp [W,verts,bitSet,KotzigReservoirEnlargement.flip,masked]
  have cost : prob ρ₂ Lost ≤ ε/3 := by
    apply KotzigSmallTreeOccupancy.average ρ₁ nn₁ (norm ρ₁ _ _ (lift_law ρ (rates (K:=Fin n) (V:=Host n) (1/2) b) A _ law))
      (rates k l) (fun w m => Lost (w,m)) (ε/3)
    intro w
    by_cases h : Prep w
    · let Z := univ \ verts (A w.1)
      let E (m : Host n → Bool) := ¬Replete hn (X w) (Z ∩ bitSet m) ((l*ν/4)*n)
      have eq (m : Field n) : Lost (w,m) ↔ E (fun i => m (.inr i)) := by
        dsimp only [Lost,E,Z]; rw [remain]; simp only [h,true_and]
      simp_rw [eq]
      apply (KotzigSmallTreeOccupancy.vertex_law (K:=Fin n) k l E).le.trans
      have rich := (ok w h).2
      have r := retain hn (X w) Z (by simpa only [show ν/2*(n:ℝ) = ν*n/2 by ring] using rich)
      simpa only [show l*(ν/2)/2 = l*ν/4 by ring] using r.le
    · simpa [Lost,mass,h] using err.le
  apply lt_of_le_of_lt (union ρ₂ nn₂ _ (fun w => ¬Prep w.1) Lost ?_) _
  · intro w bad
    by_cases h : Prep w.1
    · right; refine ⟨h,fun keep => bad ⟨X w.1,(ok _ h).1,keep⟩⟩
    · exact .inl h
  · have m := marginal ρ₁ (rates (K:=Fin n) (V:=Host n) k l) (fun w => ¬Prep w)
    change prob ρ₂ (fun w => ¬Prep w.1) = _ at m
    linarith

end KotzigSmallTreeStart
