import research.KotzigCategoricalReservoir

/-! # Splitting the unused vertex and colour pools on one extension
The input pools may depend on one another. Each splitting preserves all
previous events, and no independence between the two pools is assumed.
-/
namespace KotzigComplementPools
open Finset KotzigReservoir KotzigCoupling KotzigFinishingLaw
open KotzigCategoricalReservoir KotzigReservoirEnlargement

abbrev Space (Ω A B J : Type*) := (Ω × Labels A J) × Labels B J
def original {Ω A B J : Type*} (w : Space Ω A B J) := w.1.1

theorem split {Ω A B J : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq J]
    (ρ : Ω → ℝ) (nn : ∀ w, 0 ≤ ρ w) (X : Ω → A → Bool) (Y : Ω → B → Bool)
    (t : ℝ) (t1 : t ≤ 1) (xl : HasLaw ρ X (fun _ => 1-t)) (yl : HasLaw ρ Y (fun _ => 1-t))
    (v c : J → ℝ) (v0 : ∀ j, 0 ≤ v j) (c0 : ∀ j, 0 ≤ c j)
    (vb : ∑ j, v j ≤ t) (cb : ∑ j, c j ≤ t) :
    ∃ (θ : Space Ω A B J → ℝ) (V : J → Space Ω A B J → A → Bool)
      (C : J → Space Ω A B J → B → Bool),
      (∀ w, 0 ≤ θ w) ∧ (∀ E, prob θ (fun w => E (original w))=prob ρ E) ∧
      (∀ j, HasLaw θ (V j) (fun _ => v j)) ∧ (∀ j, HasLaw θ (C j) (fun _ => c j)) ∧
      (∀ j w, Disjoint (bitSet (X (original w))) (bitSet (V j w))) ∧
      (∀ j w, Disjoint (bitSet (Y (original w))) (bitSet (C j w))) ∧
      (∀ w, Pairwise (fun j k => Disjoint (bitSet (V j w)) (bitSet (V k w)))) ∧
      (∀ w, Pairwise (fun j k => Disjoint (bitSet (C j w)) (bitSet (C k w)))) := by
  classical
  have nx : HasLaw ρ (fun w => flip (X w)) (fun _ => t) := by
    simpa using flip_law ρ X (fun _ => 1-t) xl
  have ny : HasLaw ρ (fun w => flip (Y w)) (fun _ => t) := by
    simpa using flip_law ρ Y (fun _ => 1-t) yl
  obtain ⟨τ,V,pos,left,vl,vs,vd⟩ := KotzigCategoricalReservoir.split ρ nn
    (fun w => flip (X w)) (fun _ => t) (fun j _ => v j) (fun _ => t1)
    (fun j _ => v0 j) (fun _ => vb) nx
  obtain ⟨θ,C,pos',keep,cl,cs,cd⟩ := KotzigCategoricalReservoir.split τ pos
    (fun w => flip (Y w.1)) (fun _ => t) (fun j _ => c j) (fun _ => t1)
    (fun j _ => c0 j) (fun _ => cb) (fun E => (left _).trans (ny E))
  refine ⟨θ,fun j w => V j w.1,C,pos',fun E => (keep _).trans (left E),
    fun j E => (keep _).trans (vl j E),cl,?_,?_,fun w => vd w.1,cd⟩
  · intro j w
    apply disjoint_left.mpr
    intro a ha hb
    have h := vs j w.1 hb
    have yes : X w.1.1 a=true := (mem_filter.mp ha).2
    have no : KotzigReservoirEnlargement.flip (X w.1.1) a=true := (mem_filter.mp h).2
    simp [KotzigReservoirEnlargement.flip,yes] at no
  · intro j w
    apply disjoint_left.mpr
    intro a ha hb
    have h := cs j w hb
    have yes : Y w.1.1 a=true := (mem_filter.mp ha).2
    have no : KotzigReservoirEnlargement.flip (Y w.1.1) a=true := (mem_filter.mp h).2
    simp [KotzigReservoirEnlargement.flip,yes] at no

end KotzigComplementPools
