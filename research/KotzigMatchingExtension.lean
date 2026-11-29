import research.KotzigLayerEmbedding

/-! # MPS 6.5 for the cyclic near-distance colouring -/
namespace KotzigMatchingExtension
open Finset Filter KotzigFinishingLaw KotzigCoupling KotzigReservoir KotzigCyclicPrescribed
  KotzigRandomSwitcher KotzigCoreLeaves KotzigLayerEmbedding KotzigMatchingLayers KotzigExactRequest KotzigThinning
universe u

def Extended {n : ℕ} (hn : 0 < n) {I : Type u} {L : ℕ → Type u} (f : I ↪ Host n)
    (R : I → I → Prop) (P : (k : ℕ) → L k ↪ Vertex I L k) (l : ℕ)
    (V : Finset (Host n)) (D : Finset (Fin n)) : Prop :=
  ∃ g : Vertex I L l ↪ Host n, (∀ a, g (init l a)=f a) ∧ Rainbow (nd n hn) g (Edges R P l) ∧
    (∀ a, g a ∈ V) ∧ ∀ a b, Edges R P l a b → nd n hn (g a) (g b) ∈ D

/-- A random eligible core extends through all leaf-matching layers with
failure o(1/n). Only the independent reserve density and the layer count
are fixed. The main sampling rate and the individual layer sizes can vary. -/
theorem lemma_6_5 (l : ℕ) (l0 : 0 < l) (q ε : ℝ) (q0 : 0 < q) (q1 : q ≤ 1) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ (p : ℝ), p ≤ 1 →
      ∀ {I : Type u} {L : ℕ → Type u} [Fintype I] [∀ j, Fintype (L j)],
      (∑ j : Fin l, (Fintype.card (L j) : ℝ)) ≤ p*n →
      ∀ (R : I → I → Prop) (P : (k : ℕ) → L k ↪ Vertex I L k),
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool) (W : Ω → Field n),
      HasLaw ρ V (fun _ => p/2) → HasLaw ρ D (fun _ => p) → HasLaw ρ W (rates q q) →
      (∀ w, Disjoint (bitSet (V w)) (verts (W w))) → (∀ w, Disjoint (bitSet (D w)) (rainbowPool (W w))) →
      ∀ (f : Ω → I ↪ Host n) (V₀ : Ω → Finset (Host n)) (D₀ : Ω → Finset (Fin n)),
      (n:ℝ)*prob ρ (fun w => Rainbow (nd n hn) (f w) R ∧ (∀ a, f w a ∈ V₀ w) ∧
        (∀ a b, R a b → nd n hn (f w a) (f w b) ∈ D₀ w) ∧
        Disjoint (V₀ w) (bitSet (V w) ∪ verts (W w)) ∧ Disjoint (D₀ w) (bitSet (D w) ∪ rainbowPool (W w)) ∧
        ¬Extended hn (f w) R P l (V₀ w ∪ (bitSet (V w) ∪ verts (W w)))
          (D₀ w ∪ (bitSet (D w) ∪ rainbowPool (W w)))) < ε := by
  filter_upwards [simultaneous l l0 q ε q0 q1 ε0] with n ready
  intro hn p p1 I L _ _ size R P Ω _ ρ nn V D W vl dl wl dv dc f V₀ D₀
  let s (j : Fin l) := (Fintype.card (L j):ℝ)/n
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have fits : ∑ j, s j ≤ p := by
    simp only [s,div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ np).mpr size
  have exactSize (j : Fin l) : ⌊s j*n⌋₊ = Fintype.card (L j) := by simp [s,np.ne']
  have bound := ready hn p s p1 (fun j => by dsimp [s]; positivity) fits ρ nn V D W vl dl wl dv dc
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (prob_mono ρ nn ?_) np.le) bound
  rintro w ⟨rain,place,pal,fv,fc,fail⟩ ⟨T,G,tv,gd,td,cd,perf⟩
  obtain ⟨g,fixed,rb,loc,col⟩ := grow hn (f w) R P (V₀ w) (D₀ w) rain place pal T G
    (fun j => fv.mono_right (tv j)) (fun j => fc.mono_right (gd j)) td cd
    (fun j => exactSize j ▸ perf j) l le_rfl
  apply fail
  refine ⟨g,fixed,rb,?_,?_⟩
  · intro a; rcases loc a with h|⟨j,_,mem⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (tv j mem)
  · intro a b e; rcases col a b e with h|⟨j,_,mem⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (gd j mem)

end KotzigMatchingExtension

