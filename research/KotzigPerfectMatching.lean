import research.KotzigMiddleReservoir
import research.KotzigThinning
import research.KotzigExactRequest

/-! # Completing a near-perfect matching with an independent reserve (MPS 3.20) -/
namespace KotzigPerfectMatching
open Finset Filter KotzigReservoir KotzigCoupling KotzigFinishingLaw KotzigCyclicPrescribed
  KotzigThinning KotzigDistributive KotzigExactRequest KotzigRandomSwitcher

def Perfect {n : ℕ} (hn : 0 < n) (V : Finset (Host n)) (D : Finset (Fin n)) (cap : ℕ) : Prop :=
  ∀ U : Finset (Host n), Disjoint U V → U.card ≤ cap →
    ∃ M G, G ⊆ D ∧ Covers (nd n hn) M U V G

theorem finish {n : ℕ} (hn : 0 < n) (V W : Finset (Host n)) (D B : Finset (Fin n)) (q a b : ℕ)
    (vd : Disjoint V W) (cd : Disjoint D B) (near : middle hn V D q b)
    (degree : ∀ u, 3*(a+b) ≤ (W.filter (fun v => v ≠ u ∧ nd n hn u v ∈ B)).card) :
    Perfect hn (V ∪ W) (D ∪ B) (q+a) := by
  intro U dis size
  obtain ⟨A,au,asize⟩ := exists_subset_card_eq (min_le_right q U.card)
  obtain ⟨S,G,M,sa,gd,miss,one⟩ := near A (dis.mono au subset_union_left) (asize.trans_le (min_le_left ..))
  have su := sa.trans au
  have bound : (U \ S).card ≤ a+b := by rw [card_sdiff_of_subset su]; omega
  obtain ⟨N,F,fb,two⟩ := KotzigAlmostCover.finish_small (nd n hn) (fun u d => (nd_two hn u d).le)
    (U \ S) W B (fun u _ => (Nat.mul_le_mul_left 3 bound).trans (degree u))
  have joint := glue_two _ one two disjoint_sdiff_self_right vd (cd.mono gd fb)
  have eq : S ∪ (U \ S) = U := by ext; simp; grind
  exact ⟨_,_,union_subset_union gd fb,{joint with sources := joint.sources.trans eq}⟩

private theorem zero_middle {n : ℕ} (hn : 0 < n) (V : Finset (Host n)) (D : Finset (Fin n)) (b : ℕ) :
    middle hn V D 0 b := by
  intro X _ h
  have x : X=∅ := card_eq_zero.mp (by omega)
  subst X
  exact ⟨∅,∅,∅,by simp,by simp,by simp,by constructor <;> simp⟩

private theorem enlarge {n : ℕ} (hn : 0 < n) {V W : Finset (Host n)} {D B : Finset (Fin n)} {q b : ℕ}
    (v : V ⊆ W) (c : D ⊆ B) (near : middle hn V D q b) : middle hn W B q b := by
  intro X clean size
  obtain ⟨S,G,M,sub,pal,miss,h⟩ := near X (clean.mono_right v) size
  exact ⟨S,G,M,sub,pal.trans c,miss,{h with targets := h.targets.trans v}⟩

/-- A fixed interior density s works in every larger p-density pair on
the original, arbitrarily coupled, probability space. Includes s=0. -/
theorem lower_density (s β ε : ℝ) (s0 : 0 ≤ s) (s1 : s < 1) (β0 : 0 < β) (ε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ p : ℝ, s ≤ p →
      ∀ {Ω : Type*} [Fintype Ω] (ρ : Ω → ℝ), (∀ w, 0 ≤ ρ w) →
      ∀ (V : Ω → Host n → Bool) (D : Ω → Fin n → Bool),
      HasLaw ρ V (fun _ => p/2) → HasLaw ρ D (fun _ => p) →
      (n:ℝ)*prob ρ (fun w => ¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊s*n⌋₊ ⌊β*n⌋₊) < ε := by
  rcases eq_or_lt_of_le s0 with eq|positive
  · subst s
    filter_upwards with n hn p _ Ω _ ρ nn V D vl dl
    simpa [prob,zero_middle] using ε0
  filter_upwards [KotzigMiddleReservoir.middle_o_inv s β ε positive s1 β0 ε0] with n estimate
  intro hn p sp Ω _ ρ nn V D vl dl
  let t := s/p
  have p0 := positive.trans_le sp
  have t0 : 0 ≤ t := div_nonneg s0 p0.le
  have t1 : t ≤ 1 := (div_le_one p0).mpr sp
  have scale : p*t = s := by dsimp [t]; field_simp
  let mv (_ : Host n) := t
  let mc (_ : Fin n) := t
  let ρ₁ := extend ρ mv
  let ρ₂ := extend ρ₁ mc
  let Z (w : Ω × (Host n → Bool)) := masked true (V w.1) w.2
  let C (w : (Ω × (Host n → Bool)) × (Fin n → Bool)) := masked true (D w.1.1) w.2
  have zlaw : HasLaw ρ₁ Z (fun _ => s/2) := by
    simpa only [↓reduceIte,mv,div_mul_eq_mul_div,scale] using thin_law ρ V (fun _ => p/2) mv vl true
  have claw : HasLaw ρ₂ C (fun _ => s) := by
    simpa only [↓reduceIte,mc,scale] using thin_law ρ₁ _ (fun _ => p) mc (lift_law ρ mv D _ dl) true
  have nn₂ (w : (Ω × (Host n → Bool)) × (Fin n → Bool)) : 0 ≤ ρ₂ w :=
    mul_nonneg (mul_nonneg (nn _) (weight_nonneg mv (fun _ => t0) (fun _ => t1) _)) (weight_nonneg mc (fun _ => t0) (fun _ => t1) _)
  have bound := estimate hn ρ₂ nn₂ (fun w => Z w.1) C (lift_law ρ₁ mc Z _ zlaw) claw
  let bad (w : Ω) := ¬middle hn (bitSet (V w)) (bitSet (D w)) ⌊s*n⌋₊ ⌊β*n⌋₊
  have eq : prob ρ bad = prob ρ₂ (fun w => bad w.1.1) :=
    ((marginal ρ₁ mc (fun w => bad w.1)).trans (marginal ρ mv bad)).symm
  change n*prob ρ bad < ε
  rw [eq]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (prob_mono ρ₂ nn₂ ?_) (Nat.cast_nonneg _)) bound
  intro w fail ok
  apply fail
  apply enlarge hn _ _ ok <;> intro i hi <;>
    exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true_iff.mp (mem_filter.mp hi).2).1⟩

end KotzigPerfectMatching
