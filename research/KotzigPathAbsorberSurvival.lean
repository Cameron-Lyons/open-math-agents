import research.KotzigPathAbsorberFamily
import Mathlib.Data.Finset.Sum

/-! A finite failure bound for the random path absorbers in MPS Lemma 5.5.
The finite-cylinder concentration theorem is from nickLayman's KotzigReservoir. -/
namespace KotzigPathAbsorberSurvival
open Finset KotzigPathAbsorberFamily
open scoped Classical

/-- If more disjoint sampled blocks survive than there are vetoed coordinates,
a whole block remains available even when the vetoes are chosen after sampling. -/
theorem avoids {A I : Type*} [DecidableEq A] (s : Finset I) (block : I → Finset A)
    (sep : (s : Set I).PairwiseDisjoint block) (bad : Finset A) (h : bad.card < s.card) :
    ∃ i ∈ s, Disjoint (block i) bad := by
  classical
  by_contra! allHit
  have hit (i : s) : ∃ z : bad, (z : A) ∈ block i := by
    obtain ⟨z,hb,hz⟩ := Finset.not_disjoint_iff.mp (allHit i i.property)
    exact ⟨⟨z,hz⟩,hb⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j hij
    by_contra ne
    have dij := sep i.property j.property (fun e => ne (Subtype.ext e))
    exact Finset.disjoint_left.mp dij (hf i) (hij.symm ▸ hf j)
  have card := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at card
  omega

/-- Every request of at most h deletions still permits some complete path gadget. -/
def Robust {n : ℕ} (hn : 0 < n) (c : Fin 100 ↪ Fin n) (u v : Fin (2*n+1))
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (h : ℕ) : Prop :=
  ∀ bad : Finset (Fin n ⊕ Fin (2*n+1)), bad.card ≤ h →
    ∃ U C, Supports hn c u v U C ∧ C.disjSum U ⊆ sample ∧ Disjoint (C.disjSum U) bad

/-- For fixed endpoints and requested colours, bound failure under all
sample-dependent vetoes. The exponent 2194 counts 694 colours and 1500 vertices. -/
theorem failure {n : ℕ} (hn : 0 < n) (c : Fin 100 ↪ Fin n)
    (u v : Fin (2*n+1)) (huv : u ≠ v) {Ω : Type*} (space : Finset Ω)
    (mass : Ω → ℝ) (sample : Ω → Finset (Fin n ⊕ Fin (2*n+1))) (p : ℝ)
    (hm : ∀ w ∈ space, 0 ≤ mass w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (iid : KotzigReservoir.Cylinders space mass sample p) (h : ℕ) :
    (∑ w ∈ space, if Robust hn c u v (sample w) h then 0 else mass w) ≤
      2^h * (1-p^2194/2)^(n/10000000) := by
  classical
  obtain ⟨U,C,works,separate⟩ := corollary_5_4 hn c u v huv
  let block i := (C i).disjSum (U i)
  have sep : ((univ : Finset (Fin (n/10000000))) : Set _).PairwiseDisjoint block := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro z hi hj
    cases z with
    | inl a => exact Finset.disjoint_left.mp (separate ne).2 (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj)
    | inr a => exact Finset.disjoint_left.mp (separate ne).1 (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj)
  have size (i) (_ : i ∈ (univ : Finset (Fin (n/10000000)))) : (block i).card ≤ 2194 := by
    dsimp only [block]
    rw [card_disjSum,(works i).colours]
    have b := (works i).vertices
    omega
  have tail := KotzigReservoir.block_tail space mass sample p hm hp hp' iid univ block sep size h
  simp only [card_univ,Fintype.card_fin] at tail
  refine le_trans (Finset.sum_le_sum (g := fun w => if (univ.filter (fun i => block i ⊆ sample w)).card ≤ h then mass w else 0) ?_) tail
  intro w hw
  split_ifs with hGood hcount hcount
  · exact hm w hw
  · exact le_rfl
  · exact le_rfl
  · exfalso
    apply hGood
    intro bad hb
    let s := univ.filter (fun i => block i ⊆ sample w)
    have sep' : (s : Set (Fin (n/10000000))).PairwiseDisjoint block :=
      fun _ _ _ _ ne => sep (mem_univ _) (mem_univ _) ne
    obtain ⟨i,hi,hd⟩ := avoids s block sep' bad (lt_of_le_of_lt hb (lt_of_not_ge hcount))
    exact ⟨U i,C i,works i,(mem_filter.mp hi).2,hd⟩

/-- A single draw of the two pools must work simultaneously for every
ordered pair of distinct endpoints and every 100-colour request. -/
def AllRobust {n : ℕ} (hn : 0 < n) (sample : Finset (Fin n ⊕ Fin (2*n+1))) (h : ℕ) : Prop :=
  ∀ (u v : Fin (2*n+1)), u ≠ v → ∀ c : Fin 100 ↪ Fin n, Robust hn c u v sample h

theorem simultaneous_failure {n : ℕ} (hn : 0 < n) {Ω : Type*} (space : Finset Ω)
    (mass : Ω → ℝ) (sample : Ω → Finset (Fin n ⊕ Fin (2*n+1))) (p : ℝ)
    (hm : ∀ w ∈ space, 0 ≤ mass w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (iid : KotzigReservoir.Cylinders space mass sample p) (h : ℕ) :
    (∑ w ∈ space, if AllRobust hn (sample w) h then 0 else mass w) ≤
      ((2*n+1 : ℕ) : ℝ)^2 * (n:ℝ)^100 *
        (2^h * (1-p^2194/2)^(n/10000000)) := by
  classical
  let R := Fin (2*n+1) × Fin (2*n+1) × (Fin 100 ↪ Fin n)
  let bad (r : R) (w : Ω) := r.1 ≠ r.2.1 ∧ ¬Robust hn r.2.2 r.1 r.2.1 (sample w) h
  let B : ℝ := 2^h * (1-p^2194/2)^(n/10000000)
  have pp := pow_le_one₀ hp hp' (n := 2194)
  have pos : 0 ≤ 1-p^2194/2 := by linarith
  have hB : 0 ≤ B := mul_nonneg (by positivity) (pow_nonneg pos _)
  have one (r : R) (_ : r ∈ (univ : Finset R)) :
      (∑ w ∈ space, if bad r w then mass w else 0) ≤ B := by
    by_cases uv : r.1 = r.2.1
    · simpa [bad,uv] using hB
    · simpa [bad,uv,ite_not,B] using failure hn r.2.2 r.1 r.2.1 uv space mass sample p hm hp hp' iid h
  have bound := KotzigReservoir.union_bound space mass hm univ bad B one
  have iffBad (w : Ω) : (∃ r ∈ (univ : Finset R), bad r w) ↔ ¬AllRobust hn (sample w) h := by
    constructor
    · rintro ⟨r,_,uv,no⟩ all
      exact no (all _ _ uv _)
    · intro no
      by_contra! none
      apply no
      intro u v uv c
      by_contra fail
      exact none (u,v,c) (mem_univ _) ⟨uv,fail⟩
  simp_rw [iffBad,ite_not] at bound
  have num : Fintype.card (Fin 100 ↪ Fin n) ≤ n^100 := by
    simpa using (Fintype.card_le_of_injective (fun c : Fin 100 ↪ Fin n => (c : Fin 100 → Fin n))
      (fun _ _ e => DFunLike.coe_injective e))
  have cnt : (univ : Finset R).card ≤ (2*n+1)^2*n^100 := by
    simp only [R,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
    rw [mul_assoc]
    gcongr
  exact bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) hB)

#print axioms avoids
#print axioms failure
#print axioms simultaneous_failure
end KotzigPathAbsorberSurvival
