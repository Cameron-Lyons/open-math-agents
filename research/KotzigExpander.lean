import research.KotzigPermutation
import research.KotzigTemplate
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Existence of a sparse bipartite expander patch
A union of 25 perfect matchings expands each set of at most a quarter
of either side by a factor of two and joins every pair of larger sets.
-/
namespace KotzigExpander
open Finset KotzigPermutation KotzigTemplate
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Sample (I : Type*) := Fin 25 → Equiv.Perm I

private noncomputable def prob {Ω : Type*} [Fintype Ω] (S : Finset Ω) : ℝ := (S.card : ℝ) / Fintype.card Ω

private theorem union_prob {Ω J : Type*} [DecidableEq Ω] [Fintype Ω] (s : Finset J) (E : J → Finset Ω) :
    prob (s.biUnion E) ≤ ∑ j ∈ s, prob (E j) := by
  unfold prob
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_biUnion_le : (s.biUnion E).card ≤ _)

private def cuts (I : Type*) [Fintype I] [DecidableEq I] (t b : ℕ) (dest : Finset I → Finset I) :
    Finset (Sample I) :=
  (((univ : Finset I).powersetCard t) ×ˢ (univ.powersetCard b)).biUnion
    (fun e => independentInside 25 e.1 (dest e.2))

private theorem cut_bound {n : ℕ} (hn : Fintype.card I = n) (npos : 0 < n) (t b d : ℕ)
    (dest : Finset I → Finset I) (size : ∀ B : Finset I, B.card = b → (dest B).card = d) :
    prob (cuts I t b dest) ≤ (n.choose t : ℝ)*n.choose b*((d:ℝ)/n)^(25*t) := by
  apply (union_prob _ _).trans
  calc
    _ ≤ ∑ _e ∈ ((univ : Finset I).powersetCard t ×ˢ (univ : Finset I).powersetCard b), ((d:ℝ)/n)^(25*t) := by
      apply sum_le_sum
      intro e he
      obtain ⟨ha,hb⟩ := mem_product.mp he
      have h1 := (mem_powersetCard.mp ha).2
      have h2 := size e.2 (mem_powersetCard.mp hb).2
      simpa [h1,h2,prob] using independent_bound hn npos 25 e.1 (dest e.2)
    _ = _ := by simp [hn]

private def small (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :=
  (Ico 1 (n/4+1)).biUnion (fun t => cuts I t (2*t) id)

private def large (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :=
  cuts I (n/4+1) (n/4+1) (fun B => Bᶜ)

private theorem small_prob {n : ℕ} (hn : Fintype.card I = n) (npos : 0 < n) :
    prob (small I n) ≤ 1/99 := by
  apply (union_prob _ _).trans
  calc
    _ ≤ ∑ t ∈ Ico 1 (n/4+1), (1/100:ℝ)^t := by
      apply sum_le_sum
      intro t ht
      obtain ⟨lo,hi⟩ := mem_Ico.mp ht
      exact (cut_bound hn npos t (2*t) (2*t) id (fun _ h => h)).trans (small_cut_bound (by omega) (by omega))
    _ ≤ _ := by
      have h := geom_sum_Ico_le_of_lt_one (K:=ℝ) (x:=1/100) (m:=1) (n:=n/4+1) (by norm_num) (by norm_num)
      norm_num at h ⊢
      exact h

private theorem large_prob {n : ℕ} (hn : Fintype.card I = n) (npos : 0 < n) :
    prob (large I n) ≤ 1/4 := by
  have h := cut_bound hn npos (n/4+1) (n/4+1) (n-(n/4+1)) (fun B => Bᶜ)
    (fun B hB => by simp [card_compl,hB,hn])
  simpa [large,← pow_two] using h.trans (by simpa [pow_two] using large_cut_bound npos)

def adj (σ : Sample I) (x y : I) : Prop := ∃ j, σ j x = y

private def rev (σ : Sample I) : Sample I := fun j => (σ j).symm
omit [Fintype I] [DecidableEq I] in
private theorem inv_inv (σ : Sample I) : rev (rev σ) = σ := rfl

private theorem mem_cuts {t b : ℕ} {dest : Finset I → Finset I} {A B : Finset I} {σ : Sample I}
    (ha : A.card = t) (hb : B.card = b) (inside : ∀ j, ∀ x ∈ A, σ j x ∈ dest B) :
    σ ∈ cuts I t b dest := by
  refine mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ha⟩,
    mem_powersetCard.mpr ⟨subset_univ _,hb⟩⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro j
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact inside _ _ hx

private theorem expands {n : ℕ} (hn : Fintype.card I = n) {σ : Sample I} (good : σ ∉ small I n)
    (A : Finset I) (hs : A.card ≤ n/4) : 2*A.card ≤ (nbr (adj σ) A univ).card := by
  by_contra! fail
  let N := nbr (adj σ) A univ
  obtain ⟨B,nb,_,bc⟩ := exists_subsuperset_card_eq (subset_univ N) fail.le
    (show 2*A.card ≤ (univ : Finset I).card by simp [hn]; omega)
  apply good
  refine mem_biUnion.mpr ⟨A.card,mem_Ico.mpr ⟨by omega,by omega⟩,mem_cuts rfl bc ?_⟩
  intro j x hx
  exact nb (mem_nbr.mpr ⟨mem_univ _,x,hx,j,rfl⟩)

private theorem joined {n : ℕ} {σ : Sample I} (good : σ ∉ large I n)
    (A B : Finset I) (ha : n/4 < A.card) (hb : n/4 < B.card) :
    ∃ x ∈ A, ∃ y ∈ B, adj σ x y := by
  by_contra! empty
  obtain ⟨U,ua,hu⟩ := exists_subset_card_eq ha
  obtain ⟨W,wb,hw⟩ := exists_subset_card_eq hb
  apply good
  apply mem_cuts hu hw
  intro j x hx
  exact mem_compl.mpr (fun he => empty x (ua hx) _ (wb he) ⟨j,rfl⟩)

/-- Positive probability suffices; all estimates here hold for every nonempty size. -/
theorem exists_patch [Nonempty I] :
    ∃ σ : Sample I, Patch (adj σ) univ univ (Fintype.card I/4) := by
  classical
  let n := Fintype.card I
  let S := small I n
  let R := S.image rev
  let L := large I n
  let bad := (S ∪ R) ∪ L
  have npos : 0 < n := Fintype.card_pos
  have hS : prob S ≤ 1/99 := small_prob rfl npos
  have hL : prob L ≤ 1/4 := large_prob rfl npos
  have hR : R.card = S.card := card_image_of_injective _ (Function.LeftInverse.injective inv_inv)
  have h1 := card_union_le S R
  have h2 := card_union_le (S ∪ R) L
  have hbad : (bad.card : ℝ) ≤ S.card + (R.card:ℝ) + L.card := by
    exact_mod_cast (show bad.card ≤ S.card+R.card+L.card by dsimp [bad]; omega)
  have Ωpos : 0 < (Fintype.card (Sample I) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbad' : prob bad < 1 := by
    unfold prob at *
    rw [div_lt_one Ωpos]
    rw [div_le_iff₀ Ωpos] at hS hL
    rw [hR] at hbad
    linarith
  obtain ⟨σ,_,ok⟩ : ∃ σ ∈ (univ : Finset (Sample I)), σ ∉ bad := by
    by_contra! full
    have all := card_le_card full
    have h := (div_lt_one Ωpos).mp hbad'
    exact (not_lt_of_ge (by exact_mod_cast (by simpa using all : Fintype.card (Sample I) ≤ bad.card))) h
  have sgood : σ ∉ S := fun h => ok (mem_union_left _ (mem_union_left _ h))
  have rgood : rev σ ∉ S := fun h => ok (mem_union_left _ (mem_union_right _ (inv_inv σ ▸ mem_image_of_mem rev h)))
  have lgood : σ ∉ L := fun h => ok (mem_union_right _ h)
  refine ⟨σ,fun A _ => expands rfl sgood A,?_,fun A _ B _ => joined lgood A B⟩
  intro B _ hs
  have eq : (fun y x => adj σ x y) = adj (rev σ) := by
    funext y x
    apply propext
    constructor
    · rintro ⟨j,h⟩
      exact ⟨j,(σ j).symm_apply_eq.mpr h.symm⟩
    · rintro ⟨j,h⟩
      exact ⟨j,((σ j).symm_apply_eq.mp h).symm⟩
  rw [eq]
  exact expands rfl rgood B hs

end KotzigExpander
