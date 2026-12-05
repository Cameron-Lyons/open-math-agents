import OMAReductions.R_mo_264127_R2

-- Step mo-264127.R2.H1: hypothesis H1 of reduction mo-264127.R2
-- Credit: @Cameron-Lyons
-- uses note #1237431

open OMA.S_mo_264127

private lemma exists_inj_ext {α : Type} [Fintype α] [DecidableEq α]
    (A : Finset α) (f : α → α) (hinj : Set.InjOn f A) :
    ∃ φ : α → α, Function.Injective φ ∧ ∀ x ∈ A, φ x = f x := by
  let B : Finset α := A.image f
  have hcard : A.card = B.card := (Finset.card_image_of_injOn hinj).symm
  have hcompl : Fintype.card {x : α // x ∉ A} = Fintype.card {x : α // x ∉ B} := by
    have h1 : Fintype.card {x : α // x ∉ A} = (Finset.univ \ A).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp
    have h2 : Fintype.card {x : α // x ∉ B} = (Finset.univ \ B).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp
    rw [h1, h2, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_sdiff_of_subset (Finset.subset_univ B), hcard]
  obtain ⟨e⟩ := Fintype.card_eq.mp hcompl
  refine ⟨fun x => if hx : x ∈ A then f x else (e ⟨x, hx⟩).1, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [dif_pos hx, dif_pos hy] at hxy
      exact hinj hx hy hxy
    · simp only [dif_pos hx, dif_neg hy] at hxy
      have hmem : f x ∈ B := Finset.mem_image_of_mem f hx
      exact False.elim ((e ⟨y, hy⟩).2 (hxy ▸ hmem))
    · simp only [dif_neg hx, dif_pos hy] at hxy
      have hmem : f y ∈ B := Finset.mem_image_of_mem f hy
      exact False.elim ((e ⟨x, hx⟩).2 (hxy.symm ▸ hmem))
    · simp only [dif_neg hx, dif_neg hy] at hxy
      have hsub : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext hxy
      exact congrArg Subtype.val (e.injective hsub)
  · intro x hx
    simp only [dif_pos hx]

private lemma hit_comp {V : Type} (R T : V → V → Prop) (q : V → V) (φ : V × V → V × V)
    (hmap : ∀ a b, R a b → q a ≠ q b → T (q a) (q b))
    (hφ : ∀ a b, R a b → q a ≠ q b → φ (a, b) = (q a, q b)) :
    ∀ (k : ℕ) (w : Fin k → V × V) (x y : V),
      hit R x y k w → hit T (q x) (q y) k (φ ∘ w) := by
  intro k
  induction k with
  | zero =>
    intro w x y h
    change x = y at h
    subst h
    rfl
  | succ k ih =>
    intro w x y h
    rcases h with h | ⟨hx, hr, htail⟩
    · exact Or.inl (ih (Fin.tail w) x y h)
    · by_cases hq : q (w 0).1 = q (w 0).2
      · left
        rw [hx, hq]
        exact ih (Fin.tail w) (w 0).2 y htail
      · right
        have hpair : φ (w 0) = (q (w 0).1, q (w 0).2) := by
          simpa using hφ (w 0).1 (w 0).2 hr hq
        have htail_eq : Fin.tail (φ ∘ w) = φ ∘ Fin.tail w := rfl
        refine ⟨?_, ?_, ?_⟩
        · simp [Function.comp_apply, hpair, hx]
        · simpa [Function.comp_apply, hpair] using hmap (w 0).1 (w 0).2 hr hq
        · rw [htail_eq]
          simpa [Function.comp_apply, hpair] using ih (Fin.tail w) (w 0).2 y htail

private lemma successes_bound_le {V : Type} [Fintype V] (R : V → V → Prop) (x y : V) (k : ℕ) :
    successes R x y k ≤ ((Fintype.card V) ^ 2) ^ k := by
  classical
  unfold successes
  simpa [Fintype.card_fun, Fintype.card_prod, pow_two] using
    (Finset.card_filter_le (s := Finset.univ) (p := fun w => hit R x y k w))

private lemma summable_prob_term {V : Type} [Fintype V] (R : V → V → Prop) (x y : V)
    (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun k : ℕ => (successes R x y k : ℝ) * t ^ k / (k.factorial : ℝ)) := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _
    (Real.summable_pow_div_factorial ((Fintype.card V : ℝ) ^ 2 * t))
  intro k
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast successes_bound_le R x y k

theorem OMA.solution : OMA.R_mo_264127_R2.H1 := by
  intro V _ R T q hmap hinj x y t ht
  classical
  let A : Finset (V × V) := Finset.univ.filter (fun e => R e.1 e.2 ∧ q e.1 ≠ q e.2)
  let f : V × V → V × V := fun e => (q e.1, q e.2)
  have hf_inj : Set.InjOn f A := by
    intro e he e' he' hfe
    have h1 := (Finset.mem_filter.mp he).2
    have h2 := (Finset.mem_filter.mp he').2
    have hq1 : q e.1 = q e'.1 := congrArg Prod.fst hfe
    have hq2 : q e.2 = q e'.2 := congrArg Prod.snd hfe
    obtain ⟨ha, hb⟩ := hinj e.1 e.2 e'.1 e'.2 h1.1 h2.1 h1.2 hq1 hq2
    exact Prod.ext ha hb
  obtain ⟨φ, hφ_inj, hφ_eq⟩ := exists_inj_ext A f hf_inj
  have hφ_on : ∀ a b, R a b → q a ≠ q b → φ (a, b) = (q a, q b) := by
    intro a b hr hq
    exact hφ_eq (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hq⟩)
  have hsucc : ∀ k : ℕ, successes R x y k ≤ successes T (q x) (q y) k := by
    intro k
    unfold successes
    apply Finset.card_le_card_of_injOn (fun w => φ ∘ w)
    · intro w hw
      have hhit : hit R x y k w := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit_comp R T q φ hmap hφ_on k w x y hhit⟩
    · intro w₁ _ w₂ _ hcomp
      funext i
      exact hφ_inj (congrFun hcomp i)
  unfold prob
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (summable_prob_term R x y t ht).tsum_le_tsum _ (summable_prob_term T (q x) (q y) t ht)
  intro k
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hsucc k
