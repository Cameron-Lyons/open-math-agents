import OMAStatements.S_mo_102505

namespace OMA.S_mo_102505

variable {O F : Type} [LinearOrder O] {M : Iteration O F}


theorem left (x y : Baire) : Red x (join x y) := by
  refine RecursiveIn.iff_nat.mpr ?_
  have h := Nat.RecursiveIn.oracle (O := {fun n => Part.some (join x y n)})
    (fun n => Part.some (join x y n)) (Set.mem_singleton _)
  simpa [join,Part.bind_some,Nat.unpair_pair] using! Nat.RecursiveIn.comp .left h

theorem right (x y : Baire) : Red y (join x y) := by
  refine RecursiveIn.iff_nat.mpr ?_
  have h := Nat.RecursiveIn.oracle (O := {fun n => Part.some (join x y n)})
    (fun n => Part.some (join x y n)) (Set.mem_singleton _)
  simpa [join,Part.bind_some,Nat.unpair_pair] using! Nat.RecursiveIn.comp .right h

theorem change_ne (u : Bits) (k : ℕ) : change u k ≠ u := by
  intro e
  have h := congrFun e k
  cases ht : u k <;> simp [change,ht] at h

theorem changes (u : Bits) : Function.Injective (change u) := by
  intro a b e
  by_contra h
  have f := congrFun e a
  cases ht : u a <;> simp [change,h,ht] at f

/-- An old-parameter definition that holds of a generator already
selects infinitely many distinct generators of the same degree. -/
theorem many {i : O} {z x : Baire} {φ : F} (hz : M.rank z ≤ i) (hx : x ∈ M.gen i)
    (h : M.holds (M.next i) φ z x) :
    ∃ y : ℕ → Baire, Function.Injective y ∧
      ∀ n, y n ≠ x ∧ M.rank (y n) = M.next i ∧ M.holds (M.next i) φ z (y n) := by
  obtain ⟨f,hf,⟨u,rfl⟩,htruth⟩ := M.local_truth i z hz φ x hx h
  have hinj := M.inj i f hf
  refine ⟨fun k => f (change u k),hinj.comp (changes u),?_⟩
  intro k
  have hy := M.move i f hf u hx k
  exact ⟨fun e => change_ne u k (hinj e),M.degree i _ hy,htruth _ hy (Set.mem_range_self _)⟩

end OMA.S_mo_102505

namespace OMA.S_mo_102505

variable {O F : Type} [LinearOrder O] {M : Iteration O F}


theorem stage (M : Iteration O F) (i : O) : M.rank (M.s i) = M.next i :=
  M.degree i _ (M.generic i)

theorem later (M : Iteration O F) (i : O) : i < M.next i := (M.succ i _).mp le_rfl

theorem next_inj (M : Iteration O F) : Function.Injective M.next := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact ((later M j).not_ge (e ▸ (M.succ i j).mpr h)).elim
  · exact h
  · exact ((later M i).not_ge (e.symm ▸ (M.succ j i).mpr h)).elim

theorem amenable (M : Iteration O F) (x : Baire) :
    M.inStage (M.rank x) (trace M (Set.range M.s) x) := by
  obtain ⟨r,hr,e⟩ := M.codes (M.rank x)
  have h : trace M (Set.range M.s) x = decode r := by
    ext y
    rw [e y]
    constructor
    · rintro ⟨⟨j,rfl⟩,hle⟩
      exact ⟨j,(M.succ _ _).mp ((stage M j).ge.trans hle),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Set.mem_range_self _,(stage M j).le.trans ((M.succ _ _).mpr hj)⟩
  rw [h]
  exact M.reads _ _ hr

theorem no_definition {x z : Baire} {i : O} (hx : M.rank x = M.next i)
    (hz : M.rank z ≤ i) : ¬ OD M x z (trace M (Set.range M.s) x) := by
  rintro ⟨_,φ,hφ⟩
  have he : M.rank (M.s i) ≤ M.rank x := ((stage M i).trans hx.symm).le
  have ht := (hφ _ he).mp ⟨Set.mem_range_self _,he⟩
  rw [hx] at ht
  obtain ⟨y,_,hy⟩ := many hz (M.generic i) ht
  obtain ⟨hne,hr,htruth⟩ := hy 0
  have he' : M.rank (y 0) ≤ M.rank x := (hr.trans hx.symm).le
  rw [← hx] at htruth
  obtain ⟨⟨j,hj⟩,_⟩ := (hφ _ he').mpr htruth
  have e : j = i := next_inj M
    ((stage M j).symm.trans ((congrArg M.rank hj).trans hr))
  subst j
  exact hne hj.symm

theorem misses_cone (M : Iteration O F) (z b : Baire) :
    ∃ x : Baire, Red b x ∧ Red z x ∧ ¬ OD M x z (trace M (Set.range M.s) x) := by
  let i := M.rank (join b z)
  let x := join (join b z) (M.s i)
  have hx : M.rank x = M.next i := by
    unfold x
    rw [M.pair_rank,stage]
    exact max_eq_right (later M i).le
  have hz : M.rank z ≤ i := by
    unfold i
    rw [M.pair_rank]
    exact le_max_right _ _
  have e := left (join b z) (M.s i)
  exact ⟨x,TuringReducible.trans (left b z) e,TuringReducible.trans (right b z) e,
    no_definition hx hz⟩

end OMA.S_mo_102505

open OMA.S_mo_102505

theorem OMA.solution : type_of% @OMA.S_mo_102505.main := by
  intro O F _ M
  exact ⟨Set.range M.s,amenable M,misses_cone M⟩
