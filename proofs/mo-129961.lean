import OMAStatements.S_mo_129961

namespace OMA.S_mo_129961

private theorem singleton_slots {E V : Type} (f : E → V) (S : Set E) :
    Transversal (fun e s => s = f e) S ↔ S.InjOn f := by
  constructor
  · rintro ⟨g, hi, hg⟩ e he u hu h
    apply hi he hu
    simpa only [hg e he, hg u hu] using h
  · exact fun h => ⟨f, h, fun _ _ => rfl⟩

private def Full {m} (S : Set (Mark m)) (t : Fin m) : Prop :=
  .first t ∈ S ∧ .second t ∈ S ∧ .third t ∈ S

private noncomputable def assign {n m} (a : Fin m → Fin n) (S : Set (Mark m))
    (i : Fin n) : Mark m → Slot n m := by
  classical
  exact fun e => match e with
    | .x => .shared i
    | .second t => .left t
    | .third t => .right t
    | .first t => if .second t ∈ S then
        if .third t ∈ S then .shared (a t) else .right t
      else .left t

private theorem alloc {n m} {a b c : Fin m → Fin n} {S : Set (Mark m)}
    (hi : S.InjOn (color a b c)) (i : Fin n)
    (hfree : .x ∈ S → ∀ t, a t = i → ¬ Full S t) :
    Transversal (FirstSystem a) S := by
  classical
  refine ⟨assign a S i, ?_, ?_⟩
  · have same : ∀ t u : Fin m, Mark.first t ∈ S → Mark.first u ∈ S →
          a t = a u → t = u := by
      intro t u ht hu he
      have z := hi ht hu (congrArg Mark.first he)
      exact Mark.first.inj z
    intro e he u hu eq
    cases e <;> cases u <;> simp only [assign] at eq
    all_goals (try split_ifs at eq) <;> simp_all [Full] <;> grind
  · intro e _
    cases e <;> simp [FirstSystem, assign] <;> split_ifs <;> simp_all

private theorem blocked {n m} {a : Fin m → Fin n} {S : Set (Mark m)}
    (h : Transversal (FirstSystem a) S) (hx : .x ∈ S) :
    ∃ i, ∀ t, a t = i → ¬ Full S t := by
  obtain ⟨f, hi, hf⟩ := h
  obtain ⟨i, hxi⟩ := hf _ hx
  refine ⟨i, ?_⟩
  intro t hat hfull
  obtain ⟨h₁, h₂, h₃⟩ := hfull
  rcases hf _ h₁ with hl | hr | hz
  · have eq := hi h₁ h₂ (hl.trans (hf _ h₂).symm)
    cases eq
  · have eq := hi h₁ h₃ (hr.trans (hf _ h₃).symm)
    cases eq
  · have eq := hi h₁ hx (hz.trans (by simpa [hat] using hxi.symm))
    cases eq

private def chosen {n m} (w : Fin n → Fin m) : Set (Mark m)
  | .first t | .second t | .third t => t ∈ Set.range w
  | .x => False

private theorem chosen_injective {n m} {a b c : Fin m → Fin n} {w : Fin n → Fin m}
    (ha : ∀ i, a (w i) = i) (hb : Function.Injective (b ∘ w))
    (hc : Function.Injective (c ∘ w)) : (chosen w).InjOn (color a b c) := by
  have injRange (f : Fin m → Fin n) (h : Function.Injective (f ∘ w)) :
      (Set.range w).InjOn f := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    exact congrArg w (h e)
  have ia : (Set.range w).InjOn a := injRange a (by
    intro i j e
    simpa [Function.comp_apply, ha] using e)
  intro e he u hu eq
  cases e <;> cases u <;> simp_all only [color, Mark.first.injEq, Mark.second.injEq,
    Mark.third.injEq, reduceCtorEq] <;> try rfl
  · exact ia he hu eq
  · exact (injRange b hb) he hu eq
  · exact (injRange c hc) he hu eq

private theorem insert_color {n m} {a b c : Fin m → Fin n} {S : Set (Mark m)}
    (h : S.InjOn (color a b c)) : (insert Mark.x S).InjOn (color a b c) := by
  intro e he u hu eq
  rcases he with he | he <;> rcases hu with hu | hu
  · exact he.trans hu.symm
  · subst e; cases u <;> simp_all [color]
  · subst u; cases e <;> simp_all [color]
  · exact h he hu eq

private theorem solve {n m} (hn : 0 < n) (a b c : Fin m → Fin n) :
    Perfect a b c ↔ ∃ S : Set (Mark m), Maximal (Common a b c) S ∧ Mark.x ∉ S := by
  classical
  constructor
  · rintro ⟨w, ha, hb, hc⟩
    have hp := chosen_injective ha hb hc
    have hcom : Common a b c (chosen w) :=
      ⟨alloc hp ⟨0, hn⟩ (fun h => False.elim h), (singleton_slots _ _).mpr hp⟩
    obtain ⟨S, sub, hmax⟩ := Finite.exists_le_maximal hcom
    refine ⟨S, hmax, ?_⟩
    intro hx
    obtain ⟨i, hi⟩ := blocked hmax.1.1 hx
    apply hi (w i) (ha i)
    exact ⟨sub (show Mark.first (w i) ∈ chosen w from ⟨i,rfl⟩),
      sub (show Mark.second (w i) ∈ chosen w from ⟨i,rfl⟩),
      sub (show Mark.third (w i) ∈ chosen w from ⟨i,rfl⟩)⟩
  · rintro ⟨S, hm, hx⟩
    have hp := (singleton_slots _ _).mp hm.1.2
    have covered : ∀ i, ∃ t, a t = i ∧ Full S t := by
      intro i
      by_contra! hn
      have hp' := insert_color hp
      have hcom : Common a b c (insert Mark.x S) := by
        refine ⟨alloc hp' i ?_, (singleton_slots _ _).mpr hp'⟩
        intro _ t ht hfull
        apply hn t ht
        simpa [Full] using hfull
      exact hx ((hm.2 hcom (Set.subset_insert _ _)) (Set.mem_insert _ _))
    choose w ha hf using covered
    refine ⟨w, ha, ?_, ?_⟩
    · intro i j e
      have eqn := hp (hf i).2.1 (hf j).2.1 (congrArg Mark.second e)
      exact (ha i).symm.trans ((congrArg a (Mark.second.inj eqn)).trans (ha j))
    · intro i j e
      have eqn := hp (hf i).2.2 (hf j).2.2 (congrArg Mark.third e)
      exact (ha i).symm.trans ((congrArg a (Mark.third.inj eqn)).trans (ha j))

end OMA.S_mo_129961

theorem OMA.solution : type_of% @OMA.S_mo_129961.main :=
  @OMA.S_mo_129961.solve
