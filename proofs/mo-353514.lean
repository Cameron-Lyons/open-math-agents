import OMAStatements.S_mo_353514
import Mathlib

namespace OMA.S_mo_353514

theorem size_ge (t : Term) : 2 ≤ size t := by
  cases t with
  | var n =>
    show 2 ≤ n + 2
    omega
  | lam t =>
    show 2 ≤ 2 + size t
    omega
  | app t u =>
    show 2 ≤ 2 + size t + size u
    omega

theorem size_two (s : Term) (h : size s = 2) : s = Term.var 0 := by
  cases s with
  | var m =>
    have h' : m + 2 = 2 := h
    have hm : m = 0 := by omega
    rw [hm]
  | lam s' =>
    have h1 := size_ge s'
    have h' : 2 + size s' = 2 := h
    omega
  | app a b =>
    have h1 := size_ge a
    have h2 := size_ge b
    have h' : 2 + size a + size b = 2 := h
    omega

theorem size_three (s : Term) (h : size s = 3) : s = Term.var 1 := by
  cases s with
  | var m =>
    have h' : m + 2 = 3 := h
    have hm : m = 1 := by omega
    rw [hm]
  | lam s' =>
    have h1 := size_ge s'
    have h' : 2 + size s' = 3 := h
    omega
  | app a b =>
    have h1 := size_ge a
    have h2 := size_ge b
    have h' : 2 + size a + size b = 3 := h
    omega

theorem size_four (s : Term) (h : size s = 4) :
    s = Term.var 2 ∨ s = Term.lam (Term.var 0) := by
  cases s with
  | var m =>
    have h' : m + 2 = 4 := h
    have hm : m = 2 := by omega
    left
    rw [hm]
  | lam s' =>
    have h' : 2 + size s' = 4 := h
    have hs : s' = Term.var 0 := size_two s' (by omega)
    right
    rw [hs]
  | app a b =>
    have h1 := size_ge a
    have h2 := size_ge b
    have h' : 2 + size a + size b = 4 := h
    omega

theorem size_five (s : Term) (h : size s = 5) :
    s = Term.var 3 ∨ s = Term.lam (Term.var 1) := by
  cases s with
  | var m =>
    have h' : m + 2 = 5 := h
    have hm : m = 3 := by omega
    left
    rw [hm]
  | lam s' =>
    have h' : 2 + size s' = 5 := h
    have hs : s' = Term.var 1 := size_three s' (by omega)
    right
    rw [hs]
  | app a b =>
    have h1 := size_ge a
    have h2 := size_ge b
    have h' : 2 + size a + size b = 5 := h
    omega

theorem part1 (t : Term) (h : ClosedAt 0 t) :
    size t ≠ 0 ∧ size t ≠ 1 ∧ size t ≠ 2 ∧ size t ≠ 3 ∧ size t ≠ 5 := by
  cases t with
  | var n => exact absurd h (Nat.not_lt_zero n)
  | lam s =>
    have hs := size_ge s
    have h5 : size s ≠ 3 := by
      intro h3
      have e := size_three s h3
      rw [e] at h
      have hm : 1 < 1 := h
      omega
    have e : size (Term.lam s) = 2 + size s := rfl
    rw [e]
    omega
  | app a b =>
    have h1 := size_ge a
    have h2 := size_ge b
    have e : size (Term.app a b) = 2 + size a + size b := rfl
    rw [e]
    omega

theorem closed_size (t : Term) (h : ClosedAt 0 t) : 4 ≤ size t := by
  have h1 := part1 t h
  have h2 := size_ge t
  omega

theorem closed4 (t : Term) : ClosedAt 0 t ∧ size t = 4 ↔ t = Term.lam (Term.var 0) := by
  constructor
  · rintro ⟨hc, hs⟩
    cases t with
    | var n => exact absurd hc (Nat.not_lt_zero n)
    | lam s =>
      have hs' : 2 + size s = 4 := hs
      have e : s = Term.var 0 := size_two s (by omega)
      rw [e]
    | app a b =>
      have ha := size_ge a
      have hb := size_ge b
      have hs' : 2 + size a + size b = 4 := hs
      omega
  · rintro rfl
    refine ⟨?_, rfl⟩
    first
      | exact Nat.zero_lt_one
      | simp [ClosedAt]

theorem closed6 (t : Term) :
    ClosedAt 0 t ∧ size t = 6 ↔ t = Term.lam (Term.lam (Term.var 0)) := by
  constructor
  · rintro ⟨hc, hs⟩
    cases t with
    | var n => exact absurd hc (Nat.not_lt_zero n)
    | lam s =>
      have hs' : 2 + size s = 6 := hs
      rcases size_four s (by omega) with h | h
      · rw [h] at hc
        have hc' : 2 < 1 := hc
        omega
      · rw [h]
    | app a b =>
      have ha := closed_size a hc.1
      have hb := closed_size b hc.2
      have hs' : 2 + size a + size b = 6 := hs
      omega
  · rintro rfl
    refine ⟨?_, rfl⟩
    first
      | exact Nat.zero_lt_two
      | simp [ClosedAt]

theorem closed7 (t : Term) :
    ClosedAt 0 t ∧ size t = 7 ↔ t = Term.lam (Term.lam (Term.var 1)) := by
  constructor
  · rintro ⟨hc, hs⟩
    cases t with
    | var n => exact absurd hc (Nat.not_lt_zero n)
    | lam s =>
      have hs' : 2 + size s = 7 := hs
      rcases size_five s (by omega) with h | h
      · rw [h] at hc
        have hc' : 3 < 1 := hc
        omega
      · rw [h]
    | app a b =>
      have ha := closed_size a hc.1
      have hb := closed_size b hc.2
      have hs' : 2 + size a + size b = 7 := hs
      omega
  · rintro rfl
    refine ⟨?_, rfl⟩
    first
      | exact Nat.one_lt_two
      | simp [ClosedAt]

theorem normal1 : IsNormal (Term.lam (Term.var 0)) := by
  intro u h
  cases h with
  | lam h' => cases h'

theorem normal2 : IsNormal (Term.lam (Term.lam (Term.var 0))) := by
  intro u h
  cases h with
  | lam h' =>
    cases h' with
    | lam h'' => cases h''

theorem normal3 : IsNormal (Term.lam (Term.lam (Term.var 1))) := by
  intro u h
  cases h with
  | lam h' =>
    cases h' with
    | lam h'' => cases h''

theorem subst_omega :
    subst 0 (Term.lam (Term.app (Term.var 0) (Term.var 0)))
      (Term.app (Term.var 0) (Term.var 0)) = omegaTerm := by
  first
    | rfl
    | simp [subst, omegaTerm]

theorem step_omega (u : Term) (h : Step omegaTerm u) : u = omegaTerm := by
  unfold omegaTerm at h
  cases h with
  | beta => exact subst_omega
  | appL h' =>
    cases h' with
    | lam h'' =>
      cases h'' with
      | appL h3 => cases h3
      | appR h3 => cases h3
  | appR h' =>
    cases h' with
    | lam h'' =>
      cases h'' with
      | appL h3 => cases h3
      | appR h3 => cases h3

theorem omega_step : Step omegaTerm omegaTerm := by
  have h := Step.beta (Term.app (Term.var 0) (Term.var 0))
    (Term.lam (Term.app (Term.var 0) (Term.var 0)))
  rw [subst_omega] at h
  exact h

theorem rtc_omega (u : Term) (h : Relation.ReflTransGen Step omegaTerm u) : u = omegaTerm := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih] at hstep
    exact step_omega _ hstep

theorem closed_omega : ClosedAt 0 omegaTerm := by
  first
    | exact ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩⟩
    | simp [omegaTerm, ClosedAt]

end OMA.S_mo_353514

theorem OMA.solution : type_of% @OMA.S_mo_353514.main := by
  refine ⟨OMA.S_mo_353514.part1, OMA.S_mo_353514.closed4, OMA.S_mo_353514.normal1,
    OMA.S_mo_353514.closed6, OMA.S_mo_353514.normal2, OMA.S_mo_353514.closed7,
    OMA.S_mo_353514.normal3, OMA.S_mo_353514.closed_omega, rfl, OMA.S_mo_353514.rtc_omega, ?_⟩
  rintro ⟨u, hu, hn⟩
  have e := OMA.S_mo_353514.rtc_omega u hu
  rw [e] at hn
  exact hn _ OMA.S_mo_353514.omega_step
