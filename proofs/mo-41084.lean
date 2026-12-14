import OMAStatements.S_mo_41084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_41084.main := by
  refine ⟨?_, ?_⟩
  · intro R _ _ r S _ _ hr
    refine ⟨fun e => ?_⟩
    obtain ⟨i0, i1, h01⟩ : ∃ i0 i1 : Fin r, i0 ≠ i1 :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    have hprod : (Pi.single i0 (1 : S i0) : ∀ i, S i) * Pi.single i1 (1 : S i1) = 0 := by
      funext j
      by_cases hj : j = i0
      · rw [hj]
        simp [Pi.single_eq_of_ne h01]
      · simp [Pi.single_eq_of_ne hj]
    have hmul : e.symm (Pi.single i0 1) * e.symm (Pi.single i1 1) = 0 := by
      rw [← map_mul, hprod, map_zero]
    rcases mul_eq_zero.1 hmul with h | h
    · have h' := (map_eq_zero_iff e.symm e.symm.injective).1 h
      rw [Pi.single_eq_zero_iff] at h'
      exact one_ne_zero h'
    · have h' := (map_eq_zero_iff e.symm e.symm.injective).1 h
      rw [Pi.single_eq_zero_iff] at h'
      exact one_ne_zero h'
  · intro k _ h2
    have hker : Ideal.span ({OMA.S_mo_41084.nodalPoly k} : Set (MvPolynomial (Fin 2) k)) ≤
        RingHom.ker (MvPolynomial.eval (fun _ : Fin 2 => (0 : k))) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [OMA.S_mo_41084.nodalPoly]
    let ψ : OMA.S_mo_41084.NodalRing k →+* k :=
      Ideal.Quotient.lift _ (MvPolynomial.eval (fun _ : Fin 2 => (0 : k)))
        (fun a ha => RingHom.mem_ker.1 (hker ha))
    have hX : (Ideal.span {(Polynomial.X : Polynomial k)}).IsPrime :=
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X
    have hc : ∀ q : Ideal (Polynomial k), q.IsPrime →
        Ideal.comap ((Polynomial.C : k →+* Polynomial k).comp ψ) q = Ideal.comap ψ ⊥ := by
      intro q hq
      rw [← Ideal.comap_comap]
      congr 1
      rcases Ideal.eq_bot_or_top (Ideal.comap (Polynomial.C : k →+* Polynomial k) q) with h | h
      · exact h
      · exact absurd h (Ideal.comap_ne_top _ hq.ne_top)
    refine ⟨(Polynomial.C : k →+* Polynomial k).comp ψ, ⊥, Ideal.span {Polynomial.X},
      Ideal.isPrime_bot, hX, ?_, ?_, ?_⟩
    · intro h
      have hmem : (Polynomial.X : Polynomial k) ∈ (⊥ : Ideal (Polynomial k)) := by
        rw [h]
        exact Ideal.mem_span_singleton_self _
      have hX0 : (Polynomial.X : Polynomial k) = 0 := by simpa using hmem
      exact Polynomial.X_ne_zero hX0
    · rw [hc _ Ideal.isPrime_bot, hc _ hX]
    · refine ⟨fun e => ?_⟩
      have hmul : e.symm (1, 0) * e.symm (0, 1) = 0 := by
        rw [← map_mul]
        have h10 : ((1, 0) * (0, 1) : Localization.AtPrime (⊥ : Ideal (Polynomial k)) ×
            Localization.AtPrime (Ideal.span {(Polynomial.X : Polynomial k)})) = 0 := by
          ext <;> simp
        rw [h10, map_zero]
      rcases mul_eq_zero.1 hmul with h | h
      · have h' := (map_eq_zero_iff e.symm e.symm.injective).1 h
        simp at h'
      · have h' := (map_eq_zero_iff e.symm e.symm.injective).1 h
        simp at h'
