import OMAStatements.S_mo_355810
import Mathlib

namespace Sol355810

theorem aux {R : Type*} [CommRing R] (p q u v : R) (h : u * p + v * q = 1) :
    Nonempty (((R × R) ⧸ Submodule.span R ({(p, q)} : Set (R × R))) ≃ₗ[R] R) := by
  let φ : (R × R) →ₗ[R] R := q • LinearMap.fst R R R - p • LinearMap.snd R R R
  have hφ : ∀ x : R × R, φ x = q * x.1 - p * x.2 := fun x => rfl
  have hker : LinearMap.ker φ = Submodule.span R ({(p, q)} : Set (R × R)) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, hφ] at hx
      have hx' : q * x.1 = p * x.2 := sub_eq_zero.mp hx
      rw [Submodule.mem_span_singleton]
      refine ⟨u * x.1 + v * x.2, ?_⟩
      apply Prod.ext
      · show (u * x.1 + v * x.2) * p = x.1
        linear_combination x.1 * h - v * hx'
      · show (u * x.1 + v * x.2) * q = x.2
        linear_combination x.2 * h + u * hx'
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker, hφ]
      show q * p - p * q = 0
      ring
  have hsurj : Function.Surjective φ := by
    intro r
    refine ⟨(r * v, -(r * u)), ?_⟩
    rw [hφ]
    show q * (r * v) - p * -(r * u) = r
    linear_combination r * h
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

end Sol355810

theorem OMA.solution : type_of% @OMA.S_mo_355810.main := by
  intro k _ q f A ι I R π hspan
  have h1 : (1 : A) ∈ Ideal.span
      ({ι f, ι (MvPolynomial.pderiv 0 f), ι (MvPolynomial.pderiv 1 f)} : Set A) := by
    rw [hspan]
    exact Submodule.mem_top
  rw [Ideal.mem_span_insert] at h1
  obtain ⟨a, z, hz, h1⟩ := h1
  rw [Ideal.mem_span_pair] at hz
  obtain ⟨b, c, rfl⟩ := hz
  have hf0 : Ideal.Quotient.mk I (ι f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  have h2 := congrArg (Ideal.Quotient.mk I) h1
  simp only [map_one, map_add, map_mul, hf0, mul_zero, zero_add] at h2
  exact Sol355810.aux _ _ (Ideal.Quotient.mk I b) (Ideal.Quotient.mk I c) h2.symm
