import OMAStatements.S_mo_482894
import Mathlib

theorem OMA.S_mo_482894.geo {V : Type} [Fintype V] [DecidableEq V]
    (K : OMA.S_mo_482894.AbstractSimplicialComplex V) : OMA.S_mo_482894.IsGeometric K := by
  classical
  unfold OMA.S_mo_482894.IsGeometric
  let e := Fintype.equivFin V
  have hlin : LinearIndependent ℝ
      (fun v : V => Pi.basisFun ℝ (Fin (Fintype.card V)) (e v)) :=
    (Pi.basisFun ℝ (Fin (Fintype.card V))).linearIndependent.comp e e.injective
  have haff := hlin.affineIndependent
  have hinj := hlin.injective
  refine ⟨Fintype.card V, fun v : V => Pi.basisFun ℝ (Fin (Fintype.card V)) (e v), hinj, ?_, ?_⟩
  · intro σ _
    exact haff.comp_embedding (Function.Embedding.subtype _)
  · intro σ _ τ _
    have hr := haff.range.mono (s := ((Finset.univ.image
        (fun v : V => Pi.basisFun ℝ (Fin (Fintype.card V)) (e v)) : Finset _) : Set _))
      (by
        intro x hx
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        exact hx)
    have h := AffineIndependent.convexHull_inter (R := ℝ)
      (s := Finset.univ.image (fun v : V => Pi.basisFun ℝ (Fin (Fintype.card V)) (e v)))
      (t₁ := σ.image (fun v : V => Pi.basisFun ℝ (Fin (Fintype.card V)) (e v)))
      (t₂ := τ.image (fun v : V => Pi.basisFun ℝ (Fin (Fintype.card V)) (e v)))
      hr (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _))
    simp only [Finset.coe_image] at h
    rw [← h, Finset.coe_inter, Set.image_inter hinj]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482894.main) := by
  rintro ⟨V, V', i1, i2, i3, i4, K, K', -, -, h⟩
  exact h (@OMA.S_mo_482894.geo V' i3 i4 K')
