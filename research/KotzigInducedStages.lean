import research.KotzigTreeSplitting

/-! # Transporting decomposition stages out of an induced vertex subtype -/
namespace KotzigInducedStages
open Finset SimpleGraph KotzigLeafPeeling KotzigStarStep
variable {A : Type*} [DecidableEq A] {K : Finset A}

def lift (S : Finset K) : Finset A := S.image Subtype.val

@[simp] theorem lift_card (S : Finset K) : (lift S).card=S.card :=
  card_image_of_injective _ Subtype.val_injective

theorem lift_subset (S : Finset K) : lift S ⊆ K := by
  intro a ha; obtain ⟨x,_,rfl⟩ := mem_image.mp ha; exact x.property

theorem lift_mono {R S : Finset K} (rs : R ⊆ S) : lift R ⊆ lift S := image_subset_image rs

@[simp] theorem lift_sdiff (R S : Finset K) : lift (R \ S)=lift R \ lift S :=
  image_sdiff R S Subtype.val_injective

@[simp] theorem lift_empty : lift (∅ : Finset K)=∅ := by simp [lift]

@[simp] theorem lift_univ : lift (univ : Finset K)=K := by
  ext a; simp [lift]

noncomputable def equiv (S : Finset K) : S ≃ lift S :=
  Equiv.ofBijective (fun x => ⟨x.val.val,mem_image_of_mem _ x.property⟩) ⟨
    fun a b eq => Subtype.ext (Subtype.ext (congrArg (fun z : lift S => z.val) eq)),by
      intro y
      obtain ⟨x,hx,eq⟩ := mem_image.mp y.property
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩⟩

@[simp] theorem equiv_val (S : Finset K) (x : S) : (equiv S x).val=x.val.val := rfl

@[simp] theorem equiv_symm_val (S : Finset K) (x : lift S) :
    ((equiv S).symm x).val.val=x.val := by
  exact congrArg Subtype.val ((equiv S).apply_symm_apply x)

theorem leaf (G : SimpleGraph A) (S : Finset K) (x y : K)
    (h : At (G.induce (K : Set A)) S x y) : At G (lift S) x.val y.val := by
  refine ⟨mem_image_of_mem _ h.1,mem_image_of_mem _ h.2.1,h.2.2.1,?_⟩
  intro z hz edge
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact congrArg Subtype.val (h.2.2.2 a ha edge)

theorem batch (G : SimpleGraph A) (S Q : Finset K)
    (h : Batch (G.induce (K : Set A)) S Q) : Batch G (lift S) (lift Q) := by
  obtain ⟨qs,parent,place,leaves⟩ := h
  let p : lift Q ↪ A := ((equiv Q).symm.toEmbedding.trans parent).trans
    (Function.Embedding.subtype (fun a => a ∈ K))
  refine ⟨lift_mono qs,p,?_,?_⟩
  · intro x
    have h := mem_image_of_mem Subtype.val (place ((equiv Q).symm x))
    change p x ∈ lift (S \ Q) at h
    rwa [lift_sdiff] at h
  · intro x
    have h := leaf G S _ _ (leaves ((equiv Q).symm x))
    simpa [p] using h

theorem disjoint_lift {R S : Finset K} (h : Disjoint R S) : Disjoint (lift R) (lift S) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,eq⟩ := mem_image.mp hb
  exact Finset.disjoint_left.mp h hx ((Subtype.ext eq : y=x) ▸ hy)

theorem restores (G : SimpleGraph A) {keep R S : Finset K} {l : ℕ}
    (h : Restores (G.induce (K : Set A)) keep l R S) :
    Restores G (lift keep) l (lift R) (lift S) := by
  induction h with
  | nil S => exact .nil (lift S)
  | @step l R S Q previous h clean ih =>
    rw [lift_sdiff] at ih
    exact .step ih (batch G S Q h) (disjoint_lift clean)

theorem stars (G : SimpleGraph A) (R S : Finset K) (d : ℕ)
    (h : AddsStars (G.induce (K : Set A)) d R S) : AddsStars G d (lift R) (lift S) := by
  classical
  obtain ⟨Q,qs,eq,parent,leaves,large⟩ := h
  let p (x : lift Q) : lift R := equiv R (parent ((equiv Q).symm x))
  refine ⟨lift Q,lift_mono qs,by rw [eq,lift_sdiff],p,?_,?_⟩
  · intro x
    have h := leaf G S _ _ (leaves ((equiv Q).symm x))
    simpa [p] using h
  · intro y used
    obtain ⟨x,hx⟩ := used
    have used₀ : ∃ x, parent x=(equiv R).symm y := by
      refine ⟨(equiv Q).symm x,?_⟩
      apply (equiv R).injective
      simpa [p] using hx
    apply (large ((equiv R).symm y) used₀).trans
    apply card_le_card_of_injOn (equiv Q)
    · intro z hz
      have h := (mem_filter.mp hz).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simpa [p,h]
    · intro a _ b _ eq; exact (equiv Q).injective eq

end KotzigInducedStages
