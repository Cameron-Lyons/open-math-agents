import research.KotzigPathSwitchJoin

/-! # Assembling the seven-edge switcher while avoiding prescribed sets -/
namespace KotzigPathSwitchAssembly
open Finset KotzigLeaf KotzigPathSwitchCoordinates KotzigPathSwitchCores
open KotzigPathSwitchJoin

theorem assemble {n : ℕ} (c₁ c₂ : Fin n) (different : c₁ ≠ c₂)
    (u v : Fin (2*n+1)) (uv : u ≠ v)
    (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (room : 12*X.card+8*D.card+100 < 2*n+1) :
    ∃ c k x z, (c=step c₂ ∨ c= -step c₂) ∧ c=step c₁+k+k ∧
      Function.Injective (join u v z (path (step c₁) k x)) ∧
      Function.Injective (join u v z (alternative (step c₁) k x)) ∧
      (∀ i, z+path (step c₁) k x i ∉ X) ∧
      (∀ i, z+alternative (step c₁) k x i ∉ X) ∧
      (∀ i, KotzigPathSwitchCoordinates.increments k x i ∉
        signedPalette (insert c₁ (insert c₂ D))) ∧
      (∀ i j, i ≠ j → KotzigPathSwitchCoordinates.increments k x i ≠
        KotzigPathSwitchCoordinates.increments k x j ∧
        KotzigPathSwitchCoordinates.increments k x i ≠
        -KotzigPathSwitchCoordinates.increments k x j) ∧
      z-u ∉ signedPalette (insert c₁ (insert c₂ D)) ∧
      v-(z+(step c₁+k)) ∉ signedPalette (insert c₁ (insert c₂ D)) ∧
      (∀ i, z-u ≠ KotzigPathSwitchCoordinates.increments k x i ∧
        z-u ≠ -KotzigPathSwitchCoordinates.increments k x i) ∧
      (∀ i, v-(z+(step c₁+k)) ≠ KotzigPathSwitchCoordinates.increments k x i ∧
        v-(z+(step c₁+k)) ≠ -KotzigPathSwitchCoordinates.increments k x i) ∧
      z-u ≠ v-(z+(step c₁+k)) ∧ z-u ≠ -(v-(z+(step c₁+k))) := by
  classical
  obtain ⟨c,k,x,sign,hk,free,p,q,avoid,rainbow⟩ :=
    coloured c₁ c₂ different (v-u) D (by omega)
  let B := signedPalette (insert c₁ (insert c₂ D))
  let I := KotzigPathSwitchCoordinates.increments k x
  let S := univ.image (path (step c₁) k x) ∪ univ.image (alternative (step c₁) k x)
  let Y := insert u (insert v X)
  let F := B ∪ univ.image I ∪ univ.image (fun i => -I i)
  have sc : S.card ≤ 12 := by
    have h := card_union_le (univ.image (path (step c₁) k x))
      (univ.image (alternative (step c₁) k x))
    have h₁ := card_image_le (s:=univ) (f:=path (step c₁) k x)
    have h₂ := card_image_le (s:=univ) (f:=alternative (step c₁) k x)
    simp only [card_univ,Fintype.card_fin] at h₁ h₂
    dsimp only [S]; omega
  have yc : Y.card ≤ X.card+2 := by
    have h := card_insert_le u (insert v X)
    have h' := card_insert_le v X
    dsimp only [Y]; omega
  have bc : B.card ≤ 2*D.card+5 := by
    have h := signedPalette_card (insert c₁ (insert c₂ D))
    have h₁ := card_insert_le c₁ (insert c₂ D)
    have h₂ := card_insert_le c₂ D
    dsimp only [B]; omega
  have fc : F.card ≤ 2*D.card+13 := by
    have h₁ := card_union_le B (univ.image I)
    have h₂ := card_union_le (B ∪ univ.image I) (univ.image (fun i => -I i))
    have h₃ := card_image_le (s:=univ) (f:=I)
    have h₄ := card_image_le (s:=univ) (f:=fun i => -I i)
    simp only [card_univ,Fintype.card_fin] at h₃ h₄
    dsimp only [F]; omega
  have cap : S.card*Y.card+2*F.card+1 < 2*n+1 := by
    have h := Nat.mul_le_mul sc yc
    nlinarith
  obtain ⟨z,vertices,left,right,outer,opposite⟩ :=
    KotzigPathSwitchTranslation.translate u v (step c₁+k) free S Y F cap
  have vp (i : Fin 6) : z+path (step c₁) k x i ∉ Y :=
    vertices _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have vq (i : Fin 6) : z+alternative (step c₁) k x i ∉ Y :=
    vertices _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have unpack (a : Fin (2*n+1)) (h : a ∉ Y) : a ≠ u ∧ a ≠ v ∧ a ∉ X := by
    simpa only [Y,mem_insert,not_or] using h
  have outside (a : Fin (2*n+1)) (h : a ∉ F) :
      a ∉ B ∧ ∀ i, a ≠ I i ∧ a ≠ -I i := by
    constructor
    · intro hB
      exact h (mem_union_left _ (mem_union_left _ hB))
    · intro i
      constructor
      · intro eq
        exact h (mem_union_left _ (mem_union_right _ (eq ▸ mem_image_of_mem I (mem_univ i))))
      · intro eq
        exact h (mem_union_right _ (eq ▸ mem_image_of_mem (fun j => -I j) (mem_univ i)))
  refine ⟨c,k,x,z,sign,hk,?_,?_,?_,?_,avoid,rainbow,
    (outside _ left).1,(outside _ right).1,(outside _ left).2,(outside _ right).2,outer,opposite⟩
  · exact KotzigPathSwitchJoin.injective u v z _ uv p
      (fun i => (unpack _ (vp i)).1) (fun i => (unpack _ (vp i)).2.1)
  · exact KotzigPathSwitchJoin.injective u v z _ uv q
      (fun i => (unpack _ (vq i)).1) (fun i => (unpack _ (vq i)).2.1)
  · exact fun i => (unpack _ (vp i)).2.2
  · exact fun i => (unpack _ (vq i)).2.2

end KotzigPathSwitchAssembly
