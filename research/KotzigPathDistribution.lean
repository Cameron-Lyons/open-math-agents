import research.KotzigPathAbsorberSurvival
import research.KotzigPalette

/-! Path gadgets for MPS Lemma 5.6. The reserved colours include every
possible choice on the robust matching template, and the reserved vertices
include every terminal of every path. -/
namespace KotzigPathDistribution
open Finset KotzigPathAbsorberFamily KotzigPathAbsorberSurvival KotzigRandomSwitcher

private theorem pad {n : ℕ} (hn : 100 ≤ n) (D : Finset (Fin n)) (size : D.card ≤ 100) :
    ∃ e : Fin 100 ↪ Fin n, D ⊆ univ.image e := by
  classical
  obtain ⟨S,DS,_,ss⟩ := exists_subsuperset_card_eq (subset_univ D) size (by simpa using hn)
  let eqv := (S.equivFinOfCardEq ss).symm
  exact ⟨eqv.toEmbedding.trans (Function.Embedding.subtype _), fun a ha =>
    mem_image.mpr ⟨eqv.symm ⟨a,DS ha⟩,mem_univ _,congrArg Subtype.val (eqv.apply_symm_apply _)⟩⟩

/-- The exact path promised for one selectable colour. -/
def Realizes {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1)) (U : Finset (Fin (2*n+1)))
    (C : Finset (Fin n)) (c : Fin n) : Prop :=
  ∃ P : Fin 696 → Fin (2*n+1), Function.Injective P ∧ P 0 = u ∧ P 695 = v ∧
    (∀ j : Fin 694, P j.castSucc.succ ∈ U) ∧
    Function.Injective (fun j : Fin 695 => nd n hn (P j.castSucc) (P j.succ)) ∧
    univ.image (fun j : Fin 695 => nd n hn (P j.castSucc) (P j.succ)) = insert c C

structure Local {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1)) (req : Finset (Fin n))
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (reserved : Finset (Fin n))
    (terminals U : Finset (Fin (2*n+1))) (C : Finset (Fin n)) : Prop where
  colours : C.card = 694
  vertices : U.card ≤ 1500
  sampled : C.disjSum U ⊆ sample
  freshColours : Disjoint C reserved
  freshVertices : Disjoint U terminals
  path : ∀ c ∈ req, Realizes hn u v U C c

theorem pack {n t h : ℕ} (hn : 0 < n) (h100 : 100 ≤ n)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (good : AllRobust hn sample h)
    (u v : Fin t → Fin (2*n+1)) (uv : ∀ i, u i ≠ v i) (req : Fin t → Finset (Fin n))
    (sizes : ∀ i, (req i).card ≤ 100) (reserved : Finset (Fin n))
    (terminals : Finset (Fin (2*n+1)))
    (room : ∀ i : Fin t, reserved.card + terminals.card + 2194*i.val ≤ h) :
    ∃ (U : Fin t → Finset (Fin (2*n+1))) (C : Fin t → Finset (Fin n)),
      (∀ i, Local hn (u i) (v i) (req i) sample reserved terminals (U i) (C i)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j) ∧ Disjoint (C i) (C j)) := by
  classical
  let ok (i : Fin t) (a : Finset (Fin (2*n+1)) × Finset (Fin n)) :=
    Local hn (u i) (v i) (req i) sample reserved terminals a.1 a.2
  obtain ⟨G,works,apart⟩ := KotzigSwitcher.pack Prod.fst Prod.snd 1500 694 t ok (by
    intro i X D hx hd
    obtain ⟨c,cover⟩ := pad h100 (req i) (sizes i)
    let avoid := (reserved ∪ D).disjSum (terminals ∪ X)
    have small : avoid.card ≤ h := by
      rw [show avoid.card = (reserved ∪ D).card+(terminals ∪ X).card from card_disjSum _ _]
      have vc := card_union_le terminals X
      have cc := card_union_le reserved D
      have hi := room i
      omega
    obtain ⟨U,C,sup,sub,clean⟩ := good (u i) (v i) (uv i) c avoid small
    have cv : Disjoint C (reserved ∪ D) := disjoint_left.mpr (fun z hz h =>
      disjoint_left.mp clean (inl_mem_disjSum.mpr hz) (inl_mem_disjSum.mpr h))
    have vv : Disjoint U (terminals ∪ X) := disjoint_left.mpr (fun z hz h =>
      disjoint_left.mp clean (inr_mem_disjSum.mpr hz) (inr_mem_disjSum.mpr h))
    refine ⟨(U,C),⟨sup.colours,sup.vertices,sub,cv.mono_right subset_union_left,
      vv.mono_right subset_union_left,?_⟩,sup.vertices,sup.colours.le,
      vv.mono_right subset_union_right,cv.mono_right subset_union_right⟩
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ha)
    exact sup.path j)
  exact ⟨fun i => (G i).1,fun i => (G i).2,fun i => (works i).1,apart⟩

/-- The same internal vertex pools and common palettes work for all k-element
flexible colour sets. Every chosen path then uses one different template colour. -/
theorem distribute {n t h k : ℕ} (hn : 0 < n) (h100 : 100 ≤ n) (ht : 0 < t)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (good : AllRobust hn sample h)
    (u v : Fin (3*t) → Fin (2*n+1)) (uv : ∀ i, u i ≠ v i)
    (D F : Finset (Fin n)) (df : Disjoint D F) (ds : D.card+k = 3*t)
    (ks : k ≤ F.card) (fs : F.card ≤ t)
    (terminals : Finset (Fin (2*n+1)))
    (room : ∀ i : Fin (3*t), (D ∪ F).card+terminals.card+2194*i.val ≤ h) :
    ∃ (U : Fin (3*t) → Finset (Fin (2*n+1))) (C : Fin (3*t) → Finset (Fin n)),
      (∀ i, (C i).card = 694 ∧ (U i).card ≤ 1500 ∧ (C i).disjSum (U i) ⊆ sample ∧
        Disjoint (C i) (D ∪ F) ∧ Disjoint (U i) terminals) ∧
      Pairwise (fun i j => Disjoint (U i) (U j) ∧ Disjoint (C i) (C j)) ∧
      (D ∪ univ.biUnion C).card + k = 695*(3*t) ∧
      ∀ S ⊆ F, S.card = k → ∃ sel : Fin (3*t) ↪ Fin n, univ.image sel = D ∪ S ∧
        ∀ i, Realizes hn (u i) (v i) (U i) (C i) (sel i) := by
  classical
  obtain ⟨req,bounds,route⟩ := KotzigPalette.assign ht D F df ds ks fs
  obtain ⟨U,C,localData,apart⟩ := pack hn h100 sample good u v uv req
    (fun i => (bounds i).2.2) (D ∪ F) terminals room
  refine ⟨U,C,fun i => ⟨(localData i).colours,(localData i).vertices,(localData i).sampled,
    (localData i).freshColours,(localData i).freshVertices⟩,apart,?_,?_⟩
  · have sep : ((univ : Finset (Fin (3*t))) : Set (Fin (3*t))).PairwiseDisjoint C :=
      fun _ _ _ _ ne => (apart ne).2
    have sz := card_biUnion sep
    simp_rw [(fun i => (localData i).colours)] at sz
    have dis : Disjoint D (univ.biUnion C) := by
      apply disjoint_left.mpr
      intro z dz cz
      obtain ⟨i,_,ci⟩ := mem_biUnion.mp cz
      exact disjoint_left.mp (localData i).freshColours ci (mem_union_left _ dz)
    rw [card_union_of_disjoint dis,sz]
    simp
    omega
  · intro S sf sk
    obtain ⟨sel,belongs,image⟩ := route S sf sk
    exact ⟨sel,image,fun i => (localData i).path _ (belongs i)⟩

#print axioms pack
#print axioms distribute
end KotzigPathDistribution
