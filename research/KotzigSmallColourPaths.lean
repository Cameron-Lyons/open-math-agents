import research.KotzigDemandMatching
import research.KotzigInterleavedPaths
import research.KotzigConnectorTerminals
import research.KotzigReservedConnectors
import research.KotzigLongPathAbsorption
import research.KotzigShortPathRate

/-! Cover prescribed colours by disjoint rainbow paths of length 4t+3
in the cyclic near-distance graph (MPS Lemma 5.8). -/
namespace KotzigSmallColourPaths
open Finset Filter Topology KotzigPathAbsorberSurvival KotzigLongPathChain KotzigRandomSwitcher

theorem paths {n m t h : ℕ} (hn : 0 < n) (h100 : 100 ≤ n)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (long : AllRobust hn sample h)
    (short : KotzigShortConnections.Robust hn sample h)
    (ends : (Fin m × Bool) ↪ Fin (2*n+1)) (F : Finset (Fin n))
    (demand : F.card ≤ m*t) (room : 8*(m*(t+1)) ≤ h) :
    ∃ colours ⊆ F ∪ sample.toLeft, F ⊆ colours ∧
      Paths hn m (4*t+3) (fun i => ends (i,false)) (fun i => ends (i,true)) sample.toRight colours := by
  classical
  have cc := (KotzigLongPathLayout.pool_sizes hn h100 sample long).1
  have up : sample.toLeft.card ≤ (F ∪ sample.toLeft).card := card_le_card subset_union_right
  obtain ⟨A,fA,aAllowed,ac⟩ := exists_subsuperset_card_eq (show F ⊆ F ∪ sample.toLeft from subset_union_left)
    demand (by rw [Nat.mul_succ] at room; omega)
  let e : (Fin m × Fin t) ≃ A := Fintype.equivOfCardEq (by simp [ac])
  let D := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have usedD : univ.image D = A := by
    ext d
    constructor
    · intro hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact (e i).property
    · intro hz
      exact mem_image.mpr ⟨e.symm ⟨d,hz⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain ⟨edge,within,labels⟩ := KotzigDemandMatching.matching_on hn h100 sample long D (univ.image ends) (by
    simp [card_image_of_injective _ ends.injective]
    rw [Nat.mul_succ] at room
    omega)
  obtain ⟨T,endEq,links,lInside,rInside⟩ := KotzigConnectorTerminals.layout ends edge sample.toRight within
  obtain ⟨Q,inj,loc,colInj,sub⟩ := KotzigReservedConnectors.family hn sample short T A (by
    simp [ac]; rw [Nat.mul_succ] at room ⊢; omega)
  let d (z : (Fin m × Fin (t+1)) × Fin 3) := nd n hn (Q z.1 z.2.castSucc) (Q z.1 z.2.succ)
  have linkColour i j : nd n hn (Q (i,Fin.castSucc j) 3) (Q (i,Fin.succ j) 0) = D (i,j) := by
    rw [(loc _).2.1,(loc _).1,(links i j).1,(links i j).2,labels]
  have fresh a j : d (a,j) ∉ univ.image D := by rw [usedD]; exact (mem_sdiff.mp (sub a j)).2
  have inside i a (j : Fin 4) : (a,j) ≠ (0,0) → (a,j) ≠ (Fin.last t,3) → Q (i,a) j ∈ sample.toRight := by
    intro first last
    fin_cases j
    · change Q (i,a) 0 ∈ sample.toRight
      rw [(loc _).1]
      exact lInside _ _ (fun eq => first (Prod.ext eq rfl))
    · exact (loc _).2.2.1
    · exact (loc _).2.2.2
    · change Q (i,a) 3 ∈ sample.toRight
      rw [(loc _).2.1]
      exact rInside _ _ (fun eq => last (Prod.ext eq rfl))
  have joined := KotzigInterleavedPaths.stitch hn Q inj D linkColour colInj fresh sample.toRight inside
  have start : (fun i => Q (i,0) 0) = fun i => ends (i,false) :=
    funext (fun i => (loc _).1.trans (endEq i).1)
  have finish : (fun i => Q (i,Fin.last t) 3) = fun i => ends (i,true) :=
    funext (fun i => (loc _).2.1.trans (endEq i).2)
  rw [start,finish,usedD] at joined
  refine ⟨A ∪ univ.image d,union_subset aAllowed ?_,fA.trans subset_union_left,joined⟩
  intro z hz
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz
  exact mem_union_right _ (mem_sdiff.mp (sub i j)).1

/-- All eligible endpoint lists and all flexible palettes for this sample. -/
def Covers {n : ℕ} (hn : 0 < n) (sample : Finset (Fin n ⊕ Fin (2*n+1))) (h : ℕ) : Prop :=
  ∀ (m t : ℕ) (ends : (Fin m × Bool) ↪ Fin (2*n+1)) (F : Finset (Fin n)),
    F.card ≤ m*t → 8*(m*(t+1)) ≤ h →
      ∃ colours ⊆ F ∪ sample.toLeft, F ⊆ colours ∧ Paths hn m (4*t+3)
        (fun i => ends (i,false)) (fun i => ends (i,true)) sample.toRight colours

#print axioms paths
end KotzigSmallColourPaths
