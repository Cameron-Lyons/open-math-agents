import research.KotzigMatchedPathLayers

/-! Coordinates for the central matching edges and their two-edge joins
in the long rainbow paths of MPS Lemma 5.9. -/
namespace KotzigCoreCoordinates

abbrev Vertex (t : ℕ) := (Fin (t+1) × Bool) ⊕ Fin t
abbrev Edge (t : ℕ) := Fin (t+1) ⊕ (Fin t × Bool)

def vertexPos {t : ℕ} : Vertex t → Fin (3*t+2)
  | .inl (i,false) => ⟨3*i.val,by have := i.isLt; omega⟩
  | .inl (i,true) => ⟨3*i.val+1,by have := i.isLt; omega⟩
  | .inr i => ⟨3*i.val+2,by have := i.isLt; omega⟩

def edgePos {t : ℕ} : Edge t → Fin (3*t+1)
  | .inl i => ⟨3*i.val,by have := i.isLt; omega⟩
  | .inr (i,false) => ⟨3*i.val+1,by have := i.isLt; omega⟩
  | .inr (i,true) => ⟨3*i.val+2,by have := i.isLt; omega⟩

theorem vertex_bijective (t : ℕ) : Function.Bijective (@vertexPos t) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro (⟨i,b⟩|i) (⟨j,c⟩|j) eq
    all_goals try cases b
    all_goals try cases c
    all_goals
      have h := congrArg Fin.val eq
      simp [vertexPos] at h
      first | (exfalso; omega) | (congr 2; apply Fin.ext; omega)
  · simp [Vertex]; omega

theorem edge_bijective (t : ℕ) : Function.Bijective (@edgePos t) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro (i|⟨i,b⟩) (j|⟨j,c⟩) eq
    all_goals try cases b
    all_goals try cases c
    all_goals
      have h := congrArg Fin.val eq
      simp [edgePos] at h
      first | (exfalso; omega) | (congr 2; apply Fin.ext; omega)
  · simp [Edge]; omega

def source {t : ℕ} : Edge t → Vertex t
  | .inl i => .inl (i,false)
  | .inr (i,false) => .inl (i.castSucc,true)
  | .inr (i,true) => .inr i

def target {t : ℕ} : Edge t → Vertex t
  | .inl i => .inl (i,true)
  | .inr (i,false) => .inr i
  | .inr (i,true) => .inl (i.succ,false)

theorem adjacent {t : ℕ} (s : Edge t) :
    vertexPos (source s) = (edgePos s).castSucc ∧ vertexPos (target s) = (edgePos s).succ := by
  rcases s with i|⟨i,b⟩
  all_goals try cases b
  all_goals constructor <;> apply Fin.ext <;>
    dsimp [source,target,vertexPos,edgePos] <;> omega

#print axioms vertex_bijective
#print axioms edge_bijective
#print axioms adjacent
end KotzigCoreCoordinates
