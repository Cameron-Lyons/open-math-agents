import research.KotzigNibbleRound

/-! # Equalizing the deletion probabilities of a rainbow matching nibble

Add private rejection coins to each vertex up to the maximum degree. They
preserve all pairwise codegrees and only ever touch a single vertex.
-/
namespace KotzigNibblePadding
open Finset
variable {V I : Type*}

abbrev Coin (star : V → Finset I) (D : ℕ) := I ⊕ (Σ v : V, Fin (D-(star v).card))

def pad (star : V → Finset I) (D : ℕ) (v : V) : Finset (Coin star D) :=
  (star v).disjSum (univ.map (Function.Embedding.sigmaMk v))

@[simp] theorem real_mem (star : V → Finset I) (D : ℕ) (v : V) (i : I) :
    Sum.inl i ∈ pad star D v ↔ i ∈ star v := inl_mem_disjSum

@[simp] theorem private_mem (star : V → Finset I) (D : ℕ) (u v : V) (j : Fin (D-(star u).card)) :
    Sum.inr ⟨u,j⟩ ∈ pad star D v ↔ u = v := by
  simp only [pad,inr_mem_disjSum,mem_map,mem_univ,true_and]
  constructor
  · rintro ⟨i,eq⟩
    exact (congrArg Sigma.fst eq).symm
  · rintro rfl
    exact ⟨j,rfl⟩

theorem regular (star : V → Finset I) (D : ℕ) (v : V) (cap : (star v).card ≤ D) :
    (pad star D v).card = D := by simp [pad,Nat.add_sub_of_le cap]

theorem codegree [DecidableEq V] [DecidableEq I] (star : V → Finset I) (D : ℕ) (u v : V) (ne : u ≠ v) :
    (pad star D u ∩ pad star D v).card = (star u ∩ star v).card := by
  have eq : pad star D u ∩ pad star D v = (star u ∩ star v).map Function.Embedding.inl := by
    ext a
    rcases a with i|⟨w,j⟩
    · simp
    · simp [mem_map]; exact fun eq e => ne (eq.symm.trans e)
  simp [eq]

theorem arity [Fintype V] [DecidableEq V] [DecidableEq I] (star : V → Finset I) (D : ℕ)
    (three : ∀ i, (univ.filter (fun v => i ∈ star v)).card ≤ 3) (a : Coin star D) :
    (univ.filter (fun v => a ∈ pad star D v)).card ≤ 3 := by
  rcases a with i|⟨v,j⟩
  · simpa using three i
  · have eq : univ.filter (fun w => (Sum.inr ⟨v,j⟩ : Coin star D) ∈ pad star D w) = {v} := by
      ext w; simp [@eq_comm _ v w]
    rw [eq,card_singleton]; decide

end KotzigNibblePadding
