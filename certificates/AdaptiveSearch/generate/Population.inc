namespace CountTests

/-- Both defective labels come from the same population. We order them
increasingly to represent an unordered pair. -/
def Resolves (k n : Nat) (f : Nat → Signal) : Prop :=
  ∀ i j i' j', i < j → j < n → i' < j' → j' < n →
    replies k (f i) (f j) = replies k (f i') (f j') → i = i' ∧ j = j'

def Population (k n : Nat) := ∃ f, Resolves k n f

/-- The first query selects exactly the last b labels of the a+b labels. -/
def Opening (k a b : Nat) : Prop :=
  ∃ f, Resolves k (a+b) f ∧ ∀ i, i < a+b → f i [] = decide (a ≤ i)

variable {k a b n m : Nat}

theorem Population.restrict (h : Population k n) (u : m ≤ n) : Population k m := by
  obtain ⟨f,w⟩ := h
  exact ⟨f,fun i j i' j' p q r s => w i j i' j' p (Nat.lt_of_lt_of_le q u)
    r (Nat.lt_of_lt_of_le s u)⟩

theorem Opening.population (h : Opening k a b) : Population k (a+b) := by
  obtain ⟨f,w,_⟩ := h
  exact ⟨f,w⟩

theorem zeroBudget : Population 0 2 := by
  refine ⟨fun _ _ => false,?_⟩
  intro i j i' j' p q r s _
  omega

theorem openWith (h0 : Population k a) (h2 : Population k b)
    (h1 : Searchable k a b) : Opening (k+1) a b := by
  obtain ⟨f,cf⟩ := h0
  obtain ⟨g,cg⟩ := h2
  obtain ⟨u,v,w⟩ := h1
  let test : Nat → Signal := fun i =>
    if i < a then send false (f i) (u i) else send true (g (i-a)) (v (i-a))
  have z (i j) (hi : i < a) (hj : j < a) :
      replies (k+1) (test i) (test j) = 0 :: replies k (f i) (f j) := by
    simp only [test,if_pos hi,if_pos hj]
    rfl
  have o (i j) (hi : i < a) (hj : ¬ j < a) :
      replies (k+1) (test i) (test j) = 1 :: replies k (u i) (v (j-a)) := by
    simp only [test,if_pos hi,if_neg hj]
    rfl
  have t (i j) (hi : ¬ i < a) (hj : ¬ j < a) :
      replies (k+1) (test i) (test j) = 2 :: replies k (g (i-a)) (g (j-a)) := by
    simp only [test,if_neg hi,if_neg hj]
    rfl
  have casesFor (i j : Nat) (ij : i < j) :
      (i < a ∧ j < a) ∨ (i < a ∧ ¬ j < a) ∨ (¬ i < a ∧ ¬ j < a) := by omega
  refine ⟨test,?_,?_⟩
  · intro i j i' j' ij hi ij' hi' e
    rcases casesFor i j ij with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩ <;>
      rcases casesFor i' j' ij' with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩ <;>
      first | rw [z i j p q] at e | rw [o i j p q] at e | rw [t i j p q] at e
    all_goals first | rw [z i' j' r s] at e | rw [o i' j' r s] at e | rw [t i' j' r s] at e
    all_goals simp only [List.cons.injEq, true_and, false_and, Nat.reduceEqDiff] at e
    all_goals try contradiction
    · exact cf i j i' j' ij q ij' s e
    · have eq := w i (j-a) i' (j'-a) p (by omega) r (by omega) e
      omega
    · have eq := cg (i-a) (j-a) (i'-a) (j'-a) (by omega) (by omega) (by omega) (by omega) e
      omega
  · intro i _
    by_cases p : i < a
    · simp [test,p,send,Nat.not_le.mpr p]
    · simp [test,p,send,Nat.le_of_not_gt p]

theorem supportedOpening {T : List Rect} (h : Population k n) (s : Supports k T)
    (p : a ≤ n) (q : b ≤ n) (r : Below a b T) : Opening (k+1) a b :=
  openWith (h.restrict p) (h.restrict q) (s.below r)

end CountTests

