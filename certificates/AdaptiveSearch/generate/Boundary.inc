namespace CountTests

variable {k a b c d : Nat}

theorem Searchable.restrict (h : Searchable k a b) (u : c ≤ a) (v : d ≤ b) :
    Searchable k c d := by
  obtain ⟨f,g,w⟩ := h
  exact ⟨f,g,fun i j i' j' p q r s => w i j i' j'
    (Nat.lt_of_lt_of_le p u) (Nat.lt_of_lt_of_le q v)
    (Nat.lt_of_lt_of_le r u) (Nat.lt_of_lt_of_le s v)⟩

theorem Searchable.transpose (h : Searchable k a b) : Searchable k b a := by
  obtain ⟨f,g,w⟩ := h
  refine ⟨g,f,?_⟩
  intro i j i' j' p q r s e
  rw [replies_symm _ (g i) (f j), replies_symm _ (g i') (f j')] at e
  exact (w j i j' i' q p s r e).symm

def Supports (k : Nat) (L : List Rect) := ∀ r ∈ L, Searchable k r.1 r.2

theorem Supports.empty (k : Nat) : Supports k [] := by
  intro r hr
  cases hr

theorem Supports.add {L : List Rect} (h : Searchable k a b) (v : Supports k L) :
    Supports k ((a,b) :: L) := by
  intro r hr
  cases hr with
  | head => exact h
  | tail _ hr => exact v r hr

/-- The two sides may be exchanged. -/
def Below (a b : Nat) (table : List Rect) : Prop :=
  ∃ r ∈ table, (a ≤ r.1 ∧ b ≤ r.2) ∨ (a ≤ r.2 ∧ b ≤ r.1)

theorem Supports.below {table : List Rect} (h : Supports k table) (u : Below a b table) :
    Searchable k a b := by
  obtain ⟨r, hr, p | p⟩ := u
  · exact (h r hr).restrict p.1 p.2
  · exact (h r hr).transpose.restrict p.1 p.2

end CountTests

