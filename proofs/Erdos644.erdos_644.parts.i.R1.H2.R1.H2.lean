import OMAReductions.R_Erdos644_erdos_644_parts_i_R1_H2_R1

/- Four edges with small pair intersections and empty triple intersections require
two points to split them into two pairs. For each of the three possible pairings,
add an edge avoiding both pair intersections. The seven edges then have no
two-point transversal. -/
-- Credit: @Cameron-Lyons

namespace LocalTransversal

variable {V : Type} [DecidableEq V]

private theorem card_three (A B C : Finset V) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)

private theorem has_pair {E : Finset (Finset V)} {a : Finset V} (ha : a ∈ E)
    (h : (E : Set (Finset V)).HasFiniteTransversal 2) :
    ∃ x y : V, ∀ e ∈ E, x ∈ e ∨ y ∈ e := by
  obtain ⟨S, hs, hits⟩ := h
  by_cases hh : S.card = 2
  · obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp hh
    refine ⟨x,y,?_⟩
    intro e he
    obtain ⟨z,hz,he'⟩ := hits e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> tauto
  · have hle : S.card ≤ 1 := by omega
    obtain ⟨x,hx,_⟩ := hits a ha
    refine ⟨x,x,?_⟩
    intro e he
    obtain ⟨z,hz,hze⟩ := hits e he
    exact Or.inl ((Finset.card_le_one.mp hle z hz x hx) ▸ hze)

private theorem miss {G : Finset (Finset V)} {K : ℕ}
    (h : ¬ (G : Set (Finset V)).HasFiniteTransversal K) (U : Finset V) (hu : U.card ≤ K) :
    ∃ e ∈ G, Disjoint U e := by
  by_contra! none
  apply h
  refine ⟨U, hu, ?_⟩
  intro e he
  exact Finset.not_disjoint_iff.mp (none e he)

private theorem small {a e U : Finset V} {G : Finset (Finset V)} {q : ℕ}
    (hU : ∀ f ∈ ({f : Finset V | f ∈ G ∧ q < (a ∩ f).card} : Set (Finset V)),
      ∃ x ∈ U, x ∈ f) (he : e ∈ G) (hne : Disjoint U e) :
    (a ∩ e).card ≤ q := by
  by_contra! h
  obtain ⟨x,hx,hxe⟩ := hU e ⟨he,h⟩
  exact Finset.disjoint_left.mp hne hx hxe

private theorem excludes_triple {a b c : Finset V} (h : Disjoint (a ∩ b) c) (x : V) :
    ¬ (x ∈ a ∧ x ∈ b ∧ x ∈ c) := fun ⟨ha,hb,hc⟩ =>
  Finset.disjoint_left.mp h (Finset.mem_inter.mpr ⟨ha,hb⟩) hc

private theorem excludes_pair {a b c e f : Finset V} (h : Disjoint ((a ∩ b) ∪ (c ∩ e)) f)
    (x : V) : (x ∈ a ∧ x ∈ b ∨ x ∈ c ∧ x ∈ e) → x ∉ f := by
  intro hx
  apply Finset.disjoint_left.mp h
  simpa only [Finset.mem_union,Finset.mem_inter] using hx

end LocalTransversal

open LocalTransversal

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1.H2 := by
  classical
  intro V _ G q d seven localCovers
  by_contra bad
  obtain ⟨a,ha,_⟩ := miss bad ∅ (by simp)
  obtain ⟨A,hA,hitsA⟩ := localCovers a ha
  obtain ⟨b,hb,missA⟩ := miss bad A (by omega)
  have hab := small hitsA hb missA
  obtain ⟨B,hB,hitsB⟩ := localCovers b hb
  obtain ⟨c,hc,hc'⟩ := miss bad (A ∪ B ∪ (a ∩ b)) (by
    have := card_three A B (a ∩ b)
    omega)
  simp only [Finset.disjoint_union_left] at hc'
  have hac := small hitsA hc hc'.1.1
  have hbc := small hitsB hc hc'.1.2
  obtain ⟨C,hC,hitsC⟩ := localCovers c hc
  obtain ⟨e,he,he'⟩ := miss bad ((A ∪ B ∪ C) ∪ ((a ∩ b) ∪ (a ∩ c) ∪ (b ∩ c))) (by
    have := Finset.card_union_le (A ∪ B ∪ C) ((a ∩ b) ∪ (a ∩ c) ∪ (b ∩ c))
    have := card_three A B C
    have := card_three (a ∩ b) (a ∩ c) (b ∩ c)
    omega)
  simp only [Finset.disjoint_union_left] at he'
  have hae := small hitsA he he'.1.1.1
  have hbe := small hitsB he he'.1.1.2
  have hce := small hitsC he he'.1.2
  obtain ⟨u,hu,hu'⟩ := miss bad ((a ∩ b) ∪ (c ∩ e)) (by
    have := Finset.card_union_le (a ∩ b) (c ∩ e)
    omega)
  obtain ⟨v,hv,hv'⟩ := miss bad ((a ∩ c) ∪ (b ∩ e)) (by
    have := Finset.card_union_le (a ∩ c) (b ∩ e)
    omega)
  obtain ⟨w,hw,hw'⟩ := miss bad ((a ∩ e) ∪ (b ∩ c)) (by
    have := Finset.card_union_le (a ∩ e) (b ∩ c)
    omega)
  let E : Finset (Finset V) := {a,b,c,e,u,v,w}
  have sub : E ⊆ G := by
    intro z hz
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have size : E.card ≤ 7 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)
  obtain ⟨x,y,hxy⟩ := has_pair (a := a) (by simp [E]) (seven E sub size)
  have h₁ := hxy a (by simp [E])
  have h₂ := hxy b (by simp [E])
  have h₃ := hxy c (by simp [E])
  have h₄ := hxy e (by simp [E])
  have h₅ := hxy u (by simp [E])
  have h₆ := hxy v (by simp [E])
  have h₇ := hxy w (by simp [E])
  have tx₁ := excludes_triple hc'.2 x
  have tx₂ := excludes_triple he'.2.1.1 x
  have tx₃ := excludes_triple he'.2.1.2 x
  have tx₄ := excludes_triple he'.2.2 x
  have ty₁ := excludes_triple hc'.2 y
  have ty₂ := excludes_triple he'.2.1.1 y
  have ty₃ := excludes_triple he'.2.1.2 y
  have ty₄ := excludes_triple he'.2.2 y
  have ux := excludes_pair hu' x
  have vx := excludes_pair hv' x
  have wx := excludes_pair hw' x
  have uy := excludes_pair hu' y
  have vy := excludes_pair hv' y
  have wy := excludes_pair hw' y
  rcases h₁ with ha₁ | ha₂ <;> rcases h₂ with hb₁ | hb₂ <;>
    rcases h₃ with hc₁ | hc₂ <;> rcases h₄ with he₁ | he₂
  all_goals
    first
    | exact tx₁ ⟨by assumption, by assumption, by assumption⟩
    | exact tx₂ ⟨by assumption, by assumption, by assumption⟩
    | exact tx₃ ⟨by assumption, by assumption, by assumption⟩
    | exact tx₄ ⟨by assumption, by assumption, by assumption⟩
    | exact ty₁ ⟨by assumption, by assumption, by assumption⟩
    | exact ty₂ ⟨by assumption, by assumption, by assumption⟩
    | exact ty₃ ⟨by assumption, by assumption, by assumption⟩
    | exact ty₄ ⟨by assumption, by assumption, by assumption⟩
    | exact h₅.elim (ux (Or.inl ⟨by assumption, by assumption⟩)) (uy (Or.inr ⟨by assumption, by assumption⟩))
    | exact h₅.elim (ux (Or.inr ⟨by assumption, by assumption⟩)) (uy (Or.inl ⟨by assumption, by assumption⟩))
    | exact h₆.elim (vx (Or.inl ⟨by assumption, by assumption⟩)) (vy (Or.inr ⟨by assumption, by assumption⟩))
    | exact h₆.elim (vx (Or.inr ⟨by assumption, by assumption⟩)) (vy (Or.inl ⟨by assumption, by assumption⟩))
    | exact h₇.elim (wx (Or.inl ⟨by assumption, by assumption⟩)) (wy (Or.inr ⟨by assumption, by assumption⟩))
    | exact h₇.elim (wx (Or.inr ⟨by assumption, by assumption⟩)) (wy (Or.inl ⟨by assumption, by assumption⟩))
