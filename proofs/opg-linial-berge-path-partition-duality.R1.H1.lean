import OMAReductions.R_opg_linial_berge_path_partition_duality_R1

/-!
# Proof of `opg-linial-berge-path-partition-duality.R1.H1` (Gallai-Milgram Theorem, 1960)

We prove that every finite loopless digraph `D` on a vertex type `V` admits a partition into `N`
vertex-disjoint directed paths and an independent set `S` with `N ≤ S.card`.

The proof follows the classic double induction (outer strong induction on `|V|`, inner strong
induction on the number of paths `N` in a given path partition `P` of `V`) establishing the
stronger end-vertex containment theorem (`gallai_milgram_strong`): for any path partition `P` of
`V` with terminal vertex set `E(P)`, there exist a path partition `Q` of `V` and an independent
set `S` of `D` such that `|Q| ≤ |S|` and `E(Q) ⊆ E(P)`.
1. If `E(P)` is already independent, `Q = P` and `S = E(P)` satisfy `|Q| = |E(P)|`.
2. Otherwise, pick distinct paths `p_{j₁}`, `p_{j₂}` whose endpoints `u`, `v` satisfy `D.Adj u v`.
   - If `p_{j₂}` is a single vertex `[v]`, appending `v` to `p_{j₁}` and removing `p_{j₂}` gives
     a path partition of `V` with `N - 1 < N` paths and endpoints in `E(P)`, handled by the inner
     induction hypothesis.
   - If `p_{j₂}` has length `≥ 1` with penultimate vertex `v'`, deleting `v` yields a path
     partition of `V \ {v}` with endpoints `(E(P) \ {v}) ∪ {v'}`. Applying the outer induction
     hypothesis on `|V| - 1` produces `(Q', S')` with `|Q'| ≤ |S'|` and `E(Q') ⊆ (E(P) \ {v}) ∪ {v'}`.
     If `v' ∈ E(Q')` or `u ∈ E(Q')`, appending `v` to the corresponding path yields a path
     partition `Q` of `V` with `|Q| = |Q'| ≤ |S'|` and `E(Q) ⊆ E(P)`. Otherwise
     `E(Q') ⊆ E(P) \ {u, v}` forces `|Q'| ≤ N - 2`, so adding `[v]` as a singleton path gives a
     path partition of `V` with `|Q'| + 1 < N` paths and endpoints in `E(P)`, handled by the inner
     induction hypothesis.
-/

open OMA.S_opg_linial_berge_path_partition_duality

namespace GallaiMilgramH1

private structure PathPartition {V : Type} (D : Digraph V) where
  N : ℕ
  len : Fin N → ℕ
  p : ∀ j : Fin N, Fin (len j + 1) → V
  isPath : ∀ j : Fin N, IsDirectedPath D (p j)
  cover : ∀ v : V, ∃! x : (Σ j : Fin N, Fin (len j + 1)), p x.1 x.2 = v

private def PathPartition.endVertex {V : Type} {D : Digraph V}
    (P : PathPartition D) (j : Fin P.N) : V :=
  P.p j (Fin.last (P.len j))

private lemma PathPartition.endVertex_injective {V : Type} {D : Digraph V}
    (P : PathPartition D) : Function.Injective P.endVertex := by
  intro j₁ j₂ h
  have hu : (⟨j₁, Fin.last (P.len j₁)⟩ : Σ j : Fin P.N, Fin (P.len j + 1)) =
      ⟨j₂, Fin.last (P.len j₂)⟩ :=
    (P.cover (P.endVertex j₂)).unique h rfl
  exact congrArg Sigma.fst hu

private noncomputable def PathPartition.ends {V : Type} [DecidableEq V] {D : Digraph V}
    (P : PathPartition D) : Finset V :=
  Finset.univ.image P.endVertex

private lemma PathPartition.card_ends {V : Type} [DecidableEq V] {D : Digraph V}
    (P : PathPartition D) : P.ends.card = P.N := by
  rw [PathPartition.ends, Finset.card_image_of_injective _ P.endVertex_injective, Finset.card_fin]

private lemma PathPartition.mem_ends_iff {V : Type} [DecidableEq V] {D : Digraph V}
    (P : PathPartition D) (v : V) : v ∈ P.ends ↔ ∃ j : Fin P.N, P.endVertex j = v := by
  simp [PathPartition.ends]

private lemma PathPartition.ne_of_index_ne {V : Type} {D : Digraph V}
    (P : PathPartition D) {j₁ j₂ : Fin P.N} (hj : j₁ ≠ j₂)
    (i₁ : Fin (P.len j₁ + 1)) (i₂ : Fin (P.len j₂ + 1)) :
    P.p j₁ i₁ ≠ P.p j₂ i₂ := by
  intro h
  have hu : (⟨j₁, i₁⟩ : Σ j : Fin P.N, Fin (P.len j + 1)) = ⟨j₂, i₂⟩ :=
    (P.cover (P.p j₂ i₂)).unique h rfl
  exact hj (congrArg Sigma.fst hu)

/-- Append a vertex `w` (not already on `q`) to the end of a directed path `q` when
`D.Adj (q (Fin.last l)) w`. -/
private def appendVertex {V : Type} {l : ℕ} (q : Fin (l + 1) → V) (w : V) :
    Fin (l + 2) → V :=
  Fin.snoc q w

private lemma appendVertex_isDirectedPath {V : Type} {D : Digraph V} {l : ℕ}
    (q : Fin (l + 1) → V) (hq : IsDirectedPath D q) (w : V)
    (hw : ∀ i : Fin (l + 1), q i ≠ w) (hadj : D.Adj (q (Fin.last l)) w) :
    IsDirectedPath D (appendVertex q w) := by
  refine ⟨?_, ?_⟩
  · intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
    · intro _; rfl
    · intro hab
      simp only [appendVertex, Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab.symm (hw b')
    · intro hab
      simp only [appendVertex, Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd hab (hw a')
    · intro hab
      simp only [appendVertex, Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hq.1 hab)
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [appendVertex, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact hadj
    · dsimp only [appendVertex]
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hq.2 i'

/-- Merge a singleton path `j₂` (`len j₂ = 0`, single vertex `v`) onto the end of path `j₁`
(`j₁ ≠ j₂`, `D.Adj (endVertex j₁) v`), reducing the path count by 1 and keeping endpoints in `P.ends`. -/
private lemma mergeSingleton {V : Type} [DecidableEq V] {D : Digraph V}
    (P : PathPartition D) {j₁ j₂ : Fin P.N} (hne : j₁ ≠ j₂)
    (h0 : P.len j₂ = 0) (hadj : D.Adj (P.endVertex j₁) (P.endVertex j₂)) :
    ∃ Q : PathPartition D, Q.N + 1 = P.N ∧ Q.ends ⊆ P.ends := by
  classical
  have hNpos : 0 < P.N := Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ j₁))
  let M : ℕ := P.N - 1
  have hMN : M + 1 = P.N := Nat.sub_add_cancel hNpos
  let eFin : Fin (M + 1) ≃ Fin P.N := finCongr hMN
  let k₂ : Fin (M + 1) := eFin.symm j₂
  let emb : Fin M → Fin P.N := fun a => eFin (k₂.succAbove a)
  have hemb_inj : Function.Injective emb := eFin.injective.comp (Fin.succAbove_right_injective)
  have hemb_ne : ∀ a : Fin M, emb a ≠ j₂ := by
    intro a h
    apply Fin.succAbove_ne k₂ a
    apply eFin.injective
    simpa [emb, k₂] using h
  have hemb_surj : ∀ j : Fin P.N, j ≠ j₂ → ∃ a : Fin M, emb a = j := by
    intro j hj
    have hne' : eFin.symm j ≠ k₂ := fun h => hj (eFin.symm.injective h)
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne'
    exact ⟨a, by simp [emb, ha]⟩
  obtain ⟨a₁, ha₁⟩ := hemb_surj j₁ hne
  let w : V := P.endVertex j₂
  have hw_not_j1 : ∀ i : Fin (P.len j₁ + 1), P.p j₁ i ≠ w :=
    fun i => P.ne_of_index_ne hne i (Fin.last (P.len j₂))
  let len' : Fin M → ℕ := fun a => if a = a₁ then P.len j₁ + 1 else P.len (emb a)
  let p' : ∀ a : Fin M, Fin (len' a + 1) → V := fun a =>
    if h : a = a₁ then
      fun idx => appendVertex (P.p j₁) w (idx.cast (by simp [len', h]))
    else
      fun idx => P.p (emb a) (idx.cast (by simp [len', h]))
  have hp'_path : ∀ a : Fin M, IsDirectedPath D (p' a) := by
    intro a
    by_cases h : a = a₁
    · have hp_base := appendVertex_isDirectedPath (P.p j₁) (P.isPath j₁) w hw_not_j1 hadj
      refine ⟨?_, ?_⟩
      · intro i₁ i₂ heq
        simp only [p', dif_pos h] at heq
        exact Fin.cast_injective _ (hp_base.1 heq)
      · intro i
        simp only [p', dif_pos h]
        have heq1 : (i.castSucc.cast (by simp [len', h] : len' a + 1 = P.len j₁ + 1 + 1)) =
            (i.cast (by simp [len', h] : len' a = P.len j₁ + 1)).castSucc := rfl
        have heq2 : (i.succ.cast (by simp [len', h] : len' a + 1 = P.len j₁ + 1 + 1)) =
            (i.cast (by simp [len', h] : len' a = P.len j₁ + 1)).succ := rfl
        rw [heq1, heq2]
        exact hp_base.2 _
    · have hp_base := P.isPath (emb a)
      refine ⟨?_, ?_⟩
      · intro i₁ i₂ heq
        simp only [p', dif_neg h] at heq
        exact Fin.cast_injective _ (hp_base.1 heq)
      · intro i
        simp only [p', dif_neg h]
        have heq1 : (i.castSucc.cast (by simp [len', h] : len' a + 1 = P.len (emb a) + 1)) =
            (i.cast (by simp [len', h] : len' a = P.len (emb a))).castSucc := rfl
        have heq2 : (i.succ.cast (by simp [len', h] : len' a + 1 = P.len (emb a) + 1)) =
            (i.cast (by simp [len', h] : len' a = P.len (emb a))).succ := rfl
        rw [heq1, heq2]
        exact hp_base.2 _
  have hp'_mem_orig : ∀ (a : Fin M) (idx : Fin (len' a + 1)),
      (a = a₁ ∧ idx.val = P.len j₁ + 1 ∧ p' a idx = w) ∨
      (∃ i : Fin (P.len (emb a) + 1), p' a idx = P.p (emb a) i ∧ idx.val = i.val) := by
    intro a idx
    by_cases h : a = a₁
    · have hval : idx.val < P.len j₁ + 2 := by
        have := idx.isLt
        simp only [len', if_pos h] at this
        exact this
      by_cases hlast : idx.val = P.len j₁ + 1
      · refine Or.inl ⟨h, hlast, ?_⟩
        simp only [p', dif_pos h, appendVertex]
        have hcast : idx.cast (by simp [len', h] : len' a + 1 = P.len j₁ + 1 + 1) =
            Fin.last (P.len j₁ + 1) := Fin.ext hlast
        rw [hcast, Fin.snoc_last]
      · have hlen_emb : P.len (emb a) = P.len j₁ := congrArg P.len (by rw [h, ha₁])
        refine Or.inr ⟨⟨idx.val, by omega⟩, ?_, rfl⟩
        simp only [p', dif_pos h, appendVertex]
        have hlt : idx.val < P.len j₁ + 1 := by omega
        have hcast : idx.cast (by simp [len', h] : len' a + 1 = P.len j₁ + 1 + 1) =
            (⟨idx.val, hlt⟩ : Fin (P.len j₁ + 1)).castSucc := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        have haux : ∀ (x y : Fin P.N) (hxy : x = y) (ix : Fin (P.len x + 1)) (iy : Fin (P.len y + 1)),
            ix.val = iy.val → P.p x ix = P.p y iy := by
          intro x y hxy ix iy hval
          subst hxy
          congr 1
          exact Fin.ext hval
        exact haux j₁ (emb a) (by rw [h, ha₁]) _ _ rfl
    · refine Or.inr ⟨idx.cast (by simp [len', h]), ?_, rfl⟩
      simp only [p', dif_neg h]
  have hp'_cover : ∀ v : V, ∃! x : (Σ a : Fin M, Fin (len' a + 1)), p' x.1 x.2 = v := by
    intro v
    obtain ⟨⟨j, i⟩, hji, huniq⟩ := P.cover v
    by_cases hj2 : j = j₂
    · subst hj2
      have hi0 : i = Fin.last (P.len j) := Fin.ext (by
        have := i.isLt
        change i.val = P.len j
        omega)
      have hv_eq : v = w := by rw [← hji, hi0]; rfl
      let x0 : Σ a : Fin M, Fin (len' a + 1) := ⟨a₁, Fin.last (len' a₁)⟩
      have hx0 : p' x0.1 x0.2 = v := by
        rw [hv_eq]
        simp only [x0, p', dif_pos rfl, appendVertex]
        have hcast : (Fin.last (len' a₁)).cast (by simp [len'] : len' a₁ + 1 = P.len j₁ + 1 + 1) =
            Fin.last (P.len j₁ + 1) := Fin.ext (by simp [len'])
        rw [hcast, Fin.snoc_last]
      refine ⟨x0, hx0, ?_⟩
      rintro ⟨a, idx⟩ hax
      rcases hp'_mem_orig a idx with ⟨ha, hlast, _⟩ | ⟨i', hi', _⟩
      · subst ha
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        change idx.val = len' a
        simp only [len', if_pos rfl]
        exact hlast
      · rw [hi', hv_eq] at hax
        exact absurd hax (P.ne_of_index_ne (hemb_ne a) i' (Fin.last (P.len j)))
    · obtain ⟨a, ha⟩ := hemb_surj j hj2
      have hlen_le : i.val < len' a + 1 := by
        by_cases haa1 : a = a₁
        · subst haa1
          have hjj1 : j = j₁ := by rw [← ha, ha₁]
          subst hjj1
          have := i.isLt
          simp only [len', if_pos rfl]
          omega
        · simp only [len', if_neg haa1, ha]
          exact i.isLt
      let idx0 : Fin (len' a + 1) := ⟨i.val, hlen_le⟩
      have hidx0 : p' a idx0 = v := by
        rcases hp'_mem_orig a idx0 with ⟨haa1, hlast, _⟩ | ⟨i', hi', hval⟩
        · exfalso
          subst haa1
          have hjj1 : j = j₁ := by rw [← ha, ha₁]
          subst hjj1
          have := i.isLt
          change i.val = P.len j + 1 at hlast
          omega
        · rw [hi', ← hji]
          have hi_eq : (⟨emb a, i'⟩ : Σ k : Fin P.N, Fin (P.len k + 1)) = ⟨j, i⟩ :=
            Sigma.ext ha (by
              subst ha
              exact heq_of_eq (Fin.ext hval.symm))
          exact congrArg (fun z : Σ k : Fin P.N, Fin (P.len k + 1) => P.p z.1 z.2) hi_eq
      refine ⟨⟨a, idx0⟩, hidx0, ?_⟩
      rintro ⟨a', idx'⟩ hax
      rcases hp'_mem_orig a' idx' with ⟨_, _, hw_eq⟩ | ⟨i', hi', hval⟩
      · exfalso
        rw [hw_eq, ← hji] at hax
        exact P.ne_of_index_ne (Ne.symm hj2) (Fin.last (P.len j₂)) i hax
      · have hpair : (⟨emb a', i'⟩ : Σ k : Fin P.N, Fin (P.len k + 1)) = ⟨j, i⟩ :=
          huniq ⟨emb a', i'⟩ (hi'.symm.trans hax)
        have ha_eq : a' = a := hemb_inj ((congrArg Sigma.fst hpair).trans ha.symm)
        subst ha_eq
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        change idx'.val = i.val
        have hi'_eq : i'.val = i.val :=
          congrArg (fun z : Σ k : Fin P.N, Fin (P.len k + 1) => z.2.val) hpair
        omega
  let Q : PathPartition D := ⟨M, len', p', hp'_path, hp'_cover⟩
  refine ⟨Q, hMN, ?_⟩
  intro v hv
  rw [PathPartition.mem_ends_iff] at hv ⊢
  rcases hv with ⟨a, rfl⟩
  by_cases h : a = a₁
  · refine ⟨j₂, ?_⟩
    change w = p' a (Fin.last (len' a))
    simp only [p', dif_pos h, appendVertex]
    have hcast : (Fin.last (len' a)).cast (by simp [len', h] : len' a + 1 = P.len j₁ + 1 + 1) =
        Fin.last (P.len j₁ + 1) := Fin.ext (by simp [len', h])
    rw [hcast, Fin.snoc_last]
  · refine ⟨emb a, ?_⟩
    change P.p (emb a) (Fin.last (P.len (emb a))) = p' a (Fin.last (len' a))
    simp only [p', dif_neg h]
    congr 1
    exact Fin.ext (by simp [len', h])

/-- Lift a path partition `Q'` of `V' = {x : V // x ≠ v}` to a path partition of `V` by
appending `v` to the path `k` of `Q'` whose endpoint `x` satisfies `D.Adj x.1 v`. -/
private lemma extendPartition {V : Type} [DecidableEq V] {D : Digraph V}
    (v : V) (Q' : PathPartition (Digraph.mk (fun a b : {x : V // x ≠ v} => D.Adj a.1 b.1)))
    (k : Fin Q'.N) (hadj : D.Adj (Q'.endVertex k).1 v) :
    ∃ Q : PathPartition D, Q.N = Q'.N ∧
      ∀ y ∈ Q.ends, y = v ∨ ∃ j : Fin Q'.N, j ≠ k ∧ (Q'.endVertex j).1 = y := by
  classical
  let len : Fin Q'.N → ℕ := fun j => if j = k then Q'.len k + 1 else Q'.len j
  let p : ∀ j : Fin Q'.N, Fin (len j + 1) → V := fun j =>
    if h : j = k then
      fun idx => appendVertex (fun i => (Q'.p k i).1) v (idx.cast (by simp [len, h]))
    else
      fun idx => (Q'.p j (idx.cast (by simp [len, h]))).1
  have hp_path : ∀ j : Fin Q'.N, IsDirectedPath D (p j) := by
    intro j
    by_cases h : j = k
    · have hbase : IsDirectedPath D (fun i => (Q'.p k i).1) :=
        ⟨fun a b hab => (Q'.isPath k).1 (Subtype.ext hab), fun i => (Q'.isPath k).2 i⟩
      have happ := appendVertex_isDirectedPath (fun i => (Q'.p k i).1) hbase v
        (fun i => (Q'.p k i).2) hadj
      refine ⟨?_, ?_⟩
      · intro i₁ i₂ heq
        simp only [p, dif_pos h] at heq
        exact Fin.cast_injective _ (happ.1 heq)
      · intro i
        simp only [p, dif_pos h]
        have heq1 : (i.castSucc.cast (by simp [len, h] : len j + 1 = Q'.len k + 1 + 1)) =
            (i.cast (by simp [len, h] : len j = Q'.len k + 1)).castSucc := rfl
        have heq2 : (i.succ.cast (by simp [len, h] : len j + 1 = Q'.len k + 1 + 1)) =
            (i.cast (by simp [len, h] : len j = Q'.len k + 1)).succ := rfl
        rw [heq1, heq2]
        exact happ.2 _
    · refine ⟨?_, ?_⟩
      · intro i₁ i₂ heq
        simp only [p, dif_neg h] at heq
        exact Fin.cast_injective _ ((Q'.isPath j).1 (Subtype.ext heq))
      · intro i
        simp only [p, dif_neg h]
        have heq1 : (i.castSucc.cast (by simp [len, h] : len j + 1 = Q'.len j + 1)) =
            (i.cast (by simp [len, h] : len j = Q'.len j)).castSucc := rfl
        have heq2 : (i.succ.cast (by simp [len, h] : len j + 1 = Q'.len j + 1)) =
            (i.cast (by simp [len, h] : len j = Q'.len j)).succ := rfl
        rw [heq1, heq2]
        exact (Q'.isPath j).2 _
  have hp_mem : ∀ (j : Fin Q'.N) (idx : Fin (len j + 1)),
      (j = k ∧ idx.val = Q'.len k + 1 ∧ p j idx = v) ∨
      (∃ i : Fin (Q'.len j + 1), p j idx = (Q'.p j i).1 ∧ idx.val = i.val) := by
    intro j idx
    by_cases h : j = k
    · have hval : idx.val < Q'.len k + 2 := by
        have := idx.isLt; simp only [len, if_pos h] at this; exact this
      by_cases hlast : idx.val = Q'.len k + 1
      · refine Or.inl ⟨h, hlast, ?_⟩
        simp only [p, dif_pos h, appendVertex]
        have hcast : idx.cast (by simp [len, h] : len j + 1 = Q'.len k + 1 + 1) =
            Fin.last (Q'.len k + 1) := Fin.ext hlast
        rw [hcast, Fin.snoc_last]
      · subst h
        refine Or.inr ⟨⟨idx.val, by omega⟩, ?_, rfl⟩
        simp only [p, dif_pos rfl, appendVertex]
        have hlt : idx.val < Q'.len j + 1 := by omega
        have hcast : idx.cast (by simp [len] : len j + 1 = Q'.len j + 1 + 1) =
            (⟨idx.val, hlt⟩ : Fin (Q'.len j + 1)).castSucc := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
    · refine Or.inr ⟨idx.cast (by simp [len, h]), ?_, rfl⟩
      simp only [p, dif_neg h]
  have hp_cover : ∀ u : V, ∃! x : (Σ j : Fin Q'.N, Fin (len j + 1)), p x.1 x.2 = u := by
    intro u
    by_cases huv : u = v
    · subst huv
      refine ⟨⟨k, Fin.last (len k)⟩, ?_, ?_⟩
      · simp only [p, dif_pos rfl, appendVertex]
        have hcast : (Fin.last (len k)).cast (by simp [len] : len k + 1 = Q'.len k + 1 + 1) =
            Fin.last (Q'.len k + 1) := Fin.ext (by simp [len])
        rw [hcast, Fin.snoc_last]
      · rintro ⟨j, idx⟩ hjx
        rcases hp_mem j idx with ⟨hjk, hlast, _⟩ | ⟨i, hi, _⟩
        · subst hjk
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          change idx.val = len j
          simp only [len, if_pos rfl]
          exact hlast
        · rw [hi] at hjx
          exact absurd hjx (Q'.p j i).2
    · obtain ⟨⟨j, i⟩, hji, huniq⟩ := Q'.cover ⟨u, huv⟩
      have hlen_le : i.val < len j + 1 := by
        by_cases hjk : j = k
        · subst hjk; simp only [len, if_pos rfl]; have := i.isLt; omega
        · simp only [len, if_neg hjk]; exact i.isLt
      let idx0 : Fin (len j + 1) := ⟨i.val, hlen_le⟩
      have hidx0 : p j idx0 = u := by
        rcases hp_mem j idx0 with ⟨hjk, hlast, _⟩ | ⟨i', hi', hval⟩
        · subst hjk; have := i.isLt; change i.val = Q'.len j + 1 at hlast; omega
        · have hi_eq : i' = i := Fin.ext hval.symm
          rw [hi', hi_eq, hji]
      refine ⟨⟨j, idx0⟩, hidx0, ?_⟩
      rintro ⟨j', idx'⟩ hjx
      rcases hp_mem j' idx' with ⟨_, _, hv_eq⟩ | ⟨i', hi', hval⟩
      · exact absurd (hv_eq.symm.trans hjx) (Ne.symm huv)
      · have hpair : (⟨j', i'⟩ : Σ a : Fin Q'.N, Fin (Q'.len a + 1)) = ⟨j, i⟩ :=
          huniq ⟨j', i'⟩ (Subtype.ext (hi'.symm.trans hjx))
        have hjj' : j' = j := congrArg Sigma.fst hpair
        subst hjj'
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        change idx'.val = i.val
        have hi'_eq : i'.val = i.val :=
          congrArg (fun z : Σ a : Fin Q'.N, Fin (Q'.len a + 1) => z.2.val) hpair
        omega
  let Q : PathPartition D := ⟨Q'.N, len, p, hp_path, hp_cover⟩
  refine ⟨Q, rfl, ?_⟩
  intro y hy
  rw [PathPartition.mem_ends_iff] at hy
  rcases hy with ⟨j, rfl⟩
  by_cases hjk : j = k
  · refine Or.inl ?_
    change p j (Fin.last (len j)) = v
    simp only [p, dif_pos hjk, appendVertex]
    have hcast : (Fin.last (len j)).cast (by simp [len, hjk] : len j + 1 = Q'.len k + 1 + 1) =
        Fin.last (Q'.len k + 1) := Fin.ext (by simp [len, hjk])
    rw [hcast, Fin.snoc_last]
  · refine Or.inr ⟨j, hjk, ?_⟩
    change (Q'.p j (Fin.last (Q'.len j))).1 = p j (Fin.last (len j))
    simp only [p, dif_neg hjk]
    congr 2
    exact Fin.ext (by simp [len, hjk])

/-- Lift a path partition `Q'` of `V' = {x : V // x ≠ v}` to a path partition of `V` by adding
`[v]` as a new singleton path. -/
private lemma addSingleton {V : Type} [DecidableEq V] {D : Digraph V}
    (v : V) (Q' : PathPartition (Digraph.mk (fun a b : {x : V // x ≠ v} => D.Adj a.1 b.1))) :
    ∃ Q : PathPartition D, Q.N = Q'.N + 1 ∧
      ∀ y ∈ Q.ends, y = v ∨ ∃ j : Fin Q'.N, (Q'.endVertex j).1 = y := by
  classical
  let len : Fin (Q'.N + 1) → ℕ := fun j => if h : j.val < Q'.N then Q'.len ⟨j.val, h⟩ else 0
  let p : ∀ j : Fin (Q'.N + 1), Fin (len j + 1) → V := fun j idx =>
    if h : j.val < Q'.N then
      (Q'.p ⟨j.val, h⟩ (idx.cast (by simp [len, h]))).1
    else
      v
  have hp_path : ∀ j : Fin (Q'.N + 1), IsDirectedPath D (p j) := by
    intro j
    by_cases h : j.val < Q'.N
    · refine ⟨?_, ?_⟩
      · intro i₁ i₂ heq
        simp only [p, dif_pos h] at heq
        exact Fin.cast_injective _ ((Q'.isPath ⟨j.val, h⟩).1 (Subtype.ext heq))
      · intro i
        simp only [p, dif_pos h]
        have heq1 : (i.castSucc.cast (by simp [len, h] : len j + 1 = Q'.len ⟨j.val, h⟩ + 1)) =
            (i.cast (by simp [len, h] : len j = Q'.len ⟨j.val, h⟩)).castSucc := rfl
        have heq2 : (i.succ.cast (by simp [len, h] : len j + 1 = Q'.len ⟨j.val, h⟩ + 1)) =
            (i.cast (by simp [len, h] : len j = Q'.len ⟨j.val, h⟩)).succ := rfl
        rw [heq1, heq2]
        exact (Q'.isPath ⟨j.val, h⟩).2 _
    · refine ⟨?_, ?_⟩
      · intro a b _
        have ha := a.isLt; have hb := b.isLt
        simp only [len, dif_neg h] at ha hb
        exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        simp only [len, dif_neg h] at hi
        omega
  have hp_cover : ∀ u : V, ∃! x : (Σ j : Fin (Q'.N + 1), Fin (len j + 1)), p x.1 x.2 = u := by
    intro u
    by_cases huv : u = v
    · subst huv
      have hnot : ¬ (Fin.last Q'.N).val < Q'.N := by simp
      refine ⟨⟨Fin.last Q'.N, Fin.last (len (Fin.last Q'.N))⟩, ?_, ?_⟩
      · simp only [p, dif_neg hnot]
      · rintro ⟨j, idx⟩ hjx
        by_cases h : j.val < Q'.N
        · simp only [p, dif_pos h] at hjx
          exact absurd hjx (Q'.p ⟨j.val, h⟩ _).2
        · have hj_eq : j = Fin.last Q'.N := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
          subst hj_eq
          refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
          have h1 := idx.isLt
          have h2 : len (Fin.last Q'.N) = 0 := by simp [len]
          change idx.val = len (Fin.last Q'.N)
          omega
    · obtain ⟨⟨j, i⟩, hji, huniq⟩ := Q'.cover ⟨u, huv⟩
      have hjlt : (j.castSucc).val < Q'.N := j.isLt
      let idx0 : Fin (len j.castSucc + 1) := i.cast (by simp [len, hjlt])
      have hidx0 : p j.castSucc idx0 = u := by
        simp only [p, dif_pos hjlt]
        have h1 : (⟨(j.castSucc).val, hjlt⟩ : Fin Q'.N) = j := Fin.ext rfl
        have h2 : (idx0.cast (by simp [len, hjlt] : len j.castSucc + 1 = Q'.len ⟨(j.castSucc).val, hjlt⟩ + 1)) =
            i := Fin.ext rfl
        rw [h2]
        exact congrArg Subtype.val hji
      refine ⟨⟨j.castSucc, idx0⟩, hidx0, ?_⟩
      rintro ⟨j', idx'⟩ hjx
      by_cases h : j'.val < Q'.N
      · simp only [p, dif_pos h] at hjx
        let k : Fin Q'.N := ⟨j'.val, h⟩
        let i' : Fin (Q'.len k + 1) := idx'.cast (by simp [len, h, k])
        have hpair : (⟨k, i'⟩ : Σ a : Fin Q'.N, Fin (Q'.len a + 1)) = ⟨j, i⟩ :=
          huniq ⟨k, i'⟩ (Subtype.ext hjx)
        have hkj : k.val = j.val := congrArg Fin.val (congrArg Sigma.fst hpair)
        have hj'eq : j' = j.castSucc := Fin.ext hkj
        subst hj'eq
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        have hi'_eq : i'.val = i.val :=
          congrArg (fun z : Σ a : Fin Q'.N, Fin (Q'.len a + 1) => z.2.val) hpair
        exact hi'_eq
      · simp only [p, dif_neg h] at hjx
        exact absurd hjx.symm huv
  let Q : PathPartition D := ⟨Q'.N + 1, len, p, hp_path, hp_cover⟩
  refine ⟨Q, rfl, ?_⟩
  intro y hy
  rw [PathPartition.mem_ends_iff] at hy
  rcases hy with ⟨j, rfl⟩
  by_cases h : j.val < Q'.N
  · refine Or.inr ⟨⟨j.val, h⟩, ?_⟩
    change (Q'.p ⟨j.val, h⟩ (Fin.last (Q'.len ⟨j.val, h⟩))).1 = p j (Fin.last (len j))
    simp only [p, dif_pos h]
    congr 2
    exact Fin.ext (by simp [len, h])
  · exact Or.inl (by change p j (Fin.last (len j)) = v; simp only [p, dif_neg h])

/-- Truncate the last vertex `v` from path `j₂` (which has length `l + 1 ≥ 1`), producing a path
partition `P'` of `V' = {x : V // x ≠ v}` whose endpoints all lie in `P.ends ∪ {v'}`. -/
private lemma truncateLast {V : Type} [DecidableEq V] {D : Digraph V}
    (P : PathPartition D) (j₂ : Fin P.N) {l : ℕ} (hl : P.len j₂ = l + 1) :
    let v : V := P.endVertex j₂
    let D' : Digraph {x : V // x ≠ v} := Digraph.mk (fun a b => D.Adj a.1 b.1)
    ∃ P' : PathPartition D',
      ∀ j : Fin P'.N, (P'.endVertex j).1 ∈ P.ends ∨
        (P'.endVertex j).1 = P.p j₂ ⟨l, by omega⟩ := by
  classical
  intro v D'
  let len' : Fin P.N → ℕ := fun j => if j = j₂ then l else P.len j
  have hlen'_le : ∀ j : Fin P.N, len' j ≤ P.len j := by
    intro j
    by_cases h : j = j₂
    · subst h; simp only [len', if_pos rfl]; omega
    · simp only [len', if_neg h]; exact le_rfl
  have hne_v : ∀ (j : Fin P.N) (idx : Fin (len' j + 1)),
      P.p j ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.add_le_add_right (hlen'_le j) 1)⟩ ≠ v := by
    intro j idx heq
    by_cases h : j = j₂
    · subst h
      have hi := (P.isPath j).1 heq
      have hval := congrArg Fin.val hi
      simp only [Fin.val_last] at hval
      have hlt := idx.isLt
      simp only [len', if_pos rfl] at hlt
      omega
    · exact P.ne_of_index_ne h _ (Fin.last (P.len j₂)) heq
  let p' : ∀ j : Fin P.N, Fin (len' j + 1) → {x : V // x ≠ v} := fun j idx =>
    ⟨P.p j ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.add_le_add_right (hlen'_le j) 1)⟩, hne_v j idx⟩
  have hp'_path : ∀ j : Fin P.N, IsDirectedPath D' (p' j) := by
    intro j
    refine ⟨?_, ?_⟩
    · intro i₁ i₂ heq
      have h1 : P.p j ⟨i₁.val, _⟩ = P.p j ⟨i₂.val, _⟩ := congrArg Subtype.val heq
      have h2 := congrArg Fin.val ((P.isPath j).1 h1)
      exact Fin.ext h2
    · intro i
      have hlt : i.val < P.len j := Nat.lt_of_lt_of_le i.isLt (hlen'_le j)
      exact (P.isPath j).2 ⟨i.val, hlt⟩
  have hp'_cover : ∀ u : {x : V // x ≠ v},
      ∃! x : (Σ j : Fin P.N, Fin (len' j + 1)), p' x.1 x.2 = u := by
    intro ⟨u, huv⟩
    obtain ⟨⟨j, i⟩, hji, huniq⟩ := P.cover u
    have hlt : i.val < len' j + 1 := by
      by_cases h : j = j₂
      · subst h
        have hne_last : i ≠ Fin.last (P.len j) := by
          intro hlast
          apply huv
          rw [← hji, hlast]
          rfl
        have hval_ne : i.val ≠ P.len j := fun hv => hne_last (Fin.ext hv)
        have hislt := i.isLt
        simp only [len', if_pos rfl]
        omega
      · simp only [len', if_neg h]
        exact i.isLt
    let idx0 : Fin (len' j + 1) := ⟨i.val, hlt⟩
    refine ⟨⟨j, idx0⟩, Subtype.ext (by simpa [p', idx0] using hji), ?_⟩
    rintro ⟨j', idx'⟩ hjx
    have hval_eq : P.p j' ⟨idx'.val, _⟩ = u := congrArg Subtype.val hjx
    have hpair : (⟨j', ⟨idx'.val, _⟩⟩ : Σ k : Fin P.N, Fin (P.len k + 1)) = ⟨j, i⟩ :=
      huniq ⟨j', ⟨idx'.val, _⟩⟩ hval_eq
    have hjj' : j' = j := congrArg Sigma.fst hpair
    subst hjj'
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    exact congrArg (fun z : Σ k : Fin P.N, Fin (P.len k + 1) => z.2.val) hpair
  let P' : PathPartition D' := ⟨P.N, len', p', hp'_path, hp'_cover⟩
  refine ⟨P', fun j => ?_⟩
  by_cases h : j = j₂
  · refine Or.inr ?_
    change P.p j ⟨len' j, _⟩ = P.p j₂ ⟨l, by omega⟩
    have hlen_eq : len' j = l := by simp [len', h]
    have haux : ∀ (a b : Fin P.N) (hab : a = b) (ia : Fin (P.len a + 1)) (ib : Fin (P.len b + 1)),
        ia.val = ib.val → P.p a ia = P.p b ib := by
      intro a b hab ia ib hval
      subst hab
      congr 1
      exact Fin.ext hval
    exact haux j j₂ h _ _ hlen_eq
  · refine Or.inl ?_
    rw [PathPartition.mem_ends_iff]
    refine ⟨j, ?_⟩
    change P.p j (Fin.last (P.len j)) = P.p j ⟨len' j, _⟩
    congr 1
    exact Fin.ext (by simp [len', h])

/-- Strong Gallai-Milgram Theorem: for any finite loopless digraph `D` and any path partition `P`
of `V`, there exist a path partition `Q` of `V` and an independent set `S` of `D` with
`Q.N ≤ S.card` and `Q.ends ⊆ P.ends`. -/
private lemma gallai_milgram_strong :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V),
      Fintype.card V = n → (∀ v : V, ¬ D.Adj v v) →
      ∀ (N : ℕ) (P : PathPartition D), P.N = N →
        ∃ (Q : PathPartition D) (S : Finset V),
          (∀ u ∈ S, ∀ v ∈ S, ¬ D.Adj u v) ∧ Q.N ≤ S.card ∧ Q.ends ⊆ P.ends := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihV =>
    intro V _ _ D hcard hloop N
    induction N using Nat.strong_induction_on with
    | h N ihN =>
      intro P hPN
      by_cases hindep : ∀ u ∈ P.ends, ∀ v ∈ P.ends, ¬ D.Adj u v
      · refine ⟨P, P.ends, hindep, ?_, Finset.Subset.refl _⟩
        rw [P.card_ends]
      · push Not at hindep
        rcases hindep with ⟨u, hu, v, hv, hadj⟩
        rw [P.mem_ends_iff] at hu hv
        rcases hu with ⟨j₁, rfl⟩
        rcases hv with ⟨j₂, rfl⟩
        have hjne : j₁ ≠ j₂ := by
          intro heq
          subst heq
          exact hloop _ hadj
        cases hlen2 : P.len j₂ with
        | zero =>
          obtain ⟨P_new, hN_new, hends_new⟩ := mergeSingleton P hjne hlen2 hadj
          have hlt : P_new.N < N := by omega
          obtain ⟨Q, S, hSind, hQS, hQends⟩ := ihN P_new.N hlt P_new rfl
          exact ⟨Q, S, hSind, hQS, hQends.trans hends_new⟩
        | succ l =>
          let v₀ : V := P.endVertex j₂
          let V' := {x : V // x ≠ v₀}
          let D' : Digraph V' := Digraph.mk (fun a b => D.Adj a.1 b.1)
          have hcard' : Fintype.card V' < n := by
            have h1 : Fintype.card V' = Fintype.card V - 1 := by
              have hcompl := Fintype.card_subtype_compl (p := fun x : V => x = v₀)
              have huniq : Fintype.card {x : V // x = v₀} = 1 := Fintype.card_unique
              change Fintype.card {x : V // ¬ x = v₀} = Fintype.card V - 1
              omega
            have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
            omega
          obtain ⟨P', hP'ends⟩ := truncateLast P j₂ hlen2
          obtain ⟨Q', S', hS'ind, hQ'S', hQ'ends⟩ :=
            ihV (Fintype.card V') hcard' V' D' rfl (fun x => hloop x.1) P'.N P' rfl
          let v' : V := P.p j₂ ⟨l, by omega⟩
          have hv'_adj : D.Adj v' v₀ := by
            have hadj' := (P.isPath j₂).2 ⟨l, by omega⟩
            have h1 : (⟨l, by omega⟩ : Fin (P.len j₂)).castSucc = (⟨l, by omega⟩ : Fin (P.len j₂ + 1)) := rfl
            have h2 : (⟨l, by omega⟩ : Fin (P.len j₂)).succ = Fin.last (P.len j₂) :=
              Fin.ext (by simp [hlen2])
            rw [h1, h2] at hadj'
            exact hadj'
          have hQ'_in_ends : ∀ j : Fin Q'.N, (Q'.endVertex j).1 ∈ P.ends ∨ (Q'.endVertex j).1 = v' := by
            intro j
            have hmem : Q'.endVertex j ∈ P'.ends :=
              hQ'ends (by rw [PathPartition.mem_ends_iff]; exact ⟨j, rfl⟩)
            rw [PathPartition.mem_ends_iff] at hmem
            rcases hmem with ⟨k, hk⟩
            have hval : (Q'.endVertex j).1 = (P'.endVertex k).1 := congrArg Subtype.val hk.symm
            rw [hval]
            exact hP'ends k
          let S : Finset V := S'.image Subtype.val
          have hSind : ∀ x ∈ S, ∀ y ∈ S, ¬ D.Adj x y := by
            intro x hx y hy
            rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
            rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
            exact hS'ind x' hx' y' hy'
          have hScard : S.card = S'.card := Finset.card_image_of_injective S' Subtype.val_injective
          by_cases hv'_hit : ∃ k : Fin Q'.N, (Q'.endVertex k).1 = v'
          · rcases hv'_hit with ⟨k, hk⟩
            obtain ⟨Q, hQN, hQends⟩ := extendPartition v₀ Q' k (hk.symm ▸ hv'_adj)
            refine ⟨Q, S, hSind, by omega, ?_⟩
            intro y hy
            rcases hQends y hy with rfl | ⟨j, hjk, rfl⟩
            · rw [PathPartition.mem_ends_iff]; exact ⟨j₂, rfl⟩
            · rcases hQ'_in_ends j with hmem | hvv
              · exact hmem
              · exact absurd (Q'.endVertex_injective (Subtype.ext (hvv.trans hk.symm))) hjk
          · push Not at hv'_hit
            by_cases hu_hit : ∃ k : Fin Q'.N, (Q'.endVertex k).1 = P.endVertex j₁
            · rcases hu_hit with ⟨k, hk⟩
              obtain ⟨Q, hQN, hQends⟩ := extendPartition v₀ Q' k (hk.symm ▸ hadj)
              refine ⟨Q, S, hSind, by omega, ?_⟩
              intro y hy
              rcases hQends y hy with rfl | ⟨j, _, rfl⟩
              · rw [PathPartition.mem_ends_iff]; exact ⟨j₂, rfl⟩
              · exact (hQ'_in_ends j).resolve_right (hv'_hit j)
            · push Not at hu_hit
              have hsub : Q'.ends.image Subtype.val ⊆ (P.ends.erase (P.endVertex j₁)).erase v₀ := by
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
                rw [PathPartition.mem_ends_iff] at hy'
                rcases hy' with ⟨j, rfl⟩
                refine Finset.mem_erase.mpr ⟨(Q'.endVertex j).2, Finset.mem_erase.mpr ⟨hu_hit j, ?_⟩⟩
                exact (hQ'_in_ends j).resolve_right (hv'_hit j)
              have hcard_le : Q'.N ≤ N - 2 := by
                have h1 : (Q'.ends.image Subtype.val).card = Q'.N := by
                  rw [Finset.card_image_of_injective _ Subtype.val_injective, Q'.card_ends]
                have hmem1 : P.endVertex j₁ ∈ P.ends := by rw [PathPartition.mem_ends_iff]; exact ⟨j₁, rfl⟩
                have hmem2 : v₀ ∈ P.ends.erase (P.endVertex j₁) := by
                  refine Finset.mem_erase.mpr ⟨?_, ?_⟩
                  · intro heq; exact hjne (P.endVertex_injective heq.symm)
                  · rw [PathPartition.mem_ends_iff]; exact ⟨j₂, rfl⟩
                have h2 : ((P.ends.erase (P.endVertex j₁)).erase v₀).card = N - 2 := by
                  rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, P.card_ends, hPN]
                  omega
                have h3 := Finset.card_le_card hsub
                omega
              have hN2 : 2 ≤ N := by
                have hne_ends : P.endVertex j₁ ≠ P.endVertex j₂ :=
                  fun h => hjne (P.endVertex_injective h)
                have hsub2 : ({P.endVertex j₁, P.endVertex j₂} : Finset V) ⊆ P.ends := by
                  intro y hy
                  rcases Finset.mem_insert.mp hy with rfl | hy2
                  · rw [PathPartition.mem_ends_iff]; exact ⟨j₁, rfl⟩
                  · rw [Finset.mem_singleton.mp hy2, PathPartition.mem_ends_iff]; exact ⟨j₂, rfl⟩
                have hc2 : ({P.endVertex j₁, P.endVertex j₂} : Finset V).card = 2 :=
                  Finset.card_pair hne_ends
                have := Finset.card_le_card hsub2
                rw [P.card_ends, hPN, hc2] at this
                exact this
              obtain ⟨P_new, hPN_new, hP_new_ends⟩ := addSingleton v₀ Q'
              have hlt : P_new.N < N := by omega
              have hP_new_sub : P_new.ends ⊆ P.ends := by
                intro y hy
                rcases hP_new_ends y hy with rfl | ⟨j, rfl⟩
                · rw [PathPartition.mem_ends_iff]; exact ⟨j₂, rfl⟩
                · exact (hQ'_in_ends j).resolve_right (hv'_hit j)
              obtain ⟨Q, S_fin, hS_ind, hQS_fin, hQ_ends⟩ := ihN P_new.N hlt P_new rfl
              exact ⟨Q, S_fin, hS_ind, hQS_fin, hQ_ends.trans hP_new_sub⟩

end GallaiMilgramH1

theorem OMA.solution : OMA.R_opg_linial_berge_path_partition_duality_R1.H1 := by
  intro V _ D hloop _ _ _
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let P0 : GallaiMilgramH1.PathPartition D :=
    { N := Fintype.card V
      len := fun _ => 0
      p := fun j _ => e.symm j
      isPath := fun _ =>
        ⟨fun a b _ => Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega),
         fun i => Fin.elim0 i⟩
      cover := fun v =>
        ⟨⟨e v, 0⟩, e.symm_apply_apply v, by
          rintro ⟨j, idx⟩ hj
          have hjeq : j = e v := by
            calc j = e (e.symm j) := (e.apply_symm_apply j).symm
              _ = e v := congrArg e hj
          have hidxeq : idx = 0 := Fin.ext (by have := idx.isLt; change idx.val = 0; omega)
          exact Sigma.ext hjeq (heq_of_eq hidxeq)⟩ }
  obtain ⟨Q, S, hSind, hQS, _⟩ :=
    GallaiMilgramH1.gallai_milgram_strong (Fintype.card V) V D rfl hloop P0.N P0 rfl
  exact ⟨Q.N, Q.len, Q.p, Q.isPath, Q.cover, S, hSind, hQS⟩
