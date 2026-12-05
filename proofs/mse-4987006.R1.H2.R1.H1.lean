import OMAReductions.R_mse_4987006_R1_H2_R1

/-!
# Proof of `mse-4987006.R1.H2.R1.H1`

Every `(r, 4)`-cage `G` on `Fin n` with `r ≥ 3` is Hamiltonian:
1. The balanced complete bipartite graph `K_{r, r}` on `Fin (2 * r)` is `r`-regular and has
   extended girth `4` (it is bipartite so every cycle has even length `≥ 4`, and `0-r-1-(r+1)-0`
   is a `4`-cycle). By cage minimality, `n ≤ 2 * r`.
2. Since `G.egirth = 4`, `G` has a cycle (hence an edge `u ~ v`) and is triangle-free.
   Thus `N(u)` and `N(v)` are disjoint independent sets of size `r`, forcing `n = 2 * r`,
   `N(u) ∪ N(v) = univ`, and every vertex in `N(u)` to be adjacent to every vertex in `N(v)`.
3. Mapping the explicit alternating Hamiltonian cycle of `K_{r, r}` along the bijection
   identifying the two parts with `N(u)` and `N(v)` yields a Hamiltonian cycle in `G`.
-/

namespace OMA.Proof_mse_4987006_R1_H2_R1_H1

open SimpleGraph OMA.S_mse_4987006

/-- Balanced complete bipartite graph `K_{r, r}` on `Fin (2 * r)`. -/
private def krr (r : ℕ) : SimpleGraph (Fin (2 * r)) where
  Adj i j := (i.val < r ∧ r ≤ j.val) ∨ (r ≤ i.val ∧ j.val < r)
  symm := ⟨fun _ _ h => by rcases h with h | h <;> [exact Or.inr ⟨h.2, h.1⟩; exact Or.inl ⟨h.2, h.1⟩]⟩
  loopless := ⟨fun i h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private lemma krr_adj_iff {r : ℕ} {i j : Fin (2 * r)} :
    (krr r).Adj i j ↔ (i.val < r ∧ r ≤ j.val) ∨ (r ≤ i.val ∧ j.val < r) := Iff.rfl

private instance (r : ℕ) : DecidableRel (krr r).Adj := fun i j => by
  unfold krr
  infer_instance

private lemma krr_regular (r : ℕ) : (krr r).IsRegularOfDegree r := by
  intro i
  rw [SimpleGraph.degree]
  have hnb : (krr r).neighborFinset i = Finset.univ.filter (fun j : Fin (2 * r) => (krr r).Adj i j) := by
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  rw [hnb]
  by_cases hi : i.val < r
  · have hfilt : Finset.univ.filter (fun j : Fin (2 * r) => (krr r).Adj i j) =
        Finset.univ.filter (fun j : Fin (2 * r) => r ≤ j.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, krr_adj_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega
      · intro h; exact Or.inl ⟨hi, h⟩
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun j : Fin (2 * r) => r ≤ j.val)).card =
        (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val - r, by
        have h1 := (Finset.mem_filter.mp hj).2
        omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hval := congrArg Fin.val hab
        dsimp at hval
        ext; omega
      · intro k _
        refine ⟨⟨r + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        ext; simp
    simpa using hcard
  · have hfilt : Finset.univ.filter (fun j : Fin (2 * r) => (krr r).Adj i j) =
        Finset.univ.filter (fun j : Fin (2 * r) => j.val < r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, krr_adj_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega
      · intro h; exact Or.inr ⟨by omega, h⟩
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun j : Fin (2 * r) => j.val < r)).card =
        (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        have hval := congrArg Fin.val hab
        ext; exact hval
      · intro k _
        refine ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, ?_⟩
        ext; rfl
    simpa using hcard

private lemma krr_walk_parity {r : ℕ} {a b : Fin (2 * r)} (w : (krr r).Walk a b) :
    (a.val < r ↔ b.val < r) ↔ Even w.length := by
  induction w with
  | nil => simp
  | @cons u v c huv p ih =>
    simp only [Walk.length_cons, Nat.even_add_one]
    have hflip : ¬ (u.val < r ↔ v.val < r) := by
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    tauto

private lemma krr_egirth (r : ℕ) (hr : 2 ≤ r) : (krr r).egirth = 4 := by
  apply le_antisymm
  · let v0 : Fin (2 * r) := ⟨0, by omega⟩
    let v1 : Fin (2 * r) := ⟨r, by omega⟩
    let v2 : Fin (2 * r) := ⟨1, by omega⟩
    let v3 : Fin (2 * r) := ⟨r + 1, by omega⟩
    have h01 : (krr r).Adj v0 v1 := Or.inl ⟨by dsimp [v0]; omega, by dsimp [v1]; omega⟩
    have h12 : (krr r).Adj v1 v2 := Or.inr ⟨by dsimp [v1]; omega, by dsimp [v2]; omega⟩
    have h23 : (krr r).Adj v2 v3 := Or.inl ⟨by dsimp [v2]; omega, by dsimp [v3]; omega⟩
    have h30 : (krr r).Adj v3 v0 := Or.inr ⟨by dsimp [v3]; omega, by dsimp [v0]; omega⟩
    let p : (krr r).Walk v1 v0 :=
      Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil))
    have hp_path : p.IsPath := by
      rw [Walk.isPath_def]
      simp only [p, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rintro (h | h | h) <;> (have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)
      · rintro (h | h) <;> (have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)
      · intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega
    have hnot : s(v0, v1) ∉ p.edges := by
      simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)) <;>
        (have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega)
    have hcyc : (Walk.cons h01 p).IsCycle := (Walk.cons_isCycle_iff p h01).mpr ⟨hp_path, hnot⟩
    have hle := SimpleGraph.egirth_le_length hcyc
    simpa [p] using hle
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hev : Even w.length := (krr_walk_parity w).mp Iff.rfl
    rcases hev with ⟨k, hk⟩
    have h4 : 4 ≤ w.length := by omega
    exact_mod_cast h4

/-- Alternating path in `krr r` from `k` through `r + k, k + 1, ..., r - 1, 2 * r - 1`. -/
private def krrPath (r : ℕ) (hr : 1 ≤ r) :
    (d : ℕ) → (hd : d < r) → (krr r).Walk ⟨r - 1 - d, by omega⟩ ⟨2 * r - 1, by omega⟩
  | 0, _ =>
    Walk.cons (krr_adj_iff.mpr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)) Walk.nil
  | d + 1, hd =>
    let a : Fin (2 * r) := ⟨r - 1 - (d + 1), by omega⟩
    let b : Fin (2 * r) := ⟨2 * r - 1 - (d + 1), by omega⟩
    let c : Fin (2 * r) := ⟨r - 1 - d, by omega⟩
    have hab : (krr r).Adj a b := krr_adj_iff.mpr (Or.inl ⟨by dsimp [a]; omega, by dsimp [b]; omega⟩)
    have hbc : (krr r).Adj b c := krr_adj_iff.mpr (Or.inr ⟨by dsimp [b]; omega, by dsimp [c]; omega⟩)
    Walk.cons hab (Walk.cons hbc (krrPath r hr d (by omega)))

private lemma krrPath_mem_support {r : ℕ} (hr : 1 ≤ r) (d : ℕ) (hd : d < r) (x : Fin (2 * r)) :
    x ∈ (krrPath r hr d hd).support ↔
      (r - 1 - d ≤ x.val ∧ x.val < r) ∨ (2 * r - 1 - d ≤ x.val ∧ x.val < 2 * r) := by
  induction d with
  | zero =>
    simp only [krrPath, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · rintro (rfl | rfl) <;> dsimp <;> omega
    · intro h
      have hval : x.val = r - 1 ∨ x.val = 2 * r - 1 := by omega
      rcases hval with h1 | h2
      · left; ext; exact h1
      · right; ext; exact h2
  | succ d ih =>
    simp only [krrPath, Walk.support_cons, List.mem_cons]
    rw [ih (by omega)]
    constructor
    · rintro (rfl | rfl | h)
      · left; dsimp; omega
      · right; dsimp; omega
      · rcases h with h | h <;> [left; right] <;> omega
    · intro h
      by_cases hx1 : x.val = r - 1 - (d + 1)
      · left; ext; exact hx1
      · by_cases hx2 : x.val = 2 * r - 1 - (d + 1)
        · right; left; ext; exact hx2
        · right; right; rcases h with h | h <;> [left; right] <;> omega

private lemma krrPath_isPath {r : ℕ} (hr : 1 ≤ r) (d : ℕ) (hd : d < r) :
    (krrPath r hr d hd).IsPath := by
  induction d with
  | zero =>
    rw [Walk.isPath_def]
    simp only [krrPath, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  | succ d ih =>
    have ih' := ih (by omega)
    rw [Walk.isPath_def] at ih' ⊢
    simp only [krrPath, Walk.support_cons, List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, ih'⟩
    · rintro (h | h)
      · have := congrArg Fin.val h; dsimp at this; omega
      · have hm := (krrPath_mem_support hr d (by omega) _).mp h
        dsimp at hm; omega
    · intro h
      have hm := (krrPath_mem_support hr d (by omega) _).mp h
      dsimp at hm; omega

private lemma krrPath_length {r : ℕ} (hr : 1 ≤ r) (d : ℕ) (hd : d < r) :
    (krrPath r hr d hd).length = 2 * d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [krrPath, Walk.length_cons, ih (by omega)]
    omega

private lemma krr_isHamiltonianCycle (r : ℕ) (hr : 2 ≤ r) :
    ∃ a : Fin (2 * r), ∃ c : (krr r).Walk a a, c.IsHamiltonianCycle := by
  have hr1 : 1 ≤ r := by omega
  let p0 := krrPath r hr1 (r - 1) (by omega)
  have hstart : (⟨r - 1 - (r - 1), by omega⟩ : Fin (2 * r)) = ⟨0, by omega⟩ := by
    ext; dsimp; omega
  let p : (krr r).Walk ⟨0, by omega⟩ ⟨2 * r - 1, by omega⟩ := p0.copy hstart rfl
  have hp_path : p.IsPath := (Walk.isPath_copy _ _ _).mpr (krrPath_isPath hr1 (r - 1) (by omega))
  have hp_len : p.length = 2 * r - 1 := by
    rw [Walk.length_copy, krrPath_length hr1 (r - 1) (by omega)]
    omega
  have hp_ham : p.IsHamiltonian := by
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    exact ⟨hp_path, by simp [hp_len]⟩
  have hback : (krr r).Adj ⟨2 * r - 1, by omega⟩ ⟨0, by omega⟩ :=
    krr_adj_iff.mpr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
  let c : (krr r).Walk ⟨2 * r - 1, by omega⟩ ⟨2 * r - 1, by omega⟩ := Walk.cons hback p
  have hnot_edge : s(⟨2 * r - 1, by omega⟩, ⟨0, by omega⟩) ∉ p.edges := by
    intro hmem
    rw [Walk.edges_copy] at hmem
    have hno_edge_gen : ∀ (d : ℕ) (hd : d < r),
        s(⟨2 * r - 1, by omega⟩, ⟨0, by omega⟩) ∉ (krrPath r hr1 d hd).edges := by
      intro d hd
      induction d with
      | zero =>
        simp only [krrPath, Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff]
        rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;>
          (have := congrArg Fin.val h2; dsimp at *; omega)
      | succ d ih =>
        simp only [krrPath, Walk.edges_cons, List.mem_cons, Sym2.eq_iff]
        rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) | hrest)
        · have := congrArg Fin.val h1; dsimp at this; omega
        · have := congrArg Fin.val h1; dsimp at this; omega
        · have := congrArg Fin.val h1; dsimp at this; omega
        · have := congrArg Fin.val h2; dsimp at this; omega
        · exact ih (by omega) hrest
    exact hno_edge_gen (r - 1) (by omega) hmem
  have hc_cyc : c.IsCycle := (Walk.cons_isCycle_iff p hback).mpr ⟨hp_path, hnot_edge⟩
  exact ⟨⟨2 * r - 1, by omega⟩, c, ⟨hc_cyc, fun v => by simpa [c] using hp_ham v⟩⟩

private lemma no_triangle_of_egirth_four {n : ℕ} {G : SimpleGraph (Fin n)}
    (hg : G.egirth = 4) {a b c : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    False := by
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hca_ne : c ≠ a := hca.ne
  let p : G.Walk b a := Walk.cons hbc (Walk.cons hca Walk.nil)
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def]
    simp only [p, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨fun h => h.elim hbc_ne hab_ne.symm, hca_ne⟩
  have hnot : s(a, b) ∉ p.edges := by
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩))
    · exact hab_ne h1
    · exact hca_ne.symm h1
    · exact hca_ne.symm h1
    · exact hbc_ne h2
  have hcyc : (Walk.cons hab p).IsCycle := (Walk.cons_isCycle_iff p hab).mpr ⟨hp_path, hnot⟩
  have hle : G.egirth ≤ 3 := by
    simpa [p] using SimpleGraph.egirth_le_length hcyc
  rw [hg] at hle
  exact absurd hle (by decide)

end OMA.Proof_mse_4987006_R1_H2_R1_H1

open SimpleGraph OMA.S_mse_4987006 OMA.Proof_mse_4987006_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4987006_R1_H2_R1.H1 := by
  classical
  intro r n hr G hG
  rcases hG with ⟨hreg, hgirth, hmin⟩
  -- Step 1: n ≤ 2 * r since krr r is r-regular of girth 4
  have hn_le : n ≤ 2 * r := by
    by_contra hlt
    push Not at hlt
    exact hmin (2 * r) hlt (krr r) ⟨by convert krr_regular r, krr_egirth r (by omega)⟩
  -- Step 2: G has a cycle (since egirth = 4 ≠ ⊤), hence an edge u ~ v
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    have := hacyc.egirth_eq_top
    rw [hgirth] at this
    exact absurd this (by decide)
  obtain ⟨a0, w0, hw0, _⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot_acyc
  have hedge : ∃ u v : Fin n, G.Adj u v := by
    cases w0 with
    | nil => exact absurd rfl hw0.ne_nil
    | @cons _ b _ hab _ => exact ⟨a0, b, hab⟩
  obtain ⟨u, v, huv⟩ := hedge
  -- Step 3: N(u) and N(v) are disjoint of cardinality r
  let A : Finset (Fin n) := G.neighborFinset u
  let B : Finset (Fin n) := G.neighborFinset v
  have hA_card : A.card = r := hreg u
  have hB_card : B.card = r := hreg v
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact no_triangle_of_egirth_four hgirth huv
      ((G.mem_neighborFinset v w).mp hwB) ((G.mem_neighborFinset u w).mp hwA).symm
  have hunion_card : (A ∪ B).card = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
    omega
  have hn_eq : n = 2 * r := by
    have hle : (A ∪ B).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    simp only [hunion_card, Fintype.card_fin] at hle
    omega
  have hunion_univ : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hunion_card, Fintype.card_fin, hn_eq]
  -- Step 4: A and B are independent sets, so every a ∈ A is adjacent to every b ∈ B
  have hA_indep : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂ := fun a₁ h1 a₂ h2 hadj =>
    no_triangle_of_egirth_four hgirth
      ((G.mem_neighborFinset u a₁).mp h1) hadj ((G.mem_neighborFinset u a₂).mp h2).symm
  have hcross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro a ha b hb
    have hsub : G.neighborFinset a ⊆ B := by
      intro x hx
      have hx_mem : x ∈ A ∪ B := hunion_univ ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hx_mem with hxA | hxB
      · exact False.elim (hA_indep a ha x hxA ((G.mem_neighborFinset a x).mp hx))
      · exact hxB
    have heq : G.neighborFinset a = B :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hB_card]; exact (hreg a).ge)
    exact (G.mem_neighborFinset a b).mp (heq ▸ hb)
  -- Step 5: Bijection Fin (2 * r) ≃ Fin n sending krr r into G
  let eA : Fin r ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_card])).symm
  let eB : Fin r ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB_card])).symm
  let fFun : Fin (2 * r) → Fin n := fun i =>
    if h : i.val < r then (eA ⟨i.val, h⟩).val else (eB ⟨i.val - r, by omega⟩).val
  have hf_memA : ∀ i : Fin (2 * r), i.val < r → fFun i ∈ A := fun i h => by
    simp only [fFun, dif_pos h]; exact (eA ⟨i.val, h⟩).property
  have hf_memB : ∀ i : Fin (2 * r), ¬ i.val < r → fFun i ∈ B := fun i h => by
    simp only [fFun, dif_neg h]; exact (eB ⟨i.val - r, by omega⟩).property
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · simp only [fFun, dif_pos hi, dif_pos hj] at hij
      have hsub : eA ⟨i.val, hi⟩ = eA ⟨j.val, hj⟩ := Subtype.ext hij
      have hidx := congrArg Fin.val (eA.injective hsub)
      ext; exact hidx
    · exact False.elim (Finset.disjoint_left.mp hdisj (hf_memA i hi) (hij ▸ hf_memB j hj))
    · exact False.elim (Finset.disjoint_left.mp hdisj (hij ▸ hf_memA j hj) (hf_memB i hi))
    · simp only [fFun, dif_neg hi, dif_neg hj] at hij
      have hsub : eB ⟨i.val - r, by omega⟩ = eB ⟨j.val - r, by omega⟩ := Subtype.ext hij
      have hidx := congrArg Fin.val (eB.injective hsub)
      dsimp at hidx
      ext; omega
  have hf_bij : Function.Bijective fFun := by
    have hcard : Fintype.card (Fin (2 * r)) = Fintype.card (Fin n) := by simp [hn_eq]
    exact ⟨hf_inj, (Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hf_inj, hcard⟩ |>.2⟩
  let fHom : krr r →g G :=
    { toFun := fFun
      map_rel' := by
        intro i j hij
        rcases krr_adj_iff.mp hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact hcross _ (hf_memA i hi) _ (hf_memB j (by omega))
        · exact (hcross _ (hf_memA j hj) _ (hf_memB i (by omega))).symm }
  -- Step 6: Map the Hamiltonian cycle of krr r into G
  intro _
  obtain ⟨a, c, hc⟩ := krr_isHamiltonianCycle r (by omega)
  exact ⟨fHom a, c.map fHom, hc.map hf_bij⟩
