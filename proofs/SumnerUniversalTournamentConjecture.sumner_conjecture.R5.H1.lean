import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5

/-!
# Existence of local median orders in finite tournaments

Proves `OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5.H1` (Havet–Thomassé 2000,
property (M2)): every finite nonempty tournament admits an ordering `σ` of its vertices in which
for all `i < j < |V|`, `σ i` beats at least half of `σ ((i, j])` and is beaten by at least half
of `σ ([i, j))` at the right endpoint `σ j`.

Proof: choose an ordering `e : Fin n ≃ V` maximizing the number of forward arcs
`fwdScore G e = #{(p, q) : Fin n × Fin n | p < q ∧ G.Adj (e p) (e q)}`. Moving `e i` right
past `(i, j]` to position `j` preserves the relative order of all pairs not of the form `(i, k)`
with `k ∈ (i, j]`, while reversing each such pair; maximality gives the first half-density bound.
Applying the same lemma to the reversed tournament and reversed ordering `e ∘ Fin.rev`
(which has the exact same forward-arc count) yields the second bound.
-/

open Finset SumnerUniversalTournamentConjecture

namespace LocalMedianProof

private def fwdSet {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (e : Fin (Fintype.card V) ≃ V) : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj (e p.1) (e p.2))

private def fwdScore {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (e : Fin (Fintype.card V) ≃ V) : ℕ :=
  (fwdSet G e).card

private def rotL {n : ℕ} (i j : ℕ) (hij : i < j) (hj : j < n) : Equiv.Perm (Fin n) where
  toFun k :=
    if h1 : i ≤ k.val ∧ k.val < j then ⟨k.val + 1, by omega⟩
    else if h2 : k.val = j then ⟨i, by omega⟩
    else k
  invFun k :=
    if h1 : k.val = i then ⟨j, by omega⟩
    else if h2 : i < k.val ∧ k.val ≤ j then ⟨k.val - 1, by omega⟩
    else k
  left_inv k := by
    ext
    dsimp only
    split_ifs <;> simp_all <;> omega
  right_inv k := by
    ext
    by_cases h1 : k.val = i
    · simp only [dif_pos h1]
      have hn : ¬ (i ≤ j ∧ j < j) := by omega
      simp only [dif_neg hn, ↓reduceDIte]
      exact h1.symm
    · by_cases h2 : i < k.val ∧ k.val ≤ j
      · simp only [dif_neg h1, dif_pos h2]
        have hp : i ≤ k.val - 1 ∧ k.val - 1 < j := by omega
        simp only [dif_pos hp]
        omega
      · simp only [dif_neg h1, dif_neg h2]
        have hn1 : ¬ (i ≤ k.val ∧ k.val < j) := by omega
        have hn2 : k.val ≠ j := by omega
        simp only [dif_neg hn1, dif_neg hn2]

private lemma rotL_val {n : ℕ} {i j : ℕ} (hij : i < j) (hj : j < n) (k : Fin n) :
    (rotL i j hij hj k).val =
      if i ≤ k.val ∧ k.val < j then k.val + 1
      else if k.val = j then i
      else k.val := by
  dsimp only [rotL, Equiv.coe_fn_mk]
  split_ifs <;> rfl

private lemma rotL_symm_val {n : ℕ} {i j : ℕ} (hij : i < j) (hj : j < n) (k : Fin n) :
    ((rotL i j hij hj).symm k).val =
      if k.val = i then j
      else if i < k.val ∧ k.val ≤ j then k.val - 1
      else k.val := by
  dsimp only [rotL, Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

private lemma rotL_val_lt {n : ℕ} {i j : ℕ} (hij : i < j) (hj : j < n)
    (a b : Fin n) (hnot : ¬ (a.val = i ∧ i < b.val ∧ b.val ≤ j))
    (hnot' : ¬ (b.val = i ∧ i < a.val ∧ a.val ≤ j)) :
    (rotL i j hij hj).symm a < (rotL i j hij hj).symm b ↔ a < b := by
  simp only [Fin.lt_def, rotL_symm_val]
  split_ifs <;> omega

private lemma max_left_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (e : Fin (Fintype.card V) ≃ V) (hmax : ∀ e' : Fin (Fintype.card V) ≃ V, fwdScore G e' ≤ fwdScore G e)
    (i j : ℕ) (hij : i < j) (hj : j < Fintype.card V) :
    j - i ≤ 2 * #((Ioc i j).filter (fun k =>
      ∃ hk : k < Fintype.card V, G.Adj (e ⟨i, by omega⟩) (e ⟨k, hk⟩))) := by
  let n := Fintype.card V
  let ρ : Equiv.Perm (Fin n) := rotL i j hij hj
  let e' : Fin n ≃ V := ρ.trans e
  have hle : (fwdSet G e').card ≤ (fwdSet G e).card := hmax e'
  let P : Fin n × Fin n → Prop := fun p => p.1.val = i ∧ i < p.2.val ∧ p.2.val ≤ j
  let Q : Fin n × Fin n → Prop := fun q => i ≤ q.1.val ∧ q.1.val < j ∧ q.2.val = j
  let S_same := (fwdSet G e).filter (fun p => ¬ P p)
  let S_flip := (fwdSet G e).filter P
  let S'_same := (fwdSet G e').filter (fun q => ¬ Q q)
  let S'_flip := (fwdSet G e').filter Q
  have hS : (fwdSet G e).card = S_same.card + S_flip.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := fwdSet G e) P).symm
  have hS' : (fwdSet G e').card = S'_same.card + S'_flip.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := fwdSet G e') Q).symm
  have hsame : S_same.card = S'_same.card := by
    refine Finset.card_bij (fun p _ => (ρ.symm p.1, ρ.symm p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpf, hnP⟩ := hp
      rw [fwdSet, Finset.mem_filter] at hpf
      obtain ⟨_, hlt, hadj⟩ := hpf
      have hnot' : ¬ (p.2.val = i ∧ i < p.1.val ∧ p.1.val ≤ j) := by
        intro h; have : p.1.val < p.2.val := hlt; omega
      have hlt' : ρ.symm p.1 < ρ.symm p.2 :=
        (rotL_val_lt hij hj p.1 p.2 hnP hnot').mpr hlt
      have hadj' : G.Adj (e' (ρ.symm p.1)) (e' (ρ.symm p.2)) := by
        simpa [e'] using hadj
      have hnQ : ¬ Q (ρ.symm p.1, ρ.symm p.2) := by
        intro hQ
        dsimp only [Q] at hQ
        obtain ⟨h1, h2, h3⟩ := hQ
        have hq2 : p.2.val = i := by
          have := congrArg Fin.val (ρ.apply_symm_apply p.2)
          rw [rotL_val] at this
          split_ifs at this <;> omega
        have hq1 : i < p.1.val ∧ p.1.val ≤ j := by
          have := congrArg Fin.val (ρ.apply_symm_apply p.1)
          rw [rotL_val] at this
          split_ifs at this <;> omega
        exact hnot' ⟨hq2, hq1.1, hq1.2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hadj'⟩, hnQ⟩
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := ρ.symm.injective (congrArg Prod.fst heq)
      have h2 : p₁.2 = p₂.2 := ρ.symm.injective (congrArg Prod.snd heq)
      exact Prod.ext h1 h2
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqf, hnQ⟩ := hq
      rw [fwdSet, Finset.mem_filter] at hqf
      obtain ⟨_, hlt, hadj⟩ := hqf
      refine ⟨(ρ q.1, ρ q.2), ?_, by simp⟩
      have hnotP : ¬ P (ρ q.1, ρ q.2) := by
        intro hP
        dsimp only [P] at hP
        obtain ⟨hp1, hp2l, hp2u⟩ := hP
        have hq1_val : q.1.val = j := by
          have := congrArg Fin.val (ρ.symm_apply_apply q.1)
          rw [rotL_symm_val] at this
          split_ifs at this <;> omega
        have hq2_val : q.2.val = (ρ q.2).val - 1 := by
          have := congrArg Fin.val (ρ.symm_apply_apply q.2)
          rw [rotL_symm_val] at this
          split_ifs at this <;> omega
        have : q.1.val < q.2.val := hlt
        omega
      have hnotP' : ¬ ((ρ q.2).val = i ∧ i < (ρ q.1).val ∧ (ρ q.1).val ≤ j) := by
        intro hP'
        obtain ⟨hp2, hp1l, hp1u⟩ := hP'
        have hq2_val : q.2.val = j := by
          have := congrArg Fin.val (ρ.symm_apply_apply q.2)
          rw [rotL_symm_val] at this
          split_ifs at this <;> omega
        have hq1_val : q.1.val = (ρ q.1).val - 1 := by
          have := congrArg Fin.val (ρ.symm_apply_apply q.1)
          rw [rotL_symm_val] at this
          split_ifs at this <;> omega
        exact hnQ ⟨by omega, by omega, hq2_val⟩
      have hlt' : ρ q.1 < ρ q.2 := by
        rw [← rotL_val_lt hij hj (ρ q.1) (ρ q.2) hnotP hnotP']
        simpa [ρ] using hlt
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hadj⟩, hnotP⟩
  let F := (Ioc i j).filter (fun k =>
    ∃ hk : k < Fintype.card V, G.Adj (e ⟨i, by omega⟩) (e ⟨k, hk⟩))
  let B := (Ioc i j).filter (fun k =>
    ∃ hk : k < Fintype.card V, G.Adj (e ⟨k, hk⟩) (e ⟨i, by omega⟩))
  have hF_card : S_flip.card = F.card := by
    refine Finset.card_bij (fun p _ => p.2.val) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hpf, hp1, hp2l, hp2u⟩ := hp
      rw [fwdSet, Finset.mem_filter] at hpf
      have hp1eq : p.1 = ⟨i, by omega⟩ := Fin.ext hp1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp2l, hp2u⟩, p.2.isLt, ?_⟩
      simpa [hp1eq] using hpf.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (Fin.ext (hp₁.2.1.trans hp₂.2.1.symm)) (Fin.ext heq)
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hkI, hkl, hadj⟩ := hk
      rw [Finset.mem_Ioc] at hkI
      refine ⟨(⟨i, by omega⟩, ⟨k, hkl⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkI.1, hadj⟩, rfl, hkI.1, hkI.2⟩
  have hB_card : S'_flip.card = B.card := by
    refine Finset.card_bij (fun q _ => q.1.val + 1) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqf, hq1l, hq1u, hq2⟩ := hq
      rw [fwdSet, Finset.mem_filter] at hqf
      have hρ1 : ρ q.1 = ⟨q.1.val + 1, by omega⟩ := by
        ext
        rw [rotL_val]
        dsimp only
        split_ifs <;> omega
      have hρ2 : ρ q.2 = ⟨i, by omega⟩ := by
        ext
        rw [rotL_val]
        dsimp only
        split_ifs <;> omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
      have hadj : G.Adj (e (ρ q.1)) (e (ρ q.2)) := hqf.2.2
      rwa [hρ1, hρ2] at hadj
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_filter] at hq₁ hq₂
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (hq₁.2.2.2.trans hq₂.2.2.2.symm))
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hkI, hkl, hadj⟩ := hk
      rw [Finset.mem_Ioc] at hkI
      let q : Fin n × Fin n := (⟨k - 1, by omega⟩, ⟨j, hj⟩)
      refine ⟨q, ?_, by dsimp [q]; omega⟩
      have hρ1 : ρ q.1 = ⟨k, hkl⟩ := by
        ext
        rw [rotL_val]
        dsimp only [q]
        split_ifs <;> omega
      have hρ2 : ρ q.2 = ⟨i, by omega⟩ := by
        ext
        rw [rotL_val]
        dsimp only [q]
        split_ifs <;> omega
      have hadj' : G.Adj (e' q.1) (e' q.2) := by
        change G.Adj (e (ρ q.1)) (e (ρ q.2))
        rw [hρ1, hρ2]
        exact hadj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k - 1 < j; omega, hadj'⟩,
          by change i ≤ k - 1; omega, by change k - 1 < j; omega, rfl⟩
  have hFB : F.card + B.card = j - i := by
    have hdisj : Disjoint F B := by
      refine Finset.disjoint_left.mpr fun k hkF hkB => ?_
      obtain ⟨_, h1, ha1⟩ := Finset.mem_filter.mp hkF
      obtain ⟨_, h2, ha2⟩ := Finset.mem_filter.mp hkB
      have hne : e ⟨i, by omega⟩ ≠ e ⟨k, h1⟩ := by
        intro h
        have hv : i = k := congrArg Fin.val (e.injective h)
        have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hkF).1).1
        omega
      exact (hG.2 _ _ hne).mp ha1 ha2
    have hunion : F ∪ B = Ioc i j := by
      ext k
      simp only [Finset.mem_union, F, B, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hk
        have hkl : k < Fintype.card V := by
          have := (Finset.mem_Ioc.mp hk).2
          omega
        have hne : e ⟨i, by omega⟩ ≠ e ⟨k, hkl⟩ := by
          intro h
          have hv : i = k := congrArg Fin.val (e.injective h)
          have hlt := (Finset.mem_Ioc.mp hk).1
          omega
        by_cases ha : G.Adj (e ⟨i, by omega⟩) (e ⟨k, hkl⟩)
        · exact Or.inl ⟨hk, hkl, ha⟩
        · exact Or.inr ⟨hk, hkl, not_not.mp ((hG.2 _ _ hne).not.mp ha)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Ioc]
  change j - i ≤ 2 * F.card
  omega

private lemma fwdScore_reverse {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (e : Fin (Fintype.card V) ≃ V) :
    let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
    fwdScore Grev (Fin.revPerm.trans e) = fwdScore G e := by
  intro Grev
  dsimp only [fwdScore, fwdSet]
  refine Finset.card_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hp.2.1, ?_⟩
    simpa [Grev, Fin.revPerm_apply] using hp.2.2
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (Fin.rev_injective (congrArg Prod.snd heq))
      (Fin.rev_injective (congrArg Prod.fst heq))
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(Fin.rev q.2, Fin.rev q.1), ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hq.2.1, ?_⟩
    simpa [Grev, Fin.revPerm_apply] using hq.2.2

end LocalMedianProof

theorem OMA.solution :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5.H1 := by
  intro V _ _ G _ hpos hG
  classical
  let n := Fintype.card V
  have hne : (Finset.univ : Finset (Fin n ≃ V)).Nonempty :=
    ⟨(Fintype.equivFin V).symm, Finset.mem_univ _⟩
  obtain ⟨e, _, hmax_mem⟩ :=
    Finset.exists_max_image Finset.univ (LocalMedianProof.fwdScore G) hne
  have hmax : ∀ e' : Fin n ≃ V, LocalMedianProof.fwdScore G e' ≤ LocalMedianProof.fwdScore G e :=
    fun e' => hmax_mem e' (Finset.mem_univ e')
  let v₀ : V := e ⟨0, hpos⟩
  let σ : ℕ → V := fun k => if h : k < n then e ⟨k, h⟩ else v₀
  refine ⟨σ, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a < n := ha
    have hb' : b < n := hb
    dsimp only [σ] at hab
    rw [dif_pos ha', dif_pos hb'] at hab
    exact congrArg Fin.val (e.injective hab)
  · intro i j hij hj
    constructor
    · have h1 := LocalMedianProof.max_left_bound G hG e hmax i j hij hj
      have hcard1 :
          #((Ioc i j).filter (fun k =>
            ∃ hk : k < Fintype.card V, G.Adj (e ⟨i, by omega⟩) (e ⟨k, hk⟩))) =
          #((Ioc i j).filter (fun k => G.Adj (σ i) (σ k))) := by
        refine Finset.card_bij (fun k _ => k) ?_ (fun _ _ _ _ h => h) ?_
        · intro k hk
          rw [Finset.mem_filter] at hk
          obtain ⟨hkI, hkl, hadj⟩ := hk
          refine Finset.mem_filter.mpr ⟨hkI, ?_⟩
          dsimp only [σ]
          rw [dif_pos (by omega), dif_pos hkl]
          exact hadj
        · intro k hk
          rw [Finset.mem_filter] at hk
          obtain ⟨hkI, hadj⟩ := hk
          have hkl : k < Fintype.card V := by
            have := (Finset.mem_Ioc.mp hkI).2; omega
          refine ⟨k, Finset.mem_filter.mpr ⟨hkI, hkl, ?_⟩, rfl⟩
          dsimp only [σ] at hadj
          rw [dif_pos (by omega), dif_pos hkl] at hadj
          exact hadj
      omega
    · let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
      have hGrev : Grev.IsTournament :=
        ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩
      let erev : Fin n ≃ V := Fin.revPerm.trans e
      have hmax_rev : ∀ e' : Fin n ≃ V,
          LocalMedianProof.fwdScore Grev e' ≤ LocalMedianProof.fwdScore Grev erev := by
        intro e'
        have h1 : LocalMedianProof.fwdScore Grev erev = LocalMedianProof.fwdScore G e :=
          LocalMedianProof.fwdScore_reverse G e
        have h2 : LocalMedianProof.fwdScore Grev e' =
            LocalMedianProof.fwdScore G (Fin.revPerm.trans e') := by
          have := LocalMedianProof.fwdScore_reverse G (Fin.revPerm.trans e')
          have heq : Fin.revPerm.trans (Fin.revPerm.trans e') = e' := by
            ext k
            simp [Fin.revPerm_apply]
          rw [heq] at this
          exact this
        rw [h1, h2]
        exact hmax _
      have h2 := LocalMedianProof.max_left_bound Grev hGrev erev hmax_rev
        (n - 1 - j) (n - 1 - i) (by omega) (by omega)
      have hsub : n - 1 - i - (n - 1 - j) = j - i := by omega
      rw [hsub] at h2
      have hcard :
          #((Ioc (n - 1 - j) (n - 1 - i)).filter (fun k =>
            ∃ hk : k < Fintype.card V, Grev.Adj (erev ⟨n - 1 - j, by omega⟩) (erev ⟨k, hk⟩))) =
          #((Ico i j).filter (fun k => G.Adj (σ k) (σ j))) := by
        refine Finset.card_bij (fun k _ => n - 1 - k) ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter] at hk
          obtain ⟨hkI, hkl, hadj⟩ := hk
          rw [Finset.mem_Ioc] at hkI
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          have h1 : erev ⟨n - 1 - j, by omega⟩ = e ⟨j, hj⟩ := by
            simp only [erev, Equiv.trans_apply, Fin.revPerm_apply]
            congr 1
            ext
            simp only [Fin.val_rev]
            omega
          have h2' : erev ⟨k, hkl⟩ = e ⟨n - 1 - k, by omega⟩ := by
            simp only [erev, Equiv.trans_apply, Fin.revPerm_apply]
            congr 1
            ext
            simp only [Fin.val_rev]
            omega
          rw [h1, h2'] at hadj
          dsimp only [σ]
          rw [dif_pos (by omega), dif_pos hj]
          exact hadj
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk₁).1).2
          have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk₂).1).2
          omega
        · intro m hm
          rw [Finset.mem_filter] at hm
          obtain ⟨hmI, hadj⟩ := hm
          rw [Finset.mem_Ico] at hmI
          refine ⟨n - 1 - m, ?_, by omega⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
          have h1 : erev ⟨n - 1 - j, by omega⟩ = e ⟨j, hj⟩ := by
            simp only [erev, Equiv.trans_apply, Fin.revPerm_apply]
            congr 1
            ext
            simp only [Fin.val_rev]
            omega
          have h2' : erev ⟨n - 1 - m, by omega⟩ = e ⟨m, by omega⟩ := by
            simp only [erev, Equiv.trans_apply, Fin.revPerm_apply]
            congr 1
            ext
            simp only [Fin.val_rev]
            omega
          rw [h1, h2']
          dsimp only [σ] at hadj
          rw [dif_pos (by omega), dif_pos hj] at hadj
          exact hadj
      omega
