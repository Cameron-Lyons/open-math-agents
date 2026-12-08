import OMAReductions.R_arxiv_2509_13432_R1
import Mathlib

/-!
# Proof of `arxiv-2509.13432.R1.H1`

Any finite connected irreflexive symmetric 2-regular graph on `Fin n` has `n ≥ 3` and is
isomorphic to the cycle graph on `ZMod n` (obtained from a Hamiltonian cycle via
`SimpleGraph.IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`).

Transporting the two permutations `a ↦ a + 1` and `a ↦ a - 1` on `ZMod n` along the cycle
isomorphism `e : ZMod n ≃ Fin n` yields a 1-factorization `F : Fin 2 → Equiv.Perm (Fin n)`.
Choosing the word set `W = {[], [0], [0, 0], ..., [0^{n-2}], [1]}` realizes each shift
`k ∈ ZMod n` uniquely, giving a sharply transitive word set containing `[]`, `[0]`, and `[1]`.
-/

namespace OMA.P_arxiv_2509_13432_R1_H1

open OMA.S_arxiv_2509_13432 OMA.R_arxiv_2509_13432_R1

/-- `endpoint F (List.replicate m 0)` shifts by `+ m` along `e`. -/
private lemma endpoint_replicate_zero {n : ℕ} [NeZero n]
    (e : ZMod n ≃ Fin n) (F : Fin 2 → Equiv.Perm (Fin n))
    (hF0 : ∀ a : ZMod n, F 0 (e a) = e (a + 1)) :
    ∀ (m : ℕ) (a : ZMod n), endpoint F (List.replicate m 0) (e a) = e (a + (m : ZMod n))
  | 0, a => by simp [endpoint]
  | m + 1, a => by
    rw [List.replicate_succ]
    change F 0 (endpoint F (List.replicate m 0) (e a)) = e (a + ((m + 1 : ℕ) : ZMod n))
    rw [endpoint_replicate_zero e F hF0 m a, hF0]
    push_cast
    ring_nf

theorem proof_H1 : OMA.R_arxiv_2509_13432_R1.H1 := by
  intro n hn edge hloops hconn _htrans hdeg _hnotw hsym
  have : NeZero n := ⟨hn.ne'⟩
  -- Build the underlying 2-regular connected SimpleGraph on Fin n
  let G : SimpleGraph (Fin n) :=
    { Adj := edge
      symm := ⟨fun _ _ h => hsym _ _ h⟩
      loopless := ⟨hloops⟩ }
  have hG_conn : G.Connected := by
    refine ⟨fun x y => ?_⟩
    have hxy := hconn x y
    induction hxy with
    | refl => exact SimpleGraph.Reachable.refl x
    | tail _ hstep ih => exact ih.trans (SimpleGraph.Adj.reachable hstep)
  have hG_reg : ∀ v : Fin n, (G.neighborSet v).ncard = 2 := hdeg
  -- Show 3 ≤ n since every vertex has 2 neighbors distinct from itself
  have hn3 : 3 ≤ n := by
    let v0 : Fin n := ⟨0, hn⟩
    have hv0_not : v0 ∉ G.neighborSet v0 := hloops v0
    have hcard_ins : (insert v0 (G.neighborSet v0)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem hv0_not (Set.toFinite _), hG_reg v0]
    have hle : (insert v0 (G.neighborSet v0)).ncard ≤ (Set.univ : Set (Fin n)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [hcard_ins, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    exact hle
  -- Extract a Hamiltonian cycle p of G starting at v0 = ⟨0, hn⟩
  let v0 : Fin n := ⟨0, hn⟩
  have hcyc : G.IsCycles := fun w _ => hG_reg w
  have hv0_ne : (G.neighborSet v0).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hG_reg v0]
    norm_num
  obtain ⟨p, hp_cyc, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v0) (v := v0) SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    hv0_ne
  have hall : ∀ w : Fin n, w ∈ p.support := by
    intro w
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hverts,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound (hG_conn.preconnected w v0)
  have htail_mem : ∀ w : Fin n, w ∈ p.support.tail := by
    intro w
    rcases (SimpleGraph.Walk.mem_support_iff p).mp (hall w) with rfl | h
    · exact p.end_mem_tail_support hp_cyc.not_nil
    · exact h
  have htail_len : p.support.tail.length = n := by
    have hnd : p.support.tail.Nodup := hp_cyc.support_nodup
    have hfinset : p.support.tail.toFinset = Finset.univ := by
      ext w
      simp [htail_mem w]
    calc p.support.tail.length
        = p.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [hfinset]
      _ = n := Fintype.card_fin n
  have hplen : p.length = n := by
    have h1 : p.support.length = p.length + 1 := p.length_support
    have h2 : p.support.tail.length = p.support.length - 1 := List.length_tail
    omega
  -- Map ZMod n → Fin n via p.getVert a.val
  have hgetVert_inj : Function.Injective (fun a : ZMod n => p.getVert a.val) := by
    -- p.support.dropLast is Nodup of length n and equals List.ofFn (fun i : Fin n => p.getVert i.val)
    have hdrop_nodup : p.support.dropLast.Nodup := by
      have hsup : p.support = v0 :: p.support.tail := p.support_eq_cons
      have hperm : p.support.dropLast.Perm p.support.tail := by
        have hdl : p.support.dropLast ++ [v0] = p.support := by
          have hne : p.support ≠ [] := by
            intro hnil; have h0 := congrArg List.length hnil; rw [p.length_support] at h0; simp at h0
          have h1 := List.dropLast_append_getLast hne
          rwa [p.getLast_support] at h1
        have hrot : (v0 :: p.support.tail).Perm (p.support.dropLast ++ [v0]) := by
          rw [← hsup, hdl]
        have hrot2 : (p.support.dropLast ++ [v0]).Perm (v0 :: p.support.dropLast) :=
          List.perm_append_singleton v0 p.support.dropLast
        exact ((hrot.trans hrot2).symm.cons_inv)
      exact hperm.nodup_iff.mpr hp_cyc.support_nodup
    intro a b hab
    have ha : a.val < p.support.dropLast.length := by
      rw [List.length_dropLast, p.length_support, hplen]; simp [ZMod.val_lt a]
    have hb : b.val < p.support.dropLast.length := by
      rw [List.length_dropLast, p.length_support, hplen]; simp [ZMod.val_lt b]
    have hget_eq : ∀ i : ℕ, (hi : i < p.support.dropLast.length) →
        p.support.dropLast[i] = p.getVert i := by
      intro i hi
      rw [List.getElem_dropLast hi]
      have hi' : i ≤ p.length := by
        rw [List.length_dropLast, p.length_support] at hi; omega
      exact (p.getVert_eq_support_getElem hi').symm
    have hidx : a.val = b.val := by
      have h1 : p.support.dropLast[a.val] = p.support.dropLast[b.val] := by
        rw [hget_eq a.val ha, hget_eq b.val hb]
        exact hab
      exact (List.Nodup.getElem_inj_iff hdrop_nodup).mp h1
    exact (ZMod.val_injective n) hidx
  have hgetVert_bij : Function.Bijective (fun a : ZMod n => p.getVert a.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hgetVert_inj, by rw [ZMod.card, Fintype.card_fin]⟩
  let e : ZMod n ≃ Fin n := Equiv.ofBijective (fun a : ZMod n => p.getVert a.val) hgetVert_bij
  have he_apply : ∀ a : ZMod n, e a = p.getVert a.val := fun _ => rfl
  -- Adjacency along +1 and -1 in ZMod n
  have hedge_succ : ∀ a : ZMod n, edge (e a) (e (a + 1)) := by
    intro a
    rw [he_apply, he_apply]
    have hlt : a.val < n := ZMod.val_lt a
    have hadj : G.Adj (p.getVert a.val) (p.getVert (a.val + 1)) :=
      p.adj_getVert_succ (by omega : a.val < p.length)
    by_cases hlast : a.val + 1 = n
    · have ha1 : a + 1 = 0 := by
        have h1 : ((a.val + 1 : ℕ) : ZMod n) = (n : ZMod n) := by rw [hlast]
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_self] at h1
        exact h1
      rw [ha1, ZMod.val_zero, SimpleGraph.Walk.getVert_zero]
      have hend : p.getVert (a.val + 1) = v0 := by
        rw [show a.val + 1 = p.length by omega, SimpleGraph.Walk.getVert_length]
      rwa [hend] at hadj
    · have hlt1 : a.val + 1 < n := by omega
      have hval : (a + 1).val = a.val + 1 := by
        have h1 : a + 1 = ((a.val + 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt hlt1]
      rw [hval]
      exact hadj
  have hedge_pred : ∀ a : ZMod n, edge (e a) (e (a - 1)) := by
    intro a
    have h := hedge_succ (a - 1)
    rw [sub_add_cancel] at h
    exact hsym _ _ h
  have htwo_ne : (2 : ZMod n) ≠ 0 := by
    intro h0
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hne_pm : ∀ a : ZMod n, a + 1 ≠ a - 1 := by
    intro a h
    have h2 : (2 : ZMod n) = 0 := by
      have : (a + 1) - (a - 1) = 0 := sub_eq_zero.mpr h
      linear_combination this
    exact htwo_ne h2
  have hedge_iff : ∀ a b : ZMod n, edge (e a) (e b) ↔ b = a + 1 ∨ b = a - 1 := by
    intro a b
    constructor
    · intro hab
      have hsub : ({e (a + 1), e (a - 1)} : Set (Fin n)) ⊆ {u | edge (e a) u} := by
        rintro u (rfl | rfl)
        · exact hedge_succ a
        · exact hedge_pred a
      have hpair_card : ({e (a + 1), e (a - 1)} : Set (Fin n)).ncard = 2 := by
        rw [Set.ncard_pair (fun h => hne_pm a (e.injective h))]
      have heq_set : ({e (a + 1), e (a - 1)} : Set (Fin n)) = {u | edge (e a) u} :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hdeg (e a), hpair_card]) (Set.toFinite _)
      have hmem : e b ∈ ({e (a + 1), e (a - 1)} : Set (Fin n)) := by
        rw [heq_set]; exact hab
      rcases hmem with h1 | h2
      · exact Or.inl (e.injective h1)
      · exact Or.inr (e.injective h2)
    · rintro (rfl | rfl)
      · exact hedge_succ a
      · exact hedge_pred a
  -- Construct 1-factorization F and sharply transitive word set W
  let step : Equiv.Perm (ZMod n) := Equiv.addRight (1 : ZMod n)
  let F : Fin 2 → Equiv.Perm (Fin n) := fun i =>
    if i = 0 then (e.symm.trans step).trans e else (e.symm.trans step.symm).trans e
  have hF0 : ∀ a : ZMod n, F 0 (e a) = e (a + 1) := by
    intro a; simp [F, step]
  have hF1 : ∀ a : ZMod n, F 1 (e a) = e (a - 1) := by
    intro a
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [F, h10, step, sub_eq_add_neg]
  let wordOf : Fin n → List (Fin 2) := fun k =>
    if k.val = n - 1 then [1] else List.replicate k.val 0
  have hword_end : ∀ (k : Fin n) (a : ZMod n),
      endpoint F (wordOf k) (e a) = e (a + (k.val : ZMod n)) := by
    intro k a
    dsimp [wordOf]
    split_ifs with hk
    · change F 1 (e a) = e (a + (k.val : ZMod n))
      rw [hF1, hk]
      congr 1
      have hnm1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
        have h1 : ((n - 1 + 1 : ℕ) : ZMod n) = (n : ZMod n) := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at h1
        linear_combination h1
      rw [hnm1, sub_eq_add_neg]
    · exact endpoint_replicate_zero e F hF0 k.val a
  let W : Finset (List (Fin 2)) := Finset.univ.image wordOf
  refine ⟨F, ?_, ?_, W, ?_, ?_, ?_⟩
  · intro v i
    obtain ⟨a, rfl⟩ := e.surjective v
    fin_cases i
    · change edge (e a) (F 0 (e a)); rw [hF0]; exact hedge_succ a
    · change edge (e a) (F 1 (e a)); rw [hF1]; exact hedge_pred a
  · intro v u huv
    obtain ⟨a, rfl⟩ := e.surjective v
    obtain ⟨b, rfl⟩ := e.surjective u
    rcases (hedge_iff a b).mp huv with rfl | rfl
    · refine ⟨0, hF0 a, fun i hi => ?_⟩
      fin_cases i
      · rfl
      · change F 1 (e a) = e (a + 1) at hi
        rw [hF1] at hi; exact absurd (e.injective hi).symm (hne_pm a)
    · refine ⟨1, hF1 a, fun i hi => ?_⟩
      fin_cases i
      · change F 0 (e a) = e (a - 1) at hi
        rw [hF0] at hi; exact absurd (e.injective hi) (hne_pm a)
      · rfl
  · refine Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
    simp [wordOf, show 0 ≠ n - 1 by omega]
  · intro i
    fin_cases i
    · refine Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [wordOf, show 1 ≠ n - 1 by omega]
    · refine Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [wordOf]
  · intro v u
    obtain ⟨a, rfl⟩ := e.surjective v
    obtain ⟨b, rfl⟩ := e.surjective u
    let d : ZMod n := b - a
    let k : Fin n := ⟨d.val, ZMod.val_lt d⟩
    refine ⟨wordOf k, ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · rw [hword_end k a]
      change e (a + (d.val : ZMod n)) = e b
      rw [ZMod.natCast_zmod_val]
      simp [d]
    · rintro w ⟨hwW, hwend⟩
      obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp hwW
      rw [hword_end k' a] at hwend
      have heq_z : (k'.val : ZMod n) = d := by
        have h1 := e.injective hwend
        dsimp [d]
        linear_combination h1
      have hval_eq : k'.val = k.val := by
        have h1 := congrArg ZMod.val heq_z
        rwa [ZMod.val_natCast_of_lt k'.isLt] at h1
      have hk_eq : k' = k := Fin.ext hval_eq
      rw [hk_eq]

end OMA.P_arxiv_2509_13432_R1_H1

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1.H1 :=
  OMA.P_arxiv_2509_13432_R1_H1.proof_H1
