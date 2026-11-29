import research.KotzigShortPathPack

/-! # Short rainbow connections in independent cyclic reservoirs
An explicit failure estimate for MPS 3.25–3.26. It remains valid with
size-dependent densities and budgets. -/
namespace KotzigShortConnections
open Finset Filter KotzigReservoir KotzigCyclicPrescribed KotzigShortPathPack KotzigFinishingLaw

def Robust {n : ℕ} (hn : 0 < n) (s : Finset (Fin n ⊕ Host n)) (k : ℕ) := ∀ u v : Host n, u ≠ v →
  ∀ B : Finset (Fin n ⊕ Host n), B.card ≤ k →
    ∃ P : Path₃ n, P.u=u ∧ P.v=v ∧ Valid hn P ∧ block hn P ⊆ s ∧ Disjoint (block hn P) B

private theorem miss {I A : Type*} [DecidableEq A] (S : Finset I) (C : I → Finset A)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j))) (B : Finset A) (more : B.card < S.card) :
    ∃ i ∈ S, Disjoint (C i) B := by
  classical
  by_contra! no
  have hit (i : S) : ∃ a : B, (a:A) ∈ C i := by
    obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp (no i i.property)
    exact ⟨⟨a,hb⟩,ha⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j same
    by_contra ne
    exact disjoint_left.mp (dis (fun e => ne (Subtype.ext e))) (hf i) (same ▸ hf j)
  have bound := Fintype.card_le_of_injective f inj
  simp at bound
  omega

/-- Failure after a union bound over ordered endpoints. For each fixed pair,
each deterministic candidate asks for just five independent coordinates. -/
theorem robust_tail {n : ℕ} (hn : 0 < n) (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (m k : ℕ)
    (room : 14*m+8 < 2*n+1) :
    prob (bitMass p) (fun w => ¬Robust hn (bitSet w) k) ≤
      (2*(n:ℝ)+1)^2 * ((2:ℝ)^k*(1-p^5/2)^m) := by
  classical
  let bad (z : Host n × Host n) (w : Fin n ⊕ Host n → Bool) :=
    z.1 ≠ z.2 ∧ ∃ B : Finset (Fin n ⊕ Host n), B.card ≤ k ∧
      ¬∃ P : Path₃ n, P.u=z.1 ∧ P.v=z.2 ∧ Valid hn P ∧ block hn P ⊆ bitSet w ∧ Disjoint (block hn P) B
  let lim := (2:ℝ)^k*(1-p^5/2)^m
  have nn : 0 ≤ lim := by
    have := pow_le_one₀ p0 p1 (n:=5)
    dsimp [lim]; exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have one (z : Host n × Host n) : prob (bitMass p) (bad z) ≤ lim := by
    by_cases ne : z.1=z.2
    · simpa [prob,bad,ne] using nn
    obtain ⟨f,ok,apart⟩ := pack hn z.1 z.2 ne m room
    let C (i : Fin m) := block hn (f i)
    let low (w : Fin n ⊕ Host n → Bool) := (univ.filter (fun i => C i ⊆ bitSet w)).card ≤ k
    have h := block_tail univ (bitMass p) bitSet p (fun w _ => bitMass_nonneg p0 p1 w) p0 p1
      (bit_cylinders p) univ C (fun _ _ _ _ ne => apart ne) (fun i _ => block_size hn (f i)) k
    apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) (F:=low) ?_) (by
      simpa only [prob,low,lim,card_univ,Fintype.card_fin] using h)
    intro w failure
    by_contra high
    obtain ⟨_,B,bk,none⟩ := failure
    obtain ⟨i,hi,sep⟩ := miss _ C apart B (bk.trans_lt (lt_of_not_ge high))
    exact none ⟨f i,(ok i).1,(ok i).2.1,(ok i).2.2,(mem_filter.mp hi).2,sep⟩
  have uni := union_bound univ (bitMass p) (fun w _ => bitMass_nonneg p0 p1 w) univ bad lim (fun z _ => by
    apply le_trans _ (one z)
    unfold prob; apply sum_le_sum
    intro w _; by_cases e : bad z w <;> simp [e])
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at uni
  rw [pow_two]
  apply le_trans _ uni
  unfold prob
  apply sum_le_sum
  intro w _
  by_cases h : Robust hn (bitSet w) k
  · simp [h]; split <;> simp [bitMass_nonneg p0 p1]
  · have any : ∃ z ∈ (univ : Finset (Host n × Host n)), bad z w := by
      unfold Robust at h
      push Not at h
      obtain ⟨u,v,ne,B,sz,fail⟩ := h
      exact ⟨(u,v),mem_univ _,ne,B,sz,by simpa using fail⟩
    rw [if_pos h,if_pos any]

/-- Choose paths after the entire sample and all endpoints are known.
The internal vertices avoid every terminal, and no colours or internal
vertices are repeated. Terminals may even be repeated by the caller. -/
theorem connect {n : ℕ} (hn : 0 < n) (s : Finset (Fin n ⊕ Host n)) (k m : ℕ) (ok : Robust hn s k)
    (size : 7*m ≤ k) (u v : Fin m → Host n) (ne : ∀ i, u i ≠ v i) :
    ∃ f : Fin m → Path₃ n, (∀ i, (f i).u=u i ∧ (f i).v=v i ∧ Valid hn (f i) ∧ block hn (f i) ⊆ s ∧
      Disjoint (inner (f i)) (univ.image u ∪ univ.image v)) ∧
      Pairwise (fun i j => Disjoint (block hn (f i)) (block hn (f j))) := by
  classical
  let T := univ.image u ∪ univ.image v
  let F : Finset (Fin n ⊕ Host n) := T.image Sum.inr
  have bound : F.card ≤ 2*m := by
    have hu : (univ.image u).card ≤ m := (card_image_le).trans_eq (by simp)
    have hv : (univ.image v).card ≤ m := (card_image_le).trans_eq (by simp)
    have t := card_union_le (univ.image u) (univ.image v)
    have f : F.card ≤ T.card := card_image_le
    dsimp [T] at f; omega
  obtain ⟨f,works,apart⟩ := KotzigSwitcher.pack (block hn) (fun _ => (∅:Finset Unit)) 5 0 m
    (fun i P => P.u=u i ∧ P.v=v i ∧ Valid hn P ∧ block hn P ⊆ s ∧ Disjoint (inner P) T)
    (fun i X _ xs _ => by
      obtain ⟨P,pu,pv,valid,sub,fresh⟩ := ok (u i) (v i) (ne i) (F ∪ X)
        (by have := card_union_le F X; have := i.isLt; omega)
      have sep : Disjoint (inner P) T := by
        apply disjoint_left.mpr
        intro z hz ht
        exact disjoint_left.mp fresh (inr_mem_disjSum.mpr hz) (mem_union_left _ (mem_image_of_mem _ ht))
      exact ⟨P,⟨pu,pv,valid,sub,sep⟩,block_size hn _,by simp,fresh.mono_right subset_union_right,by simp⟩)
  exact ⟨f,fun i => (works i).1,fun _ _ h => (apart h).1⟩

end KotzigShortConnections
