import OMAStatements.S_mo_376746

namespace OMA.S_mo_376746
open Finset

private def Favor (rank : ℕ → ℕ) (a b : Labels) := ∃ j ∈ b, ∀ i ∈ a, rank i ≤ rank j

private lemma either_favor (r : ℕ → ℕ) {A B : Labels} (a : A.Nonempty) (b : B.Nonempty) :
    Favor r A B ∨ Favor r B A := by
  obtain ⟨i,hi,hi'⟩ := A.exists_max_image r a
  obtain ⟨j,hj,hj'⟩ := B.exists_max_image r b
  rcases le_total (r i) (r j) with h|h
  · exact Or.inl ⟨j,hj,fun x hx => (hi' x hx).trans h⟩
  · exact Or.inr ⟨i,hi,fun x hx => (hj' x hx).trans h⟩

private lemma selected {r : ℕ → ℕ} {X x y : ℕ} {A B SA SB ST : Labels}
    (_hA : Smallest r X A SA) (hB : Smallest r X B SB)
    (hT : Smallest r X (insert x (B.erase y)) ST)
    (hx : x ∈ SA) (fav : Favor r SA SB) : x ∈ ST := by
  by_contra hn
  obtain ⟨j,hj,hj'⟩ := fav
  have earlier : ∀ z ∈ ST, r z < r x := fun z hz => hT.2.2 z hz x (mem_insert_self ..) hn
  have sub : ST ⊆ SB := by
    intro z hz
    have hzB : z ∈ B := by
      have := hT.1 hz
      simp only [mem_insert, mem_erase] at this
      rcases this with rfl | ⟨_, h⟩
      · contradiction
      · exact h
    by_contra hz'
    exact (not_lt_of_ge (hj' x hx)) (lt_trans (hB.2.2 j hj z hzB hz') (earlier z hz))
  have he := eq_of_subset_of_card_le sub (hB.2.1.trans hT.2.1.symm).le
  exact (not_lt_of_ge (hj' x hx)) (earlier j (he.symm ▸ hj))

private lemma draw {X t b x y : ℕ} {C A B D U SA SB ST : Labels} {r : ℕ → ℕ}
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hub : U ⊆ A) (hu : U.card = b) (hx : x ∈ U)
    (hb : b = X - t + 1) (_ht : 0 < t) (htX : t ≤ X)
    (hC : C = (A \ U) ∪ D)
    (hA : Smallest r X A SA) (hB : Smallest r X B SB)
    (hT : Smallest r X (insert x (B.erase y)) ST) :
    (next C A SA t ∩ insert x (B.erase y)).card = (if U ⊆ SA then 1 else 0) ∧
    (U ⊆ SA → Favor r SA SB → 1 ≤ (next C A SA t ∩ ST).card) := by
  classical
  subst C
  have hdA := disjoint_left.mp had
  have hdB := disjoint_left.mp hbd
  have hAB := disjoint_left.mp hab
  have hi : ((A \ U) ∪ D) ∩ SA = SA \ U := by
    ext z; simp only [mem_inter,mem_union,mem_sdiff]; grind [hA.1]
  have htest : ((A \ U ∪ D) ∩ SA).card < t ↔ U ⊆ SA := by
    rw [hi]
    have eq := card_sdiff_add_card_inter SA U
    have less := card_le_card (inter_subset_right (s₁ := SA) (s₂ := U))
    have same : (SA ∩ U).card = b ↔ U ⊆ SA := by
      constructor
      · intro h
        have he : SA ∩ U = U := eq_of_subset_of_card_le inter_subset_right (hu.trans h.symm).le
        exact he ▸ inter_subset_left
      · intro h; rw [inter_eq_right.mpr h, hu]
    rw [← same]
    have := hA.2.1
    omega
  have yes : (((A \ U ∪ D) ∪ A) ∩ insert x (B.erase y)) = {x} := by
    ext z; simp only [mem_inter,mem_union,mem_sdiff,mem_insert,mem_erase,mem_singleton]; grind
  have no : ((A \ U ∪ D) ∩ insert x (B.erase y)) = ∅ := by
    ext z; simp only [mem_inter,mem_union,mem_sdiff,mem_insert,mem_erase,notMem_empty,iff_false]; grind
  by_cases h : U ⊆ SA
  · simp only [next, if_pos (htest.mpr h), if_pos h,yes,card_singleton,true_and]
    intro _ fav
    exact card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_union_right _ (hub hx), selected hA hB hT (h hx) fav⟩⟩
  · simp [next,if_neg (mt htest.mp h),h,no]

private lemma choose_sum (A D : Labels) (b : ℕ) (w : ℝ) (hd : D ⊆ A) :
    (∑ U ∈ A.powersetCard b, if U ⊆ D then w else 0) = D.card.choose b * w := by
  classical
  have h : (A.powersetCard b).filter (· ⊆ D) = D.powersetCard b := by
    ext U; simp only [mem_filter, mem_powersetCard]; grind
  rw [← sum_filter, h]
  simp

private noncomputable def mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → Prop) :=
  open Classical in ∑ ω, if f ω then w ω else 0

private lemma sum_mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : Labels) (D : Ω → Labels)
    (X b : ℕ) (s : Ω → Prop) (hd : ∀ ω, D ω ⊆ A) (hX : ∀ ω, (D ω).card = X) :
    (∑ U ∈ A.powersetCard b, mass w (fun ω => s ω ∧ U ⊆ D ω)) =
      (X.choose b : ℝ) * mass w s := by
  classical
  unfold mass
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro ω _
  by_cases hs : s ω
  · simpa [hs,hX] using choose_sum A (D ω) b (w ω) (hd ω)
  · simp [hs]

private lemma orientation {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (r : Ω → ℕ → ℕ)
    (sample : Ω → Labels → Labels) (n X t : ℕ) (c : ℝ)
    (ht : 0 < t) (htX : t ≤ X) (hXn : X ≤ n) (hc : 0 < c) (hw : ∀ ω, 0 ≤ w ω)
    (hs : ∀ ω A, A.card = n → Smallest (r ω) X A (sample ω A))
    (hg : Guarantee w sample n X t c) (A B W : Labels) (ha : A.card = n)
    (hb : B.card = n) (hW : W.card = n) (hab : Disjoint A B) (haw : Disjoint A W)
    (hbw : Disjoint B W) (Ain : A ⊆ range (3*n)) (Bin : B ⊆ range (3*n))
    (Win : W ⊆ range (3*n)) :
    c*n*mass w (fun ω => Favor (r ω) (sample ω A) (sample ω B)) ≤
      X * mass w (fun _ => True) := by
  classical
  let b := X-t+1
  have bp : 0 < b := by dsimp [b]; omega
  have bx : b ≤ X := by dsimp [b]; omega
  obtain ⟨D,hd,hD⟩ := exists_subset_card_eq (s := W) (show b ≤ W.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  let fav := fun ω => Favor (r ω) (sample ω A) (sample ω B)
  have each : ∀ U ∈ A.powersetCard b,
      c*n*mass w (fun ω => fav ω ∧ U ⊆ sample ω A) ≤
        X * mass w (fun ω => True ∧ U ⊆ sample ω A) := by
    intro U hU
    obtain ⟨hu,hub⟩ := mem_powersetCard.mp hU
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    let C := (A \ U) ∪ D
    let T := insert x (B.erase y)
    have hC : C.card = n := by
      rw [show C = _ from rfl, card_union_of_disjoint ((haw.mono_left sdiff_subset).mono_right hd),
        card_sdiff_of_subset hu,hub,hD]; omega
    have hxB := disjoint_left.mp hab (hu hx)
    have hT : T.card = n := by
      rw [show T = _ from rfl, card_insert_of_notMem (fun h => hxB (mem_of_mem_erase h)), card_erase_of_mem hy]
      omega
    have act ω := draw hab (haw.mono_right hd) (hbw.mono_right hd) hu hub hx
      (by rfl : b = X - t + 1) ht htX (rfl : C = _) (hs ω A ha) (hs ω B hb) (hs ω T hT)
    have htrue : ∀ ω, w ω * ((next C A (sample ω A) t ∩ T).card : ℝ) =
        if True ∧ U ⊆ sample ω A then w ω else 0 := by
      intro ω; rw [(act ω).1]; by_cases h : U ⊆ sample ω A <;> simp [h]
    have hsample : mass w (fun ω => fav ω ∧ U ⊆ sample ω A) ≤
        ∑ ω, w ω * ((next C A (sample ω A) t ∩ sample ω T).card : ℝ) := by
      apply sum_le_sum; intro ω _
      by_cases h : fav ω ∧ U ⊆ sample ω A
      · simp only [if_pos h]
        exact le_mul_of_one_le_right (hw ω) (by exact_mod_cast (act ω).2 h.2 h.1)
      · simp only [if_neg h]; positivity [hw ω]
    have Cin : C ⊆ range (3*n) := union_subset (sdiff_subset.trans Ain) (hd.trans Win)
    have Tin : T ⊆ range (3*n) := insert_subset (Ain (hu hx)) ((erase_subset ..).trans Bin)
    have h := hg C A T Cin Ain Tin hC ha hT
    simp_rw [htrue] at h
    apply (mul_le_mul_of_nonneg_left hsample (by positivity : 0 ≤ c*n)).trans
    simpa [mass] using h
  have total := sum_le_sum each
  simp only [← mul_sum, sum_mass w A (fun ω => sample ω A) X b _
    (fun ω => (hs ω A ha).1) (fun ω => (hs ω A ha).2.1)] at total
  have bc : (0 : ℝ) < X.choose b := by exact_mod_cast Nat.choose_pos bx
  apply (mul_le_mul_iff_of_pos_left bc).mp
  change (X.choose b : ℝ) * (c * n * mass w fav) ≤ _
  simpa only [mul_assoc, mul_left_comm, mul_comm] using total

end OMA.S_mo_376746

open Finset OMA.S_mo_376746 in
theorem OMA.solution : type_of% @OMA.S_mo_376746.main := by
  classical
  constructor
  · intro Ω _ w r sample n X t c ht htX hXn hc hw hprob hs hg
    let A := Finset.range n
    let B := Finset.Ico n (2*n)
    let W := Finset.Ico (2*n) (3*n)
    have ha : A.card = n := card_range n
    have hb : B.card = n := by simp [B]; omega
    have hd : W.card = n := by simp [W]; omega
    have hab : Disjoint A B := by simp only [A,B,disjoint_left,mem_range,mem_Ico]; omega
    have had : Disjoint A W := by simp only [A,W,disjoint_left,mem_range,mem_Ico]; omega
    have hbd : Disjoint B W := by simp only [B,W,disjoint_left,mem_Ico]; omega
    have ar : A ⊆ range (3*n) := by intro x; simp [A]; omega
    have br : B ⊆ range (3*n) := by intro x; simp [B]; omega
    have dr : W ⊆ range (3*n) := by intro x; simp [W]
    have h₁ := orientation w r sample n X t c ht htX hXn hc hw hs hg A B W ha hb hd hab had hbd ar br dr
    have h₂ := orientation w r sample n X t c ht htX hXn hc hw hs hg B A W hb ha hd hab.symm hbd had br ar dr
    have hmass : mass w (fun _ => True) ≤
        mass w (fun ω => Favor (r ω) (sample ω A) (sample ω B)) +
        mass w (fun ω => Favor (r ω) (sample ω B) (sample ω A)) := by
      unfold mass
      rw [← sum_add_distrib]
      apply sum_le_sum; intro ω _
      have he := either_favor (r ω)
        (card_pos.mp (show 0 < (sample ω A).card by rw [(hs ω A ha).2.1]; omega))
        (card_pos.mp (show 0 < (sample ω B).card by rw [(hs ω B hb).2.1]; omega))
      split_ifs <;> grind [hw ω]
    have one : mass w (fun _ => True) = 1 := by simpa [mass] using hprob
    rw [one] at h₁ h₂ hmass
    have bound := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ c * n)
    rw [mul_add, mul_one] at bound
    linarith
  · intro n r C A S ha hs
    rw [eq_of_subset_of_card_le hs.1 (ha.trans hs.2.1.symm).le]
