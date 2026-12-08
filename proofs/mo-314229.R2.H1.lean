import OMAReductions.R_mo_314229_R2
import Mathlib

/-! Explicit 140 x 140 oblong tilings verifying all seven inventories of
`OMA.R_mo_314229_R2.H1` via pairwise rectangle disjointness and exact area equality. -/

open OMA.S_mo_314229 OMA.R_mo_314229_R2

namespace OMA.P_mo_314229_R2_H1

private abbrev Tile := ℕ × ℕ × ℕ × Bool

private def lookupX : List Tile → ℕ → ℕ
  | [], _ => 0
  | (k, x, _, _) :: rest, m => if k = m then x else lookupX rest m

private def lookupY : List Tile → ℕ → ℕ
  | [], _ => 0
  | (k, _, y, _) :: rest, m => if k = m then y else lookupY rest m

private def lookupR : List Tile → ℕ → Bool
  | [], _ => false
  | (k, _, _, r) :: rest, m => if k = m then r else lookupR rest m

private def sepTile (a b : Tile) : Bool :=
  decide (a.2.1 + wd a.1 a.2.2.2 ≤ b.2.1 ∨ b.2.1 + wd b.1 b.2.2.2 ≤ a.2.1 ∨
    a.2.2.1 + ht a.1 a.2.2.2 ≤ b.2.2.1 ∨ b.2.2.1 + ht b.1 b.2.2.2 ≤ a.2.2.1)

private def allPairsDisjoint : List Tile → Bool
  | [] => true
  | a :: rest => rest.all (fun b => sepTile a b) && allPairsDisjoint rest

private def validTiling (s : ℕ) (P : List Tile) : Bool :=
  decide (0 < s) &&
  decide (P.map Prod.fst).Nodup &&
  P.all (fun a => decide (a.2.1 + wd a.1 a.2.2.2 ≤ s ∧ a.2.2.1 + ht a.1 a.2.2.2 ≤ s)) &&
  allPairsDisjoint P &&
  decide ((P.map (fun a => wd a.1 a.2.2.2 * ht a.1 a.2.2.2)).sum = s * s)

private lemma lookup_mem_of_nodup {P : List Tile} (hnd : (P.map Prod.fst).Nodup)
    {a : Tile} (ha : a ∈ P) :
    lookupX P a.1 = a.2.1 ∧ lookupY P a.1 = a.2.2.1 ∧ lookupR P a.1 = a.2.2.2 := by
  induction P with
  | nil => cases ha
  | cons hd tl ih =>
    rcases hd with ⟨k, x, y, r⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp [lookupX, lookupY, lookupR]
    · have hne : k ≠ a.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem)
      simp only [lookupX, lookupY, lookupR, hne, ↓reduceIte]
      exact ih hnd.2 hmem

private lemma disjoint_of_allPairsDisjoint {P : List Tile} (hnd : (P.map Prod.fst).Nodup)
    (hdisj : allPairsDisjoint P = true) {a b : Tile} (ha : a ∈ P) (hb : b ∈ P) (hne : a.1 ≠ b.1) :
    a.2.1 + wd a.1 a.2.2.2 ≤ b.2.1 ∨ b.2.1 + wd b.1 b.2.2.2 ≤ a.2.1 ∨
    a.2.2.1 + ht a.1 a.2.2.2 ≤ b.2.2.1 ∨ b.2.2.1 + ht b.1 b.2.2.2 ≤ a.2.2.1 := by
  induction P with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [allPairsDisjoint, Bool.and_eq_true, List.all_eq_true] at hdisj
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hne rfl).elim
    · have := hdisj.1 b hb'
      simpa [sepTile] using this
    · have := hdisj.1 a ha'
      simp only [sepTile, decide_eq_true_eq] at this
      omega
    · exact ih hnd.2 hdisj.2 ha' hb'

private lemma tiles_of_valid {s : ℕ} {S : Finset ℕ} {P : List Tile}
    (hset : S = (P.map Prod.fst).toFinset) (hval : validTiling s P = true) :
    Tiles S := by
  simp only [validTiling, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
  obtain ⟨⟨⟨⟨hs, hnd⟩, hfit⟩, hdisj⟩, harea⟩ := hval
  let x := lookupX P
  let y := lookupY P
  let r := lookupR P
  have hmemP : ∀ k ∈ S, ∃ a ∈ P, a.1 = k := by
    intro k hk
    rw [hset, List.mem_toFinset, List.mem_map] at hk
    exact hk
  have hfitS : ∀ k ∈ S, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := hmemP k hk
    obtain ⟨hx, hy, hr⟩ := lookup_mem_of_nodup hnd ha
    simpa [x, y, r, hx, hy, hr] using hfit a ha
  let rect (k : ℕ) : Finset (ℕ × ℕ) :=
    Finset.Ico (x k) (x k + wd k (r k)) ×ˢ Finset.Ico (y k) (y k + ht k (r k))
  have hrect_sub : ∀ k ∈ S, rect k ⊆ Finset.Ico 0 s ×ˢ Finset.Ico 0 s := by
    intro k hk p hp
    obtain ⟨hx, hy⟩ := hfitS k hk
    simp only [rect, Finset.mem_product, Finset.mem_Ico] at hp ⊢
    omega
  have hrect_disj : (S : Set ℕ).PairwiseDisjoint rect := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (rect k₁) (rect k₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨a, ha, rfl⟩ := hmemP k₁ hk₁
    obtain ⟨b, hb, rfl⟩ := hmemP k₂ hk₂
    obtain ⟨hx₁, hy₁, hr₁⟩ := lookup_mem_of_nodup hnd ha
    obtain ⟨hx₂, hy₂, hr₂⟩ := lookup_mem_of_nodup hnd hb
    have hsep := disjoint_of_allPairsDisjoint hnd hdisj ha hb hne
    simp only [rect, Finset.mem_product, Finset.mem_Ico, x, y, r, hx₁, hy₁, hr₁, hx₂, hy₂, hr₂] at hp₁ hp₂
    omega
  have hcard_rect (k : ℕ) : (rect k).card = wd k (r k) * ht k (r k) := by
    simp [rect, Finset.card_product]
  have hsum_area : ∑ k ∈ S, (rect k).card = s * s := by
    simp_rw [hcard_rect]
    rw [hset, List.sum_toFinset _ hnd]
    rw [← harea, List.map_map]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨_, _, hr⟩ := lookup_mem_of_nodup hnd ha
    simp [r, hr]
  have hunion_eq : S.biUnion rect = Finset.Ico 0 s ×ˢ Finset.Ico 0 s := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.biUnion_subset.mpr hrect_sub
    · rw [Finset.card_biUnion hrect_disj, hsum_area]
      simp [Finset.card_product]
  refine ⟨s, hs, x, y, r, hfitS, fun i hi j hj => ?_⟩
  have hmem : (i, j) ∈ S.biUnion rect := by
    rw [hunion_eq, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact ⟨⟨Nat.zero_le _, hi⟩, ⟨Nat.zero_le _, hj⟩⟩
  obtain ⟨k, hk, hrectk⟩ := Finset.mem_biUnion.mp hmem
  refine ⟨k, ⟨hk, ?_⟩, ?_⟩
  · simp only [rect, Finset.mem_product, Finset.mem_Ico] at hrectk
    exact ⟨hrectk.1.1, hrectk.1.2, hrectk.2.1, hrectk.2.2⟩
  · rintro k' ⟨hk', h1, h2, h3, h4⟩
    by_contra hne
    have hp1 : (i, j) ∈ rect k' := by
      simp only [rect, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact Finset.disjoint_left.mp (hrect_disj hk' hk hne) hp1 hrectk

private def P1 : List Tile :=
  [(2, 106, 30, false), (3, 68, 67, true), (10, 90, 95, true), (16, 123, 124, false),
   (17, 123, 106, true), (18, 49, 30, false), (22, 46, 48, true), (24, 46, 71, false),
   (28, 71, 67, false), (29, 80, 0, true), (30, 49, 0, false), (31, 109, 0, true),
   (33, 90, 106, true), (34, 106, 32, true), (37, 68, 30, false), (39, 100, 67, false),
   (44, 46, 95, true), (45, 0, 95, false), (46, 0, 48, true), (48, 0, 0, false)]

private def P2 : List Tile :=
  [(2, 30, 104, false), (6, 96, 67, false), (12, 30, 91, true), (14, 16, 91, true),
   (15, 0, 91, false), (21, 119, 45, true), (22, 96, 45, false), (25, 70, 48, false),
   (27, 42, 77, false), (28, 42, 48, true), (32, 70, 73, false), (33, 0, 106, true),
   (34, 106, 105, true), (35, 70, 105, false), (36, 33, 104, false), (37, 103, 67, true),
   (42, 0, 48, true), (44, 96, 0, true), (47, 49, 0, true), (48, 0, 0, false)]

private def P3 : List Tile :=
  [(2, 30, 104, false), (5, 96, 67, true), (12, 30, 91, true), (14, 16, 91, true),
   (15, 0, 91, false), (21, 119, 45, true), (22, 96, 45, false), (25, 70, 48, false),
   (27, 42, 77, false), (28, 42, 48, true), (31, 70, 73, true), (33, 0, 106, true),
   (34, 106, 105, true), (35, 70, 105, false), (36, 33, 104, false), (38, 101, 67, false),
   (42, 0, 48, true), (44, 96, 0, true), (47, 49, 0, true), (48, 0, 0, false)]

private def P4 : List Tile :=
  [(1, 48, 48, true), (2, 106, 30, false), (4, 68, 67, false), (10, 90, 95, true),
   (16, 123, 124, false), (17, 123, 106, true), (19, 49, 30, true), (20, 48, 50, true),
   (24, 48, 71, false), (27, 73, 67, true), (29, 80, 0, true), (30, 49, 0, false),
   (31, 109, 0, true), (33, 90, 106, true), (34, 106, 32, true), (37, 68, 30, false),
   (39, 100, 67, false), (44, 46, 95, true), (45, 0, 95, false), (47, 0, 48, false),
   (48, 0, 0, false)]

private def P5 : List Tile :=
  [(1, 48, 48, true), (2, 106, 30, false), (3, 68, 67, true), (10, 90, 95, true),
   (16, 123, 124, false), (17, 123, 106, true), (19, 49, 30, true), (20, 48, 50, true),
   (23, 48, 71, true), (28, 71, 67, false), (29, 80, 0, true), (30, 49, 0, false),
   (31, 109, 0, true), (33, 90, 106, true), (34, 106, 32, true), (37, 68, 30, false),
   (39, 100, 67, false), (44, 46, 95, true), (45, 0, 95, false), (47, 0, 48, false),
   (48, 0, 0, false)]

private def P6 : List Tile :=
  [(3, 96, 45, false), (4, 70, 94, false), (5, 70, 88, true), (6, 63, 88, false),
   (11, 63, 77, false), (12, 100, 86, false), (17, 45, 77, false), (22, 47, 118, false),
   (23, 47, 94, true), (24, 75, 74, false), (25, 75, 48, true), (26, 113, 114, false),
   (27, 113, 86, true), (29, 45, 48, false), (40, 100, 45, true), (42, 70, 98, false),
   (44, 96, 0, true), (45, 0, 48, true), (46, 0, 94, false), (47, 49, 0, true),
   (48, 0, 0, false)]

private def P7 : List Tile :=
  [(3, 96, 45, false), (4, 70, 94, false), (12, 100, 86, false), (14, 61, 79, true),
   (15, 45, 79, false), (22, 47, 118, false), (23, 47, 94, true), (24, 75, 74, false),
   (25, 75, 48, true), (26, 113, 114, false), (27, 113, 86, true), (30, 45, 48, true),
   (40, 100, 45, true), (42, 70, 98, false), (44, 96, 0, true), (45, 0, 48, true),
   (46, 0, 94, false), (47, 49, 0, true), (48, 0, 0, false)]

private theorem seven_tilings : H1 :=
  ⟨tiles_of_valid (s := 140) (P := P1) (by decide) (by decide),
   tiles_of_valid (s := 140) (P := P2) (by decide) (by decide),
   tiles_of_valid (s := 140) (P := P3) (by decide) (by decide),
   tiles_of_valid (s := 140) (P := P4) (by decide) (by decide),
   tiles_of_valid (s := 140) (P := P5) (by decide) (by decide),
   tiles_of_valid (s := 140) (P := P6) (by decide) (by decide),
   tiles_of_valid (s := 140) (P := P7) (by decide) (by decide)⟩

end OMA.P_mo_314229_R2_H1

theorem OMA.solution : OMA.R_mo_314229_R2.H1 :=
  OMA.P_mo_314229_R2_H1.seven_tilings
