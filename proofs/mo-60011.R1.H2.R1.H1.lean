import OMAReductions.R_mo_60011_R1_H2_R1

/-!
# Maximal quotients preserving exponential growth and an infinite-order element (`mo-60011.R1.H2.R1.H1`)

Given a finitely generated group `G` with generating set `S`, exponential growth lower bound `c ^ n`,
an infinite-order element `t`, amenability (absence of a paradoxical/expanding finite set `K`), and
absence of a free subsemigroup on two generators, we construct a quotient `q : G →* Q` preserving
all these properties such that every nontrivial normal subgroup `N ◁ Q` either kills a positive
power of `q t` or drops some ball size below `c ^ n`.

The quotient `Q = G ⧸ M` is obtained via Zorn's lemma applied to the poset of normal subgroups
`N ◁ G` disjoint from `{t ^ n | n > 0}` whose quotient preserves the `c ^ n` ball lower bound.
Along any nonempty chain of such normal subgroups, their union `U` is normal, misses every `t ^ n`,
and stabilizes the finite ball `ball S n` modulo `N` for some single member `N` of the chain, hence
preserves the growth lower bound for every `n`. Non-amenability (doubling/expansion witness) pulls
back from `Q` to `G` by a finite layer-cake decomposition over fibers of `q`, and any free
subsemigroup on two generators in `Q` lifts directly to `G`.
-/

namespace OMA_mo_60011_R1_H2_R1_H1

open OMA.S_mo_60011
open scoped Pointwise

private lemma ball_image {G H : Type} [Group G] [Group H] (f : G →* H) (S : Set G) (n : ℕ) :
    ball (f '' S) n = f '' ball S n := by
  ext y
  constructor
  · rintro ⟨l, hlen, hmem, rfl⟩
    have hlift : ∀ (l : List H), (∀ x ∈ l, x ∈ f '' S ∨ x⁻¹ ∈ f '' S) →
        ∃ k : List G, k.length = l.length ∧ (∀ a ∈ k, a ∈ S ∨ a⁻¹ ∈ S) ∧ k.map f = l := by
      intro l
      induction l with
      | nil =>
        intro _
        exact ⟨[], rfl, by simp, rfl⟩
      | cons x xs ih =>
        intro hx
        have hx0 : x ∈ f '' S ∨ x⁻¹ ∈ f '' S := hx x (by simp)
        obtain ⟨k, hklen, hkmem, hkmap⟩ := ih (fun z hz => hx z (by simp [hz]))
        rcases hx0 with ⟨a, ha, rfl⟩ | ⟨a, ha, hax⟩
        · refine ⟨a :: k, by simp [hklen], ?_, by simp [hkmap]⟩
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inl ha
          · exact hkmem b hb'
        · refine ⟨a⁻¹ :: k, by simp [hklen], ?_, ?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact Or.inr (by simpa using ha)
            · exact hkmem b hb'
          · simp only [List.map_cons, map_inv, hkmap, List.cons.injEq, and_true]
            rw [hax, inv_inv]
    obtain ⟨k, hklen, hkmem, hkmap⟩ := hlift l hmem
    refine ⟨k.prod, ⟨k, hklen.symm ▸ hlen, hkmem, rfl⟩, ?_⟩
    rw [map_list_prod f k, hkmap]
  · rintro ⟨g, ⟨k, hlen, hmem, rfl⟩, rfl⟩
    refine ⟨k.map f, by simpa using hlen, ?_, (map_list_prod f k).symm⟩
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    rcases hmem a ha with h | h
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨a⁻¹, h, map_inv f a⟩

private lemma ball_finite {G : Type} [Group G] (S : Finset G) :
    ∀ n : ℕ, (ball (S : Set G) n).Finite
  | 0 => by
    have hsub : ball (S : Set G) 0 ⊆ {1} := by
      rintro g ⟨l, hlen, _, rfl⟩
      have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      simp [hl]
    exact (Set.finite_singleton (1 : G)).subset hsub
  | n + 1 => by
    have ih := ball_finite S n
    let T : Set G := (S : Set G) ∪ (S : Set G)⁻¹
    have hT : T.Finite := S.finite_toSet.union S.finite_toSet.inv
    have hsub : ball (S : Set G) (n + 1) ⊆
        ball (S : Set G) n ∪ (fun p : G × G => p.1 * p.2) '' (T ×ˢ ball (S : Set G) n) := by
      rintro g ⟨l, hlen, hmem, rfl⟩
      cases l with
      | nil =>
        exact Or.inl ⟨[], Nat.zero_le n, by simp, rfl⟩
      | cons a l' =>
        right
        have ha : a ∈ T := by
          rcases hmem a (by simp) with h | h
          · exact Or.inl h
          · exact Or.inr (Set.mem_inv.mpr h)
        have hl' : l'.prod ∈ ball (S : Set G) n :=
          ⟨l', Nat.le_of_succ_le_succ hlen, fun x hx => hmem x (by simp [hx]), rfl⟩
        exact ⟨(a, l'.prod), ⟨ha, hl'⟩, rfl⟩
    exact (ih.union ((hT.prod ih).image _)).subset hsub

private lemma exists_chain_upper_of_finite {G : Type} [Group G]
    {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C) (hCne : C.Nonempty)
    {ι : Type} (F : Finset ι) (f : ι → G) (hf : ∀ i ∈ F, ∃ N ∈ C, f i ∈ N) :
    ∃ N ∈ C, ∀ i ∈ F, f i ∈ N := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨N₀, hN₀⟩ := hCne
    exact ⟨N₀, hN₀, by simp⟩
  | @insert a s has ih =>
    obtain ⟨N₁, hN₁, hmem₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨N₂, hN₂, hmem₂⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rcases hC.total hN₁ hN₂ with hle | hle
    · refine ⟨N₂, hN₂, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hle hmem₁
      · exact hmem₂ i hi'
    · refine ⟨N₁, hN₁, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hmem₁
      · exact hle (hmem₂ i hi')

private lemma ncard_quotient_eq_of_ball_eq {G : Type} [Group G]
    (N U : Subgroup G) [N.Normal] [U.Normal] (hNU : N ≤ U)
    (B : Set G) (hB : B.Finite)
    (hagree : ∀ x ∈ B, ∀ y ∈ B, x⁻¹ * y ∈ U → x⁻¹ * y ∈ N) :
    ((QuotientGroup.mk' U) '' B).ncard = ((QuotientGroup.mk' N) '' B).ncard := by
  classical
  let π : G ⧸ N →* G ⧸ U := QuotientGroup.map N U (MonoidHom.id G) hNU
  have hπ_mk : ∀ x : G, π (QuotientGroup.mk' N x) = QuotientGroup.mk' U x := fun _ => rfl
  let Bf : Finset G := hB.toFinset
  have hBf : (Bf : Set G) = B := hB.coe_toFinset
  have himgU : ((Bf.image (QuotientGroup.mk' U) : Finset (G ⧸ U)) : Set (G ⧸ U)) =
      (QuotientGroup.mk' U) '' B := by
    rw [Finset.coe_image, hBf]
  have himgN : ((Bf.image (QuotientGroup.mk' N) : Finset (G ⧸ N)) : Set (G ⧸ N)) =
      (QuotientGroup.mk' N) '' B := by
    rw [Finset.coe_image, hBf]
  rw [← himgU, ← himgN, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hcomp : Bf.image (QuotientGroup.mk' U) = (Bf.image (QuotientGroup.mk' N)).image π := by
    rw [Finset.image_image]
    rfl
  rw [hcomp]
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  have hxB : x ∈ B := hB.mem_toFinset.mp hx
  have hyB : y ∈ B := hB.mem_toFinset.mp hy
  have hxyU : x⁻¹ * y ∈ U := QuotientGroup.eq.mp hab
  have hxyN : x⁻¹ * y ∈ N := hagree x hxB y hyB hxyU
  exact QuotientGroup.eq.mpr hxyN

private lemma layer_cake_eq {α : Type} [DecidableEq α] (B : Finset α) (f : α → ℕ) (M : ℕ)
    (hM : ∀ a ∈ B, f a ≤ M) :
    ∑ a ∈ B, f a = ∑ j ∈ Finset.Icc 1 M, (B.filter (fun a => j ≤ f a)).card := by
  have h1 : ∑ j ∈ Finset.Icc 1 M, (B.filter (fun a => j ≤ f a)).card =
      ∑ j ∈ Finset.Icc 1 M, ∑ a ∈ B, if j ≤ f a then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.card_filter]
  have hfilt : (Finset.Icc 1 M).filter (fun j => j ≤ f a) = Finset.Icc 1 (f a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hfa := hM a ha
    omega
  rw [hfilt, Nat.card_Icc]
  omega

private lemma layer_cake_le {α : Type} [DecidableEq α] (B : Finset α) (g : α → ℕ) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (B.filter (fun a => j ≤ g a)).card ≤ ∑ a ∈ B, g a := by
  have h1 : ∑ j ∈ Finset.Icc 1 M, (B.filter (fun a => j ≤ g a)).card =
      ∑ j ∈ Finset.Icc 1 M, ∑ a ∈ B, if j ≤ g a then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.card_filter]
  have hsub : (Finset.Icc 1 M).filter (fun j => j ≤ g a) ⊆ Finset.Icc 1 (g a) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    omega
  calc
    ((Finset.Icc 1 M).filter (fun j => j ≤ g a)).card ≤ (Finset.Icc 1 (g a)).card :=
      Finset.card_le_card hsub
    _ = g a := by
      rw [Nat.card_Icc]
      omega

private lemma amenable_quotient {G Q : Type} [Group G] [Group Q] [DecidableEq G] [DecidableEq Q]
    (q : G →* Q) (hq : Function.Surjective q)
    (hAmen : ¬ ∃ K : Finset G, ∃ d : ℝ, 1 < d ∧ ∀ F : Finset G,
      d * (F.card : ℝ) ≤ ((F * K).card : ℝ)) :
    ¬ ∃ K : Finset Q, ∃ d : ℝ, 1 < d ∧ ∀ F : Finset Q,
      d * (F.card : ℝ) ≤ ((F * K).card : ℝ) := by
  rintro ⟨K, d, hd, hK⟩
  apply hAmen
  choose lift hlift using hq
  let KG : Finset G := K.image lift
  refine ⟨KG, d, hd, fun F => ?_⟩
  let fiber : Finset G → Q → Finset G := fun A y => A.filter (fun g => q g = y)
  let f : Q → ℕ := fun y => (fiber F y).card
  let g : Q → ℕ := fun z => (fiber (F * KG) z).card
  let M : ℕ := F.card
  have hF_sum : F.card = ∑ y ∈ F.image q, f y := by
    simpa [f, fiber] using (Finset.card_eq_sum_card_image q F)
  have hFK_sum : (F * KG).card = ∑ z ∈ (F * KG).image q, g z := by
    simpa [g, fiber] using (Finset.card_eq_sum_card_image q (F * KG))
  have hf_le : ∀ y ∈ F.image q, f y ≤ M := fun y _ =>
    Finset.card_filter_le F (fun x => q x = y)
  have hF_lc : (F.card : ℝ) =
      ∑ j ∈ Finset.Icc 1 M, (((F.image q).filter (fun y => j ≤ f y)).card : ℝ) := by
    exact_mod_cast (hF_sum.trans (layer_cake_eq (F.image q) f M hf_le))
  have hFK_lc :
      ∑ j ∈ Finset.Icc 1 M, ((((F * KG).image q).filter (fun z => j ≤ g z)).card : ℝ) ≤
        ((F * KG).card : ℝ) := by
    exact_mod_cast ((layer_cake_le ((F * KG).image q) g M).trans_eq hFK_sum.symm)
  have hstep : ∀ j ∈ Finset.Icc 1 M,
      d * (((F.image q).filter (fun y => j ≤ f y)).card : ℝ) ≤
        ((((F * KG).image q).filter (fun z => j ≤ g z)).card : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    let Fj : Finset Q := (F.image q).filter (fun y => j ≤ f y)
    have hsub : Fj * K ⊆ ((F * KG).image q).filter (fun z => j ≤ g z) := by
      intro z hz
      rcases Finset.mem_mul.mp hz with ⟨y, hy, k, hk, rfl⟩
      have hjy : j ≤ f y := (Finset.mem_filter.mp hy).2
      have hkG : lift k ∈ KG := Finset.mem_image_of_mem lift hk
      have himg_sub : (fiber F y).image (fun x => x * lift k) ⊆ fiber (F * KG) (y * k) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxF, hxq⟩
        refine Finset.mem_filter.mpr ⟨Finset.mul_mem_mul hxF hkG, ?_⟩
        rw [map_mul, hxq, hlift k]
      have hjz : j ≤ g (y * k) := by
        calc
          j ≤ (fiber F y).card := hjy
          _ = ((fiber F y).image (fun x => x * lift k)).card :=
            (Finset.card_image_of_injective _ (mul_left_injective (lift k))).symm
          _ ≤ (fiber (F * KG) (y * k)).card := Finset.card_le_card himg_sub
      have hne : (fiber (F * KG) (y * k)).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_le_iff.mp hj1) hjz)
      obtain ⟨w, hw⟩ := hne
      rcases Finset.mem_filter.mp hw with ⟨hwFK, hwq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, hwFK, hwq⟩, hjz⟩
    have hcard_le : ((Fj * K).card : ℝ) ≤
        ((((F * KG).image q).filter (fun z => j ≤ g z)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact (hK Fj).trans hcard_le
  calc
    d * (F.card : ℝ)
        = d * ∑ j ∈ Finset.Icc 1 M, (((F.image q).filter (fun y => j ≤ f y)).card : ℝ) := by
          rw [hF_lc]
    _ = ∑ j ∈ Finset.Icc 1 M, d * (((F.image q).filter (fun y => j ≤ f y)).card : ℝ) := by
          rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.Icc 1 M, ((((F * KG).image q).filter (fun z => j ≤ g z)).card : ℝ) :=
          Finset.sum_le_sum hstep
    _ ≤ ((F * KG).card : ℝ) := hFK_lc

private lemma no_free_subsemigroup_quotient {G Q : Type} [Group G] [Group Q]
    (q : G →* Q) (hq : Function.Surjective q)
    (hFree : ¬ ∃ a b : G, Function.Injective
      (fun l : List Bool => (l.map (fun bit => if bit then a else b)).prod)) :
    ¬ ∃ a b : Q, Function.Injective
      (fun l : List Bool => (l.map (fun bit => if bit then a else b)).prod) := by
  rintro ⟨a, b, hinj⟩
  apply hFree
  obtain ⟨a', ha'⟩ := hq a
  obtain ⟨b', hb'⟩ := hq b
  refine ⟨a', b', fun l₁ l₂ h => hinj ?_⟩
  have hmap : ∀ l : List Bool,
      q ((l.map (fun bit => if bit then a' else b')).prod) =
        (l.map (fun bit => if bit then a else b)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons bit ls ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih]
      cases bit <;> simp [ha', hb']
  dsimp only at h ⊢
  rw [← hmap l₁, ← hmap l₂, h]

end OMA_mo_60011_R1_H2_R1_H1

open OMA.S_mo_60011
open OMA_mo_60011_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_60011_R1_H2_R1.H1 := by
  intro G _ _ S c t hS hc hball ht hAmen hFree
  classical
  let P : Set (Subgroup G) :=
    {N | ∃ hN : N.Normal, letI : N.Normal := hN
      (∀ n : ℕ, 0 < n → t ^ n ∉ N) ∧
      ∀ n : ℕ, c ^ n ≤ ((ball ((QuotientGroup.mk' N) '' (S : Set G)) n).ncard : ℝ)}
  have hbot : (⊥ : Subgroup G) ∈ P := by
    refine ⟨inferInstance, fun n hn hmem => ht n hn (Subgroup.mem_bot.mp hmem), fun n => ?_⟩
    have hinj : Function.Injective (QuotientGroup.mk' (⊥ : Subgroup G)) :=
      (MonoidHom.ker_eq_bot_iff _).mp (QuotientGroup.ker_mk' ⊥)
    rw [ball_image, Set.ncard_image_of_injective _ hinj]
    exact hball n
  have hchain : ∀ C ⊆ P, IsChain (· ≤ ·) C → C.Nonempty → ∃ ub ∈ P, ∀ N ∈ C, N ≤ ub := by
    intro C hCP hC hCne
    let U : Subgroup G :=
      { carrier := {g : G | ∃ N ∈ C, g ∈ N}
        one_mem' := by
          obtain ⟨N₀, hN₀⟩ := hCne
          exact ⟨N₀, hN₀, N₀.one_mem⟩
        mul_mem' := by
          rintro a b ⟨N₁, hN₁, ha⟩ ⟨N₂, hN₂, hb⟩
          rcases hC.total hN₁ hN₂ with hle | hle
          · exact ⟨N₂, hN₂, N₂.mul_mem (hle ha) hb⟩
          · exact ⟨N₁, hN₁, N₁.mul_mem ha (hle hb)⟩
        inv_mem' := by
          rintro a ⟨N, hN, ha⟩
          exact ⟨N, hN, N.inv_mem ha⟩ }
    have hUN : U.Normal := by
      refine ⟨fun a ha g => ?_⟩
      rcases ha with ⟨N, hN, haN⟩
      obtain ⟨hNN, _, _⟩ := hCP hN
      exact ⟨N, hN, hNN.conj_mem a haN g⟩
    have hleU : ∀ N ∈ C, N ≤ U := fun N hN g hg => ⟨N, hN, hg⟩
    have hU_mem : U ∈ P := by
      refine ⟨hUN, ?_, ?_⟩
      · intro n hn ⟨N, hN, htn⟩
        obtain ⟨_, hNtN, _⟩ := hCP hN
        exact hNtN n hn htn
      · intro n
        let B : Set G := ball (S : Set G) n
        have hB : B.Finite := ball_finite S n
        let D : Set (G × G) := {p ∈ B ×ˢ B | p.1⁻¹ * p.2 ∈ U}
        have hD : D.Finite := (hB.prod hB).subset (fun _ hp => hp.1)
        obtain ⟨N, hN, hND⟩ := exists_chain_upper_of_finite hC hCne hD.toFinset
          (fun p => p.1⁻¹ * p.2) (fun p hp => (hD.mem_toFinset.mp hp).2)
        obtain ⟨hNN, _, hNgN⟩ := hCP hN
        have : N.Normal := hNN
        have : U.Normal := hUN
        have hagree : ∀ x ∈ B, ∀ y ∈ B, x⁻¹ * y ∈ U → x⁻¹ * y ∈ N := by
          intro x hx y hy hxy
          exact hND (x, y) (hD.mem_toFinset.mpr ⟨⟨hx, hy⟩, hxy⟩)
        rw [ball_image, ncard_quotient_eq_of_ball_eq N U (hleU N hN) B hB hagree, ← ball_image]
        exact hNgN n
    exact ⟨U, hU_mem, hleU⟩
  obtain ⟨M, _, hMmax⟩ := zorn_le_nonempty₀ P (fun C hCP hC y hy => hchain C hCP hC ⟨y, hy⟩) ⊥ hbot
  obtain ⟨hMN, hMt, hMg⟩ := hMmax.prop
  have : M.Normal := hMN
  let Q := G ⧸ M
  let q : G →* Q := QuotientGroup.mk' M
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective M
  refine ⟨Q, inferInstance, inferInstance, q, hq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective q hq]
  · intro n
    rw [Finset.coe_image]
    exact hMg n
  · intro n hn hpow
    apply hMt n hn
    rw [← map_pow] at hpow
    exact (QuotientGroup.eq_one_iff (t ^ n)).mp hpow
  · exact amenable_quotient q hq hAmen
  · exact no_free_subsemigroup_quotient q hq hFree
  · intro N hNN hNt hNg
    let L : Subgroup G := N.comap q
    have : L.Normal := inferInstance
    have hML : M ≤ L := by
      intro x hx
      change q x ∈ N
      have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [hqx]
      exact N.one_mem
    have hL_mem : L ∈ P := by
      refine ⟨inferInstance, ?_, ?_⟩
      · intro n hn htn
        apply hNt n hn
        change QuotientGroup.mk' N (q t) ^ n = 1
        rw [← map_pow, ← map_pow]
        exact (QuotientGroup.eq_one_iff (q (t ^ n))).mpr htn
      · intro n
        let ψ : G →* Q ⧸ N := (QuotientGroup.mk' N).comp q
        have hker : L ≤ ψ.ker := by
          intro x hx
          change QuotientGroup.mk' N (q x) = 1
          exact (QuotientGroup.eq_one_iff (q x)).mpr hx
        let e : G ⧸ L →* Q ⧸ N := QuotientGroup.lift L ψ hker
        have he_inj : Function.Injective e := by
          rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
          intro y hy
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective L y
          have hx : QuotientGroup.mk' N (q x) = 1 := hy
          have hxL : x ∈ L := (QuotientGroup.eq_one_iff (q x)).mp hx
          exact (QuotientGroup.eq_one_iff x).mpr hxL
        have himg : (QuotientGroup.mk' N) '' (S.image q : Set Q) =
            e '' ((QuotientGroup.mk' L) '' (S : Set G)) := by
          rw [Finset.coe_image, ← Set.image_comp, ← Set.image_comp]
          rfl
        have hnc : ((ball ((QuotientGroup.mk' N) '' (S.image q : Set Q)) n).ncard : ℝ) =
            ((ball ((QuotientGroup.mk' L) '' (S : Set G)) n).ncard : ℝ) := by
          rw [himg, ball_image, Set.ncard_image_of_injective _ he_inj]
        rw [← hnc]
        exact hNg n
    have hLM : M = L := hMmax.eq_of_le hL_mem hML
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hq y
    have hxL : x ∈ L := hy
    have hxM : x ∈ M := hLM ▸ hxL
    exact (QuotientGroup.eq_one_iff x).mpr hxM
