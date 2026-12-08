import OMAReductions.R_mo_195557_R1
import Mathlib

/-! Proof of `OMA.R_mo_195557_R1.H2`: Foster's upper bound `∑ s ∈ S, freeR S 1 s ≤ 2`
for every finite-by-Z group `G` with a finite symmetric generating set `S` not containing `1`.

We establish left-translation invariance and symmetry of `freeR`, prove Foster's inequality
`∑ e ∈ E(V), freeR S e.1 e.2 ≤ V.card` on any finite vertex subset `V ⊆ G` by constructing
minimum-energy unit currents via orthogonal projection onto the image of the edge-vertex
incidence operator using `stdOrthonormalBasis`, and apply this bound to finite strips
`V_N = {g ∈ G | 0 ≤ ψ(g) < N}` along a homomorphism `φ : G →* Multiplicative ℤ` with
finite kernel as `N → ∞`. -/

namespace OMA.P_mo_195557_R1_H2

open OMA.S_mo_195557 OMA.R_mo_195557_R1
open scoped InnerProductSpace

private lemma freeR_nonneg {G : Type} [Group G] (S : Finset G) (x y : G) :
    0 ≤ freeR S x y := by
  apply Real.sInf_nonneg
  rintro _ ⟨f, _, _, rfl⟩
  unfold energy Finsupp.sum
  positivity

private lemma net_neg {G : Type} (f : Current G) (v : G) :
    net (-f) v = -net f v := by
  classical
  have h : ∀ g : Current G, net g v = g.sum (fun e i => if e.1 = v then i else 0) := fun _ => rfl
  rw [h, h]
  have hsupp : (-f).support = f.support := Finsupp.support_neg f
  unfold Finsupp.sum
  rw [hsupp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finsupp.neg_apply]
  split_ifs <;> ring

private lemma energy_neg {G : Type} (f : Current G) :
    energy (-f) = energy f := by
  unfold energy Finsupp.sum
  rw [Finsupp.support_neg]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finsupp.neg_apply, neg_sq]

private lemma unitFlow_neg {G : Type} [Group G] {S : Finset G} {x y : G} {f : Current G}
    (hf : unitFlow S x y f) : unitFlow S y x (-f) := by
  classical
  rcases hf with ⟨hanti, hsupp, hnet⟩
  refine ⟨fun a b => ?_, fun e he => ?_, fun v => ?_⟩
  · simp only [Finsupp.neg_apply]
    rw [hanti a b]
  · rw [Finsupp.support_neg] at he
    exact hsupp e he
  · rw [net_neg, hnet v]
    ring

private lemma freeR_symm {G : Type} [Group G] (S : Finset G) (x y : G) :
    freeR S x y = freeR S y x := by
  unfold freeR
  congr 1
  ext t
  constructor
  · rintro ⟨f, hf, -, rfl⟩
    exact ⟨-f, unitFlow_neg hf, trivial, energy_neg f⟩
  · rintro ⟨f, hf, -, rfl⟩
    exact ⟨-f, unitFlow_neg hf, trivial, energy_neg f⟩

private noncomputable def shiftCurrent {G : Type} [Group G] (z : G) (f : Current G) :
    Current G :=
  Finsupp.equivMapDomain (Equiv.prodCongr (Equiv.mulLeft z) (Equiv.mulLeft z)) f

private lemma shiftCurrent_apply {G : Type} [Group G] (z : G) (f : Current G) (a b : G) :
    shiftCurrent z f (a, b) = f (z⁻¹ * a, z⁻¹ * b) := by
  unfold shiftCurrent
  rw [Finsupp.equivMapDomain_apply]
  rfl

private lemma energy_shiftCurrent {G : Type} [Group G] (z : G) (f : Current G) :
    energy (shiftCurrent z f) = energy f := by
  unfold energy shiftCurrent
  congr 1
  exact Finsupp.sum_equivMapDomain _ _ _

private lemma net_shiftCurrent {G : Type} [Group G] (z : G) (f : Current G) (v : G) :
    net (shiftCurrent z f) v = net f (z⁻¹ * v) := by
  classical
  change (Finsupp.equivMapDomain _ f).sum (fun (e : G × G) i => if e.1 = v then i else 0) =
    f.sum (fun (e : G × G) i => if e.1 = z⁻¹ * v then i else 0)
  rw [Finsupp.sum_equivMapDomain]
  refine Finsupp.sum_congr fun e _ => ?_
  change (if z * e.1 = v then f e else 0) = if e.1 = z⁻¹ * v then f e else 0
  have hiff : z * e.1 = v ↔ e.1 = z⁻¹ * v := by
    constructor <;> intro h
    · rw [← h, inv_mul_cancel_left]
    · rw [h, mul_inv_cancel_left]
  simp only [hiff]

private lemma unitFlow_shiftCurrent {G : Type} [Group G] {S : Finset G} {x y : G}
    (z : G) {f : Current G} (hf : unitFlow S x y f) :
    unitFlow S (z * x) (z * y) (shiftCurrent z f) := by
  classical
  rcases hf with ⟨hanti, hsupp, hnet⟩
  refine ⟨fun a b => ?_, fun e he => ?_, fun v => ?_⟩
  · rw [shiftCurrent_apply, shiftCurrent_apply]
    exact hanti (z⁻¹ * a) (z⁻¹ * b)
  · rw [Finsupp.mem_support_iff, shiftCurrent_apply] at he
    have hmem : (z⁻¹ * e.1, z⁻¹ * e.2) ∈ f.support := Finsupp.mem_support_iff.mpr he
    have hs := hsupp (z⁻¹ * e.1, z⁻¹ * e.2) hmem
    simpa [mul_assoc] using hs
  · rw [net_shiftCurrent, hnet (z⁻¹ * v)]
    have hx : z⁻¹ * v = x ↔ v = z * x := by
      constructor <;> intro h
      · rw [← h, mul_inv_cancel_left]
      · rw [h, inv_mul_cancel_left]
    have hy : z⁻¹ * v = y ↔ v = z * y := by
      constructor <;> intro h
      · rw [← h, mul_inv_cancel_left]
      · rw [h, inv_mul_cancel_left]
    simp only [hx, hy]

private lemma freeR_mul_left {G : Type} [Group G] (S : Finset G) (z x y : G) :
    freeR S (z * x) (z * y) = freeR S x y := by
  unfold freeR
  congr 1
  ext t
  constructor
  · rintro ⟨f, hf, -, rfl⟩
    refine ⟨shiftCurrent z⁻¹ f, ?_, trivial, energy_shiftCurrent z⁻¹ f⟩
    simpa [inv_mul_cancel_left] using unitFlow_shiftCurrent z⁻¹ hf
  · rintro ⟨f, hf, -, rfl⟩
    exact ⟨shiftCurrent z f, unitFlow_shiftCurrent z hf, trivial, energy_shiftCurrent z f⟩

private lemma net_add {G : Type} (f g : Current G) (v : G) :
    net (f + g) v = net f v + net g v := by
  classical
  change (f + g).sum (fun e i => if e.1 = v then i else 0) =
    f.sum (fun e i => if e.1 = v then i else 0) +
    g.sum (fun e i => if e.1 = v then i else 0)
  exact Finsupp.sum_add_index (fun _ _ => by simp) (fun _ _ _ _ => by split_ifs <;> ring)

private lemma net_sub {G : Type} (f g : Current G) (v : G) :
    net (f - g) v = net f v - net g v := by
  rw [sub_eq_add_neg, net_add, net_neg, sub_eq_add_neg]

private lemma net_zero {G : Type} (v : G) : net (0 : Current G) v = 0 := by
  classical
  change (0 : Current G).sum (fun e i => if e.1 = v then i else 0) = 0
  exact Finsupp.sum_zero_index

private lemma net_finset_sum {G : Type} {ι : Type*} (s : Finset ι) (F : ι → Current G) (v : G) :
    net (∑ i ∈ s, F i) v = ∑ i ∈ s, net (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [net_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, net_add, ih]

private lemma net_single {G : Type} (a b : G) (c : ℝ) (v : G) [Decidable (a = v)] :
    net (Finsupp.single (a, b) c) v = if a = v then c else 0 := by
  classical
  change (Finsupp.single (a, b) c).sum (fun (e : G × G) i => if e.1 = v then i else 0) =
    if a = v then c else 0
  rw [Finsupp.sum_single_index (by simp)]
  by_cases h : a = v <;> simp [h]

/-- Foster's upper bound on any finite vertex subset `V ⊆ G`: the sum of `freeR` over all
ordered Cayley edges inside `V` is at most `2 * V.card`. -/
private lemma foster_on_finset {G : Type} [Group G] [DecidableEq G] {S : Finset G}
    (h1 : (1 : G) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (V : Finset G) :
    ∑ u ∈ V, ∑ s ∈ S with u * s ∈ V, freeR S u (u * s) ≤ 2 * (V.card : ℝ) := by
  let idx : ↥V ≃ Fin V.card := V.equivFin
  let E : Finset (↥V × ↥V) :=
    Finset.univ.filter (fun p : ↥V × ↥V => idx p.1 < idx p.2 ∧ (p.1 : G)⁻¹ * (p.2 : G) ∈ S)
  -- Incidence map B : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ↥E
  let B : (↥V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ↥E :=
    { toFun := fun φ => (WithLp.equiv 2 (↥E → ℝ)).symm (fun e => φ e.1.1 - φ e.1.2)
      map_add' := fun φ₁ φ₂ => by
        ext e
        change (φ₁ e.1.1 + φ₂ e.1.1) - (φ₁ e.1.2 + φ₂ e.1.2) =
          (φ₁ e.1.1 - φ₁ e.1.2) + (φ₂ e.1.1 - φ₂ e.1.2)
        ring
      map_smul' := fun c φ => by
        ext e
        change c * φ e.1.1 - c * φ e.1.2 = c * (φ e.1.1 - φ e.1.2)
        ring }
  let W : Submodule ℝ (EuclideanSpace ℝ ↥E) := LinearMap.range B
  let w : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let wv : Fin (Module.finrank ℝ W) → EuclideanSpace ℝ ↥E := fun i => (w i : EuclideanSpace ℝ ↥E)
  have hw_ortho : Orthonormal ℝ wv := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij := orthonormal_iff_ite.mp w.orthonormal i j
    simpa [wv] using hij
  -- For each oriented edge e ∈ E, construct the projected current g e and verify freeR bound
  have hedge : ∀ e : ↥E, freeR S (e.1.1 : G) (e.1.2 : G) ≤ ∑ i, (wv i e) ^ 2 := by
    intro e
    let g : EuclideanSpace ℝ ↥E := ∑ i, (wv i e) • wv i
    -- Projection property: ⟪g, u⟫ = u e for every u ∈ W
    have hg_proj : ∀ u : EuclideanSpace ℝ ↥E, u ∈ W → ⟪g, u⟫_ℝ = u e := by
      intro u hu
      have hrepr : ∑ i, ⟪wv i, u⟫_ℝ • wv i = u := by
        have h1 := congrArg Subtype.val (w.sum_repr' ⟨u, hu⟩)
        simpa [wv, AddSubmonoidClass.coe_finsetSum] using h1
      have hLHS : ⟪g, u⟫_ℝ = ∑ i, (wv i e) * ⟪wv i, u⟫_ℝ := by
        simp only [g, sum_inner, real_inner_smul_left]
      have hRHS : u e = ∑ i, ⟪wv i, u⟫_ℝ * (wv i e) := by
        conv_lhs => rw [← hrepr]
        simp
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    -- Build the Finsupp current f_e from g
    let f : Current G :=
      ∑ e' : ↥E, (Finsupp.single ((e'.1.1 : G), (e'.1.2 : G)) (g e') -
                  Finsupp.single ((e'.1.2 : G), (e'.1.1 : G)) (g e'))
    -- Basic distinctness properties for oriented edges in E
    have hidx_lt : ∀ e' : ↥E, idx e'.1.1 < idx e'.1.2 := fun e' =>
      (Finset.mem_filter.mp e'.2).2.1
    have hne_end : ∀ e' : ↥E, (e'.1.1 : G) ≠ (e'.1.2 : G) := fun e' h => by
      have hsub : e'.1.1 = e'.1.2 := Subtype.ext h
      exact (ne_of_lt (hidx_lt e')) (congrArg idx hsub)
    have hfwd_inj : Function.Injective (fun e' : ↥E => ((e'.1.1 : G), (e'.1.2 : G))) := by
      intro e1 e2 heq
      have h1 : e1.1.1 = e2.1.1 := Subtype.ext (congrArg Prod.fst heq)
      have h2 : e1.1.2 = e2.1.2 := Subtype.ext (congrArg Prod.snd heq)
      exact Subtype.ext (Prod.ext h1 h2)
    have hbwd_inj : Function.Injective (fun e' : ↥E => ((e'.1.2 : G), (e'.1.1 : G))) := by
      intro e1 e2 heq
      have h1 : e1.1.2 = e2.1.2 := Subtype.ext (congrArg Prod.fst heq)
      have h2 : e1.1.1 = e2.1.1 := Subtype.ext (congrArg Prod.snd heq)
      exact Subtype.ext (Prod.ext h2 h1)
    have hfwd_ne_bwd : ∀ e1 e2 : ↥E,
        ((e1.1.1 : G), (e1.1.2 : G)) ≠ ((e2.1.2 : G), (e2.1.1 : G)) := by
      intro e1 e2 heq
      have h1 : e1.1.1 = e2.1.2 := Subtype.ext (congrArg Prod.fst heq)
      have h2 : e1.1.2 = e2.1.1 := Subtype.ext (congrArg Prod.snd heq)
      have hlt1 := hidx_lt e1
      have hlt2 := hidx_lt e2
      rw [h1, h2] at hlt1
      exact lt_asymm hlt1 hlt2
    -- 1. Verify unitFlow S e.1.1 e.1.2 f
    have hunit : unitFlow S (e.1.1 : G) (e.1.2 : G) f := by
      classical
      refine ⟨?_, ?_, ?_⟩
      · -- Antisymmetry
        intro a b
        simp only [f, Finsupp.finsetSum_apply, Finsupp.sub_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e' _ => ?_
        by_cases h1 : ((e'.1.1 : G), (e'.1.2 : G)) = (a, b)
        · have h2 : ((e'.1.2 : G), (e'.1.1 : G)) = (b, a) := by
            rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
          have h3 : ((e'.1.2 : G), (e'.1.1 : G)) ≠ (a, b) := by
            intro hc; rw [← h1] at hc; exact hne_end e' (Prod.mk.inj hc).1.symm
          have h4 : ((e'.1.1 : G), (e'.1.2 : G)) ≠ (b, a) := by
            intro hc; rw [← h2] at hc; exact hne_end e' (Prod.mk.inj hc).1
          rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply,
            if_pos h1, if_neg h3, if_neg h4, if_pos h2]
          ring
        · by_cases h2 : ((e'.1.2 : G), (e'.1.1 : G)) = (a, b)
          · have h1' : ((e'.1.1 : G), (e'.1.2 : G)) = (b, a) := by
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
            have h4 : ((e'.1.2 : G), (e'.1.1 : G)) ≠ (b, a) := by
              intro hc; rw [← h1'] at hc; exact hne_end e' (Prod.mk.inj hc).1.symm
            rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply,
              if_neg h1, if_pos h2, if_pos h1', if_neg h4]
            ring
          · have h1' : ((e'.1.1 : G), (e'.1.2 : G)) ≠ (b, a) := by
              intro hc; exact h2 (by rcases Prod.mk.inj hc with ⟨rfl, rfl⟩; rfl)
            have h2' : ((e'.1.2 : G), (e'.1.1 : G)) ≠ (b, a) := by
              intro hc; exact h1 (by rcases Prod.mk.inj hc with ⟨rfl, rfl⟩; rfl)
            rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply,
              if_neg h1, if_neg h2, if_neg h1', if_neg h2']
            ring
      · -- Support lies in Cayley edges
        intro p hp
        rw [Finsupp.mem_support_iff] at hp
        have hex : ∃ e' : ↥E,
            (Finsupp.single ((e'.1.1 : G), (e'.1.2 : G)) (g e') -
             Finsupp.single ((e'.1.2 : G), (e'.1.1 : G)) (g e')) p ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hp
          simp only [f, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun e' _ => hall e'
        obtain ⟨e', he'⟩ := hex
        have hs' : (e'.1.1 : G)⁻¹ * (e'.1.2 : G) ∈ S := (Finset.mem_filter.mp e'.2).2.2
        by_cases h1 : ((e'.1.1 : G), (e'.1.2 : G)) = p
        · rw [← h1]; exact hs'
        · by_cases h2 : ((e'.1.2 : G), (e'.1.1 : G)) = p
          · rw [← h2]
            have hinv : ((e'.1.2 : G)⁻¹ * (e'.1.1 : G)) = ((e'.1.1 : G)⁻¹ * (e'.1.2 : G))⁻¹ := by
              simp
            rw [hinv]
            exact hsym _ hs'
          · exfalso
            apply he'
            simp [Finsupp.sub_apply, Finsupp.single_apply, h1, h2]
      · -- Net flow condition
        intro v
        have hnet_f : net f v =
            ∑ e' : ↥E, g e' * ((if (e'.1.1 : G) = v then (1 : ℝ) else 0) -
                               (if (e'.1.2 : G) = v then (1 : ℝ) else 0)) := by
          simp only [f, net_finset_sum, net_sub, net_single]
          refine Finset.sum_congr rfl fun e' _ => ?_
          by_cases h1 : (e'.1.1 : G) = v <;> by_cases h2 : (e'.1.2 : G) = v <;> simp [h1, h2]
        rw [hnet_f]
        by_cases hv : v ∈ V
        · let v' : ↥V := ⟨v, hv⟩
          let φ : ↥V → ℝ := fun x => if x = v' then 1 else 0
          have hBφ : ⟪g, B φ⟫_ℝ = (B φ) e := hg_proj (B φ) ⟨φ, rfl⟩
          have hLHS : ⟪g, B φ⟫_ℝ =
              ∑ e' : ↥E, g e' * ((if (e'.1.1 : G) = v then (1 : ℝ) else 0) -
                                 (if (e'.1.2 : G) = v then (1 : ℝ) else 0)) := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun e' _ => ?_
            rw [RCLike.inner_apply, conj_trivial, mul_comm]
            change g e' * ((if e'.1.1 = v' then (1 : ℝ) else 0) -
                           (if e'.1.2 = v' then (1 : ℝ) else 0)) = _
            have h1 : (e'.1.1 = v') ↔ ((e'.1.1 : G) = v) := by
              simp [v', Subtype.ext_iff]
            have h2 : (e'.1.2 = v') ↔ ((e'.1.2 : G) = v) := by
              simp [v', Subtype.ext_iff]
            simp only [h1, h2]
          have hRHS : (B φ) e =
              (if v = (e.1.1 : G) then (1 : ℝ) else 0) -
              (if v = (e.1.2 : G) then (1 : ℝ) else 0) := by
            change (if e.1.1 = v' then (1 : ℝ) else 0) - (if e.1.2 = v' then (1 : ℝ) else 0) = _
            have h1 : (e.1.1 = v') ↔ (v = (e.1.1 : G)) := by
              simp [v', Subtype.ext_iff, eq_comm]
            have h2 : (e.1.2 = v') ↔ (v = (e.1.2 : G)) := by
              simp [v', Subtype.ext_iff, eq_comm]
            simp only [h1, h2]
          rw [← hLHS, hBφ, hRHS]
          by_cases hc1 : v = (e.1.1 : G) <;> by_cases hc2 : v = (e.1.2 : G) <;> simp [hc1, hc2]
        · have hne1 : v ≠ (e.1.1 : G) := fun h => hv (h ▸ e.1.1.2)
          have hne2 : v ≠ (e.1.2 : G) := fun h => hv (h ▸ e.1.2.2)
          simp only [hne1, hne2, ↓reduceIte, sub_self]
          refine Finset.sum_eq_zero fun e' _ => ?_
          have h1 : (e'.1.1 : G) ≠ v := fun h => hv (h ▸ e'.1.1.2)
          have h2 : (e'.1.2 : G) ≠ v := fun h => hv (h ▸ e'.1.2.2)
          simp [h1, h2]
    -- 2. Compute energy f = ∑ i, (wv i e)^2
    have henergy : energy f = ∑ i, (wv i e) ^ 2 := by
      let Sfwd : Finset (G × G) := Finset.univ.image (fun e' : ↥E => ((e'.1.1 : G), (e'.1.2 : G)))
      let Sbwd : Finset (G × G) := Finset.univ.image (fun e' : ↥E => ((e'.1.2 : G), (e'.1.1 : G)))
      have hdisj : Disjoint Sfwd Sbwd := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨e1, -, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨e2, -, h2⟩ := Finset.mem_image.mp hp2
        exact hfwd_ne_bwd e1 e2 h2.symm
      have hsub : f.support ⊆ Sfwd ∪ Sbwd := by
        intro p hp
        rw [Finsupp.mem_support_iff] at hp
        by_contra hnot
        apply hp
        simp only [f, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun e' _ => ?_
        have h1 : ((e'.1.1 : G), (e'.1.2 : G)) ≠ p := fun h => hnot (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, h⟩))
        have h2 : ((e'.1.2 : G), (e'.1.1 : G)) ≠ p := fun h => hnot (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, h⟩))
        simp [Finsupp.sub_apply, Finsupp.single_apply, h1, h2]
      have hf_fwd : ∀ e' : ↥E, f ((e'.1.1 : G), (e'.1.2 : G)) = g e' := by
        intro e'
        simp only [f, Finsupp.finsetSum_apply, Finsupp.sub_apply]
        rw [Finset.sum_eq_single e']
        · have hne : ((e'.1.2 : G), (e'.1.1 : G)) ≠ ((e'.1.1 : G), (e'.1.2 : G)) :=
            (hfwd_ne_bwd e' e').symm
          simp [Finsupp.single_apply, hne]
        · intro e'' _ hne''
          have h1 : ((e''.1.1 : G), (e''.1.2 : G)) ≠ ((e'.1.1 : G), (e'.1.2 : G)) :=
            fun h => hne'' (hfwd_inj h)
          have h2 : ((e''.1.2 : G), (e''.1.1 : G)) ≠ ((e'.1.1 : G), (e'.1.2 : G)) :=
            (hfwd_ne_bwd e' e'').symm
          simp [Finsupp.single_apply, h1, h2]
        · intro h; exact absurd (Finset.mem_univ e') h
      have hf_bwd : ∀ e' : ↥E, f ((e'.1.2 : G), (e'.1.1 : G)) = -g e' := by
        intro e'
        rw [hunit.1, hf_fwd]
      have hsum_sq : f.sum (fun _ i => i ^ 2) = 2 * ∑ e' : ↥E, (g e') ^ 2 := by
        rw [Finsupp.sum_of_support_subset f hsub _ (fun _ _ => by ring)]
        rw [Finset.sum_union hdisj]
        rw [Finset.sum_image (fun a _ b _ h => hfwd_inj h),
            Finset.sum_image (fun a _ b _ h => hbwd_inj h)]
        simp only [hf_fwd, hf_bwd, neg_sq]
        ring
      have hinner_g : ∑ e' : ↥E, (g e') ^ 2 = ⟪g, g⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [RCLike.inner_apply, conj_trivial, sq]
      have hgg : ⟪g, g⟫_ℝ = ∑ i, (wv i e) ^ 2 := by
        simp only [g, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · have h1 := (orthonormal_iff_ite.mp hw_ortho) i i
          simp only [↓reduceIte] at h1
          rw [h1]; ring
        · intro j _ hji
          have h0 := (orthonormal_iff_ite.mp hw_ortho) j i
          simp only [hji, ↓reduceIte] at h0
          rw [h0]; ring
        · intro h; exact absurd (Finset.mem_univ i) h
      unfold energy
      rw [hsum_sq, hinner_g, hgg]
      ring
    -- Conclude freeR ≤ energy f
    calc freeR S (e.1.1 : G) (e.1.2 : G)
        ≤ energy f := csInf_le (OMA.R_mo_195557_R1.bounded S _ _ _) ⟨f, hunit, trivial, rfl⟩
      _ = ∑ i, (wv i e) ^ 2 := henergy
  -- Sum hedge over all e : ↥E
  have hsum_E : ∑ e : ↥E, freeR S (e.1.1 : G) (e.1.2 : G) ≤ (V.card : ℝ) := by
    calc ∑ e : ↥E, freeR S (e.1.1 : G) (e.1.2 : G)
        ≤ ∑ e : ↥E, ∑ i, (wv i e) ^ 2 := Finset.sum_le_sum fun e _ => hedge e
      _ = ∑ i, ∑ e : ↥E, (wv i e) ^ 2 := Finset.sum_comm
      _ = ∑ i : Fin (Module.finrank ℝ W), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ⟪wv i, wv i⟫_ℝ = 1 := by
            simpa using (orthonormal_iff_ite.mp hw_ortho) i i
          rw [PiLp.inner_apply] at h1
          simpa [RCLike.inner_apply, sq] using h1
      _ = (Module.finrank ℝ W : ℝ) := by simp
      _ ≤ (V.card : ℝ) := by
          exact_mod_cast (LinearMap.finrank_range_le B).trans (by
            rw [Module.finrank_pi, Fintype.card_coe])
  -- Relate the sum over ordered pairs (u ∈ V, s ∈ S with u * s ∈ V) to 2 * ∑ e : ↥E
  have hdouble :
      ∑ u ∈ V, ∑ s ∈ S with u * s ∈ V, freeR S u (u * s) =
      2 * ∑ e : ↥E, freeR S (e.1.1 : G) (e.1.2 : G) := by
    let P : Finset (↥V × ↥S) := Finset.univ.filter (fun p : ↥V × ↥S => (p.1 : G) * (p.2 : G) ∈ V)
    have hLHS : ∑ u ∈ V, ∑ s ∈ S with u * s ∈ V, freeR S u (u * s) =
        ∑ p ∈ P, freeR S (p.1 : G) ((p.1 : G) * (p.2 : G)) := by
      have h1 : ∑ u ∈ V, ∑ s ∈ S with u * s ∈ V, freeR S u (u * s) =
          ∑ u : ↥V, ∑ s : ↥S,
            if (u : G) * (s : G) ∈ V then freeR S (u : G) ((u : G) * (s : G)) else 0 := by
        rw [← Finset.sum_attach V]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_filter, ← Finset.sum_attach S]
        rfl
      rw [h1]
      simp only [P, Finset.sum_filter, ← Fintype.sum_prod_type']
    rw [hLHS]
    have hRHS : 2 * ∑ e : ↥E, freeR S (e.1.1 : G) (e.1.2 : G) =
        ∑ x : ↥E ⊕ ↥E, Sum.elim (fun e : ↥E => freeR S (e.1.1 : G) (e.1.2 : G))
                                (fun e : ↥E => freeR S (e.1.1 : G) (e.1.2 : G)) x := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
    rw [hRHS]
    -- Explicit bijection between P and ↥E ⊕ ↥E
    refine Finset.sum_bij'
      (fun (p : ↥V × ↥S) (hp : p ∈ P) =>
        let v : ↥V := ⟨(p.1 : G) * (p.2 : G), (Finset.mem_filter.mp hp).2⟩
        if h : idx p.1 < idx v then
          Sum.inl ⟨(p.1, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by
            simpa [v] using p.2.2⟩⟩
        else
          Sum.inr ⟨(v, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hne : p.1 ≠ v := fun heq => by
              have hval : (p.1 : G) = (p.1 : G) * (p.2 : G) := congrArg Subtype.val heq
              have hs1 : (p.2 : G) = 1 := by
                have := congrArg (fun x => (p.1 : G)⁻¹ * x) hval
                simpa using this.symm
              exact h1 (hs1 ▸ p.2.2)
            exact lt_of_le_of_ne (not_lt.mp h) (fun hidx => hne (idx.injective hidx).symm), by
            have hinv : (v : G)⁻¹ * (p.1 : G) = (p.2 : G)⁻¹ := by
              change ((p.1 : G) * (p.2 : G))⁻¹ * (p.1 : G) = (p.2 : G)⁻¹
              simp [mul_assoc]
            rw [hinv]
            exact hsym _ p.2.2⟩⟩)
      (fun (x : ↥E ⊕ ↥E) (_ : x ∈ Finset.univ) =>
        match x with
        | Sum.inl e =>
            (e.1.1, ⟨(e.1.1 : G)⁻¹ * (e.1.2 : G), (Finset.mem_filter.mp e.2).2.2⟩)
        | Sum.inr e =>
            (e.1.2, ⟨(e.1.2 : G)⁻¹ * (e.1.1 : G), by
              have hinv : (e.1.2 : G)⁻¹ * (e.1.1 : G) = ((e.1.1 : G)⁻¹ * (e.1.2 : G))⁻¹ := by
                simp
              rw [hinv]
              exact hsym _ (Finset.mem_filter.mp e.2).2.2⟩))
      (fun _ _ => Finset.mem_univ _)
      (fun x _ => by
        cases x with
        | inl e =>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using e.1.2.2⟩
        | inr e =>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using e.1.1.2⟩)
      (fun p hp => by
        dsimp only
        by_cases hlt : idx p.1 < idx ⟨(p.1 : G) * (p.2 : G), (Finset.mem_filter.mp hp).2⟩
        · rw [dif_pos hlt]; dsimp only
          exact Prod.ext rfl (Subtype.ext (by simp))
        · rw [dif_neg hlt]; dsimp only
          exact Prod.ext rfl (Subtype.ext (by simp)))
      (fun x _ => by
        cases x with
        | inl e =>
          dsimp only
          have hveq : (⟨(e.1.1 : G) * ((e.1.1 : G)⁻¹ * (e.1.2 : G)), by simp [e.1.2.2]⟩ : ↥V) =
              e.1.2 := Subtype.ext (by simp)
          have hlt : idx e.1.1 < idx e.1.2 := (Finset.mem_filter.mp e.2).2.1
          simp only [hveq, hlt, ↓reduceDIte]
        | inr e =>
          dsimp only
          have hveq : (⟨(e.1.2 : G) * ((e.1.2 : G)⁻¹ * (e.1.1 : G)), by simp [e.1.1.2]⟩ : ↥V) =
              e.1.1 := Subtype.ext (by simp)
          have hlt : ¬ idx e.1.2 < idx e.1.1 := not_lt.mpr (le_of_lt (Finset.mem_filter.mp e.2).2.1)
          simp only [hveq, hlt, ↓reduceDIte])
      (fun p hp => by
        dsimp only
        by_cases hlt : idx p.1 < idx ⟨(p.1 : G) * (p.2 : G), (Finset.mem_filter.mp hp).2⟩
        · rw [dif_pos hlt]; rfl
        · rw [dif_neg hlt]; exact freeR_symm S _ _)
  linarith

/-- Main theorem: Foster's upper bound `∑ s ∈ S, freeR S 1 s ≤ 2` for every finite-by-Z group. -/
theorem proof_H2 : OMA.R_mo_195557_R1.H2 := by
  intro G _ S hm hZ
  classical
  rcases hZ with ⟨φ, hsurj, hfin⟩
  let ψ : G → ℤ := fun g => Multiplicative.toAdd (φ g)
  have hψ_mul : ∀ a b : G, ψ (a * b) = ψ a + ψ b := fun a b => by
    simp [ψ]
  have hψ_one : ψ 1 = 0 := by simp [ψ]
  have hψ_inv : ∀ a : G, ψ a⁻¹ = -ψ a := fun a => by simp [ψ]
  have hψ_surj : Function.Surjective ψ := fun n => by
    obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd n)
    exact ⟨g, by simp [ψ, hg]⟩
  choose t ht using hψ_surj
  let Kset : Finset G := hfin.toFinset
  have hmemK : ∀ k : G, k ∈ Kset ↔ ψ k = 0 := fun k => by
    simp only [Kset, Set.Finite.mem_toFinset, SetLike.mem_coe, MonoidHom.mem_ker, ψ]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      have h' := congrArg Multiplicative.ofAdd h
      simpa using h'
  have hKpos : 0 < Kset.card := Finset.card_pos.mpr ⟨1, (hmemK 1).mpr hψ_one⟩
  -- Maximum ψ-displacement of generators in S
  let R : ℕ := S.sup (fun s => (ψ s).natAbs)
  have hR_le : ∀ s ∈ S, -(R : ℤ) ≤ ψ s ∧ ψ s ≤ (R : ℤ) := fun s hs => by
    have hnat : (ψ s).natAbs ≤ R := Finset.le_sup (f := fun x => (ψ x).natAbs) hs
    have habs : |ψ s| ≤ (R : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hnat
    exact abs_le.mp habs
  -- Fiber-strip builder for any interval of integers [a, b)
  let strip : ℕ → ℕ → Finset G := fun a b =>
    (Finset.Ico a b).biUnion (fun i => Kset.image (fun k => t (i : ℤ) * k))
  have hstrip_mem : ∀ a b : ℕ, ∀ g : G,
      g ∈ strip a b ↔ (a : ℤ) ≤ ψ g ∧ ψ g < (b : ℤ) := by
    intro a b g
    simp only [strip, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨i, ⟨hai, hib⟩, k, hk, rfl⟩
      rw [hψ_mul, ht, (hmemK k).mp hk, add_zero]
      exact ⟨by exact_mod_cast hai, by exact_mod_cast hib⟩
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ ψ g := le_trans (Nat.cast_nonneg a) h1
      let i : ℕ := (ψ g).toNat
      have hi_eq : (i : ℤ) = ψ g := Int.toNat_of_nonneg h0
      refine ⟨i, ⟨by omega, by omega⟩, (t (i : ℤ))⁻¹ * g, ?_, by simp⟩
      rw [hmemK, hψ_mul, hψ_inv, ht, hi_eq, neg_add_cancel]
  have hstrip_card : ∀ a b : ℕ, (strip a b).card = (b - a) * Kset.card := by
    intro a b
    rw [Finset.card_biUnion]
    · calc ∑ i ∈ Finset.Ico a b, (Kset.image (fun k => t (i : ℤ) * k)).card
          = ∑ _i ∈ Finset.Ico a b, Kset.card := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact Finset.card_image_of_injective _ (mul_right_injective _)
        _ = (b - a) * Kset.card := by simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hgi hgj
      obtain ⟨ki, hki, rfl⟩ := Finset.mem_image.mp hgi
      obtain ⟨kj, hkj, hEq⟩ := Finset.mem_image.mp hgj
      have hψeq := congrArg ψ hEq
      rw [hψ_mul, hψ_mul, ht, ht, (hmemK ki).mp hki, (hmemK kj).mp hkj, add_zero, add_zero] at hψeq
      exact hij (Int.ofNat.inj hψeq).symm
  -- Quantitative inequality for every strip length N > 2 * R
  let tot : ℝ := ∑ s ∈ S, freeR S 1 s
  have hbound : ∀ N : ℕ, 2 * R < N → ((N : ℝ) - 2 * (R : ℝ)) * tot ≤ 2 * (N : ℝ) := by
    intro N hN
    let V : Finset G := strip 0 N
    let I : Finset G := strip R (N - R)
    have hIV : I ⊆ V := by
      intro g hg
      rw [hstrip_mem] at hg ⊢
      omega
    have hI_edges : ∀ u ∈ I, ∀ s ∈ S, u * s ∈ V := by
      intro u hu s hs
      rw [hstrip_mem] at hu ⊢
      rw [hψ_mul]
      have ⟨hs1, hs2⟩ := hR_le s hs
      omega
    have hI_sum : (I.card : ℝ) * tot ≤ ∑ u ∈ V, ∑ s ∈ S with u * s ∈ V, freeR S u (u * s) := by
      calc (I.card : ℝ) * tot
          = ∑ _u ∈ I, ∑ s ∈ S, freeR S 1 s := by simp [tot]
        _ = ∑ u ∈ I, ∑ s ∈ S, freeR S u (u * s) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
            simpa using (freeR_mul_left S u 1 s).symm
        _ = ∑ u ∈ I, ∑ s ∈ S with u * s ∈ V, freeR S u (u * s) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hfilt : S.filter (fun s => u * s ∈ V) = S :=
              Finset.filter_true_of_mem fun s hs => hI_edges u hu s hs
            rw [hfilt]
        _ ≤ ∑ u ∈ V, ∑ s ∈ S with u * s ∈ V, freeR S u (u * s) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hIV fun u _ _ => ?_
            exact Finset.sum_nonneg fun s _ => freeR_nonneg S u (u * s)
    have hfoster : ∑ u ∈ V, ∑ s ∈ S with u * s ∈ V, freeR S u (u * s) ≤ 2 * (V.card : ℝ) :=
      foster_on_finset hm.1 hm.2.1 V
    have hVcard : (V.card : ℝ) = (N : ℝ) * (Kset.card : ℝ) := by
      have h := hstrip_card 0 N
      simp only [Nat.sub_zero] at h
      exact_mod_cast h
    have hIcard : (I.card : ℝ) = ((N : ℝ) - 2 * (R : ℝ)) * (Kset.card : ℝ) := by
      have h := hstrip_card R (N - R)
      have hsub : N - R - R = N - 2 * R := by omega
      rw [hsub] at h
      have hcast : ((N - 2 * R : ℕ) : ℝ) = (N : ℝ) - 2 * (R : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      rw [← hcast]
      exact_mod_cast h
    have hKposR : (0 : ℝ) < (Kset.card : ℝ) := Nat.cast_pos.mpr hKpos
    have hcomb : ((N : ℝ) - 2 * (R : ℝ)) * (Kset.card : ℝ) * tot ≤ 2 * ((N : ℝ) * (Kset.card : ℝ)) := by
      rw [← hIcard, ← hVcard]
      exact hI_sum.trans hfoster
    nlinarith
  -- Let N → ∞ to conclude tot ≤ 2
  change tot ≤ 2
  by_contra hgt
  push Not at hgt
  have hε : 0 < tot - 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * (R : ℝ)) (2 * (R : ℝ) * tot / (tot - 2)))
  have hN1 : 2 * (R : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 2 * (R : ℝ) * tot / (tot - 2) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hNnat : 2 * R < N := by
    have : ((2 * R : ℕ) : ℝ) < (N : ℝ) := by push_cast; exact hN1
    exact Nat.cast_lt.mp this
  have hle := hbound N hNnat
  have hmul : 2 * (R : ℝ) * tot < (N : ℝ) * (tot - 2) := (div_lt_iff₀ hε).mp hN2
  linarith

end OMA.P_mo_195557_R1_H2

theorem OMA.solution : OMA.R_mo_195557_R1.H2 :=
  OMA.P_mo_195557_R1_H2.proof_H2
