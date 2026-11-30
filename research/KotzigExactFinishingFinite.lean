import research.KotzigExactAssembly
import research.KotzigRepletePartitionFinite
import research.KotzigAlmostCoverWhp

/-! # Finite exact-palette matching from the Case A reservoir properties

Deterministic part of MPS Lemma 2.6, including selection of the replete
partitions. The random inputs are precisely the uniform absorber, degree
and surplus-matching properties. All matching and palette sizes are integral. -/
namespace KotzigExactFinishingFinite
open Finset Filter KotzigRandomSwitcher KotzigCyclicPrescribed KotzigCoupling KotzigReservoir
  KotzigRandomAbsorber KotzigDistributive KotzigAlmostCoverWhp KotzigRepletePartition

/-- Explicit sampling gates replace the two eventual fixed-density thresholds. -/
theorem from_reservoirs (n : ℕ) (hn : 0 < n) (ξ p δ : ℝ)
    (ξ0 : 0 < ξ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (δ0 : 0 < δ)
    (splitGate : 4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((ξ/6)/96))*(ξ/6)*n/2) < 1)
    (thinGate : 4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (δ/96))*δ*n/2) < 1) :
    ∀ (V₁ W₂ X Z : Finset (Host n)) (A B I : Finset (Fin n)) (w : Fin n ⊕ Host n → Bool)
      (r extra σ α : ℝ) (Q l s : ℕ),
    let D := rainbowPool w
    let W₃ := bitSet (fun u => w (.inr u))
    Disjoint V₁ W₂ → Disjoint (V₁ ∪ W₂) W₃ → Disjoint (V₁ ∪ W₂ ∪ W₃) Z →
    Disjoint X V₁ → Disjoint A B → Disjoint (A ∪ B) D → I ⊆ A →
    X.card = A.card+B.card+D.card → s ≤ A.card → l ≤ B.card → 0 < B.card → B.card ≤ Q →
    (X.card:ℝ) ≤ (r+extra)*n → σ*n ≤ s →
    (∀ d, ξ*n ≤ ((edges (nd n hn) X Z d).card:ℝ)) →
    (1200*(Q:ℝ)+2*(99+2*α*n))*4 < ξ*n/3 →
    4*((B.card:ℝ)+D.card) ≤ ξ*n/6 →
    p*X.card+δ*n ≤ (l:ℝ)+s → 8*(s:ℝ) < p*(ξ*n/6)-δ*n →
    Matchable hn V₁ I r extra σ →
    (∀ u ∈ X, 3*l ≤ (W₂.filter (fun v => v ≠ u ∧ nd n hn u v ∈ B)).card) →
    Good (nd n hn) α Q w →
    ∃ M, Covers (nd n hn) M X (V₁ ∪ W₂ ∪ W₃ ∪ Z) (A ∪ B ∪ D) := by
  have split := KotzigRepletePartitionFinite.split_target n hn ξ ξ0 splitGate
  have thin := KotzigRepletePartitionFinite.thin_source n hn p δ p0 p1 δ0 thinGate
  intro V₁ W₂ X Z A B I w r extra σ α Q l s D W₃ d12 d3 dz xv ab abd ia total sa lb bp bq
    xmax surplus rich room loss small retain matchable degree good
  let c := nd n hn
  have sym := nd_symm hn
  have two := nd_two hn
  obtain ⟨Z₁,Z₂,zdis,zall,rez⟩ := split c sym two X Z rich
  have db : Disjoint D B := (abd.mono_left (subset_union_right (s₁:=A))).symm
  obtain ⟨X₃,T₃,x3sub,t3sub,_,x3size,flex⟩ := good.2 B.card (B.card-l) bp bq X Z₂ B db
    (Nat.sub_le ..) le_rfl (fun d _ => by simpa only [Fintype.card_fin] using room.trans_le (rez d).2)
  change X₃.card = D.card+(B.card-l) at x3size
  let X' := X \ X₃
  have x'size : X'.card = A.card+l := by
    have := card_sdiff_add_card_eq_card x3sub
    dsimp [X']; omega
  have prior (d) : ξ*n/6 ≤ ((edges c X' Z₁ d).card:ℝ) := by
    have del := deletion c sym two X Z₁ X₃ d
    have del' : ((edges c X Z₁ d).card:ℝ) ≤ (edges c X' Z₁ d).card + 4*(X₃.card:ℝ) := by exact_mod_cast del
    have len : (X₃.card:ℝ) ≤ (D.card:ℝ)+B.card := by exact_mod_cast (show X₃.card ≤ D.card+B.card by omega)
    linarith [(rez d).1]
  have x'x : X' ⊆ X := sdiff_subset
  obtain ⟨X₂,x2sub,x2size,re2⟩ := thin c sym two X' Z₁ (l+s) (by omega) (by
    push_cast
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card x'x)) p0])
  let X₁ := X' \ X₂
  have x1size : X₁.card+s = A.card := by
    have := card_sdiff_add_card_eq_card x2sub
    dsimp [X₁]; omega
  have x1x : X₁ ⊆ X := sdiff_subset.trans x'x
  have first := matchable X₁ A (xv.mono_left x1x) ia
    ((Nat.cast_le.mpr (card_le_card x1x)).trans xmax) (by
      have eq : (X₁.card:ℝ)+s = A.card := by exact_mod_cast x1size
      linarith)
  have z1 : Z₁ ⊆ Z := zall ▸ subset_union_left
  have z2 : Z₂ ⊆ Z := zall ▸ subset_union_right
  have wz : Disjoint W₂ Z₁ := (dz.mono_left ((subset_union_right (s₁:=V₁)).trans subset_union_left)).mono_right z1
  have second (R : Finset (Fin n)) (ra : R ⊆ A) (rs : R.card = s) :=
    KotzigExactAssembly.prescribed c sym two X₂ Z₁ W₂ R B wz.symm (ab.mono_left ra)
      (fun d _ => by
        have le := mul_le_mul_of_nonneg_left (prior d) p0
        exact_mod_cast (show 8*(R.card:ℝ) < (edges c X₂ Z₁ d).card by rw [rs]; linarith [re2 d]))
      (fun u hu => by
        have eq : X₂.card-R.card = l := by omega
        rw [eq]; exact degree u (x'x (x2sub hu)))
  have third (H : Finset (Fin n)) (hb : H ⊆ B) (hs : H.card = B.card-l) :
      ∃ M, Covers c M X₃ (W₃ ∪ Z₂) (D ∪ H) := by
    obtain ⟨M,ok⟩ := flex H hb hs
    exact ⟨M,{ok with targets := ok.targets.trans t3sub}⟩
  have eq12 : X₁ ∪ X₂ = X' := by ext u; simp [X₁]; grind
  have d13 : Disjoint (X₁ ∪ X₂) X₃ := by rw [eq12]; exact sdiff_disjoint
  have vs : Disjoint V₁ (Z₁ ∪ W₂) := disjoint_union_right.mpr
    ⟨(dz.mono_left (subset_union_left.trans subset_union_left)).mono_right z1,d12⟩
  have vs3 : Disjoint (V₁ ∪ (Z₁ ∪ W₂)) (W₃ ∪ Z₂) := by
    apply disjoint_left.mpr
    intro u h k
    simp only [mem_union] at h k
    have zv : u ∈ V₁ ∪ W₂ ∪ W₃ → u ∉ Z := fun h => disjoint_left.mp dz h
    have v3 : u ∈ V₁ ∪ W₂ → u ∉ W₃ := fun h => disjoint_left.mp d3 h
    have zz : u ∈ Z₁ → u ∉ Z₂ := fun h => disjoint_left.mp zdis h
    simp only [mem_union] at zv v3
    grind
  obtain ⟨M,done⟩ := KotzigExactAssembly.assemble c X₁ X₂ X₃ V₁ (Z₁ ∪ W₂) (W₃ ∪ Z₂) A B D
    sdiff_disjoint d13 vs vs3 ab abd s (B.card-l) x1size (by omega) first
    (fun R ra rs => by simpa only [rs] using second R ra rs) third
  have eqX : X₁ ∪ X₂ ∪ X₃ = X := by rw [eq12]; ext u; simp [X']; grind
  refine ⟨M,{done with sources := done.sources.trans eqX, targets := done.targets.trans ?_}⟩
  intro u mem
  simp only [mem_union] at mem ⊢
  grind

end KotzigExactFinishingFinite
