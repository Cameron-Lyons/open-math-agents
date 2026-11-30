import research.KotzigLongPathLayout
import research.KotzigLongPathChain
import research.KotzigPaletteRemainder
import research.KotzigPathAbsorberRates

/-! MPS Corollary 5.7 in the near-distance colouring, for every positive
multiple of 695. The flexible palette may intersect the random colour pool. -/
namespace KotzigLongPathAbsorption
open Finset Filter Topology KotzigPathAbsorberSurvival KotzigLongPathChain

/-- A single robust draw serves every length, request and terminal list
within the finite packing budget. Each chosen path has 695(r+1) edges. -/
theorem paths {n m r h k : ℕ} (hn : 0 < n) (h100 : 100 ≤ n)
    (sample : Finset (Fin n ⊕ Fin (2*n+1))) (good : AllRobust hn sample h)
    (ends : (Fin m × Bool) ↪ Fin (2*n+1)) (F : Finset (Fin n))
    (ks : k ≤ F.card) (fs : 3*F.card ≤ m*(r+1)) (budget : 2200*(m*(r+1)) ≤ h) :
    ∃ base ⊆ sample.toLeft, Disjoint base F ∧ base.card+k = m*(695*(r+1)) ∧
      ∀ S ⊆ F, S.card=k → Paths hn m (695*(r+1)) (fun i => ends (i,false))
        (fun i => ends (i,true)) sample.toRight (base ∪ S) := by
  classical
  let N := m*(r+1)
  let I := Fin m × Fin (r+1)
  have count : Fintype.card I = N := by simp [I,N]
  let e : I ≃ Fin N := Fintype.equivFinOfCardEq count
  obtain ⟨colSize,vertSize⟩ := KotzigLongPathLayout.pool_sizes hn h100 sample good
  have oldFit : m*r+2*m ≤ sample.toRight.card := by
    rw [Nat.mul_succ] at budget
    omega
  obtain ⟨E,endsEq,mid⟩ := KotzigLongPathLayout.layout ends sample.toRight oldFit
  have cap := card_le_card_sdiff_add_card (s:=sample.toLeft) (t:=F)
  obtain ⟨D,dSub,dc⟩ := exists_subset_card_eq (s := sample.toLeft \ F) (n := N-k) (by
    dsimp [N]
    omega)
  have dPool : D ⊆ sample.toLeft := dSub.trans sdiff_subset
  have df : Disjoint D F := disjoint_left.mpr (fun z hz => (mem_sdiff.mp (dSub hz)).2)
  have dSize : D.card+k = N := by dsimp [N] at *; omega
  obtain ⟨req,sizes,route⟩ := KotzigPaletteRemainder.assign (I:=I) D F df
    (dSize.trans count.symm) ks (by simpa only [count] using fs)
  let u (a : I) := E (a.1,a.2.castSucc)
  let v (a : I) := E (a.1,a.2.succ)
  have uv (a : I) : u a ≠ v a := by
    intro eq
    have he := congrArg (fun p : Fin m × Fin (r+2) => p.2.val) (E.injective eq)
    simp at he
  let anchors := univ.image E
  have an : anchors.card = m*(r+2) := by simp [anchors,card_image_of_injective _ E.injective]
  obtain ⟨U,C,data,sep⟩ := KotzigPathDistribution.pack hn h100 sample good
    (fun i => u (e.symm i)) (fun i => v (e.symm i)) (fun i => uv _) (fun i => req (e.symm i))
    (fun i => sizes _) (D ∪ F) anchors (by
      intro i
      have hi := i.isLt
      rw [card_union_of_disjoint df,an]
      change i.val < m*(r+1) at hi
      dsimp [N] at dSize
      rw [show m*(r+2)=m*(r+1)+m by ring]
      have hm : m ≤ m*(r+1) := by rw [Nat.mul_succ]; omega
      omega)
  let W (a : I) := U (e a)
  let B (a : I) := C (e a)
  have bi (a : I) : (B a).card=694 := (data (e a)).colours
  have inC (a : I) : B a ⊆ sample.toLeft := fun z hz =>
    mem_toLeft.mpr ((data (e a)).sampled (inl_mem_disjSum.mpr hz))
  have inU (a : I) : W a ⊆ sample.toRight := fun z hz =>
    mem_toRight.mpr ((data (e a)).sampled (inr_mem_disjSum.mpr hz))
  have clean (a : I) : Disjoint (B a) (D ∪ F) := (data (e a)).freshColours
  have sep' : Pairwise (fun a b => Disjoint (W a) (W b) ∧ Disjoint (B a) (B b)) :=
    fun _ _ ne => sep (fun eq => ne (e.injective eq))
  let common := univ.biUnion B
  have fresh : Disjoint common (D ∪ F) := by
    apply disjoint_left.mpr
    intro z hz
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hz
    exact disjoint_left.mp (clean a) ha
  have cSize : common.card = N*694 := by
    have pair : ((univ : Finset I) : Set I).PairwiseDisjoint B := fun _ _ _ _ ne => (sep' ne).2
    simp [common,card_biUnion pair,bi,count]
  refine ⟨D ∪ common,union_subset dPool (biUnion_subset.mpr (fun a _ => inC a)),
    disjoint_union_left.mpr ⟨df,fresh.mono_right subset_union_right⟩,?_,?_⟩
  · rw [card_union_of_disjoint (fresh.mono_right subset_union_left).symm,cSize]
    rw [show m*(695*(r+1))=N*695 by dsimp [N]; ring]
    omega
  · intro S sf sc
    obtain ⟨picked,allowed,full⟩ := route S sf sc
    have selected (a : I) : KotzigPathDistribution.Realizes hn (u a) (v a) (W a) (B a) (picked a) := by
      simpa only [e.symm_apply_apply] using
        (data (e a)).path (picked a) (by simpa only [e.symm_apply_apply] using allowed a)
    have all := join hn E sample.toRight mid W B picked inU (fun a => (data (e a)).freshVertices)
      (fun a => full.symm ▸ (clean a).mono_right (union_subset_union subset_rfl sf)) sep' selected
    have xeq : (fun i => E (i,0)) = (fun i => ends (i,false)) := funext (fun i => (endsEq i).1)
    have yeq : (fun i => E (i,Fin.last (r+1))) = (fun i => ends (i,true)) := funext (fun i => (endsEq i).2)
    rw [xeq,yeq,full] at all
    have pal : common ∪ (D ∪ S) = D ∪ common ∪ S := by ac_rfl
    rw [← pal]
    exact all

/-- All positive path-length multiples and all feasible requests succeed
simultaneously with high probability at fixed independent pool densities. -/
def Universal {n : ℕ} (hn : 0 < n) (sample : Finset (Fin n ⊕ Fin (2*n+1))) (h : ℕ) : Prop :=
  ∀ (m r k : ℕ) (ends : (Fin m × Bool) ↪ Fin (2*n+1)) (F : Finset (Fin n)),
    k ≤ F.card → 3*F.card ≤ m*(r+1) → 2200*(m*(r+1)) ≤ h →
    ∃ base ⊆ sample.toLeft, Disjoint base F ∧ base.card+k = m*(695*(r+1)) ∧
      ∀ S ⊆ F, S.card=k → Paths hn m (695*(r+1)) (fun i => ends (i,false))
        (fun i => ends (i,true)) sample.toRight (base ∪ S)

theorem whp {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (h : ℕ → ℕ) (budget : ∀ᶠ n in atTop, (h n:ℝ) ≤ (min q p)^2194*n/40000000) :
    Tendsto (fun n : ℕ => if hn : 0 < n then KotzigCoupling.mass (KotzigCoupling.rates q p)
      (fun w => ¬Universal hn (KotzigReservoir.bitSet w) (h n)) else 0) atTop (𝓝 0) := by
  classical
  have bound := KotzigPathAbsorberRates.high_probability hp hp1 hq hq1 h budget
  apply squeeze_zero' _ _ bound
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [dif_pos hn]
    unfold KotzigCoupling.mass
    apply sum_nonneg
    intro w _
    split
    · exact KotzigCoupling.weight_nonneg _ (fun i => by cases i <;> first | exact hp.le | exact hq.le)
        (fun i => by cases i <;> first | exact hp1 | exact hq1) w
    · exact le_rfl
  · filter_upwards [eventually_ge_atTop 100] with n h100
    have hn : 0 < n := by omega
    simp only [dif_pos hn]
    unfold KotzigPathAbsorberRates.failureMass KotzigCoupling.mass
    apply sum_le_sum
    intro w _
    have nn := KotzigCoupling.weight_nonneg (KotzigCoupling.rates (K:=Fin n) (V:=Fin (2*n+1)) q p)
      (fun a => by cases a <;> first | exact hp.le | exact hq.le) (fun a => by cases a <;> first | exact hp1 | exact hq1) w
    by_cases hg : AllRobust hn (KotzigReservoir.bitSet w) (h n)
    · have win : Universal hn (KotzigReservoir.bitSet w) (h n) :=
        fun _ _ _ ends F ks fs cap => paths hn h100 _ hg ends F ks fs cap
      simp [hg,win]
    · simp [hg]
      split <;> simp [nn]

#print axioms paths
#print axioms whp
end KotzigLongPathAbsorption
