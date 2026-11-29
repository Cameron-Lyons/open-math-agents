import research.KotzigNibbleChoice

/-! # Removing irregular vertices and passing to the next nibble round -/
namespace KotzigNibbleStep
open Finset KotzigHypergraphRound KotzigNibbleChoice
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

def prune (E : Finset I) (ends : I → Finset V) (B : Finset V) : Finset I :=
  E.filter (fun i => Disjoint (ends i) B)

theorem prune_loss (E : Finset I) (ends : I → Finset V) (B : Finset V)
    (x : V) (k : ℕ)
    (thin : ∀ v ∈ B, (incident E ends x ∩ incident E ends v).card ≤ k) :
    (incident E ends x).card ≤ (incident (prune E ends B) ends x).card + B.card*k := by
  classical
  let T := incident E ends x
  let T' := incident (prune E ends B) ends x
  have sub : T' ⊆ T := by
    intro i hi
    obtain ⟨h,xm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,xm⟩
  have diff : T \ T' ⊆ B.biUnion (fun v => T ∩ incident E ends v) := by
    intro i hi
    obtain ⟨h,nh⟩ := mem_sdiff.mp hi
    obtain ⟨ei,xi⟩ := mem_filter.mp h
    have touch : ¬Disjoint (ends i) B := fun di => nh (mem_filter.mpr ⟨mem_filter.mpr ⟨ei,di⟩,xi⟩)
    obtain ⟨v,vi,vb⟩ := not_disjoint_iff.mp touch
    exact mem_biUnion.mpr ⟨v,vb,mem_inter.mpr ⟨h,mem_filter.mpr ⟨ei,vi⟩⟩⟩
  have bound := (card_le_card diff).trans (card_biUnion_le_card_mul B _ k thin)
  have eq := card_sdiff_add_card_eq_card sub
  change T.card ≤ T'.card + _
  omega

structure Step (E : Finset I) (ends : I → Finset V) (X : Finset V) (s : ℝ)
    (D : ℕ) (t waste : ℝ) (D' lo' : ℕ) where
  matching : Finset I
  nextEdges : Finset I
  nextSources : Finset V
  fromEdges : matching ⊆ E
  nextSub : nextEdges ⊆ E
  sourceSub : nextSources ⊆ X
  pairwise : (matching : Set I).PairwiseDisjoint ends
  separate : Disjoint (matching.biUnion ends) (nextEdges.biUnion ends)
  uncovered : ((X \ (matching.biUnion ends ∪ nextSources)).card:ℝ) ≤ waste
  size : (nextSources.card:ℝ) ≤ X.card*s^D + t
  upper : ∀ v, (incident nextEdges ends v).card ≤ D'
  lower : ∀ v ∈ nextSources, lo' ≤ (incident nextEdges ends v).card

/-- A deterministic step that can be iterated. Its scalar hypotheses bound
the next maximum degree and the next source minimum degree after pruning. -/
theorem step [Fintype V] [Fintype I] (E : Finset I) (ends : I → Finset V) (X : Finset V)
    (D k lo D' lo' : ℕ) (three : ∀ i ∈ E, (ends i).card = 3) (cap : ∀ v, (incident E ends v).card ≤ D)
    (thin : ∀ x v, x ≠ v → (incident E ends x ∩ incident E ends v).card ≤ k)
    (minDegree : ∀ x ∈ X, lo ≤ (incident E ends x).card)
    (s z a b t : ℝ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (z0 : 0 < z) (a0 : 0 < a) (b0 : 0 < b) (t0 : 0 < t)
    (budget : X.card*((D-lo:ℝ)*(1-s)+3*(D:ℝ)^2*(1-s)^2)/a +
      Fintype.card V*((1-s)*(3*k)*(D*(2*D))/z^2)/b + (1-s)*3*(X.card*D)/t^2 < 1)
    (ceiling : (D:ℝ)*s^(2*D)+(z+(1-s)*(3*k)*D) ≤ D')
    (floor : (lo':ℝ)+(z+(1-s)*(3*k)*D)+b*k ≤ lo*s^(2*D)) :
    Nonempty (Step E ends X s D t (a+b) D' lo') := by
  classical
  obtain ⟨w,waste,bad,sz⟩ := choose_round E ends X D k lo three cap thin minDegree s z a b t s0 s1 z0 a0 b0 t0 budget
  let A := live E ends D w
  let F := residual E ends D w
  let M := matchingEdges E ends D w
  let err := z+(1-s)*(3*k)*D
  let B := univ.filter (fun x => x ∈ A ∧ err ≤ |((incident F ends x).card:ℝ) - (incident E ends x).card*s^(2*D)|)
  let Y := (X ∩ A) \ B
  let F' := prune F ends B
  have bs : (B.card:ℝ) < b := bad
  have xm : M ⊆ E := filter_subset _ _
  have fx : F ⊆ E := filter_subset _ _
  have f'f : F' ⊆ F := filter_subset _ _
  have yX : Y ⊆ X := sdiff_subset.trans inter_subset_left
  have sat : F.biUnion ends ⊆ A := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).2 xi
  have chosen := (one_round E ends D k three cap thin s z s0 s1 z0.le).1 w
  have regular (v : V) (hv : v ∈ A) (out : v ∉ B) :
      |((incident F ends v).card:ℝ)-(incident E ends v).card*s^(2*D)| < err := by
    exact lt_of_not_ge (fun far => out (mem_filter.mpr ⟨mem_univ _,hv,far⟩))
  have subset (v) : incident F' ends v ⊆ incident F ends v := filter_subset_filter _ f'f
  have coveredSub : F'.biUnion ends ⊆ F.biUnion ends := by
    intro v hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,f'f hi,vi⟩
  refine ⟨⟨M,F',Y,xm,f'f.trans fx,yX,chosen.1,chosen.2.mono_right (coveredSub.trans sat),?_,?_,?_,?_⟩⟩
  · have lost : X \ (M.biUnion ends ∪ Y) ⊆ (X \ (A ∪ M.biUnion ends)) ∪ B := by
      intro x hx
      simp only [Y,mem_sdiff,mem_union,mem_inter] at hx ⊢
      tauto
    have cnt := (card_le_card lost).trans (card_union_le _ _)
    have num : ((X \ (M.biUnion ends ∪ Y)).card:ℝ) ≤ (X \ (A ∪ M.biUnion ends)).card+B.card := by exact_mod_cast cnt
    change ((X \ (A ∪ M.biUnion ends)).card:ℝ) < a at waste
    linarith
  · have h := (abs_lt.mp sz).2
    have sub : Y ⊆ X ∩ A := sdiff_subset
    have c : (Y.card:ℝ) ≤ (X ∩ A).card := by exact_mod_cast card_le_card sub
    change _ - _ < _ at h
    dsimp only [A] at c
    linarith
  · intro v
    by_cases mem : v ∈ A ∧ v ∉ B
    · have h := (abs_lt.mp (regular v mem.1 mem.2)).2
      have c : ((incident F' ends v).card:ℝ) ≤ (incident F ends v).card := by exact_mod_cast card_le_card (subset v)
      have d : ((incident E ends v).card:ℝ)*s^(2*D) ≤ D*s^(2*D) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cap v) (pow_nonneg s0 _)
      exact_mod_cast (show ((incident F' ends v).card:ℝ) ≤ D' by dsimp [err] at h; linarith)
    · have empty : incident F' ends v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨ei,vi⟩ := mem_filter.mp hi
        obtain ⟨fi,dis⟩ := mem_filter.mp ei
        exact mem ⟨(mem_filter.mp fi).2 vi,fun vb => disjoint_left.mp dis vi vb⟩
      simp [empty]
  · intro v hv
    obtain ⟨inXA,notB⟩ := mem_sdiff.mp hv
    obtain ⟨vx,va⟩ := mem_inter.mp inXA
    have h := (abs_lt.mp (regular v va notB)).1
    have cnt := prune_loss F ends B v k (fun u ub =>
      (card_le_card (inter_subset_inter (filter_subset_filter _ fx) (filter_subset_filter _ fx))).trans
        (thin v u (fun eq => notB (eq ▸ ub))))
    have loss : ((incident F ends v).card:ℝ) ≤ (incident F' ends v).card+B.card*k := by exact_mod_cast cnt
    have min := mul_le_mul_of_nonneg_right (show (lo:ℝ) ≤ (incident E ends v).card by exact_mod_cast minDegree v vx) (pow_nonneg s0 (2*D))
    have bc := mul_le_mul_of_nonneg_right bs.le (show 0 ≤ (k:ℝ) by positivity)
    exact_mod_cast (show (lo':ℝ) ≤ (incident F' ends v).card by dsimp [err] at h; linarith)

end KotzigNibbleStep
