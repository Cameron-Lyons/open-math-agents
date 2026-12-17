import OMAStatements.S_mo_321535

namespace OMA.S_mo_321535

/-- The descending sequence can be made using least integers even
when no dependent choice principle is available. -/
theorem pathCriterion : PathTest := by
  intro R em
  let _ : ∀ p : Prop, Decidable p := em
  constructor
  · rintro hw ⟨f,hf⟩
    have no : ∀ x, ∀ n, f n ≠ x := by
      intro x
      induction x using hw.induction with
      | h x ih =>
        rintro n rfl
        exact ih (f (n+1)) (hf n) (n+1) rfl
    exact no _ 0 rfl
  · intro h
    apply WellFounded.intro
    intro a
    apply @Decidable.byContradiction _ (em _)
    intro ha
    let U := {x : ℕ // ¬ Acc R x}
    have child (x : U) : ∃ n, R n x.val ∧ ¬ Acc R n := by
      apply @Decidable.byContradiction _ (em _)
      intro b
      apply x.property
      apply Acc.intro
      intro y hy
      exact @Decidable.byContradiction _ (em _) (fun ny => b ⟨y,hy,ny⟩)
    let step : U → U := fun x => ⟨Nat.find (child x), (Nat.find_spec (child x)).2⟩
    let root : U := ⟨a,ha⟩
    apply h
    refine ⟨fun n => (step^[n] root).val, ?_⟩
    intro n
    dsimp only
    rw [Function.iterate_succ_apply']
    exact (Nat.find_spec (child (step^[n] root))).1


namespace Decisions

variable {I : Type} (F : Decisions I)

/-- Gather all affirmative decisions, with no choice of any
representative name, witness condition or enumeration of I. -/
def code (i : I) : Code := {n | ∃ p, F.bit p i n True}

theorem settled (i : I) (n : ℕ) (p : List I) :
    ∃ s, F.bit (p ++ s) i n (n ∈ F.code i) := by
  obtain ⟨s,b,d⟩ := F.boolean p i n
  have e : b = (n ∈ F.code i) := by
    apply propext
    constructor
    · intro h
      have k : b = True := propext ⟨fun _ => trivial,fun _ => h⟩
      rw [k] at d
      exact ⟨p ++ s,d⟩
    · rintro ⟨q,t⟩
      exact (F.product _ _ _ _ _ _ d t).symm ▸ trivial
  rw [← e]
  exact ⟨s,d⟩


theorem unique {A : Atlas} (G : Decisions A.I) {p : List A.I} {i : A.I} {c : Code}
    (h : FixedCode (A := A) G p i c) : c = G.code i := by
  ext n
  obtain ⟨s,d⟩ := h n []
  obtain ⟨t,e⟩ := G.settled i n []
  exact Iff.of_eq (G.product _ _ _ _ _ _ d e)

end Decisions

end OMA.S_mo_321535

namespace OMA.S_mo_321535

theorem compareCovers : Comparison := by
  intro X Z Y _ _ _ _ _ _ _ p q hp hq a b e
  obtain ⟨u,⟨ua,cu⟩,_⟩ := hq.existsUnique_continuousMap_lifts ⟨p,hp.continuous⟩ a b e.symm
  obtain ⟨v,⟨vb,cv⟩,_⟩ := hp.existsUnique_continuousMap_lifts ⟨q,hq.continuous⟩ b a e
  change q ∘ u = p at cu
  change p ∘ v = q at cv
  have vu : v ∘ u = id := by
    refine hp.eq_of_comp_eq (v.continuous.comp u.continuous) continuous_id ?_ a ?_
    · rw [← Function.comp_assoc,cv,cu,Function.comp_id]
    · simp only [Function.comp_apply,ua,vb,id_eq]
  have uv : u ∘ v = id := by
    refine hq.eq_of_comp_eq (u.continuous.comp v.continuous) continuous_id ?_ b ?_
    · rw [← Function.comp_assoc,cu,cv,Function.comp_id]
    · simp only [Function.comp_apply,vb,ua,id_eq]
  exact ⟨{ toFun := u
           invFun := v
           left_inv := fun x => congrFun vu x
           right_inv := fun x => congrFun uv x
           continuous_toFun := u.continuous
           continuous_invFun := v.continuous }, ua, cu⟩

theorem rigid : Normalized := by
  intro X Y D _ _ _ _ _ _ p q hp hq u v hu hv he a _ M marks
  obtain ⟨h,ha,k⟩ := compareCovers X X Y p q hp hq (u a) (v a) (congrFun he a)
  have same : h ∘ u = v := by
    apply hq.eq_of_comp_eq (h.continuous.comp hu) hv _ a ha
    rw [← Function.comp_assoc,k,he]
  have point := marks h k (fun z _ => congrFun same z)
  funext x
  have hx : q (h x) = p x := congrFun k x
  rw [point x] at hx
  exact hx.symm

open Topology

lemma simpleBase {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {p : X → Y} (hp : IsCoveringMap p) :
    ∃ H : X ≃ₜ Y, ∀ x, H x = p x := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨s,⟨hs,e⟩,_⟩ := hp.existsUnique_continuousMap_lifts
    ⟨id,continuous_id⟩ (p x) x rfl
  change p ∘ s = id at e
  have t : s ∘ p = id := by
    refine hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id ?_ x hs
    rw [← Function.comp_assoc,e,Function.id_comp,Function.comp_id]
  exact ⟨{ toFun := p
           invFun := s
           left_inv := fun z => congrFun t z
           right_inv := fun z => congrFun e z
           continuous_toFun := hp.continuous
           continuous_invFun := s.continuous }, fun _ => rfl⟩

end OMA.S_mo_321535

namespace OMA.S_mo_321535

open Topology

variable {A : Atlas} {B : Decoder A} {c : A.I → Code}

structure Complete (B : Decoder A) (c : A.I → Code) : Prop where
  localSheet : ∀ i, Valid B (c i)
  pair : ∀ i j, Compatible B i j (c i) (c j)
  covers : ∀ x, ∃ i, Hits B (c i) x

lemma decode (F : Decisions A.I) (h : Checks B F) : Complete B F.code := by
  have settled (p : List A.I) (i : A.I) : FixedCode (A := A) F p i (F.code i) :=
    fun n t => F.settled i n (p ++ t)
  refine ⟨fun i => h.1 i [] _ (settled _ _),
    fun i j => h.2.1 i j [] _ _ (settled _ _) (settled _ _),?_⟩
  intro x
  obtain ⟨p,i,hit⟩ := h.2.2 x
  exact ⟨i, hit _ (settled p i)⟩


def Agrees (B : Decoder A) (c : A.I → Code) (p : A.X → A.Y) :=
  ∀ i n, n ∈ B.used (c i) → ∀ z, p (B.branch (c i) n z) = A.chart i z

def Related (B : Decoder A) (c : A.I → Code) (x : A.X) (y : A.Y) :=
  ∃ i n, n ∈ B.used (c i) ∧ ∃ z, B.branch (c i) n z = x ∧ A.chart i z = y

lemma projection (h : Complete B c) (x : A.X) : ∃! y, Related B c x y := by
  obtain ⟨i,n,hn,z,rfl⟩ := h.covers x
  refine ⟨A.chart i z,⟨i,n,hn,z,rfl,rfl⟩,?_⟩
  rintro _ ⟨j,m,hm,w,e,rfl⟩
  exact (h.pair j i w z m hm).1 n hn e


lemma graph (h : Complete B c) : ∃! p, Agrees B c p := by
  let p := fun x => (projection h x).exists.choose
  have agree : Agrees B c p := by
    intro i n hn z
    exact (projection h _).unique (projection h _).exists.choose_spec ⟨i,n,hn,z,rfl,rfl⟩
  refine ⟨p,agree,?_⟩
  intro q hq
  funext x
  obtain ⟨i,n,hn,z,rfl⟩ := h.covers x
  exact (hq i n hn z).trans (agree i n hn z).symm

lemma onto (h : Complete B c) {p : A.X → A.Y} (hp : Agrees B c p) :
    Function.Surjective p := by
  intro y
  obtain ⟨i,z,rfl⟩ := A.full y
  obtain ⟨n,hn⟩ := (h.localSheet i).1
  exact ⟨_,hp i n hn z⟩

/-- The second implication in the overlap test is used here. Pairwise
agreement alone would only give an open subset of each preimage. -/
lemma fullFiber (h : Complete B c) {p : A.X → A.Y} (hp : Agrees B c p)
    (i : A.I) (x : A.X) (z : A.D) (e : p x = A.chart i z) :
    ∃ n ∈ B.used (c i), B.branch (c i) n z = x := by
  obtain ⟨j,m,hm,w,rfl⟩ := h.covers x
  obtain ⟨n,hn,u⟩ := (h.pair j i w z m hm).2 ((hp j m hm w).symm.trans e)
  exact ⟨n,hn,u.symm⟩

def sheets (B : Decoder A) (c : A.I → Code) (i : A.I)
    (a : A.D × B.used (c i)) : A.X := B.branch (c i) a.2.val a.1

lemma sheetRange (h : Complete B c) {p : A.X → A.Y} (hp : Agrees B c p)
    (i : A.I) : Set.range (sheets B c i) = p ⁻¹' Set.range (A.chart i) := by
  ext x
  constructor
  · rintro ⟨⟨z,n⟩,rfl⟩
    exact ⟨z,(hp i n.val n.property z).symm⟩
  · rintro ⟨z,e⟩
    obtain ⟨n,hn,u⟩ := fullFiber h hp i x z e.symm
    exact ⟨(z,⟨n,hn⟩),u⟩

lemma openSheets (h : Complete B c) (i : A.I) : IsOpenEmbedding (sheets B c i) := by
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  have valid := h.localSheet i
  refine ⟨continuous_prod_of_discrete_right.mpr (fun n =>
    (valid.2.1 _ n.property).1.continuous),?_,
    isOpenMap_prod_of_discrete_right.mpr (fun n => (valid.2.1 _ n.property).1.isOpenMap)⟩
  rintro ⟨z,n⟩ ⟨w,m⟩ e
  have a : n = m := Subtype.ext (valid.2.2 _ n.property _ m.property z w e)
  subst m
  exact Prod.ext ((valid.2.1 _ n.property).1.injective e) rfl

end OMA.S_mo_321535

namespace OMA.S_mo_321535

open Topology

variable {A : Atlas} {B : Decoder A} {c : A.I → Code}

lemma evenly (h : Complete B c) {p : A.X → A.Y} (hp : Agrees B c p)
    (i : A.I) (z : A.D) : IsEvenlyCovered p (A.chart i z) (B.used (c i)) := by
  let S := B.used (c i)
  let W := Set.range (A.chart i)
  have oh := openSheets h i
  have hr : Set.range (sheets B c i) = p ⁻¹' W := sheetRange h hp i
  let g : (A.D × S) ≃ₜ (p ⁻¹' W) :=
    oh.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  let k : A.D ≃ₜ W := (A.emb i).toIsEmbedding.toHomeomorph
  let H : (p ⁻¹' W) ≃ₜ (W × S) :=
    g.symm.trans (k.prodCongr (Homeomorph.refl S))
  refine ⟨inferInstance,W,⟨z,rfl⟩,(A.emb i).isOpen_range,hr ▸ oh.isOpen_range,H,?_⟩
  intro x
  obtain ⟨⟨w,n⟩,rfl⟩ := g.surjective x
  change (k (g.symm (g (w,n))).1).val = p (sheets B c i (w,n))
  rw [g.symm_apply_apply]
  exact (hp i n.val n.property w).symm

theorem assembled (h : Complete B c) : ∃ p, Uniformizes A p := by
  obtain ⟨p,hp,_⟩ := graph h
  have cover : IsCoveringMap p := by
    intro y
    obtain ⟨i,z,rfl⟩ := A.full y
    exact (evenly h hp i z).to_isEvenlyCovered_preimage
  refine ⟨p,onto h hp,cover,?_, fun _ _ => simpleBase cover⟩
  intro x
  obtain ⟨i,n,hn,z,hz⟩ := h.covers x
  obtain ⟨op,good⟩ := (h.localSheet i).2.1 n hn
  exact ⟨i,_,op,good,⟨z,hz⟩,funext (hp i n hn)⟩

end OMA.S_mo_321535

open OMA.S_mo_321535

theorem OMA.solution : type_of% @OMA.S_mo_321535.main := by
  exact ⟨compareCovers, rigid, pathCriterion, fun _ _ F h => assembled (decode F h)⟩
