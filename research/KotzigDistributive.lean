import research.KotzigRandomSwitcher
import research.KotzigPalette
import research.KotzigRobustGraph

/-!
# Distributive absorption with rainbow matchings
Matching assembly for Montgomery–Pokrovskiy–Sudakov Lemma 4.3. The sources
are fixed before the flexible colours are selected.
-/
namespace KotzigDistributive
open Finset KotzigRandomSwitcher
variable {V K : Type*} [DecidableEq V] [DecidableEq K]

/-- A matching saturates S, stays inside T on the target side, and uses each colour of C once. -/
structure Covers (colour : V → V → K) (M : Finset (V × V)) (S T : Finset V) (C : Finset K) : Prop where
  sources : M.image Prod.fst = S
  targets : M.image Prod.snd ⊆ T
  colours : M.image (fun e => colour e.1 e.2) = C
  source_inj : Set.InjOn Prod.fst (M : Set (V × V))
  target_inj : Set.InjOn Prod.snd (M : Set (V × V))
  colour_inj : Set.InjOn (fun e : V × V => colour e.1 e.2) (M : Set (V × V))

private theorem family_inj {I A B : Type*} [Fintype I] [DecidableEq A] [DecidableEq B]
    (M : I → Finset A) (D : I → Finset B) (f : A → B)
    (ok : ∀ i, Set.InjOn f (M i) ∧ (M i).image f ⊆ D i)
    (dis : Pairwise (fun i j => Disjoint (D i) (D j))) :
    Set.InjOn f (univ.biUnion M : Finset A) := by
  intro x hx y hy eq
  obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,yj⟩ := mem_biUnion.mp hy
  by_cases e : i = j
  · subst j; exact (ok i).1 xi yj eq
  · exact (disjoint_left.mp (dis e) ((ok i).2 (mem_image_of_mem _ xi))
      (eq ▸ (ok j).2 (mem_image_of_mem _ yj))).elim

theorem glue {I : Type*} [Fintype I] (colour : V → V → K) (M : I → Finset (V × V))
    (S T : I → Finset V) (C : I → Finset K) (ok : ∀ i, Covers colour (M i) (S i) (T i) (C i))
    (ss : Pairwise (fun i j => Disjoint (S i) (S j)))
    (tt : Pairwise (fun i j => Disjoint (T i) (T j)))
    (cc : Pairwise (fun i j => Disjoint (C i) (C j))) :
    Covers colour (univ.biUnion M) (univ.biUnion S) (univ.biUnion T) (univ.biUnion C) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [biUnion_image,(ok _).sources]
  · rw [biUnion_image]
    intro y hy
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,(ok i).targets h⟩
  · simp only [biUnion_image,(ok _).colours]
  · exact family_inj M S _ (fun i => ⟨(ok i).source_inj,(ok i).sources.le⟩) ss
  · exact family_inj M T _ (fun i => ⟨(ok i).target_inj,(ok i).targets⟩) tt
  · exact family_inj M C _ (fun i => ⟨(ok i).colour_inj,(ok i).colours.le⟩) cc

private theorem by_index {I : Type*} [Fintype I] (colour : V → V → K) (x f : I → V)
    (hx : Function.Injective x) (hf : Function.Injective f) (T : Finset V) (mem : ∀ i, f i ∈ T)
    (hc : Function.Injective (fun i => colour (x i) (f i))) :
    Covers colour (univ.image (fun i => (x i,f i))) (univ.image x) T
      (univ.image (fun i => colour (x i) (f i))) := by
  refine ⟨by simp [image_image,Function.comp_def],?_,by simp [image_image,Function.comp_def],?_,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (by simpa [image_image,Function.comp_def] using hv : v ∈ univ.image f)
    exact mem i
  all_goals
    intro a ha b hb eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    first | rw [hx eq] | rw [hf eq] | rw [hc eq]

structure Gadget (V K : Type*) where
  S : Finset V
  T : Finset V
  aux : Finset K

def Gadget.vertices (g : Gadget V K) : Finset V := g.S ∪ g.T

def Gadget.works (g : Gadget V K) (colour : V → V → K) (request : Finset K) : Prop :=
  ∀ d ∈ request, ∃ M, Covers colour M g.S g.T (insert d g.aux)

/-- Translate a local switcher into a gadget with a fixed source set. -/
theorem one_gadget [Fintype V] [Fintype K] (colour : V → V → K) (pool : Finset (K ⊕ V))
    (h vMax cMax : ℕ) (supports : Supports colour pool h vMax cMax)
    (X Z banV : Finset V) (banC request : Finset K) (nonempty : request.Nonempty)
    (size : request.card ≤ h+1) (hv : banV.card ≤ vMax) (hc : banC.card ≤ cMax)
    (replete : ∀ d ∈ request, (banV.card+2*h)*4 < (edges colour X Z d).card) :
    ∃ g : Gadget V K, g.works colour request ∧ g.S.card = request.card ∧ g.aux.card + 1 = request.card ∧
      g.vertices.card ≤ 4*(h+1) ∧ g.S ⊆ X ∧
      g.T ⊆ (univ.filter (fun v => Sum.inr v ∈ pool)) ∪ Z ∧ Disjoint g.S g.T ∧
      Disjoint g.vertices banV ∧ g.aux ⊆ (univ.filter (fun d => Sum.inl d ∈ pool)) ∧ Disjoint g.aux banC := by
  classical
  let t := request.card-1
  have size' : t+1 = request.card := by have := card_pos.mpr nonempty; dsimp [t]; omega
  let e : Fin (t+1) ≃ request := (Fintype.equivFinOfCardEq (by simp [size'])).symm
  let c : Fin (t+1) ↪ K := e.toEmbedding.trans (Function.Embedding.subtype _)
  have cm i : c i ∈ request := (e i).property
  have ht : t ≤ h := by omega
  obtain ⟨x,T,D,source,target,small,dsize,dsub,_,matchings⟩ :=
    supports t ht c X Z banV banC hv hc (fun i => lt_of_le_of_lt (by omega) (replete _ (cm i)))
  let S := univ.image x
  let g : Gadget V K := ⟨S,T,D⟩
  have scard : S.card = t+1 := by simp [S,card_image_of_injective _ x.injective]
  have sx (v) (hv : v ∈ S) : v ∈ X \ banV ∧ v ∉ T := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact source i
  refine ⟨g,?_,scard.trans size',by dsimp [g]; omega,?_,fun v h => (mem_sdiff.mp (sx v h).1).1,
    fun v h => (mem_sdiff.mp (target h)).1,disjoint_left.mpr (fun _ hv => (sx _ hv).2),?_,
    fun v h => (mem_sdiff.mp (dsub h)).1,disjoint_left.mpr (fun _ hd => (mem_sdiff.mp (dsub hd)).2)⟩
  · intro d hd
    let i := e.symm ⟨d,hd⟩
    have ci : c i = d := congrArg Subtype.val (e.apply_symm_apply ⟨d,hd⟩)
    obtain ⟨f,hf,inj,im⟩ := matchings i
    refine ⟨univ.image (fun j => (x j,f j)),?_⟩
    have result := by_index colour x f x.injective f.injective T hf inj
    rw [im,ci] at result
    exact result
  · exact (card_union_le S T).trans (by omega)
  · apply disjoint_left.mpr
    intro v h
    rcases mem_union.mp h with s|t
    exacts [(mem_sdiff.mp (sx _ s).1).2,(mem_sdiff.mp (target t)).2]


structure LocalData [Fintype V] [Fintype K] (colour : V → V → K) (pool : Finset (K ⊕ V))
    (X Z : Finset V) (reserved request : Finset K) (g : Gadget V K) : Prop where
  works : g.works colour request
  source_size : g.S.card = request.card
  aux_size : g.aux.card+1 = request.card
  sx : g.S ⊆ X
  target : g.T ⊆ univ.filter (fun v => Sum.inr v ∈ pool) ∪ Z
  separate : Disjoint g.S g.T
  aux : g.aux ⊆ univ.filter (fun d => Sum.inl d ∈ pool)
  fresh : Disjoint g.aux reserved

/-- Pack one switcher per template vertex, reserving every actual template colour. -/
theorem pack_gadgets [Fintype V] [Fintype K] (colour : V → V → K) (pool : Finset (K ⊕ V))
    (h vMax cMax m : ℕ) (supports : Supports colour pool h vMax cMax)
    (X Z : Finset V) (reserved : Finset K) (req : Fin m → Finset K)
    (nonempty : ∀ i, (req i).Nonempty) (size : ∀ i, (req i).card ≤ h+1)
    (vRoom : m*(4*(h+1)) ≤ vMax) (cRoom : reserved.card + m*h ≤ cMax)
    (replete : ∀ i, ∀ d ∈ req i, (vMax+2*h)*4 < (edges colour X Z d).card) :
    ∃ G : Fin m → Gadget V K,
      (∀ i, LocalData colour pool X Z reserved (req i) (G i) ∧ (G i).vertices.card ≤ 4*(h+1)) ∧
      Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧ Disjoint (G i).aux (G j).aux) := by
  obtain ⟨G,ok,apart⟩ := KotzigSwitcher.pack Gadget.vertices Gadget.aux (4*(h+1)) h m
    (fun i g => LocalData colour pool X Z reserved (req i) g) (by
      intro i Vdone Cdone hv hc
      have vi := (hv.trans (Nat.mul_le_mul_right _ i.isLt.le)).trans vRoom
      have ci := hc.trans (Nat.mul_le_mul_right _ i.isLt.le)
      have cs := card_union_le reserved Cdone
      obtain ⟨g,w,ss,as,vs,sx,tz,st,vd,aux,cd⟩ :=
        one_gadget colour pool h vMax cMax supports X Z Vdone (reserved ∪ Cdone) (req i)
          (nonempty i) (size i) vi (by omega) (fun d hd => lt_of_le_of_lt (by omega) (replete i d hd))
      exact ⟨g,⟨w,ss,as,sx,tz,st,aux,cd.mono_right subset_union_left⟩,vs,by have := size i; omega,
        vd,cd.mono_right subset_union_right⟩)
  exact ⟨G,fun i => ⟨(ok i).1,(ok i).2.1⟩,apart⟩

/-- Greedily match the reservoir colours which were never allocated to a switcher. -/
theorem greedy [Fintype V] [Fintype K] (colour : V → V → K)
    (sym : ∀ u v, colour u v = colour v u) (two : ∀ u d, (neighbours colour u d).card = 2)
    (X Z avoid : Finset V) (R : Finset K)
    (replete : ∀ d ∈ R, (avoid.card + 2*R.card)*4 < (edges colour X Z d).card) :
    ∃ (S T : Finset V) (M : Finset (V × V)), Covers colour M S T R ∧ S.card = R.card ∧
      S ⊆ X ∧ T ⊆ Z ∧ Disjoint S T ∧ Disjoint (S ∪ T) avoid := by
  classical
  let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (by simp)).symm
  let c (i : Fin R.card) : K := e i
  obtain ⟨g,ok,apart⟩ := KotzigSwitcher.choose_bases (fun i => edges colour X Z (c i)) avoid
    (fun i w => edge_load colour sym two X Z (c i) w)
    (fun i => lt_of_le_of_lt (by have := i.isLt; omega) (replete (c i) (e i).property))
  let a i := (g i).1
  let b i := (g i).2
  have valid i := mem_filter.mp (ok i).1
  have aa i : a i ∈ ({(g i).1,(g i).2} : Finset V) := by simp [a]
  have bb i : b i ∈ ({(g i).1,(g i).2} : Finset V) := by simp [b]
  have ai : Function.Injective a := by
    intro i j eq; by_contra ne; exact disjoint_left.mp (apart ne) (aa i) (eq ▸ aa j)
  have bi : Function.Injective b := by
    intro i j eq; by_contra ne; exact disjoint_left.mp (apart ne) (bb i) (eq ▸ bb j)
  have co : (fun i => colour (a i) (b i)) = c := funext (fun i => (valid i).2.2)
  have ci : Function.Injective c := Subtype.val_injective.comp e.injective
  have pal : univ.image c = R := by
    ext d
    constructor
    · intro hd; obtain ⟨i,_,rfl⟩ := mem_image.mp hd; exact (e i).property
    · intro hd; exact mem_image.mpr ⟨e.symm ⟨d,hd⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have match' := by_index colour a b ai bi (univ.image b) (fun i => mem_image_of_mem _ (mem_univ _))
    (co ▸ ci)
  rw [co,pal] at match'
  refine ⟨_,_,_,match',by simp [card_image_of_injective _ ai],?_,?_,?_,?_⟩
  · intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (mem_product.mp (valid i).1).1
  · intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact (mem_product.mp (valid i).1).2
  · apply disjoint_left.mpr
    intro v hs ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,eq⟩ := mem_image.mp ht
    by_cases ij : i = j
    · subst j; exact (valid i).2.1 eq.symm
    · exact disjoint_left.mp (apart ij) (aa i) (eq ▸ bb j)
  · apply disjoint_left.mpr
    intro v hv
    rcases mem_union.mp hv with ha|hb
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha; exact (ok i).2.1
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb; exact (ok i).2.2

/-- Assemble the local choices indicated by one matching of the template. -/
theorem distribute {I : Type*} [Fintype I] (colour : V → V → K)
    (G : I → Gadget V K) (req : I → Finset K) (reserved : Finset K)
    (within : ∀ i, req i ⊆ reserved) (work : ∀ i, (G i).works colour (req i))
    (clean : ∀ i, Disjoint (G i).aux reserved)
    (apart : Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧ Disjoint (G i).aux (G j).aux))
    (sel : I ↪ K) (choice : ∀ i, sel i ∈ req i) :
    ∃ M, Covers colour M (univ.biUnion (fun i => (G i).S)) (univ.biUnion (fun i => (G i).T))
      ((univ.biUnion (fun i => (G i).aux)) ∪ univ.image sel) := by
  classical
  choose M ok using fun i => work i (sel i) (choice i)
  have dis : Pairwise (fun i j => Disjoint (insert (sel i) (G i).aux) (insert (sel j) (G j).aux)) := by
    intro i j ne
    apply disjoint_left.mpr
    intro d di dj
    rcases mem_insert.mp di with ei|ai <;> rcases mem_insert.mp dj with ej|aj
    · exact ne (sel.injective (ei.symm.trans ej))
    · exact disjoint_left.mp (clean j) aj (ei ▸ within i (choice i))
    · exact disjoint_left.mp (clean i) ai (ej ▸ within j (choice j))
    · exact disjoint_left.mp (apart ne).2 ai aj
  have g := glue colour M _ _ _ ok (fun _ _ h => (apart h).1.mono subset_union_left subset_union_left)
    (fun _ _ h => (apart h).1.mono subset_union_right subset_union_right) dis
  have eq : univ.biUnion (fun i => insert (sel i) (G i).aux) =
      univ.biUnion (fun i => (G i).aux) ∪ univ.image sel := by
    ext d
    simp only [mem_biUnion,mem_insert,mem_union,mem_image,mem_univ,true_and]
    grind
  rw [eq] at g
  exact ⟨_,g⟩

private theorem bool_disjoint {A : Type*} [DecidableEq A] (P Q : Finset A) (d : Disjoint P Q) :
      Pairwise (fun i j : Bool => Disjoint (if i then P else Q) (if j then P else Q)) := by
    intro i j ne; cases i <;> cases j <;> simp_all [disjoint_comm]

private theorem glue_two (colour : V → V → K) {M₁ M₂ : Finset (V × V)} {S₁ S₂ T₁ T₂ : Finset V}
    {C₁ C₂ : Finset K} (a : Covers colour M₁ S₁ T₁ C₁) (b : Covers colour M₂ S₂ T₂ C₂)
    (ds : Disjoint S₁ S₂) (dt : Disjoint T₁ T₂) (dc : Disjoint C₁ C₂) :
    Covers colour (M₁ ∪ M₂) (S₁ ∪ S₂) (T₁ ∪ T₂) (C₁ ∪ C₂) := by
  have all := glue colour (fun i : Bool => if i then M₁ else M₂)
    (fun i : Bool => if i then S₁ else S₂) (fun i : Bool => if i then T₁ else T₂)
    (fun i : Bool => if i then C₁ else C₂) (by intro i; cases i <;> assumption)
    (bool_disjoint _ _ ds) (bool_disjoint _ _ dt) (bool_disjoint _ _ dc)
  simpa [Fintype.univ_bool] using all

/-- Finite deterministic form of MPS Lemma 4.3. A reservoir providing the
local switcher property absorbs every k-subset of C. The matching uses every
reservoir colour, including those outside the flexible template. -/
theorem absorber [Fintype V] [Fintype K] (colour : V → V → K)
    (sym : ∀ u v, colour u v = colour v u) (two : ∀ u d, (neighbours colour u d).card = 2)
    (sample : Finset (K ⊕ V)) (D₀ : Finset K) (hD : D₀ = univ.filter (fun d => Sum.inl d ∈ sample))
    (q k vMax cMax : ℕ) (pq : 0 < q) (supports : Supports colour sample 99 vMax cMax)
    (X Z : Finset V) (C : Finset K) (dis : Disjoint D₀ C) (ks : k ≤ C.card) (cs : C.card ≤ q)
    (enough : 3*q ≤ D₀.card+k) (vRoom : (3*q)*400 ≤ vMax)
    (cRoom : 3*q-k+C.card+(3*q)*99 ≤ cMax)
    (replete : ∀ d ∈ D₀ ∪ C, (vMax+2*(99+D₀.card))*4 < (edges colour X Z d).card) :
    ∃ (S T : Finset V), S ⊆ X ∧ T ⊆ univ.filter (fun v => Sum.inr v ∈ sample) ∪ Z ∧
      Disjoint S T ∧ S.card = D₀.card+k ∧
      ∀ F ⊆ C, F.card = k → ∃ M, Covers colour M S T (D₀ ∪ F) := by
  classical
  obtain ⟨D,dD,dsize⟩ := exists_subset_card_eq (show 3*q-k ≤ D₀.card by omega)
  let reserved := D ∪ C
  have all : reserved ⊆ D₀ ∪ C := union_subset_union_left dD
  obtain ⟨req,hr,route⟩ := KotzigPalette.assign pq D C (dis.mono_left dD) (by omega) ks cs
  obtain ⟨G,ok,apart⟩ := pack_gadgets colour sample 99 vMax cMax (3*q) supports X Z reserved req
    (fun i => (hr i).1) (fun i => (hr i).2.2) vRoom
    (by have := card_union_le D C; change (D ∪ C).card + _ ≤ _; omega)
    (fun i d hd => lt_of_le_of_lt (by omega) (replete d (all ((hr i).2.1 hd))))
  let A := univ.biUnion (fun i => (G i).aux)
  let S := univ.biUnion (fun i => (G i).S)
  let T := univ.biUnion (fun i => (G i).T)
  let Vused := univ.biUnion (fun i => (G i).vertices)
  let R := D₀ \ (D ∪ A)
  have aD : A ⊆ D₀ := by
    intro d hd; obtain ⟨i,_,di⟩ := mem_biUnion.mp hd; rw [hD]; exact (ok i).1.aux di
  have Rsub : R ⊆ D₀ := sdiff_subset
  have vused : Vused.card ≤ vMax := by
    have b := card_biUnion_le_card_mul univ (fun i => (G i).vertices) 400 (fun i _ => (ok i).2)
    simpa [Vused] using b.trans (by simpa using vRoom)
  obtain ⟨S₀,T₀,M₀,base,_,sX,tZ,st,baseFresh⟩ := greedy colour sym two X Z Vused R (fun d hd => by
    have rc := card_le_card Rsub
    exact lt_of_le_of_lt (by omega) (replete d (mem_union_left _ (Rsub hd))))
  have src : S ⊆ Vused := by
    intro x hx; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ hi⟩
  have dst : T ⊆ Vused := by
    intro x hx; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ hi⟩
  have cut : Disjoint S T := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,_,vi⟩ := mem_biUnion.mp hv
    obtain ⟨j,_,vj⟩ := mem_biUnion.mp hw
    by_cases eq : i = j
    · subst j; exact disjoint_left.mp (ok i).1.separate vi vj
    · exact disjoint_left.mp (apart eq).1 (mem_union_left _ vi) (mem_union_right _ vj)
  have complete (F : Finset K) (fc : F ⊆ C) (fs : F.card = k) :
      ∃ M, Covers colour M (S₀ ∪ S) (T₀ ∪ T) (D₀ ∪ F) := by
    obtain ⟨sel,choice,image⟩ := route F fc fs
    obtain ⟨M,localM⟩ := distribute colour G req reserved (fun i => (hr i).2.1) (fun i => (ok i).1.works)
      (fun i => (ok i).1.fresh) apart sel choice
    rw [image] at localM
    have dc : Disjoint R (A ∪ (D ∪ F)) := by
      apply disjoint_left.mpr
      intro d hr hd
      obtain ⟨d0,free⟩ := mem_sdiff.mp hr
      rcases mem_union.mp hd with a|h
      · exact free (mem_union_right _ a)
      · rcases mem_union.mp h with dD|f
        exacts [free (mem_union_left _ dD),disjoint_left.mp dis d0 (fc f)]
    have eq : R ∪ (A ∪ (D ∪ F)) = D₀ ∪ F := by
      ext d
      simp only [R,mem_union,mem_sdiff]
      have h1 := @aD d
      have h2 := @dD d
      tauto
    have finish := glue_two colour base localM (baseFresh.mono subset_union_left src)
      (baseFresh.mono subset_union_right dst) dc
    exact ⟨_,eq ▸ finish⟩
  obtain ⟨F,fc,fs⟩ := exists_subset_card_eq ks
  obtain ⟨M,test⟩ := complete F fc fs
  have card : (S₀ ∪ S).card = D₀.card+k := by
    calc
      _ = M.card := by rw [← test.sources,card_image_of_injOn test.source_inj]
      _ = (D₀ ∪ F).card := by rw [← test.colours,card_image_of_injOn test.colour_inj]
      _ = _ := by rw [card_union_of_disjoint (dis.mono_right fc),fs]
  refine ⟨_,_,union_subset sX ?_,union_subset (tZ.trans subset_union_right) ?_,?_,card,complete⟩
  · intro v hv; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv; exact (ok i).1.sx hi
  · intro v hv; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv; exact (ok i).1.target hi
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨st,baseFresh.mono subset_union_left dst⟩,
      disjoint_union_right.mpr ⟨(baseFresh.mono subset_union_right src).symm,cut⟩⟩

end KotzigDistributive
