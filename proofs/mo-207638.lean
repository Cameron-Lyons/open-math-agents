import OMAStatements.S_mo_207638
open OMA.S_mo_207638
open scoped symmDiff

namespace CubeEncoding

private abbrev Aux {n : ℕ} (E : Graph n) := ↥E ⊕ (Fin n × Fin 3)
private abbrev C {n : ℕ} {E : Graph n} (i : Fin n) : Node E := Sum.inl i
private abbrev A {n : ℕ} {E : Graph n} (a : Aux E) : Node E := Sum.inr a
private abbrev Near {n : ℕ} {E : Graph n} (u v : Node E) := cubeAdj (bits u) (bits v)

private def ends {n : ℕ} {E : Graph n} : Aux E → Finset (Fin n)
  | .inl e => e.val
  | .inr (i,_) => {i}

private theorem mem_bit {n : ℕ} {E : Graph n} (i : Fin n) (a : Aux E) :
    Sum.inl i ∈ bits (A a) ↔ i ∈ ends a := by
  cases a with
  | inl e => simp [bits, ends, Finset.mem_map]
  | inr l => simp [bits, ends]

private theorem cc {n : ℕ} {E : Graph n} (i j : Fin n) :
    ¬ Near (C (E := E) i) (C j) := by simp [Near, bits, cubeAdj]

private theorem card_two {n : ℕ} {E : Graph n} (h : Simple E) (a : Aux E) :
    (bits (A a)).card = 2 := by
  cases a with
  | inl e => simpa [bits] using h e.val e.property
  | inr l => simp [bits]

private theorem aa {n : ℕ} {E : Graph n} (h : Simple E) (a b : Aux E) :
    ¬ Near (A a) (A b) := by simp [Near, cubeAdj, card_two h]

private theorem ca {n : ℕ} {E : Graph n} (h : Simple E) (i : Fin n) (a : Aux E) :
    Near (C i) (A a) ↔ i ∈ ends a := by
  change cubeAdj {Sum.inl i} (bits (A a)) ↔ _
  simp [cubeAdj, card_two h, mem_bit]

private theorem ac {n : ℕ} {E : Graph n} (h : Simple E) (i : Fin n) (a : Aux E) :
    Near (A a) (C i) ↔ i ∈ ends a := by
  change cubeAdj (bits (A a)) {Sum.inl i} ↔ _
  simp [cubeAdj, card_two h, mem_bit]

private theorem injective {n : ℕ} {E : Graph n} (h : Simple E) : Function.Injective (@bits n E) := by
  rintro (i|a) (j|b) eq
  · simpa [bits] using eq
  · have h' := congrArg Finset.card eq
    change ({Sum.inl i} : Finset (Bit n)).card = (bits (A b)).card at h'
    simp [card_two h] at h'
  · have h' := congrArg Finset.card eq
    change (bits (A a)).card = ({Sum.inl j} : Finset (Bit n)).card at h'
    simp [card_two h] at h'
  · have he : ends a = ends b := by
      ext i
      have heq : bits (A a) = bits (A b) := eq
      rw [← mem_bit, heq, mem_bit]
    cases a with
    | inl e =>
      cases b with
      | inl f => exact congrArg (fun z : ↥E => A (.inl z)) (Subtype.ext he)
      | inr l =>
        have hh := congrArg Finset.card he
        simp [ends, h e.val e.property] at hh
    | inr l =>
      cases b with
      | inl f =>
        have hh := congrArg Finset.card he
        simp [ends, h f.val f.property] at hh
      | inr k =>
        have h₁ : l.1 = k.1 := by simpa [ends] using he
        have hh : Sum.inr l.2 ∈ bits (A (E := E) (.inr k)) := by rw [← eq]; simp [bits]
        have h₂ : l.2 = k.2 := by simpa [bits] using hh
        exact congrArg (fun z : Fin n × Fin 3 => A (E := E) (.inr z)) (Prod.ext h₁ h₂)

private theorem forward {n : ℕ} {E F : Graph n} (hE : Simple E) (hF : Simple F)
    (w : GraphIso E F) : InducedIso E F := by
  obtain ⟨p,hp⟩ := w
  let ep : ↥E ≃ ↥F := Equiv.subtypeEquiv p.finsetCongr hp
  let ea : Aux E ≃ Aux F := Equiv.sumCongr ep (Equiv.prodCongr p (Equiv.refl _))
  let f : Node E ≃ Node F := Equiv.sumCongr p ea
  have em (a : Aux E) (i : Fin n) : p i ∈ ends (ea a) ↔ i ∈ ends a := by
    cases a with
    | inl e =>
      change p i ∈ e.val.map p.toEmbedding ↔ i ∈ e.val
      simp
    | inr l => change p i ∈ {p l.1} ↔ i ∈ {l.1}; simp
  refine ⟨f,?_⟩
  rintro (i|a) (j|b)
  · exact iff_of_false (cc i j) (cc (p i) (p j))
  · exact (ca hE i b).trans ((em b i).symm.trans (ca hF (p i) (ea b)).symm)
  · exact (ac hE j a).trans ((em a j).symm.trans (ac hF (p j) (ea a)).symm)
  · exact iff_of_false (aa hE a b) (aa hF (ea a) (ea b))

private def Triple {n : ℕ} {E : Graph n} (x : Node E) : Prop :=
  ∃ f : Fin 3 ↪ Node E, ∀ t, Near x (f t)

private theorem core_three {n : ℕ} {E : Graph n} (h : Simple E) (i : Fin n) : Triple (C (E := E) i) := by
  let f (t : Fin 3) : Node E := A (.inr (i,t))
  refine ⟨⟨f,?_⟩, fun t => (ca h i _).2 (by simp [ends])⟩
  intro a b eq
  simpa [f] using eq

private theorem aux_not_three {n : ℕ} {E : Graph n} (h : Simple E) (a : Aux E) : ¬ Triple (A a) := by
  rintro ⟨f,hf⟩
  have nh (t : Fin 3) : ∃ i ∈ ends a, f t = C i := by
    have ht := hf t
    cases eq : f t with
    | inl i => exact ⟨i,(ac h i a).1 (by rw [eq] at ht; exact ht),rfl⟩
    | inr b => exact False.elim (aa h a b (by rw [eq] at ht; exact ht))
  choose i hi eq using nh
  let g (t : Fin 3) : ↥(ends a) := ⟨i t,hi t⟩
  have inj : Function.Injective g := by
    intro x y e
    apply f.injective
    rw [eq x,eq y]
    exact congrArg Sum.inl (congrArg Subtype.val e)
  have hh := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin,Fintype.card_coe] at hh
  cases a with
  | inl e => change 3 ≤ e.val.card at hh; rw [h e.val e.property] at hh; omega
  | inr l => simp [ends] at hh

private theorem common {n : ℕ} {E : Graph n} (h : Simple E) (i j : Fin n) :
    {i,j} ∈ E ↔ i ≠ j ∧ ∃ v : Node E, Near (C i) v ∧ Near (C j) v := by
  constructor
  · intro he
    have hn : i ≠ j := by rintro rfl; have hh := h _ he; simp at hh
    let a : Aux E := .inl ⟨{i,j},he⟩
    exact ⟨hn,A a,(ca h i a).2 (by simp [a, ends]),(ca h j a).2 (by simp [a,ends])⟩
  · rintro ⟨hne,(k|a),hi,hj⟩
    · exact False.elim (cc i k hi)
    · have he := (ca h i a).1 hi
      have hf := (ca h j a).1 hj
      cases a with
      | inr l => simp [ends] at he hf; exact (hne (he.trans hf.symm)).elim
      | inl e =>
        have hsub : {i,j} ⊆ e.val := Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf)
        have hh : {i,j} = e.val := Finset.eq_of_subset_of_card_le hsub (by simp [h _ e.property,hne])
        rw [hh]; exact e.property

private theorem backward {n : ℕ} {E F : Graph n} (hE : Simple E) (hF : Simple F)
    (w : InducedIso E F) : GraphIso E F := by
  obtain ⟨f,hf⟩ := w
  have cores (i : Fin n) : ∃ j : Fin n, f (C i) = C j := by
    obtain ⟨g,hg⟩ := core_three hE i
    have h3 : Triple (f (C i)) :=
      ⟨g.trans f.toEmbedding,fun t => (hf _ _).1 (hg t)⟩
    cases eq : f (C i) with
    | inl j => exact ⟨j,rfl⟩
    | inr b => exact False.elim (aux_not_three hF b (by rw [eq] at h3; exact h3))
  choose v hv using cores
  have vi : Function.Injective v := by
    intro i j h
    apply Sum.inl.inj (α := Fin n) (β := Aux E)
    apply f.injective
    rw [hv i,hv j,h]
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective v ((Finite.injective_iff_bijective).1 vi)
  have cv (i : Fin n) : f (C i) = C (p i) := hv i
  have edge (i j : Fin n) : {i,j} ∈ E ↔ {p i,p j} ∈ F := by
    rw [common hE, common hF]
    constructor
    · rintro ⟨h,x,h₁,h₂⟩
      exact ⟨p.injective.ne h,f x,cv i ▸ (hf _ _).1 h₁,cv j ▸ (hf _ _).1 h₂⟩
    · rintro ⟨h,x,h₁,h₂⟩
      rw [← cv i] at h₁
      rw [← cv j] at h₂
      obtain ⟨y,rfl⟩ := f.surjective x
      exact ⟨fun e => h (congrArg p e),y,(hf _ _).2 h₁,(hf _ _).2 h₂⟩
  refine ⟨p,fun s => ?_⟩
  by_cases hs : s.card = 2
  · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp hs
    simpa using edge i j
  · refine iff_of_false (fun e => hs (hE s e)) (fun e => hs ?_)
    simpa using hF _ e

private def translate {n : ℕ} (t : Finset (Fin n)) : Equiv.Perm (Finset (Fin n)) where
  toFun := (· ∆ t)
  invFun := (· ∆ t)
  left_inv _ := symmDiff_symmDiff_cancel_right _ _
  right_inv _ := symmDiff_symmDiff_cancel_right _ _

private theorem cancels {n : ℕ} (a b t : Finset (Fin n)) :
    (a ∆ t) ∆ (b ∆ t) = a ∆ b := by
  ext i
  simp only [Finset.mem_symmDiff]
  tauto

private theorem recognize {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    i ∈ s ↔ (s ∆ {i}).card < s.card := by
  by_cases h : i ∈ s
  · have e : s ∆ {i} = s.erase i := by
      ext j
      simp only [Finset.mem_symmDiff,Finset.mem_singleton,Finset.mem_erase]
      constructor
      · rintro (⟨hj,ne⟩|⟨rfl,hj⟩); exact ⟨ne,hj⟩; contradiction
      · rintro ⟨ne,hj⟩; exact Or.inl ⟨hj,ne⟩
    rw [e]
    exact iff_of_true h (Finset.card_erase_lt_of_mem h)
  · have e : s ∆ {i} = insert i s := by
      ext j
      simp only [Finset.mem_symmDiff,Finset.mem_singleton,Finset.mem_insert]
      by_cases ej : j = i
      · subst j; simp [h]
      · simp [ej]
    simp [e, h]

private theorem colors {n : ℕ} {α : Type} (c d : Finset (Fin n) → α) :
    ColorIso c d ↔ ∃ t : Finset (Fin n), ∃ p : Equiv.Perm (Fin n),
      ∀ s, c s = d ((s.map p.toEmbedding) ∆ t) := by
  classical
  constructor
  · rintro ⟨f,hf,hcol⟩
    let t := f ∅
    let g := f.trans (translate t)
    have ge (s : Finset (Fin n)) : g s = f s ∆ t := rfl
    have g0 : g ∅ = ∅ := by ext; simp [ge,t]
    have hd (u v : Finset (Fin n)) : ((g u) ∆ (g v)).card = (u ∆ v).card := by
      rw [ge, ge, cancels, hf]
    have hc (s : Finset (Fin n)) : (g s).card = s.card := by
      have hh := hd s ∅
      rw [g0] at hh
      have nil (a : Finset (Fin n)) : a ∆ ∅ = a := by ext; simp [Finset.mem_symmDiff]
      simpa only [nil] using hh
    have single (i : Fin n) : ∃ j : Fin n, g {i} = {j} := by
      apply Finset.card_eq_one.mp
      rw [hc]; simp
    choose q hq using single
    have inj : Function.Injective q := by
      intro i j h
      have eq : g {i} = g {j} := by rw [hq i,hq j,h]
      simpa using g.injective eq
    let p := Equiv.ofBijective q ((Finite.injective_iff_bijective).1 inj)
    have gp (s : Finset (Fin n)) : g s = s.map p.toEmbedding := by
      ext j
      obtain ⟨i,rfl⟩ := p.surjective j
      have he : g {i} = {p i} := hq i
      rw [recognize,← he,hd,hc,← recognize]
      simp
    refine ⟨t,p,fun s => ?_⟩
    rw [← gp,ge,symmDiff_symmDiff_cancel_right,hcol]
  · rintro ⟨t,p,hcol⟩
    let f := p.finsetCongr.trans (translate t)
    refine ⟨f,?_,hcol⟩
    intro u v
    change ((u.map p.toEmbedding ∆ t) ∆ (v.map p.toEmbedding ∆ t)).card = _
    rw [cancels]
    have hm : (u ∆ v).map p.toEmbedding = u.map p.toEmbedding ∆ v.map p.toEmbedding := by
      simpa only [Finset.map_eq_image] using Finset.image_symmDiff u v p.toEmbedding.injective
    rw [← hm,Finset.card_map]

theorem result : type_of% @OMA.S_mo_207638.main := by
  constructor
  · intro n E F hE hF
    refine ⟨injective hE,?_,forward hE hF,backward hE hF⟩
    simp [Node,Fintype.card_sum,Fintype.card_prod]
    omega
  · intro n α c d; exact colors c d

end CubeEncoding

theorem OMA.solution : type_of% @OMA.S_mo_207638.main := CubeEncoding.result
