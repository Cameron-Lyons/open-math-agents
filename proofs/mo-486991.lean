import OMAStatements.S_mo_486991

/-!
# Partial transversals from quotient charts
Credit: @Cameron-Lyons

For a nonwellorderable quotient, choose one representative per diagram
using the common coordinate order. The intersection property prevents
two diagrams from selecting the same class. The resulting set is large
by quotient classification. Ordinal-indexed choice assembles the result
for arbitrary partitions by assigning each part to its first layer.
-/

namespace OMA.S_mo_486991

lemma woProduct {D T : Type} (d : WO D) (t : WO T) : WO (D × T) := by
  obtain ⟨R, hR⟩ := d
  obtain ⟨S, hS⟩ := t
  refine ⟨fun a b => R a.1 b.1 ∧ (a.1 = b.1 → S a.2 b.2), ?_⟩
  intro P h
  obtain ⟨⟨i, j⟩, hij⟩ := h
  obtain ⟨u, ⟨hu, mu⟩, uniqU⟩ := hR (fun i => ∃ j, P (i, j)) ⟨i, j, hij⟩
  obtain ⟨v, ⟨hv, mv⟩, uniqV⟩ := hS (fun j => P (u, j)) hu
  refine ⟨(u, v), ⟨hv, ?_⟩, ?_⟩
  · rintro ⟨k, l⟩ hkl
    refine ⟨mu k ⟨l, hkl⟩, ?_⟩
    intro e
    change u = k at e
    subst k
    exact mv l hkl
  · rintro ⟨k, l⟩ ⟨hkl, mkl⟩
    have ek : k = u := by
      apply uniqU
      refine ⟨⟨l, hkl⟩, ?_⟩
      rintro a ⟨b, hab⟩
      exact (mkl (a, b) hab).1
    subst k
    have el : l = v := uniqV l ⟨hkl, fun b hb => (mkl (u, b) hb).2 rfl⟩
    subst l
    rfl

/-- A surjection from a product of two wellordered sets gives a
wellordering of the target via the first occurrence of each element. -/
lemma woCover (uc : UniqueChoice) {D T X : Type} (d : WO D) (t : WO T)
    (r : D → T → X) (surj : ∀ x, ∃ i j, r i j = x) : WO X := by
  obtain ⟨R, hR⟩ := woProduct d t
  let P := fun x (p : D × T) => r p.1 p.2 = x
  have hit (x : X) : ∃ p, P x p := by
    obtain ⟨i, j, hij⟩ := surj x
    exact ⟨(i, j), hij⟩
  obtain ⟨f, hf⟩ := uc X (D × T)
    (fun x p => P x p ∧ ∀ q, P x q → R p q) (fun x => hR (P x) (hit x))
  have inj : Function.Injective f := by
    intro x y e
    have eq : r (f x).1 (f x).2 = x := (hf x).1
    rw [e] at eq
    exact eq.symm.trans (hf y).1
  refine ⟨fun x y => R (f x) (f y), ?_⟩
  rintro U ⟨x, hx⟩
  obtain ⟨p, ⟨⟨y, hy, rfl⟩, m⟩, uniq⟩ := hR (fun p => ∃ y, U y ∧ f y = p)
    ⟨f x, x, hx, rfl⟩
  refine ⟨y, ⟨hy, fun z hz => m (f z) ⟨z, hz, rfl⟩⟩, ?_⟩
  rintro z ⟨hz, mz⟩
  apply inj
  apply uniq
  refine ⟨⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact mz a ha

end OMA.S_mo_486991

namespace OMA.S_mo_486991

variable {A D T Y : Type} {g : A → Y} {r : D → T → A} {tag : Y → A}

/-- Two diagrams intersect in a diagram. A common fresh label forces
both diagrams to be this intersection. -/
lemma sameDiagram (h : Chart g D T r tag) {i j : D} {z : A}
    (hi : Fresh r i z) (hj : Fresh r j z) : i = j := by
  obtain ⟨k,meet⟩ := h.meet i j
  have atK := (meet z).mpr ⟨hi.1,hj.1⟩
  have ik := hi.2 k (fun x hx => ((meet x).mp hx).1) atK
  have jk := hj.2 k (fun x hx => ((meet x).mp hx).2) atK
  exact ik.trans jk.symm

/-- Select the least coordinate whose class is tagged by a fresh label.
The coordinate order is common to all the diagrams. -/
lemma pickRows (uc : UniqueChoice) (h : Chart g D T r tag) :
    ∃ s : D → A, Function.Injective (g ∘ s) := by
  obtain ⟨le,ho⟩ := h.ordered
  let P := fun i t => Fresh r i (tag (g (r i t)))
  obtain ⟨m,hm⟩ := uc D T (fun i t => P i t ∧ ∀ u, P i u → le t u)
    (fun i => ho (P i) (h.visible i))
  refine ⟨fun i => r i (m i), ?_⟩
  intro i j eq
  have e : g (r i (m i)) = g (r j (m j)) := eq
  have left : Fresh r i (tag (g (r i (m i)))) := (hm i).1
  rw [e] at left
  exact sameDiagram h left (hm j).1

lemma mapBack (dec : ∀ p : Prop, Decidable p) (uc : UniqueChoice)
    (nw : ¬ WO D) {s : D → A} (inj : Function.Injective s) :
    ∃ b : A → D, Function.Surjective b := by
  have inhabited : Nonempty D := by
    cases dec (Nonempty D) with
    | isTrue yes => exact yes
    | isFalse no =>
      exact (nw ⟨fun _ _ => True,fun _ ne =>
        Exists.elim ne (fun x _ => (no ⟨x⟩).elim)⟩).elim
  obtain ⟨d⟩ := inhabited
  let R : A → D → Prop := fun a x => s x = a ∨ (x = d ∧ ¬ ∃ y, s y = a)
  have existsOne (a : A) : ∃! x, R a x := by
    cases dec (∃ y, s y = a) with
    | isTrue yes =>
      obtain ⟨x,hx⟩ := yes
      refine ⟨x, Or.inl hx, ?_⟩
      rintro y (hy|bad)
      · exact inj (hy.trans hx.symm)
      · exact (bad.2 ⟨x,hx⟩).elim
    | isFalse no =>
      refine ⟨d, Or.inr ⟨rfl,no⟩, ?_⟩
      rintro y (hy|ok)
      · exact (no ⟨y,hy⟩).elim
      · exact ok.1
  obtain ⟨b,hb⟩ := uc A D R existsOne
  refine ⟨b,?_⟩
  intro x
  refine ⟨s x,?_⟩
  rcases hb (s x) with e|bad
  · exact inj e
  · exact (bad.2 ⟨x,rfl⟩).elim

lemma fromRows (dec : ∀ p : Prop, Decidable p) (uc : UniqueChoice)
    (classify : Classify A) (h : Chart g D T r tag) (nw : ¬ WO D)
    (onto : Function.Surjective g) (ny : ¬ WO Y) : Transversal g := by
  obtain ⟨s,hs⟩ := pickRows uc h
  have isInj : Function.Injective s := fun _ _ e => hs (congrArg g e)
  obtain ⟨b,hb⟩ := mapBack dec uc nw isInj
  obtain ⟨toD⟩ := classify D b hb nw
  obtain ⟨toY⟩ := classify Y g onto ny
  refine ⟨fun y => s (toD (toY.symm y)), ?_⟩
  intro y z eq
  exact toY.symm.injective (toD.injective (hs eq))

end OMA.S_mo_486991

namespace OMA.S_mo_486991

/-- Extend the partial transversal on a single slice to a total map.
Only values on the slice are constrained. -/
lemma one_slice (dec : ∀ p : Prop, Decidable p) {A X Y : Type}
    (localStep : Local A) (s : A → X) (x₀ : X) (f : X → Y) (P : Y → Prop)
    (cover : ∀ y, P y → ∃ a, f (s a) = y) :
    ∃ e : Y → X, (∀ y, P y → P (f (e y))) ∧
      ∀ y z, P y → P z → f (e y) = f (e z) → y = z := by
  let inst (p : Prop) : Decidable p := dec p
  by_cases h : ∃ y, P y
  · obtain ⟨y₀,hy₀⟩ := h
    obtain ⟨a₀,ha₀⟩ := cover y₀ hy₀
    let d := fun a => if P (f (s a)) then a else a₀
    have hd (a : A) : P (f (s (d a))) := by
      unfold d
      by_cases hp : P (f (s a))
      · rw [if_pos hp]
        exact hp
      · rw [if_neg hp,ha₀]
        exact hy₀
    let g : A → {y // P y} := fun a => ⟨f (s (d a)),hd a⟩
    have onto : Function.Surjective g := by
      rintro ⟨y,hy⟩
      obtain ⟨a,rfl⟩ := cover y hy
      refine ⟨a, Subtype.ext ?_⟩
      change f (s (d a)) = f (s a)
      unfold d
      rw [if_pos hy]
    obtain ⟨b,hb⟩ := localStep _ g onto
    let e := fun y => if hy : P y then s (d (b ⟨y,hy⟩)) else x₀
    refine ⟨e, ?_, ?_⟩
    · intro y hy
      unfold e
      rw [dif_pos hy]
      exact hd _
    · intro y z hy hz eq
      unfold e at eq
      rw [dif_pos hy,dif_pos hz] at eq
      have e' : (g ∘ b) ⟨y,hy⟩ = (g ∘ b) ⟨z,hz⟩ := Subtype.ext eq
      exact congrArg Subtype.val (hb e')
  · exact ⟨fun _ => x₀, fun y hy => False.elim (h ⟨y,hy⟩),
      fun y _ hy => False.elim (h ⟨y,hy⟩)⟩

/-- Assign each target to the first row hitting it. The selected maps
have images in disjoint slices, so injectivity survives assembly. -/
lemma assemble (dec : ∀ p : Prop, Decidable p) (uc : UniqueChoice) (ac : OrdChoice)
    {A : Type} (cov : Cover A) (localStep : Local A) : Principle := by
  intro X Y f hf
  let inst (p : Prop) : Decidable p := dec p
  by_cases h : Nonempty X
  · obtain ⟨I,⟨r,hr⟩,s,hs⟩ := cov X h
    obtain ⟨x₀⟩ := h
    let hit := fun y i => ∃ a, f (s i a) = y
    have hits (y : Y) : ∃ i, hit y i := by
      obtain ⟨x,rfl⟩ := hf y
      obtain ⟨i,a,rfl⟩ := hs x
      exact ⟨i,a,rfl⟩
    obtain ⟨row,hrow⟩ := uc Y I
      (fun y i => hit y i ∧ ∀ j, hit y j → r i j)
      (fun y => hr (hit y) (hits y))
    let good := fun i (e : Y → X) =>
      (∀ y, row y = i → row (f (e y)) = i) ∧
      ∀ y z, row y = i → row z = i → f (e y) = f (e z) → y = z
    have avail (i : I) : ∃ e, good i e := by
      apply one_slice dec localStep (s i) x₀ f (fun y => row y = i)
      intro y hy
      rw [← hy]
      exact (hrow y).1
    obtain ⟨e,he⟩ := ac I (Y → X) ⟨r,hr⟩ good avail
    refine ⟨fun y => e (row y) y, ?_⟩
    intro y z eq
    change f (e (row y) y) = f (e (row z) z) at eq
    have same : row y = row z :=
      ((he _).1 y rfl).symm.trans ((congrArg row eq).trans ((he _).1 z rfl))
    rw [same] at eq
    exact (he _).2 y z same rfl eq
  · have empty (y : Y) : False := by
      obtain ⟨x,_⟩ := hf y
      exact h ⟨x⟩
    exact ⟨fun y => False.elim (empty y), fun y _ _ => False.elim (empty y)⟩

end OMA.S_mo_486991

namespace OMA.S_mo_486991

lemma localFromCharts (dec : ∀ p : Prop, Decidable p) (uc : UniqueChoice)
    (ac : OrdChoice) {A : Type} (nA : ¬ WO A) (classify : Classify A)
    (data : Charts A) : Local A := by
  intro Y g onto
  cases dec (WO Y) with
  | isTrue small =>
    obtain ⟨s,hs⟩ := ac Y A small (fun y a => g a = y) onto
    refine ⟨s,?_⟩
    intro y z eq
    exact (hs y).symm.trans (eq.trans (hs z))
  | isFalse large =>
    obtain ⟨D,T,r,tag,h⟩ := data Y g onto large
    have nw : ¬ WO D := fun wo => nA (woCover uc wo h.ordered r h.cover)
    exact fromRows dec uc classify h nw onto large

end OMA.S_mo_486991

open OMA.S_mo_486991

theorem OMA.solution : type_of% @OMA.S_mo_486991.main := by
  intro dec uc ac A nA cov classify data
  exact ⟨fun wo => nA (wo A),
    assemble dec uc ac cov (localFromCharts dec uc ac nA classify data)⟩
