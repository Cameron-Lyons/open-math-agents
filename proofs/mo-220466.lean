import OMAStatements.S_mo_220466

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

/-- The least identifications forced by extensionality. Inductive
generation matters here. A coinductive notion could merge distinct loops. -/
inductive Fuse (r : X → Set X) : X → X → Prop where
  | same (a) : Fuse r a a
  | step {a b} (s : X → X → Prop)
    (forth : ∀ x ∈ r a, ∃ y ∈ r b, s x y)
    (back : ∀ y ∈ r b, ∃ x ∈ r a, s x y)
    (rec : ∀ x ∈ r a, ∀ y ∈ r b, s x y → Fuse r x y) : Fuse r a b

variable {a b c : X}

theorem Fuse.link (forth : ∀ x ∈ r a, ∃ y ∈ r b, Fuse r x y)
    (back : ∀ y ∈ r b, ∃ x ∈ r a, Fuse r x y) : Fuse r a b :=
  .step (Fuse r) forth back (fun _ _ _ _ h => h)

theorem Fuse.left (h : Fuse r a b) (x) (hx : x ∈ r a) : ∃ y ∈ r b, Fuse r x y := by
  cases h with
  | same => exact ⟨_,hx,.same _⟩
  | step _ f _ rec =>
    obtain ⟨y,hy,e⟩ := f x hx
    exact ⟨y,hy,rec x hx y hy e⟩

theorem Fuse.symm (h : Fuse r a b) : Fuse r b a := by
  induction h with
  | same => exact .same _
  | step s f g _ ih => exact .step (fun y x => s x y) g f (fun y hy x hx h => ih x hx y hy h)

theorem Fuse.right (h : Fuse r a b) (y) (hy : y ∈ r b) : ∃ x ∈ r a, Fuse r x y := by
  obtain ⟨x,hx,e⟩ := h.symm.left y hy
  exact ⟨x,hx,e.symm⟩

theorem Fuse.trans (h : Fuse r a b) (k : Fuse r b c) : Fuse r a c := by
  induction h generalizing c with
  | same => exact k
  | step _ f g _ ih =>
    apply Fuse.link
    · intro x hx
      obtain ⟨y,hy,ex⟩ := f x hx
      obtain ⟨z,hz,ey⟩ := k.left _ hy
      exact ⟨z,hz,ih x hx y hy ex ey⟩
    · intro z hz
      obtain ⟨y,hy,ey⟩ := k.right _ hz
      obtain ⟨x,hx,ex⟩ := g y hy
      exact ⟨x,hx,ih x hx y hy ex ey⟩

theorem Fuse.rigid (h : Fuse r a b) (sub : Diagram r L)
    (ha : a ∈ L) (hb : b ∈ L) : a = b := by
  induction h with
  | same => rfl
  | step _ f g _ ih =>
    apply sub.2 ha hb
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,e⟩ := f x hx
      exact (ih _ hx _ hy e (sub.1 _ ha hx) (sub.1 _ hb hy)).symm ▸ hy
    · intro hx
      obtain ⟨y,hy,e⟩ := g x hx
      exact (ih _ hy _ hx e (sub.1 _ ha hy) (sub.1 _ hb hx)) ▸ hy

theorem Fuse.map (h : Fuse r a b) (f : X → X) (cl : Down r L)
    (hom : ∀ x ∈ L, r (f x) = f '' r x) (ha : a ∈ L) (hb : b ∈ L) :
    Fuse r (f a) (f b) := by
  induction h with
  | same => exact .same _
  | step _ left right _ ih =>
    apply Fuse.link
    · rw [hom _ ha, hom _ hb]
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,e⟩ := left x hx
      exact ⟨_,⟨y,hy,rfl⟩,ih x hx y hy e (cl _ ha hx) (cl _ hb hy)⟩
    · rw [hom _ ha, hom _ hb]
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,e⟩ := right y hy
      exact ⟨_,⟨x,hx,rfl⟩,ih x hx y hy e (cl _ ha hx) (cl _ hb hy)⟩

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

theorem Copy.diagram {el : U → Set U} {j : X → U} (h : Copy r L el j) (d : Diagram r L) :
    Diagram el (j '' L) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    rw [h.2 x hx]
    exact image_mono (d.1 x hx)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [h.2 x hx, h.2 y hy] at eq
    exact congrArg j (d.2 hx hy ((h.1.image_eq_image_iff (d.1 _ hx) (d.1 _ hy)).mp eq))

theorem Copy.comp {Y : Type 1} {q : Y → Set Y} {A : Set Y} {el : U → Set U}
    {j : X → Y} {f : Y → U} (h : Copy r L q j) (k : Copy q A el f) (sub : MapsTo j L A) :
    Copy r L el (f ∘ j) := by
  refine ⟨k.1.comp h.1 sub, ?_⟩
  intro x hx
  rw [Function.comp_apply, k.2 _ (sub hx), h.2 x hx, image_image]
  rfl

theorem Copy.reverse [Nonempty X] {el : U → Set U} {j : X → U} (h : Copy r L el j)
    (cl : Down r L) : Copy el (j '' L) r (Function.invFunOn j L) := by
  have left := h.1.leftInvOn_invFunOn
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [left hx,left hy] at eq
    exact congrArg j eq
  · rintro _ ⟨x,hx,rfl⟩
    rw [left hx,h.2 _ hx,image_image]
    exact (image_congr (g := id) (s := r x) (fun _ ha => left (cl x hx ha))).trans
      (image_id _) |>.symm

def block (r : X → Set X) (L : Set X) (x : X) := {y ∈ L | Fuse r x y}
def succs (r : X → Set X) (L : Set X) (z : Set X) := ⋃ x ∈ z, block r L '' r x

theorem block_eq {a b : X} (hb : b ∈ L) : block r L a = block r L b ↔ Fuse r a b := by
  constructor
  · intro eq
    have e : b ∈ block r L b := ⟨hb,.same b⟩
    exact (show b ∈ block r L a from eq.symm ▸ e).2
  · intro eq
    ext x
    exact ⟨fun h => ⟨h.1,eq.symm.trans h.2⟩, fun h => ⟨h.1,eq.trans h.2⟩⟩

theorem children_block (cl : Down r L) {a : X} (ha : a ∈ L) :
    succs r L (block r L a) = block r L '' r a := by
  ext y
  simp only [succs, mem_iUnion]
  constructor
  · rintro ⟨b,hb,x,hx,rfl⟩
    obtain ⟨z,hz,e⟩ := hb.2.right x hx
    exact ⟨z,hz,(block_eq (cl b hb.1 hx)).mpr e⟩
  · intro hy
    exact ⟨a,⟨ha,.same _⟩,hy⟩

theorem quotient_diagram (cl : Down r L) : Diagram (succs r L) (block r L '' L) := by
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    rw [children_block cl ha]
    exact image_mono (cl _ ha)
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ eq
    rw [children_block cl ha,children_block cl hb] at eq
    apply (block_eq hb).mpr
    apply Fuse.link
    · intro x hx
      obtain ⟨y,hy,e⟩ := eq.subset (mem_image_of_mem _ hx)
      exact ⟨y,hy, (block_eq (cl _ hb hy)).mp e.symm⟩
    · intro y hy
      obtain ⟨x,hx,e⟩ := eq.symm.subset (mem_image_of_mem _ hy)
      exact ⟨x,hx,(block_eq (cl _ hb hy)).mp e⟩

theorem block_faithful (cl : Down r L) {B : Set X} (h : Diagram r B) (sub : B ⊆ L) :
    Copy r B (succs r L) (block r L) :=
  ⟨fun _ hx _ hy eq => ((block_eq (sub hy)).mp eq).rigid h hx hy, fun _ hx =>
   children_block cl (sub hx)⟩

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

structure Collapse (m : Ground U) (r : X → Set X) (L : Set X) (w : X → U) : Prop where
  edges : ∀ x ∈ L, m.el (w x) = w '' r x
  fibers : ∀ x ∈ L, ∀ y ∈ L, w x = w y ↔ Fuse r x y

theorem Collapse.faithful {w : X → U} (cw : Collapse m r L w) {B : Set U}
    {d : U → Set U} {j : U → X} (hj : Copy d B r j) (h : Diagram d B) (sub : MapsTo j B L) :
    Copy d B m.el (w ∘ j) := by
  have co : Copy r (j '' B) m.el w := by
    refine ⟨?_,fun _ hx => cw.edges _ (sub.image_subset hx)⟩
    intro x hx y hy e
    exact ((cw.fibers _ (sub.image_subset hx) _ (sub.image_subset hy)).mp e).rigid
      (hj.diagram h) hx hy
  exact hj.comp co (mapsTo_image _ _)

/-- Realize a possibly nonextensional union inside the ground model,
honoring one preassigned copy pointwise. -/
theorem realize (m : Ground U) (sm : Small.{0} L) (cl : Down r L)
    {B : Set U} (tr : Down m.el B) {j : U → X} (hj : Copy m.el B r j)
    (sub : MapsTo j B L) :
    ∃ w, Collapse m r L w ∧ ∀ x ∈ B, w (j x) = x := by
  let _ : Nonempty U := ⟨m.enum 0⟩
  let _ := sm
  have d := hj.diagram (show Diagram m.el B from ⟨tr,m.ext.injOn⟩)
  have hb := block_faithful cl d sub.image_subset
  let k := block r L ∘ j
  have hk : Copy m.el B (succs r L) k := hj.comp hb (mapsTo_image _ _)
  have bd := hk.diagram (show Diagram m.el B from ⟨tr,m.ext.injOn⟩)
  have sub' : k '' B ⊆ block r L '' L := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨j x,sub hx,rfl⟩
  obtain ⟨v,hv,fix⟩ := m.boffa _ _ (inferInstanceAs (Small.{0} (block r L '' L)))
    _ (quotient_diagram cl) _ sub' bd.1 _ (hk.reverse tr)
  refine ⟨v ∘ block r L, ⟨?_,?_⟩,?_⟩
  · intro x hx
    rw [Function.comp_apply,hv.2 _ (mem_image_of_mem _ hx),children_block cl hx,image_image]
    rfl
  · intro x hx y hy
    exact (hv.1.eq_iff (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)).trans (block_eq hy)
  · intro x hx
    exact (fix (mem_image_of_mem k hx)).trans (hk.1.leftInvOn_invFunOn hx)

theorem Action.cancel (p : Action U) (g : G) (x : U) : p.op g⁻¹ (p.op g x) = x := by
  rw [← p.mul, inv_mul_cancel,p.one]

theorem Action.undo (p : Action U) (g : G) (x : U) : p.op g (p.op g⁻¹ x) = x := by
  rw [← p.mul, mul_inv_cancel,p.one]

theorem Action.inj (p : Action U) (g : G) : Function.Injective (p.op g) :=
  Function.LeftInverse.injective (g := p.op g⁻¹) (p.cancel g)

theorem Action.image_iff (p : Action U) (g : G) (s : Set U) (x : U) :
    p.op g x ∈ p.op g '' s ↔ x ∈ s := (p.inj g).mem_set_image

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

/-- Transport an action across a quotient and extend it by the identity
away from its image. -/
theorem transport [Nonempty X] (t : Action X) (w : X → U)
    (moves : ∀ g, MapsTo (t.op g) L L)
    (ok : ∀ g x, x ∈ L → ∀ y ∈ L, w x = w y → w (t.op g x) = w (t.op g y)) :
    ∃ p : Action U, ∀ g x, x ∈ L → p.op g (w x) = w (t.op g x) := by
  classical
  let v := Function.invFunOn w L
  let f (g : G) (z : U) := if z ∈ w '' L then w (t.op g (v z)) else z
  have rule (g) (x) (hx : x ∈ L) : f g (w x) = w (t.op g x) := by
    have mem := mem_image_of_mem w hx
    have hp := Function.invFunOn_pos (f := w) (s := L) mem
    exact (if_pos mem).trans (ok g _ hp.1 x hx hp.2)
  refine ⟨⟨f,?_,?_⟩,rule⟩
  · intro z
    by_cases h : z ∈ w '' L
    · obtain ⟨x,hx,rfl⟩ := h
      rw [rule _ _ hx,t.one]
    · exact if_neg h
  · intro g h z
    by_cases hz : z ∈ w '' L
    · obtain ⟨x,hx,rfl⟩ := hz
      rw [rule _ _ hx,rule _ _ hx,rule _ _ (moves h hx),t.mul]
    · simp only [f,if_neg hz]

structure Stage (m : Ground U) where
  D : Set U
  p : Action U
  small : Small.{0} D
  down : Down m.el D
  moves : ∀ g, MapsTo (p.op g) D D
  valid : ∀ g x, x ∈ D → m.el (p.op g x) = p.op g '' m.el x

def Extends (s v : Stage m) := s.D ⊆ v.D ∧ ∀ g, EqOn (v.p.op g) (s.p.op g) s.D

theorem Extends.self (s : Stage m) : Extends s s := ⟨Subset.rfl,fun _ _ _ => rfl⟩

theorem Extends.trans {s v u : Stage m} (h : Extends s v) (k : Extends v u) : Extends s u :=
  ⟨h.1.trans k.1,fun g _ hx => (k.2 g (h.1 hx)).trans (h.2 g hx)⟩

theorem descend [Nonempty X] {w : X → U} (cw : Collapse m r L w)
    (sm : Small.{0} L) (cl : Down r L) (t : Action X)
    (moves : ∀ g, MapsTo (t.op g) L L)
    (hom : ∀ g x, x ∈ L → r (t.op g x) = t.op g '' r x) :
    ∃ s : Stage m, s.D = w '' L ∧ ∀ g x, x ∈ L → s.p.op g (w x) = w (t.op g x) := by
  let _ := sm
  have ok (g) (x) (hx : x ∈ L) (y) (hy : y ∈ L) (eq : w x = w y) :
      w (t.op g x) = w (t.op g y) :=
    (cw.fibers _ (moves g hx) _ (moves g hy)).mpr
      (((cw.fibers _ hx _ hy).mp eq).map _ cl (hom g) hx hy)
  obtain ⟨p,hp⟩ := transport t w moves ok
  refine ⟨⟨w '' L,p,inferInstance,?_,?_,?_⟩,rfl,hp⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [cw.edges _ hx]
    exact image_mono (cl _ hx)
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,moves g hx,(hp g x hx).symm⟩
  · rintro g _ ⟨x,hx,rfl⟩
    rw [hp g x hx,cw.edges _ (moves g hx),hom _ _ hx,cw.edges _ hx,image_image,image_image]
    exact image_congr fun y hy => (hp _ _ (cl _ hx hy)).symm

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

variable {s v : Stage m} {B : Set U}

abbrev Request (U : Type 1) := Set U × Set (U × U)

def rename (p : Action U) (g : G) (a : Request U) : Request U :=
  (p.op g '' a.1, Prod.map (p.op g) (p.op g) '' a.2)

theorem rename_one (p : Action U) (a : Request U) : rename p 1 a = a := by
  have eq : p.op 1 = id := funext p.one
  have pr : Prod.map (p.op 1) (p.op 1) = id := by rw [eq]; rfl
  unfold rename
  rw [pr,eq,image_id,image_id]

theorem rename_mul (p : Action U) (g h : G) (a : Request U) :
    rename p (g*h) a = rename p g (rename p h a) := by
  simp only [rename, image_image]
  apply Prod.ext
  · exact image_congr fun x _ => p.mul g h x
  · apply image_congr
    rintro ⟨x,y⟩ _
    exact Prod.ext (p.mul g h x) (p.mul g h y)

theorem children_rename (p : Action U) (g : G) (a : Request U) (x : U) :
    Children (rename p g a).2 (p.op g x) = p.op g '' Children a.2 x := by
  ext z
  constructor
  · rintro ⟨⟨y,t⟩,h,eq⟩
    have ty : t = x := p.inj g (congrArg Prod.snd eq)
    subst t
    exact ⟨y,h,congrArg Prod.fst eq⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨(y,x),h,rfl⟩

/-- Original points, free translates of the ambient extension, and
a labeled vertex for each requested graph. -/
inductive Vertex (U : Type 1) where
  | old (x : U)
  | extra (h : G) (x : U)
  | tag (a : Request U) (x : U)

open Vertex

def shift (p : Action U) (g : G) : Vertex U → Vertex U
  | old x => old (p.op g x)
  | extra h x => extra (g*h) x
  | tag a x => tag (rename p g a) (p.op g x)

def shifts (p : Action U) : Action (Vertex U) where
  op := shift p
  one := by intro v; cases v <;> simp only [shift,p.one,one_mul,rename_one]
  mul := by intro g h v; cases v <;> simp only [shift,p.mul,mul_assoc,rename_mul]

def live (D B : Set U) : Set (Vertex U) :=
  {v | match v with
    | old x => x ∈ D
    | extra _ x => x ∈ B
    | tag a x => a.1 ⊆ D ∧ a.2 ⊆ D ×ˢ D ∧ x ∈ D}

theorem live_small {D B : Set U} (sd : Small.{0} D) (sb : Small.{0} B) :
    Small.{0} (live D B) := by
  let _ := sd
  let _ := sb
  let requests := (𝒫 D) ×ˢ (𝒫 (D ×ˢ D))
  let Z := (old '' D) ∪ (Function.uncurry extra '' ((univ : Set G) ×ˢ B)) ∪
    (Function.uncurry tag '' (requests ×ˢ D))
  have sub : live D B ⊆ Z := by
    rintro (x|⟨h,x⟩|⟨a,x⟩) hx
    · exact Or.inl (Or.inl ⟨x,hx,rfl⟩)
    · exact Or.inl (Or.inr ⟨(h,x),⟨trivial,hx⟩,rfl⟩)
    · change a.1 ⊆ D ∧ a.2 ⊆ D ×ˢ D ∧ x ∈ D at hx
      exact Or.inr ⟨(a,x), ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩, rfl⟩
  exact small_subset sub

theorem move_live (s : Stage m) (B : Set U) (g : G) :
    MapsTo (shift s.p g) (live s.D B) (live s.D B) := by
  intro v hx
  cases v with
  | old x => exact s.moves g hx
  | extra => exact hx
  | tag a x =>
    change a.1 ⊆ s.D ∧ a.2 ⊆ s.D ×ˢ s.D ∧ x ∈ s.D at hx
    refine ⟨(image_mono hx.1).trans (s.moves g).image_subset, ?_,s.moves g hx.2.2⟩
    rintro _ ⟨⟨y,z⟩,h,rfl⟩
    exact ⟨s.moves g (hx.2.1 h).1,s.moves g (hx.2.1 h).2⟩

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

variable {s v : Stage m} {B : Set U}

open Vertex
open scoped Classical

def free (s : Stage m) (g : G) (x : U) : Vertex U :=
  if x ∈ s.D then old (s.p.op g x) else extra g x

def point (a : Request U) (x : U) : Vertex U :=
  if x ∈ a.1 then old x else tag a x

def edges (s : Stage m) : Vertex U → Set (Vertex U)
  | old x => old '' m.el x
  | extra g x => free s g '' m.el x
  | tag a x => point a '' Children a.2 x

theorem free_inj (s : Stage m) (g : G) : Function.Injective (free s g) := by
  intro x y h
  unfold free at h
  split at h <;> split at h
  · exact s.p.inj g (old.inj h)
  · contradiction
  · contradiction
  · exact (extra.inj h).2

theorem point_inj (a : Request U) : Function.Injective (point a) := by
  intro x y h
  unfold point at h
  split at h <;> split at h
  · exact old.inj h
  · contradiction
  · contradiction
  · exact (tag.inj h).2

theorem free_live (s : Stage m) (g : G) (B : Set U) :
    MapsTo (free s g) B (live s.D B) := by
  intro x hx
  unfold free
  split
  · exact s.moves g (by assumption : x ∈ s.D)
  · exact hx

theorem point_live {D : Set U} (B : Set U) {a : Request U}
    (ht : a.1 ⊆ D) (he : a.2 ⊆ D ×ˢ D) : MapsTo (point a) D (live D B) := by
  intro x hx
  unfold point
  split
  · exact hx
  · exact ⟨ht,he,hx⟩

theorem edges_down (s : Stage m) (tr : Down m.el B) : Down (edges s) (live s.D B) := by
  intro v hv
  cases v with
  | old x =>
    rintro _ ⟨y,hy,rfl⟩
    exact s.down x hv hy
  | extra g x =>
    rintro _ ⟨y,hy,rfl⟩
    exact free_live s g B (tr x hv hy)
  | tag a x =>
    change a.1 ⊆ s.D ∧ a.2 ⊆ s.D ×ˢ s.D ∧ x ∈ s.D at hv
    rintro _ ⟨y,hy,rfl⟩
    exact point_live B hv.1 hv.2.1 (hv.2.1 (show (y,x) ∈ a.2 from hy)).1

theorem shift_free (s : Stage m) (g h : G) (x : U) :
    shift s.p g (free s h x) = free s (g*h) x := by
  by_cases hx : x ∈ s.D
  · simp only [free,if_pos hx,shift,s.p.mul]
  · simp only [free,if_neg hx,shift]

theorem shift_point (p : Action U) (g : G) (a : Request U) (x : U) :
    shift p g (point a x) = point (rename p g a) (p.op g x) := by
  simp only [point,rename,p.image_iff]
  split <;> rfl

theorem shift_edges (s : Stage m) (B : Set U) (g : G) (v : Vertex U) (h : v ∈ live s.D B) :
    edges s (shift s.p g v) = shift s.p g '' edges s v := by
  cases v with
  | old x =>
    simp only [shift,edges,s.valid g x h,image_image]
  | extra k x =>
    rw [shift,edges,edges,image_image]
    exact image_congr fun y _ => (shift_free s g k y).symm
  | tag a x =>
    rw [shift,edges,edges,children_rename,image_image,image_image]
    exact image_congr fun y _ => (shift_point s.p g a y).symm

theorem base_copy (s : Stage m) (B : Set U) :
    Copy m.el B (edges s) (free s 1) := by
  refine ⟨(free_inj s 1).injOn,?_⟩
  intro x _
  by_cases hx : x ∈ s.D
  · rw [show free s 1 x = old x by rw [free, if_pos hx,s.p.one],edges]
    exact image_congr fun y hy => by rw [free, if_pos (s.down x hx hy),s.p.one]
  · rw [show free s 1 x = extra 1 x by rw [free,if_neg hx],edges]

theorem req_copy (s : Stage m) {A : Set U} {a : Request U}
    (tr : Down m.el a.1) (idOn : EqOn (Children a.2) m.el a.1) :
    Copy (Children a.2) A (edges s) (point a) := by
  refine ⟨(point_inj a).injOn,?_⟩
  intro x _
  by_cases hx : x ∈ a.1
  · rw [show point a x = old x from if_pos hx,edges,idOn hx]
    exact image_congr fun y hy => (if_pos (tr x hx hy)).symm
  · rw [show point a x = tag a x from if_neg hx, edges]

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

variable {s v : Stage m} {B : Set U}

open Vertex
open scoped Classical

def Agrees (v : Stage m) (p : Action U) := ∀ g, EqOn (p.op g) (v.p.op g) v.D

structure Legal (m : Ground U) (A : Set U) (a : Request U) : Prop where
  base : a.1 ⊆ A
  old : Down m.el a.1
  internal : a.2 ⊆ A ×ˢ A
  diagram : Diagram (Children a.2) A
  fix : EqOn (Children a.2) m.el a.1

def Solves (m : Ground U) (p : Action U) (A : Set U) (a : Request U) :=
  ∃ f : U → U, Copy (Children a.2) A m.el f ∧ EqOn f id a.1 ∧
    ∀ g, rename p g a = a → ∀ x ∈ A, f (p.op g x) = p.op g (f x)

def Serves (s v : Stage m) :=
  ∀ p, Agrees v p → ∀ A, A ⊆ s.D → ∀ a, Legal m A a → Solves m p A a

theorem rename_eq {A : Set U} {a : Request U} (ok : Legal m A a)
    {q : Action U} {g : G} (eq : EqOn (p.op g) (q.op g) A) :
    rename p g a = rename q g a := by
  apply Prod.ext
  · exact (eq.mono ok.base).image_eq
  · exact image_congr fun z hz => Prod.ext (eq (ok.internal hz).1) (eq (ok.internal hz).2)

theorem serve_copy {w : Vertex U → U} (wc : Collapse m (edges s) (live s.D B) w)
    (oldId : ∀ x ∈ s.D, w (old x) = x)
    (agree : ∀ g, EqOn (p.op g) (s.p.op g) s.D)
    (shifted : ∀ g x, x ∈ live s.D B → p.op g (w x) = w (shift s.p g x))
    {A : Set U} (sub : A ⊆ s.D) {a : Request U} (ok : Legal m A a) : Solves m p A a := by
  have mem : MapsTo (point a) A (live s.D B) :=
    fun _ hx => point_live B (ok.base.trans sub) (ok.internal.trans (prod_mono sub sub)) (sub hx)
  refine ⟨w ∘ point a, wc.faithful (req_copy s ok.old ok.fix) ok.diagram mem, ?_, ?_⟩
  · intro x hx
    change w (point a x) = x
    rw [point, if_pos hx, oldId _ (sub (ok.base hx))]
  · intro g same x hx
    have eq : rename s.p g a = a := (rename_eq ok ((agree g).mono sub)).symm.trans same
    rw [Function.comp_apply,Function.comp_apply,shifted _ _ (mem hx),shift_point,eq,
      agree g (sub hx)]

/-- Enlarge the action to include an arbitrary transitive superset
and solve all the old requests at once, equivariantly. -/
theorem advance (s : Stage m) (sb : Small.{0} B) (tr : Down m.el B) (sub : s.D ⊆ B) :
    ∃ v : Stage m, Extends s v ∧ B ⊆ v.D ∧ Serves s v := by
  let _ : Nonempty (Vertex U) := ⟨old (m.enum 0)⟩
  have sm := live_small s.small sb
  have cl := edges_down s tr
  obtain ⟨w,wc,fixed⟩ := realize m sm cl tr (base_copy s B) (free_live s 1 B)
  obtain ⟨v,hv,eq⟩ := descend wc sm cl (shifts s.p) (move_live s B) (shift_edges s B)
  have inSet (x) (hx : x ∈ live s.D B) : w x ∈ v.D := hv.symm ▸ mem_image_of_mem w hx
  have oldId (x) (hx : x ∈ s.D) : w (old x) = x := by
    have e := fixed _ (sub hx)
    rwa [free,if_pos hx,s.p.one] at e
  have incl : B ⊆ v.D := by
    intro x hx
    exact fixed x hx ▸ inSet _ (free_live s 1 B hx)
  have agrees : Agrees s v.p := by
    intro g x hx
    have e := eq g (old x) hx
    change v.p.op g (w (old x)) = w (old (s.p.op g x)) at e
    rwa [oldId x hx,oldId _ (s.moves g hx)] at e
  refine ⟨v,⟨sub.trans incl,agrees⟩,incl,?_⟩
  intro p hp A ha a legal
  exact serve_copy wc oldId
    (fun g _ hx => (hp g (incl (sub hx))).trans (agrees g hx))
    (fun g x hx => (hp g (inSet _ hx)).trans (eq g x hx)) ha legal

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

variable {s v : Stage m} {B : Set U}

theorem encompass (s : Stage m) (x : U) :
    ∃ B : Set U, Small.{0} B ∧ Down m.el B ∧ s.D ⊆ B ∧ x ∈ B := by
  let F : ℕ → Set U := Nat.rec (insert x s.D) fun _ a => ⋃ y : a, m.el y
  have small (n : ℕ) : Small.{0} ↥(F n) := by
    induction n with
    | zero =>
      let _ := s.small
      exact small_insert x s.D
    | succ n ih =>
      exact @small_iUnion U (↥(F n)) ih (fun y => m.el y.val) (fun y => m.sizes y.val)
  refine ⟨⋃ n, F n, @small_iUnion U ℕ inferInstance F small, ?_, fun _ h => mem_iUnion.mpr ⟨0,Or.inr h⟩,
    mem_iUnion.mpr ⟨0,Or.inl rfl⟩⟩
  intro a ha b hb
  obtain ⟨n,hn⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨n+1,mem_iUnion.mpr ⟨⟨a,hn⟩,hb⟩⟩

variable {I : Type 1} {F : I → Stage m}

def Chain (F : I → Stage m) :=
  ∀ i j, Extends (F i) (F j) ∨ Extends (F j) (F i)

theorem compatible (ch : Chain F) (g : G) (i j : I) (x : U)
    (hi : x ∈ (F i).D) (hj : x ∈ (F j).D) : (F i).p.op g x = (F j).p.op g x := by
  rcases ch i j with h|h
  · exact (h.2 g hi).symm
  · exact h.2 g hj

theorem assemble (ch : Chain F) : ∃ p, ∀ i, Agrees (F i) p := by
  classical
  let op (g : G) (x : U) :=
    if h : ∃ i, x ∈ (F i).D then (F h.choose).p.op g x else x
  have localEq (g : G) (x : U) (i : I) (hx : x ∈ (F i).D) :
      op g x = (F i).p.op g x := by
    have h : ∃ i, x ∈ (F i).D := ⟨i,hx⟩
    exact (dif_pos h).trans (compatible ch g _ i x h.choose_spec hx)
  refine ⟨⟨op,?_,?_⟩,fun i g x hx => localEq g x i hx⟩
  · intro x
    by_cases h : ∃ i, x ∈ (F i).D
    · obtain ⟨i,hi⟩ := h
      exact (localEq _ _ i hi).trans ((F i).p.one x)
    · exact dif_neg h
  · intro g k x
    by_cases h : ∃ i, x ∈ (F i).D
    · obtain ⟨i,hi⟩ := h
      rw [localEq _ _ i hi,localEq _ _ i hi,localEq _ _ i ((F i).moves k hi),(F i).p.mul]
    · simp only [op,dif_neg h]

theorem Agrees.valid (ok : Agrees s p) (g : G) (x : U) (hx : x ∈ s.D) :
    m.el (p.op g x) = p.op g '' m.el x := by
  rw [ok g hx,s.valid _ _ hx]
  exact image_congr fun y hy => (ok g (s.down _ hx hy)).symm

theorem amalgamate [Small.{0} I] (ch : Chain F) : ∃ s, ∀ i, Extends (F i) s := by
  obtain ⟨p,ok⟩ := assemble ch
  let _ : ∀ i, Small.{0} (F i).D := fun i => (F i).small
  let D := ⋃ i, (F i).D
  refine ⟨⟨D,p,inferInstance,?_,?_,?_⟩,fun i => ⟨subset_iUnion (fun j => (F j).D) i,ok i⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ((F i).down _ hi).trans (subset_iUnion (fun j => (F j).D) i)
  · intro g x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [ok i g hi]
    exact mem_iUnion.mpr ⟨i,(F i).moves g hi⟩
  · intro g x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (ok i).valid g x hi

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

variable {s v : Stage m} {B : Set U}

open scoped Classical

def Progress (seed : Stage m) (i : Ordinal.{0}) (F : ∀ j, j < i → Stage m) (v : Stage m) :=
  Extends seed v ∧ m.enum i ∈ v.D ∧
  ∀ j hj, Extends (F j hj) v ∧ Serves (F j hj) v

def step (seed : Stage m) (i : Ordinal.{0}) (F : ∀ j, j < i → Stage m) : Stage m :=
  if h : ∃ v, Progress seed i F v then h.choose else seed

theorem stages (seed : Stage m) :
    ∃ f : Ordinal.{0} → Stage m, ∀ i, Progress seed i (fun j _ => f j) (f i) := by
  let f := wellFounded_lt.fix (C := fun _ => Stage m) (step seed)
  refine ⟨f,?_⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let D : Unit ⊕ ↥(Iio i) → Stage m := Sum.elim (fun _ => seed) (fun j => f j.val)
    have ch : Chain D := by
      rintro (a|⟨j,hj⟩) (b|⟨k,hk⟩)
      · exact Or.inl (Extends.self seed)
      · exact Or.inl (ih k hk).1
      · exact Or.inr (ih j hj).1
      · rcases lt_trichotomy j k with l|rfl|l
        · exact Or.inl ((ih k hk).2.2 j l).1
        · exact Or.inl (Extends.self (f _))
        · exact Or.inr ((ih j hj).2.2 k l).1
    obtain ⟨s,hs⟩ := amalgamate ch
    obtain ⟨B,sb,tr,sub,hx⟩ := encompass s (m.enum i)
    obtain ⟨v,hv,bin,serv⟩ := advance s sb tr sub
    have ex : ∃ v, Progress seed i (fun j _ => f j) v := by
      refine ⟨v,(hs (.inl ())).trans hv,bin hx,?_⟩
      intro j hj
      have incl : Extends (f j) s := hs (.inr ⟨j,hj⟩)
      exact ⟨incl.trans hv,fun p hp A ha a ok => serv p hp A (ha.trans incl.1) a ok⟩
    have eq : f i = step seed i (fun j _ => f j) :=
      wellFounded_lt.fix_eq (C := fun _ => Stage m) (step seed) i
    rw [eq,step,dif_pos ex]
    exact ex.choose_spec

def Rich (m : Ground U) (p : Action U) :=
  ∀ A : Set U, Small.{0} A → ∀ a, Legal m A a → Solves m p A a

theorem buildAction (seed : Stage m) : ∃ p, Agrees seed p ∧ Auto m p ∧ Rich m p := by
  obtain ⟨f,good⟩ := stages seed
  have ch : Chain f := by
    intro i j
    rcases lt_trichotomy i j with l|rfl|l
    · exact Or.inl ((good j).2.2 i l).1
    · exact Or.inl (Extends.self _)
    · exact Or.inr ((good i).2.2 j l).1
  obtain ⟨p,ok⟩ := assemble ch
  have init := (good 0).1
  refine ⟨p,fun g _ hx => (ok 0 g (init.1 hx)).trans (init.2 g hx),?_,?_⟩
  · intro g x
    obtain ⟨i,rfl⟩ := m.covers x
    exact (ok i).valid _ _ (good i).2.1
  · intro A sa a ha
    let pick := Function.surjInv m.covers
    obtain ⟨b,hb⟩ := @Ordinal.bddAbove_of_small (pick '' A) (@small_image _ _ pick A sa)
    let i := Order.succ b
    have incl : A ⊆ (f i).D := by
      intro x hx
      have l : pick x < i := lt_of_le_of_lt (hb (mem_image_of_mem pick hx)) (Order.lt_succ b)
      have mem := ((good i).2.2 _ l).1.1 (good (pick x)).2.1
      exact Function.surjInv_eq m.covers x ▸ mem
    exact ((good (Order.succ i)).2.2 i (Order.lt_succ i)).2 p (ok _) A incl a ha

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

variable {s v : Stage m} {B : Set U}

structure Atoms (m : Ground U) (p : Action U) (q : ℕ → U) : Prop where
  inj : Function.Injective q
  loop : ∀ n, m.el (q n) = {q n}
  act : ∀ g n, p.op g (q n) = q (g n)

theorem seedAtoms (m : Ground U) :
    ∃ s : Stage m, ∃ q : ℕ → U, range q ⊆ s.D ∧ Atoms m s.p q := by
  let I := ULift.{1} ℕ
  let r : I → Set I := fun i => {i}
  have d : Diagram r univ :=
    ⟨fun _ _ => subset_univ _, fun _ _ _ _ h => singleton_injective h⟩
  have vac : Copy r ∅ m.el (fun _ => m.enum 0) :=
    ⟨fun _ h => h.elim,fun _ h => h.elim⟩
  obtain ⟨w,cw,_⟩ := m.boffa I univ inferInstance r d ∅ (empty_subset _)
    (fun _ h => h.elim) _ vac
  have loop (i : I) : m.el (w i) = {w i} := (cw.2 i trivial).trans image_singleton
  let t : Action I := ⟨fun g i => ⟨g i.down⟩,fun _ => rfl,fun _ _ _ => rfl⟩
  have inj : Function.Injective w := fun _ _ h => cw.1 trivial trivial h
  obtain ⟨p,hp⟩ := transport (L := univ) t w (fun _ _ _ => trivial)
    (fun g _ _ _ _ h => congrArg (w ∘ t.op g) (inj h))
  refine ⟨⟨range w,p,small_range _,?_,?_,?_⟩,fun n => w ⟨n⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [loop]
    exact singleton_subset_iff.mpr (mem_range_self _)
  · rintro g _ ⟨i,rfl⟩
    exact ⟨_,(hp g i trivial).symm⟩
  · rintro g _ ⟨i,rfl⟩
    rw [hp g i trivial,loop,loop,image_singleton,hp g i trivial]
  · rintro _ ⟨n,rfl⟩
    exact ⟨⟨n⟩,rfl⟩
  · exact ⟨fun _ _ h => congrArg ULift.down (inj h),fun n => loop ⟨n⟩,
      fun g n => hp g ⟨n⟩ trivial⟩

theorem actionWithAtoms (m : Ground U) :
    ∃ p : Action U, Auto m p ∧ Rich m p ∧ ∃ q, Atoms m p q := by
  obtain ⟨s,q,sub,atms⟩ := seedAtoms m
  obtain ⟨p,ag,au,rich⟩ := buildAction s
  exact ⟨p,au,rich,q,atms.inj,atms.loop,
    fun g n => (ag g (sub (mem_range_self n))).trans (atms.act g n)⟩

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

variable {P Q : G → Prop} {a : Set U} {x : U}

theorem Supported.mono (h : Supported P) (imp : ∀ g, P g → Q g) : Supported Q := by
  obtain ⟨s,fin,ok⟩ := h
  exact ⟨s,fin,fun g hg => imp g (ok g hg)⟩

theorem Supported.and (h : Supported P) (k : Supported Q) : Supported (fun g => P g ∧ Q g) := by
  obtain ⟨s,fin,ok⟩ := h
  obtain ⟨t,fn,good⟩ := k
  exact ⟨s ∪ t,fin.union fn,fun g hg => ⟨ok g (fun n hn => hg n (Or.inl hn)),
      good g (fun n hn => hg n (Or.inr hn))⟩⟩

theorem every {I : Type} [Finite I] {R : I → G → Prop} (h : ∀ i, Supported (R i)) :
    Supported (fun g => ∀ i, R i g) := by
  unfold Supported at h
  choose s fin ok using h
  exact ⟨⋃ i, s i,finite_iUnion fin,fun g hg i => ok i g
    (fun n hn => hg n (mem_iUnion.mpr ⟨i,hn⟩))⟩

theorem universal (h : ∀ g, P g) : Supported P := ⟨∅,finite_empty,fun g _ => h g⟩

theorem Fixes.inv {s : Set ℕ} {g : G} (h : Fixes s g) : Fixes s g⁻¹ := by
  intro n hn
  have eq := congrArg (fun i => g.symm i) (h n hn)
  exact eq.symm.trans (g.symm_apply_apply n)

theorem symmFrom (a : Set U) (s : Set ℕ) (hs : s.Finite)
    (h : ∀ g, Fixes s g → MapsTo (p.op g) a a) : Sym p a := by
  refine ⟨s,hs,fun g hg => Subset.antisymm (h g hg).image_subset ?_⟩
  intro x hx
  exact ⟨_,h _ hg.inv hx,p.undo g x⟩

theorem symmAll (a : Set U) (h : ∀ g, MapsTo (p.op g) a a) : Sym p a :=
  symmFrom _ ∅ finite_empty fun g _ => h g

theorem translate {x : U} (h : Supported (fun g => p.op g x = x)) (g : G) :
    Supported (fun k => p.op k (p.op g x) = p.op g x) := by
  obtain ⟨s,fin,ok⟩ := h
  refine ⟨g '' s,fin.image _,?_⟩
  intro k hk
  have fixes : Fixes s (g⁻¹ * (k * g)) := by
    intro n hn
    change g⁻¹ (k (g n)) = n
    rw [hk _ (mem_image_of_mem g hn)]
    exact g.symm_apply_apply n
  have eq := congrArg (p.op g) (ok _ fixes)
  rwa [p.mul,p.undo,p.mul] at eq

theorem supportOf (h : x ∈ HS m p) : Supported (fun g => p.op g x = x) := by
  obtain ⟨a,hx,_,sym⟩ := h
  exact sym x hx

theorem closed : Down m.el (HS m p) := by
  rintro x ⟨a,hx,cl,sym⟩ y hy
  exact ⟨a,cl x hx hy,cl,sym⟩

theorem hereditary (h : Supported (fun g => p.op g x = x))
    (sub : m.el x ⊆ HS m p) : x ∈ HS m p := by
  refine ⟨insert x (HS m p),Or.inl rfl,?_,?_⟩
  · rintro y (rfl|hy) z hz
    · exact Or.inr (sub hz)
    · exact Or.inr (closed y hy hz)
  · rintro y (rfl|hy)
    · exact h
    · exact supportOf hy

theorem hsMove (au : Auto m p) (g : G) : MapsTo (p.op g) (HS m p) (HS m p) := by
  rintro x ⟨a,hx,cl,sym⟩
  refine ⟨p.op g '' a,mem_image_of_mem _ hx,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [au]
    exact image_mono (cl _ hy)
  · rintro _ ⟨y,hy,rfl⟩
    exact translate (sym y hy) g

theorem inside (au : Auto m p) (hx : x ∈ HS m p) : ModelClass m p (m.el x) := by
  refine ⟨closed x hx,(supportOf hx).mono ?_⟩
  intro g hg
  rw [← au,hg]

theorem existsSet (au : Auto m p) (ha : ModelClass m p a) (sm : Small.{0} a) :
    ∃ x ∈ HS m p, m.el x = a := by
  obtain ⟨x,rfl⟩ := m.full a sm
  refine ⟨x,hereditary (ha.2.mono ?_) ha.1,rfl⟩
  intro g hg
  exact m.ext ((au g x).trans hg)

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

variable {a : Set U} {x : U} {f : U → U}

theorem collect (au : Auto m p) (ha : a ⊆ HS m p) (sm : Small.{0} a) :
    ∃ x ∈ HS m p, a ⊆ m.el x := by
  let b := ⋃ g, p.op g '' a
  have sub : b ⊆ HS m p := by
    intro y hy
    obtain ⟨g,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact hsMove au g (ha hz)
  have sym : Sym p b := by
    apply symmAll
    intro k y hy
    obtain ⟨g,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨k*g,z,hz,p.mul k g z⟩
  have size : Small.{0} ↥b :=
    @small_iUnion U G inferInstance (fun g => p.op g '' a)
      (fun g => @small_image U U (p.op g) a sm)
  obtain ⟨w,hw,eq⟩ := existsSet au ⟨sub,sym⟩ size
  refine ⟨w,hw,?_⟩
  rw [eq]
  exact fun y hy => mem_iUnion.mpr ⟨1,y,hy,p.one y⟩

theorem power (au : Auto m p) (hx : x ∈ HS m p) :
    ∃ b ∈ HS m p, m.el b = {z ∈ HS m p | m.el z ⊆ m.el x} := by
  let a := {z ∈ HS m p | m.el z ⊆ m.el x}
  have size : Small.{0} ↥a := by
    let _ := m.sizes x
    let i : ↥a → ↥(𝒫 (m.el x)) := fun z => ⟨m.el z.val,mem_powerset z.property.2⟩
    exact small_of_injective (f := i) fun _ _ e => Subtype.ext (m.ext (congrArg Subtype.val e))
  refine existsSet au ⟨fun _ h => h.1,?_⟩ size
  obtain ⟨s,fin,ok⟩ := supportOf hx
  refine symmFrom _ s fin ?_
  intro g hg z hz
  refine ⟨hsMove au g hz.1,?_⟩
  have sub := image_mono (f := p.op g) hz.2
  rwa [← au,← au,ok g hg] at sub

theorem imageSym (ha : Sym p a) (hf : SymFn p a f) : Sym p (f '' a) := by
  apply (ha.and hf).mono
  intro g h
  rw [image_image]
  have eq : (fun x => p.op g (f x)) '' a = (fun x => f (p.op g x)) '' a :=
    image_congr (fun x hx => (h.2 x hx).symm)
  rw [eq,← image_image,h.1]

theorem replaceSet (au : Auto m p) (hx : x ∈ HS m p)
    (maps : MapsTo f (m.el x) (HS m p)) (hf : SymFn p (m.el x) f) :
    ∃ b ∈ HS m p, m.el b = f '' m.el x :=
  existsSet au ⟨maps.image_subset,imageSym (inside au hx).2 hf⟩
    (@small_image _ _ f _ (m.sizes x))

theorem infinity (au : Auto m p) :
    ∃ a ∈ HS m p, (∃ x ∈ m.el a, m.el x = ∅) ∧
      ∀ x ∈ m.el a, ∃ y ∈ m.el a, m.el y = insert x (m.el x) := by
  obtain ⟨z,hz⟩ := m.full ∅ inferInstance
  have succ (x : U) := m.full (insert x (m.el x)) (@small_insert _ x _ (m.sizes x))
  choose t ht using succ
  let f : ℕ → U := Nat.rec z fun _ x => t x
  have next (n) : m.el (f (n+1)) = insert (f n) (m.el (f n)) := ht _
  have fix (n : ℕ) (g : G) : p.op g (f n) = f n := by
    induction n with
    | zero =>
      change p.op g z = z
      apply m.ext
      rw [au,hz,image_empty]
    | succ n ih =>
      apply m.ext
      rw [au,next,image_insert_eq,← au,ih]
  have sym : Sym p (range f) := by
    apply symmAll
    rintro g _ ⟨n,rfl⟩
    exact ⟨n,(fix n g).symm⟩
  have cl : Down m.el (range f) := by
    rintro _ ⟨n,rfl⟩
    induction n with
    | zero => exact hz.symm ▸ empty_subset _
    | succ n ih =>
      rw [next]
      exact insert_subset (mem_range_self _) ih
  have supported : ∀ x ∈ range f, Supported (fun g => p.op g x = x) := by
    rintro _ ⟨n,rfl⟩
    exact universal (fix n)
  obtain ⟨a,ha,eq⟩ := existsSet au
    ⟨fun _ h => ⟨range f,h,cl,supported⟩,sym⟩ (small_range f)
  refine ⟨a,ha,?_⟩
  rw [eq]
  refine ⟨⟨f 0,mem_range_self 0,hz⟩,?_⟩
  rintro _ ⟨n,rfl⟩
  exact ⟨_,mem_range_self (n+1),next n⟩

theorem modelClosure (au : Auto m p) : Closure m p :=
  ⟨closed,fun _ _ h => m.ext h,fun _ => existsSet au,fun _ => collect au,fun _ => power au,
    fun _ hx _ => replaceSet au hx,infinity au⟩

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

theorem put_comp (g : G) (p : Action U) (v : ℕ → U) (x : U) :
    p.op g ∘ put x v = put (p.op g x) (p.op g ∘ v) := by
  funext i
  cases i <;> rfl

theorem invariant {n : ℕ} {K : Fin n → Set U} (au : Auto m p)
    {g : G} (fix : ∀ i, p.op g '' K i = K i) (f : Formula n) (v : ℕ → U) :
    Sat m p K f (p.op g ∘ v) ↔ Sat m p K f v := by
  induction f generalizing v with
  | eq i j => exact (p.inj g).eq_iff
  | mem i j =>
    simp only [Sat,Function.comp_apply]
    rw [au,p.image_iff]
  | cls i j =>
    change p.op g (v j) ∈ K i ↔ v j ∈ K i
    have eq := p.image_iff g (K i) (v j)
    rwa [fix i] at eq
  | neg f ih => exact not_congr (ih v)
  | and f h ih ik => exact and_congr (ih v) (ik v)
  | some f ih =>
    simp only [Sat]
    constructor
    · rintro ⟨y,hy,sat⟩
      refine ⟨_,hsMove au g⁻¹ hy,(ih _).mp ?_⟩
      rwa [put_comp,p.undo]
    · rintro ⟨y,hy,sat⟩
      refine ⟨_,hsMove au g hy,?_⟩
      rw [← put_comp]
      exact (ih _).mpr sat

theorem parameters_comp {k : ℕ} {a : Fin k → U} {g : G}
    (fix : ∀ i, p.op g (a i) = a i) (x : U) :
    p.op g ∘ parameters x a = parameters (p.op g x) a := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases hi : i < k
    · simp only [parameters,Function.comp_apply,put,dif_pos hi,fix]
    · simp only [parameters,Function.comp_apply,put,dif_neg hi]

theorem modelComprehension (au : Auto m p) : Comprehension m p := by
  intro n K hK k a ha f
  have cls : Supported (fun g => ∀ i, p.op g '' K i = K i) :=
    every (R := fun i g => p.op g '' K i = K i) fun i => (hK i).2
  have pars : Supported (fun g => ∀ i, p.op g (a i) = a i) :=
    every (R := fun i g => p.op g (a i) = a i) fun i => supportOf (ha i)
  obtain ⟨s,fin,ok⟩ := cls.and pars
  refine ⟨fun _ h => h.1,symmFrom _ s fin ?_⟩
  intro g hg x hx
  refine ⟨hsMove au g hx.1,?_⟩
  have sat := (invariant au (ok g hg).1 f (parameters x a)).mpr hx.2
  rwa [parameters_comp (ok g hg).2] at sat

theorem internal (au : Auto m p) (rich : Rich m p) : InternalBAFA m p := by
  intro A t e sm hA sub ht down he sy d fix
  have ok : Legal m A (t,e) := ⟨sub,down,he,d,fix⟩
  obtain ⟨f,hf,base,eq⟩ := rich A sm _ ok
  have sf : SymFn p A f := (ht.and sy).mono fun g hg => eq g (Prod.ext hg.1 hg.2)
  have cl : Down m.el (f '' A) := (hf.diagram d).1
  have sym : ∀ y ∈ f '' A, Supported (fun g => p.op g y = y) := by
    rintro _ ⟨x,hx,rfl⟩
    apply (sf.and (supportOf (hA.1 hx))).mono
    intro g hg
    exact (hg.1 x hx).symm.trans (congrArg f hg.2)
  have incl : f '' A ⊆ HS m p := fun _ hy => ⟨_,hy,cl,sym⟩
  exact ⟨f,hf,base,fun _ hx => incl (mem_image_of_mem f hx),sf,
    existsSet au ⟨incl,imageSym hA.2 sf⟩ (@small_image _ _ f A sm)⟩

end OMA.S_mo_220466
end

noncomputable section
namespace OMA.S_mo_220466

open Set

variable {X U : Type 1} {r : X → Set X} {L : Set X} {m : Ground U} {p : Action U}

variable {q : ℕ → U}

theorem atomHS (atoms : Atoms m p q) (i : ℕ) : q i ∈ HS m p := by
  refine ⟨{q i},rfl,?_,?_⟩
  · rintro x (rfl : x = q i)
    exact (atoms.loop i).subset
  · rintro x (rfl : x = q i)
    refine ⟨{i},finite_singleton i,fun g hg => ?_⟩
    exact (atoms.act g i).trans (congrArg q (hg i rfl))

theorem failsChoice (au : Auto m p) (atoms : Atoms m p q) : NoChoice m p := by
  have pairs (i j : ℕ) := m.full {q i,q j} inferInstance
  choose b hb using pairs
  have act (g : G) (i j : ℕ) : p.op g (b i j) = b (g i) (g j) := by
    apply m.ext
    rw [au,hb,hb,image_pair,atoms.act,atoms.act]
  let a := {x | ∃ i j, i ≠ j ∧ x = b i j}
  have size : Small.{0} ↥a := by
    have sub : a ⊆ range (Function.uncurry b) := by
      rintro _ ⟨i,j,_,rfl⟩
      exact ⟨(i,j),rfl⟩
    exact small_subset sub
  have sym : Sym p a := by
    apply symmAll
    rintro g _ ⟨i,j,ne,rfl⟩
    exact ⟨g i,g j,g.injective.ne ne,act g i j⟩
  have sub : a ⊆ HS m p := by
    rintro _ ⟨i,j,_,rfl⟩
    refine hereditary ⟨{i,j},(finite_singleton j).insert i,?_⟩ ?_
    · intro g hg
      rw [act,hg i (Or.inl rfl),hg j (Or.inr rfl)]
    · rw [hb]
      exact insert_subset (atomHS atoms i) (singleton_subset_iff.mpr (atomHS atoms j))
  obtain ⟨z,hz,eq⟩ := existsSet au ⟨sub,sym⟩ size
  refine ⟨z,hz,?_⟩
  rw [eq]
  constructor
  · rintro _ ⟨i,j,ne,rfl⟩
    exact ⟨_,_,atoms.inj.ne ne,hb i j⟩
  · rintro ⟨f,⟨s,fin,ok⟩,sel⟩
    obtain ⟨i,hi⟩ := fin.exists_notMem
    obtain ⟨j,hj⟩ := (fin.insert i).exists_notMem
    have ne : i ≠ j := fun h => hj (Or.inl h.symm)
    let g : G := Equiv.swap i j
    have fixes : Fixes s g := by
      intro n hn
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hi (e ▸ hn))
        (fun e => hj (Or.inr (e ▸ hn)))
    have left : g i = j := Equiv.swap_apply_left i j
    have right : g j = i := Equiv.swap_apply_right i j
    have fixed : p.op g (b i j) = b i j := by
      rw [act,left,right]
      apply m.ext
      rw [hb,hb,pair_comm]
    have mem : b i j ∈ a := ⟨i,j,ne,rfl⟩
    have eqf := ok g fixes (b i j) mem
    rw [fixed] at eqf
    have pick := sel _ mem
    rw [hb] at pick
    rcases pick with h|h
    · change f (b i j) = q i at h
      rw [h,atoms.act,left] at eqf
      exact ne (atoms.inj eqf)
    · change f (b i j) = q j at h
      rw [h,atoms.act,right] at eqf
      exact ne (atoms.inj eqf.symm)

end OMA.S_mo_220466
end

open OMA.S_mo_220466

theorem OMA.solution : type_of% @OMA.S_mo_220466.main := by
  intro U m
  obtain ⟨p,au,rich,q,atoms⟩ := actionWithAtoms m
  exact ⟨p,au,modelComprehension au,modelClosure au,internal au rich,failsChoice au atoms⟩
