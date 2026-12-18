import OMAStatements.S_mo_490961
import Mathlib.SetTheory.Cardinal.Order

namespace OMA.S_mo_490961

open Set Order

variable {B K I : Type} [CompleteBooleanAlgebra B] [LinearOrder K]
variable {C : K → Level B} {J : Set K} {a c : I → B} {p q : B}

theorem Agree.mono {X : Type} {u v : X → B} (h : Agree q u v) (e : p ≤ q) :
    Agree p u v := by
  intro x
  have eq := congrArg (fun t => p ⊓ t) (h x)
  simpa only [←inf_assoc,inf_eq_left.mpr e] using eq

theorem restrict_compl {b : B} (e : p ≤ b) : p ⊓ bᶜ = ⊥ :=
  le_antisymm ((inf_le_inf_right _ e).trans_eq inf_compl_eq_bot) bot_le

theorem separated {a : I → B} (h : Pairwise (fun i j => a i ⊓ a j = ⊥))
    (f : I → B) (i : I) : a i ⊓ (⨆ j, a j ⊓ f j) = a i ⊓ f i := by
  apply le_antisymm
  · rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    by_cases e : i = j
    · subst j
      rw [←inf_assoc,inf_idem]
    · rw [←inf_assoc,h e,bot_inf_eq]
      exact bot_le
  · exact le_inf inf_le_left (le_iSup (fun j => a j ⊓ f j) i)

namespace Level

variable (L : Level B) (w : I → B) (s : I → L.X → B)

def blend : L.X → B := fun x =>
  (⨆ i, w i ⊓ s i x) ⊔ (⨆ i, w i)ᶜ ⊓ L.one x

theorem is_name (hw : ∀ i, L.sub (w i)) (hs : ∀ i x, L.sub (s i x)) :
    ∀ x, L.sub (L.blend w s x) :=
  fun x => L.join (L.sup _ fun i => L.meet (hw i) (hs i x))
    (L.meet (L.neg (L.sup w hw)) (L.name_one x))

theorem at_piece (h : Pairwise (fun i j => w i ⊓ w j = ⊥)) (i : I) :
    Agree (w i) (L.blend w s) (s i) := by
  intro x
  unfold blend
  rw [inf_sup_left,separated h (fun j => s j x),←inf_assoc,
    restrict_compl (le_iSup w i),bot_inf_eq,sup_bot_eq]

theorem off_pieces : Agree (⨆ i, w i)ᶜ (L.blend w s) L.one := by
  intro x
  have eq : (⨆ i, w i)ᶜ ⊓ (⨆ i, w i ⊓ s i x) = ⊥ := by
    rw [inf_comm]
    exact restrict_compl (iSup_le fun i => inf_le_left.trans (le_iSup w i))
  unfold blend
  rw [inf_sup_left,eq,bot_sup_eq,←inf_assoc,inf_idem]

theorem total (h : Pairwise (fun i j => w i ⊓ w j = ⊥)) (e : ∀ i, w i ≤ L.ok (s i)) :
    L.ok (L.blend w s) = ⊤ := by
  have left : (⨆ i, w i) ≤ L.ok (L.blend w s) := by
    apply iSup_le
    intro i
    have eq := L.ok_local (L.at_piece w s h i)
    rw [inf_eq_left.mpr (e i)] at eq
    exact inf_eq_left.mp eq
  have right := L.ok_local (L.off_pieces w s)
  rw [L.ok_one,inf_top_eq] at right
  have both := sup_le left (inf_eq_left.mp right)
  rw [sup_compl_eq_top] at both
  exact top_unique both

end Level

end OMA.S_mo_490961

namespace OMA.S_mo_490961

open Set Order

variable {B K I : Type} [CompleteBooleanAlgebra B] [LinearOrder K]
variable {C : K → Level B} {J : Set K} {a c : I → B} {p q : B}

def Follows (C : K → Level B) (p q : B) (t s : Tail C) :=
  ∀ k, Agree (p ⊓ Guard C q s k) (t k) (s k)

theorem Total.valid {t : Tail C} (h : Total C t J) (b : B) : Valid C b t J :=
  ⟨h.1,h.2.1,fun k => (le_top : Guard C b t k ≤ ⊤).trans_eq (h.2.2 k).symm⟩

theorem make_tail {s : I → Tail C} (ha : ∀ i k, (C k).sub (a i))
    (dis : Pairwise (fun i j => a i ⊓ a j = ⊥)) (hs : ∀ i, Valid C (c i) (s i) J) :
    ∃ t, Total C t J ∧ ∀ i, Follows C (a i) (c i) t (s i) := by
  have each (k : K) :
      ∃ v : (C k).X → B, (∀ x, (C k).sub (v x)) ∧
        (k ∉ J → v = (C k).one) ∧ (C k).ok v = ⊤ ∧
        ∀ i, Agree (a i ⊓ Guard C (c i) (s i) k) v (s i k) := by
    by_cases mem : k ∈ J
    · let L := C k
      let w := fun i => a i ⊓ L.ok (s i k)
      have ok (i) := (hs i).1 k
      have sub (i) : L.sub (w i) := L.meet (ha i k) (L.ok_sub _ (ok i))
      have dw : Pairwise (fun i j => w i ⊓ w j = ⊥) := by
        intro i j h
        exact bot_unique ((inf_le_inf inf_le_left inf_le_left).trans_eq (dis h))
      refine ⟨L.blend w (fun i => s i k),L.is_name _ _ sub ok,fun h => (h mem).elim,
        L.total _ _ dw (fun _ => inf_le_right),fun i => ?_⟩
      exact (L.at_piece _ _ dw i).mono (inf_le_inf_left _ ((hs i).2.2 k))
    · refine ⟨(C k).one,(C k).name_one,fun _ => rfl,(C k).ok_one,fun i => ?_⟩
      rw [(hs i).2.1 k mem]
      exact fun _ => rfl
  choose t hn hout legal agree using each
  exact ⟨t,⟨hn,hout,legal⟩,fun i k => agree k i⟩

omit [LinearOrder K] in
theorem Total.small {t : Tail C} (h : Total C t J) (hc : J.Countable) :
    (Supp C t).Countable := by
  apply hc.mono
  intro k hk
  exact Classical.byContradiction fun ng => hk (h.2.1 k ng)

theorem unconditional (C : K → Level B) : CoordinateChoice C := by
  intro I a c s J cj ha dis hs
  obtain ⟨t,ht,e⟩ := make_tail ha dis hs
  exact ⟨t,ht,ht.small cj,ht.valid,e⟩

theorem guard_left {t : Tail C} (k : K) : Guard C p t k ≤ p := inf_le_left

theorem guard_hit {t : Tail C} {j k : K} (e : j < k) :
    Guard C p t k ≤ (C j).hit (t j) :=
  inf_le_right.trans (iInf_le (fun i : Set.Iio k => (C i.val).hit (t i.val)) ⟨j,e⟩)

theorem guard_mono {t : Tail C} {j k : K} (e : j ≤ k) :
    Guard C p t k ≤ Guard C p t j :=
  le_inf (guard_left _) (le_iInf fun i => guard_hit (lt_of_lt_of_le (mem_Iio.mp i.property) e))

theorem hit_guard {t : Tail C} (k : K) : Hit C p t ≤ Guard C p t k :=
  le_inf inf_le_left (le_iInf fun _ => inf_le_right.trans (iInf_le _ _))

omit [LinearOrder K] in
theorem hit_at {t : Tail C} (k : K) : Hit C p t ≤ (C k).hit (t k) :=
  inf_le_right.trans (iInf_le _ _)

end OMA.S_mo_490961

namespace OMA.S_mo_490961

open Set Order

variable {B K I : Type} [CompleteBooleanAlgebra B] [LinearOrder K]
variable {C : K → Level B} {J : Set K} {a c : I → B} {p q : B}

variable {t s : Tail C} {w b : B}

theorem hit_eq (h : Follows C w q t s) (hw : b ≤ w) {k : K}
    (hg : b ≤ Guard C q s k) :
    b ⊓ (C k).hit (t k) = b ⊓ (C k).hit (s k) :=
  (C k).hit_local ((h k).mono (le_inf hw hg))

theorem follow_back (h : Follows C w q t s) (hp : w ≤ p) (hw : b ≤ w) (hs : b ≤ Hit C q s) :
    b ≤ Hit C p t := by
  refine le_inf (hw.trans hp) (le_iInf fun k => ?_)
  exact inf_eq_left.mp ((hit_eq h hw (hs.trans (hit_guard k))).trans
    (inf_eq_left.mpr (hs.trans (hit_at k))))

variable [WellFoundedLT K]

theorem follow_forward (h : Follows C w q t s) (hq : w ≤ q) (hw : b ≤ w)
    (ht : b ≤ Hit C p t) : b ≤ Hit C q s := by
  refine le_inf (hw.trans hq) (le_iInf fun k => ?_)
  induction k using (wellFounded_lt (α := K)).induction with
  | h k ih =>
    have hg : b ≤ Guard C q s k :=
      le_inf (hw.trans hq) (le_iInf fun j => ih _ (mem_Iio.mp j.property))
    exact inf_eq_left.mp ((hit_eq h hw hg).symm.trans (inf_eq_left.mpr (ht.trans (hit_at k))))

theorem reads (h : Follows C w q t s) (hp : w ≤ p) (hq : w ≤ q) : Reads C p t w q s :=
  ⟨le_antisymm (le_inf inf_le_left (follow_forward h hq inf_le_left inf_le_right))
    (le_inf inf_le_left (follow_back h hp inf_le_left inf_le_right)),h⟩

theorem step (C : K → Level B) : Step C := by
  intro I a p q target J c d s u cj ha dis cover qp ac ad hs hu loc nonzero
  obtain ⟨t,tt,ft⟩ := make_tail ha dis hs
  obtain ⟨v,tv,fv⟩ := make_tail ha dis hu
  have aq (i : I) : a i ≤ q := (le_iSup a i).trans_eq cover
  have rt (i) := reads (ft i) ((aq i).trans qp) (ac i)
  have rv (i) := reads (fv i) (aq i) (ad i)
  refine ⟨t,v,tt,tv,tt.valid p,tv.valid q,tt.small cj,tv.small cj,fun i => ⟨rt i,rv i⟩,?_,?_⟩
  · obtain ⟨i,hi⟩ := nonzero
    intro e
    apply hi
    rw [←(rv i).1,e,inf_bot_eq]
  · have split : Hit C q v = ⨆ i, a i ⊓ Hit C q v := by
      rw [←iSup_inf_eq,cover,inf_eq_right.mpr (show Hit C q v ≤ q from inf_le_left)]
    rw [split]
    refine iSup_le fun i => ?_
    rw [(rv i).1]
    have x := (loc i).trans inf_le_left
    have y := (loc i).trans inf_le_right
    exact le_inf (((le_inf inf_le_left x).trans_eq (rt i).1.symm).trans inf_le_right) y

end OMA.S_mo_490961

namespace OMA.S_mo_490961


open Set

def flipChoice (b : Option Bool) : Bool :=
  match b with
  | some true => false
  | _ => true

theorem nonuniform : NoUniformChoice := by
  intro N cnt const
  obtain ⟨f,hf⟩ := cnt.exists_eq_range ⟨_,const true⟩
  let t := fun n => some (flipChoice (f n n))
  refine ⟨t,fun n => ⟨_,const (flipChoice (f n n)),fun b => Iff.rfl⟩,?_⟩
  rintro ⟨s,hs,e⟩
  rw [hf] at hs
  obtain ⟨i,rfl⟩ := hs
  have ef := e i false
  unfold AtomicHit t at ef
  cases u : f i i with
  | none => simp [u,flipChoice] at ef
  | some b => cases b <;> simp [u,flipChoice] at ef

theorem later : DelayedBit := by
  rintro ⟨b,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

end OMA.S_mo_490961

namespace OMA.S_mo_490961

open Set

variable {U P X I : Type}

theorem capture [Nonempty I] {A : I → Set U} (d : Directed (· ⊆ ·) A) (l : List U)
    (h : ∀ x ∈ l, x ∈ ⋃ i, A i) :
    ∃ i, ∀ x ∈ l, x ∈ A i := by
  induction l with
  | nil => exact ⟨Classical.arbitrary I,by simp⟩
  | cons y l ih =>
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h y List.mem_cons_self)
    obtain ⟨j,hj⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨k,hik,hjk⟩ := d i j
    refine ⟨k,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|e
    · exact hik hi
    · exact hjk (hj x e)

theorem list_lift {M : Set U} (l : List U) (h : ∀ x ∈ l, x ∈ M) :
    ∃ v : List M, v.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons y l ih =>
    obtain ⟨v,hv⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨⟨y,h y List.mem_cons_self⟩ :: v, by simp [hv]⟩

variable (f : List U → Set U)

def iteration (M : Set U) : ℕ → Set U
  | 0 => M
  | n+1 => iteration M n ∪ {y | ∃ l, (∀ x ∈ l, x ∈ iteration M n) ∧ y ∈ f l}

def hull (M : Set U) := ⋃ n, iteration f M n

theorem inside_hull (M : Set U) : M ⊆ hull f M :=
  fun _ hx => mem_iUnion.mpr ⟨0,hx⟩

theorem closed_hull (M : Set U) : ClosedUnder f (hull f M) := by
  have mono : Monotone (iteration f M) :=
    monotone_nat_of_le_succ fun _ => fun _ hx => Or.inl hx
  intro l hl y hy
  obtain ⟨i,hi⟩ := capture mono.directed_le l hl
  exact mem_iUnion.mpr ⟨i+1,Or.inr ⟨l,hi,hy⟩⟩

theorem hull_mono {M N : Set U} (sub : M ⊆ N) : hull f M ⊆ hull f N := by
  apply iUnion_mono
  intro i
  induction i with
  | zero => exact sub
  | succ i ih =>
    rintro y (h|⟨l,hl,hy⟩)
    · exact Or.inl (ih h)
    · exact Or.inr ⟨l,fun x hx => ih (hl x hx),hy⟩

theorem hull_small (cf : ∀ l, (f l).Countable) {M : Set U} (cm : M.Countable) :
    (hull f M).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => exact cm
  | succ n ih =>
    let _ := ih.to_subtype
    have h : (⋃ l : List (iteration f M n), f (l.map Subtype.val)).Countable :=
      countable_iUnion fun _ => cf _
    refine ih.union (h.mono ?_)
    rintro y ⟨l,hl,hy⟩
    obtain ⟨v,rfl⟩ := list_lift l hl
    exact mem_iUnion.mpr ⟨v,hy⟩

end OMA.S_mo_490961

namespace OMA.S_mo_490961

open Set

variable {U P X I : Type}

theorem project_club (e : X ↪ U) (Q : Set X → Prop)
    (h : Club fun M => Q (e ⁻¹' M)) : Club Q := by
  obtain ⟨f,cf,hf⟩ := h
  let H := fun l : List X => hull f {u | u ∈ l.map e}
  have small (l) : (H l).Countable := hull_small f cf (List.finite_toSet _).countable
  refine ⟨fun l => e ⁻¹' H l,fun l => (small l).preimage e.injective,?_⟩
  intro S cs hs
  let _ := cs.to_subtype
  let F := fun l : List S => H (l.map Subtype.val)
  have dir : Directed (· ⊆ ·) F := by
    intro l m
    refine ⟨l ++ m,hull_mono f ?_,hull_mono f ?_⟩
    · intro x hx
      simp only [List.map_append,mem_ofPred,List.mem_append] at *
      exact Or.inl hx
    · intro x hx
      simp only [List.map_append,mem_ofPred,List.mem_append] at *
      exact Or.inr hx
  let M := ⋃ l, F l
  have closed : ClosedUnder f M := by
    intro l hl y hy
    obtain ⟨v,hv⟩ := capture dir l hl
    exact mem_iUnion.mpr ⟨v,closed_hull f _ _ hv hy⟩
  have eq : e ⁻¹' M = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp (show e x ∈ M from hx)
      apply hs (v.map Subtype.val) _ hv
      intro y hy
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
      exact z.property
    · intro hx
      change e x ∈ M
      exact mem_iUnion.mpr ⟨[⟨x,hx⟩],inside_hull f _ (by simp)⟩
  rw [←eq]
  exact hf M (countable_iUnion fun _ => small _) closed

variable [Preorder P]

theorem extract (W : Ambient P U) (h : ClubTest W) (p : P) : ∃ f, Witness p f := by
  have claim : Club (fun M => ∃ q ≥ p, Master (W.data ⁻¹' M) q) := by
    obtain ⟨f,cf,hf⟩ := h p
    exact ⟨f,cf,fun M cnt cl => (hf M cnt cl).2⟩
  obtain ⟨g,cg,hg⟩ := project_club W.data (fun S => ∃ q ≥ p, Master S q) claim
  exact ⟨g,cg,hg⟩

theorem upgrade (W : Ambient P U) (h : ∀ p : P, ∃ f, Witness p f) : ProperAt W := by
  intro M e root p hp
  obtain ⟨close,reflect⟩ := e.2.2 root
  obtain ⟨f,c,cf,hf⟩ := reflect p hp (h p)
  exact hf (Trace W M) (e.1.preimage W.data.injective) (close f c cf)

end OMA.S_mo_490961

namespace OMA.S_mo_490961

open Set

variable {U P X I : Type}

theorem Club.mono {Q R : Set U → Prop} (h : Club Q)
    (e : ∀ M, M.Countable → Q M → R M) : Club R := by
  obtain ⟨f,c,hf⟩ := h
  exact ⟨f,c,fun M cm hm => e M cm (hf M cm hm)⟩

theorem Club.both {Q R : Set U → Prop} (h : Club Q) (k : Club R) :
    Club fun M => Q M ∧ R M := by
  obtain ⟨f,c,hf⟩ := h
  obtain ⟨g,d,hg⟩ := k
  exact ⟨fun l => f l ∪ g l,fun _ => (c _).union (d _),fun M cm cl =>
    ⟨hf M cm (fun l hl _ hx => cl l hl (Or.inl hx)),
      hg M cm (fun l hl _ hx => cl l hl (Or.inr hx))⟩⟩

theorem Club.all {Q : ℕ → Set U → Prop} (h : ∀ i, Club (Q i)) :
    Club fun M => ∀ i, Q i M := by
  choose f c hf using h
  refine ⟨fun l => ⋃ i, f i l,fun l => countable_iUnion fun i => c i l,?_⟩
  intro M cm cl i
  exact hf i M cm fun l hl _ hx => cl l hl (mem_iUnion.mpr ⟨i,hx⟩)

theorem Club.point (x : U) : Club fun M => x ∈ M :=
  ⟨fun _ => {x},fun _ => countable_singleton _,fun _ _ cl => cl [] (by simp) rfl⟩

theorem Club.tv (R : List U → U → Prop) : Club (TV R) := by
  classical
  let f (l) : Set U := if h : ∃ y, R l y then {h.choose} else ∅
  refine ⟨f,fun l => ?_,fun M _ cm l hl h => ?_⟩
  · unfold f
    split
    · exact countable_singleton _
    · exact countable_empty
  · exact ⟨h.choose,cm l hl (by simp [f,h]),h.choose_spec⟩

theorem Club.input (g : X → List U) (inj : Function.Injective g)
    (R : X → Prop) (out : X → Set U) (small : ∀ x, R x → (out x).Countable) :
    Club fun M => ∀ x, (∀ u ∈ g x, u ∈ M) → R x → out x ⊆ M := by
  classical
  let f (l : List U) : Set U :=
    if h : ∃ x, g x = l ∧ R x then out h.choose else ∅
  refine ⟨f,fun l => ?_,fun M _ cm x hx r => ?_⟩
  · unfold f
    split
    · rename_i h
      exact small _ h.choose_spec.2
    · exact countable_empty
  · have h : ∃ y, g y = g x ∧ R y := ⟨x,rfl,r⟩
    have key := cm _ hx
    rwa [show f (g x) = out x from by simp only [f,dif_pos h,inj h.choose_spec.1]] at key

end OMA.S_mo_490961

namespace OMA.S_mo_490961

open Set

variable {U P X I : Type}

variable [Preorder P] (W : Ambient P U)

abbrev Call (P : Type) := (List (D P) → Set (D P)) × List (D P)

def arguments (v : Call P) : List U := W.graph v.1 :: v.2.map W.data

omit [Preorder P] in
theorem arguments_inj : Function.Injective (arguments W) := by
  intro x y e
  obtain ⟨h,k⟩ := List.cons.inj e
  exact Prod.ext (W.graph.injective h) ((List.map_injective_iff.mpr W.data.injective) k)

omit [Preorder P] in
theorem club_eval :
    Club fun M => ∀ f : List (D P) → Set (D P), W.graph f ∈ M →
      (∀ l, (f l).Countable) → ClosedUnder f (Trace W M) := by
  have h := Club.input (arguments W) (arguments_inj W)
    (fun v => ∀ l, (v.1 l).Countable) (fun v => W.data '' v.1 v.2)
    (fun v h => (h v.2).image _)
  refine h.mono fun M _ hm f hf cf l hl x hx => ?_
  refine hm (f,l) ?_ cf (mem_image_of_mem W.data hx)
  intro y hy
  rcases List.mem_cons.mp hy with rfl|m
  · exact hf
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    exact hl z hz

theorem club_choose :
    Club fun M => ∀ p : P, Sum.inl p ∈ Trace W M → (∃ f, Witness p f) →
      ∃ f, W.graph f ∈ M ∧ Witness p f := by
  let R := fun (l : List U) (y : U) => ∃ p : P, ∃ f, l = [W.data (Sum.inl p)] ∧ y = W.graph f ∧ Witness p f
  refine (Club.tv R).mono fun M _ tv p hp h => ?_
  obtain ⟨f,hf⟩ := h
  have hlist : ∀ y ∈ [W.data (Sum.inl p)], y ∈ M := by
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact hp
  obtain ⟨y,hy,t,g,e,rfl,hg⟩ := tv _ hlist ⟨_,p,f,rfl,rfl,hf⟩
  have pt : p = t := Sum.inl.inj (W.data.injective (List.cons.inj e).1)
  exact ⟨g,hy,pt.symm ▸ hg⟩

theorem club_elem : Club (Elem W) := by
  have h := Club.all (fun n => Club.tv (W.ordinary n))
  exact (h.both ((club_eval W).both (club_choose W))).mono
    fun _ cm hm => ⟨cm,hm.1,fun _ => hm.2⟩

theorem proper_club (h : ProperAt W) : ClubTest W := by
  intro p
  have k := (club_elem W).both ((Club.point W.root).both (Club.point (W.data (.inl p))))
  exact k.mono fun M _ hm => ⟨hm.1,h M hm.1 hm.2.1 p hm.2.2⟩

theorem club_iff :
    (ProperAt W ↔ ClubTest W) ∧ (ClubTest W ↔ ∀ p : P, ∃ f, Witness p f) :=
  ⟨⟨proper_club W,fun h => upgrade W (extract W h)⟩,
    ⟨extract W,fun h => proper_club W (upgrade W h)⟩⟩

end OMA.S_mo_490961

namespace OMA.S_mo_490961

open Set

variable {U P X I : Type}

variable [Preorder P]

def Selects (d : Set P) (r t : P) :=
  t ∈ d ∧ t ≤ r ∧ ∀ y ∈ d, (∃ u, r ≤ u ∧ y ≤ u) → ¬WellOrderingRel y t

theorem decisions_dense {d : Set P} (h : DenseIn d) (p : P) :
    ∃ r ≥ p, ∃ t, Selects d r t := by
  let A := {t ∈ d | ∃ u, p ≤ u ∧ t ≤ u}
  obtain ⟨y,hy,py⟩ := h p
  have ne : A.Nonempty := ⟨y,hy,y,py,le_rfl⟩
  have wf : WellFounded (@WellOrderingRel P) := WellOrderingRel.isWellOrder.wf
  let t := wf.min A ne
  have ht : t ∈ A := wf.min_mem A ne
  obtain ⟨r,pr,tr⟩ := ht.2
  refine ⟨r,pr,t,ht.1,tr,?_⟩
  rintro z hz ⟨u,ru,zu⟩
  exact wf.not_lt_min A (show z ∈ A from ⟨hz,u,pr.trans ru,zu⟩)

theorem decisions_unique {d : Set P} {r s t v : P} (hr : Selects d r t)
    (hs : Selects d s v) (comp : ∃ u, r ≤ u ∧ s ≤ u) : t = v := by
  obtain ⟨u,ru,su⟩ := comp
  rcases trichotomous (r := WellOrderingRel) t v with lt|e|gt
  · exact (hs.2.2 t hr.1 ⟨u,su,hr.2.1.trans ru⟩ lt).elim
  · exact e
  · exact (hr.2.2 v hs.1 ⟨u,ru,hs.2.1.trans su⟩ gt).elim

open Classical in
noncomputable def request : List (D P) → Set P
  | [.inr d] => if DenseIn d then d else univ
  | _ => univ

theorem requested (l : List (D P)) : DenseIn (request l) := by
  have trivialD : DenseIn (univ : Set P) := fun p => ⟨p,mem_univ _,le_rfl⟩
  unfold request
  split
  · split
    · assumption
    · exact trivialD
  · exact trivialD

def chooser (l : List (D P)) (r : P) (x : D P) :=
  ∃ t, x = Sum.inl t ∧ Selects (request l) r t

theorem chooser_decisions : Decisions (chooser (P := P)) := by
  constructor
  · intro l p
    obtain ⟨r,pr,t,ht⟩ := decisions_dense (requested l) p
    exact ⟨r,⟨_,t,rfl,ht⟩,pr⟩
  · rintro l r s _ _ ⟨t,rfl,ht⟩ ⟨v,rfl,hv⟩ h
    exact congrArg Sum.inl (decisions_unique ht hv h)

theorem preservation_closure (h : Preserves P) (p : P) : ∃ f, Witness p f := by
  by_contra no
  let bad := {M : Set (D P) | ¬∃ q ≥ p, Master M q}
  have st : StationaryOn bad := by
    rintro Q ⟨f,cf,hf⟩
    by_contra! missing
    refine no ⟨f,cf,fun M hm cm => ?_⟩
    by_contra e
    exact missing M e hm (hf M hm cm)
  obtain ⟨q,pq,M,hm,_,closed⟩ := h _ bad st p chooser chooser_decisions
  refine hm ⟨q,pq,fun d hd dense r qr => ?_⟩
  obtain ⟨s,rs,t,ht⟩ := decisions_dense dense r
  have sel : chooser [.inr d] s (.inl t) := ⟨t,rfl,by simpa [request,dense] using ht⟩
  refine ⟨t,ht.1,closed [.inr d] ?_ s (qr.trans rs) _ sel,s,rs,ht.2.1⟩
  intro x hx
  rwa [List.mem_singleton.mp hx]

end OMA.S_mo_490961

namespace OMA.S_mo_490961

open Set

variable {U P X I : Type}

variable [Preorder P]

theorem stationary_lift (e : X ↪ U) {S : Set (Set X)} (hs : StationaryOn S)
    {Q : Set U → Prop} (hq : Club Q) :
    ∃ M, M.Countable ∧ Q M ∧ e ⁻¹' M ∈ S := by
  let R := fun Z => ∃ M : Set U, M.Countable ∧ Q M ∧ e ⁻¹' M = Z
  have cr : Club R := project_club e R (hq.mono fun M cm h => ⟨M,cm,h,rfl⟩)
  obtain ⟨Z,hz,_,M,cm,hm,rfl⟩ := hs R cr
  exact ⟨M,cm,hm,hz⟩

theorem club_preimage (e : X ↪ U) {f : List X → Set X} (cf : ∀ l, (f l).Countable) :
    Club fun M => ClosedUnder f (e ⁻¹' M) := by
  have h := Club.input (List.map e) (List.map_injective_iff.mpr e.injective)
    (fun _ => True) (fun l => e '' f l) (fun l _ => (cf l).image _)
  refine h.mono fun M _ hm l hl x hx => hm l ?_ trivial (mem_image_of_mem _ hx)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact hl z hz

abbrev Space (X P : Type) := X ⊕ D P

def asks (v : List X → P → X → Prop) (l : List X) : Set P := {r | ∃ x, v l r x}

def entries (v : List X → P → X → Prop) (M : Set (Space X P)) :=
  ∀ l : List X, (∀ x ∈ l, Sum.inl x ∈ M) → Sum.inr (.inr (asks v l)) ∈ M

def values (v : List X → P → X → Prop) (M : Set (Space X P)) :=
  ∀ l : List X, (∀ x ∈ l, Sum.inl x ∈ M) →
    ∀ r : P, Sum.inr (.inl r) ∈ M → ∀ x, v l r x → Sum.inl x ∈ M

omit [Preorder P] in
theorem club_entries (v : List X → P → X → Prop) : Club (entries v) := by
  have h := Club.input (List.map (Sum.inl : X → Space X P))
    (List.map_injective_iff.mpr Sum.inl_injective) (fun _ => True)
    (fun l => {Sum.inr (Sum.inr (asks v l))}) (fun _ _ => countable_singleton _)
  refine h.mono fun M _ hm l hl => hm l ?_ trivial rfl
  intro y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact hl z hz

theorem club_values {v : List X → P → X → Prop} (h : Decisions v) : Club (values v) := by
  let g : P × List X → List (Space X P) :=
    fun (r,l) => Sum.inr (.inl r) :: l.map Sum.inl
  have inj : Function.Injective g := by
    intro x y e
    have ge := List.cons.inj e
    exact Prod.ext (Sum.inl.inj (Sum.inr.inj ge.1))
      ((List.map_injective_iff.mpr Sum.inl_injective) ge.2)
  let out : P × List X → Set (Space X P) :=
    fun (r,l) => Sum.inl '' {x | v l r x}
  have small (t) : (out t).Countable := by
    apply Set.Countable.image
    apply Set.Subsingleton.countable
    exact fun {x} hx {y} hy => h.2 _ _ _ x y hx hy ⟨t.1,le_rfl,le_rfl⟩
  have use := Club.input g inj (fun _ => True) out (fun t _ => small t)
  refine use.mono fun M _ hm l hl r hr x hx => hm (r,l) ?_ trivial ⟨x,hx,rfl⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|m
  · exact hr
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    exact hl z hz

end OMA.S_mo_490961

namespace OMA.S_mo_490961

open Set

variable {U P X I : Type}

variable [Preorder P]

theorem closure_preservation (h : ∀ p : P, ∃ f, Witness p f) : Preserves P := by
  intro X S st p v dec
  obtain ⟨f,cf,hf⟩ := h p
  let e : D P ↪ Space X P := Function.Embedding.inr
  let i : X ↪ Space X P := Function.Embedding.inl
  have club := (club_preimage e cf).both ((club_entries v).both (club_values dec))
  obtain ⟨M,cm,⟨cl,entry,value⟩,hs⟩ := stationary_lift i st club
  obtain ⟨q,le,master⟩ := hf (e ⁻¹' M) (cm.preimage e.injective) cl
  refine ⟨q,le,i ⁻¹' M,hs,cm.preimage i.injective,?_⟩
  intro l hl r qr x hx
  obtain ⟨t,⟨y,hy⟩,ht,comp⟩ := master (asks v l) (entry l hl) (dec.1 l) r qr
  rw [dec.2 _ _ _ x y hx hy comp]
  exact value l hl t ht y hy

theorem criterion (W : Ambient P U) : Preserves P ↔ ClubTest W :=
  ⟨fun h => (club_iff W).2.mpr (preservation_closure h),
    fun h => closure_preservation (extract W h)⟩

end OMA.S_mo_490961

open OMA.S_mo_490961

theorem OMA.solution : type_of% @OMA.S_mo_490961.main := by
  exact ⟨fun _ _ _ _ _ C => ⟨unconditional C,step C⟩,
    nonuniform,later,fun _ _ _ W => ⟨criterion W,club_iff W⟩⟩
