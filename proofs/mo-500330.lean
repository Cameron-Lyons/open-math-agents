import OMAStatements.S_mo_500330
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Filter

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


theorem Same.refl (u : Set K) (f : Row K) : Same u f f := fun _ _ => rfl

theorem Same.symm {u : Set K} {f g : Row K} (h : Same u f g) :
    Same u g f := fun i hi => (h i hi).symm

theorem Same.trans {u : Set K} {f g r : Row K} (h : Same u f g) (k : Same u g r) :
    Same u f r := fun i hi => (h i hi).trans (k i hi)

theorem Same.sub {u v : Set K} {f g : Row K} (h : Same u f g) (k : v ⊆ u) :
    Same v f g := fun i hi => h i (k hi)

theorem Ref.refl (p : Level K) : Ref p p :=
  ⟨Set.Subset.rfl,fun f h => ⟨f,h,Same.refl _ _⟩,fun f h => ⟨f,h,Same.refl _ _⟩⟩

theorem Ref.trans {p q r : Level K} (h : Ref r q) (k : Ref q p) : Ref r p := by
  refine ⟨k.1.trans h.1,?_,?_⟩
  · intro f hf
    obtain ⟨g,hg,e⟩ := h.2.1 f hf
    obtain ⟨l,hl,d⟩ := k.2.1 g hg
    exact ⟨l,hl,(e.sub k.1).trans d⟩
  · intro f hf
    obtain ⟨g,hg,e⟩ := k.2.2 f hf
    obtain ⟨l,hl,d⟩ := h.2.2 g hg
    exact ⟨l,hl,(d.sub k.1).trans e⟩

theorem On.mono {p q : Level K} {a : Node K} (ha : On p a) (h : Ref q p) : On q a := by
  obtain ⟨hs,f,hf,e⟩ := ha
  obtain ⟨g,hg,d⟩ := h.2.2 _ hf
  exact ⟨hs.trans h.1,g,hg,(d.sub hs).trans e⟩

def node (p : Level K) (f : Row K) (hf : f ∈ p.rows) (s : W) : Node K :=
  ⟨s,p.u,f,p.off f hf⟩

theorem node_on (p : Level K) (f : Row K) (hf : f ∈ p.rows) (s : W) :
    On p (node p f hf s) := ⟨Set.Subset.rfl,f,hf,Same.refl _ _⟩

theorem Le.trans {a b c : Node K} (h : Le a b) (k : Le b c) : Le a c :=
  ⟨k.1.trans h.1,k.2.1.trans h.2.1,fun i hi x hx =>
    (h.2.2 i (k.2.1 hi) x hx).trans (k.2.2 i hi x (h.1.trans hx))⟩

theorem nocone {s t : W} (h : ¬ s <+: t) (k : ¬ t <+: s) {x : W}
    (e : t <+: x) : ¬ s <+: x :=
  fun d => (List.prefix_or_prefix_of_prefix d e).elim h k

theorem const_stable (b : Bool) : Settles (fun _ => b) :=
  fun s => ⟨s,List.prefix_rfl,b,fun _ _ => rfl⟩

theorem flip_stable (a : K) {f : Row K} (h : ∀ i, Settles (f i)) (i : K) :
    Settles (flip a f i) := by
  classical
  intro s
  obtain ⟨t,ht,b,hb⟩ := h i s
  exact ⟨t,ht,if i = a then !b else b,fun x hx => by simp [flip,hb x hx]⟩

theorem paste_stable (s : W) {f g : Row K} (hf : ∀ i, Settles (f i))
    (hg : ∀ i, Settles (g i)) (i : K) : Settles (paste s f g i) := by
  intro t
  by_cases h : s <+: t ∨ t <+: s
  · obtain ⟨u,hu,hs⟩ : ∃ u : W, t <+: u ∧ s <+: u :=
      h.elim (fun e => ⟨t,List.prefix_rfl,e⟩) (fun e => ⟨s,e,List.prefix_rfl⟩)
    obtain ⟨v,hv,b,hb⟩ := hf i u
    exact ⟨v,hu.trans hv,b,fun x hx => by simp [paste,hs.trans (hv.trans hx),hb x hx]⟩
  · obtain ⟨v,hv,b,hb⟩ := hg i t
    refine ⟨v,hv,b,?_⟩
    intro x hx
    have h' : ¬ s <+: x := fun e => h (List.prefix_or_prefix_of_prefix e (hv.trans hx))
    simp [paste,h',hb x hx]

theorem flip_same {u : Set K} {f g : Row K} (h : Same u f g) (a : K) :
    Same u (flip a f) (flip a g) := by
  intro i hi
  funext x
  simp [flip,h i hi]

theorem flip_same_out {u : Set K} {a : K} (ha : a ∉ u) (f : Row K) :
    Same u (flip a f) f := by
  intro i hi
  funext x
  have h : i ≠ a := fun e => ha (e ▸ hi)
  simp [flip,h]

theorem paste_same {u : Set K} {f g j k : Row K} (h : Same u f g)
    (e : Same u j k) (s : W) : Same u (paste s f j) (paste s g k) := by
  intro i hi
  funext x
  simp [paste,h i hi,e i hi]

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


def step (u : Set K) (X : Set (Row K)) : Set (Row K) :=
  X ∪ (fun t : K × Row K => flip t.1 t.2) '' (u ×ˢ X) ∪
    (fun t : W × Row K × Row K => paste t.1 t.2.1 t.2.2) '' (Set.univ ×ˢ X ×ˢ X)

def layers (u : Set K) (X : Set (Row K)) : ℕ → Set (Row K)
  | 0 => X
  | n+1 => step u (layers u X n)

def hull (u : Set K) (X : Set (Row K)) := ⋃ n, layers u X n

variable {u : Set K} {X : Set (Row K)} {f g : Row K}

theorem layers_mono {i j : ℕ} (h : i ≤ j) : layers u X i ⊆ layers u X j := by
  induction j, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact fun _ h => Or.inl (Or.inl (ih h))

theorem start_mem (h : f ∈ X) : f ∈ hull u X := Set.mem_iUnion.mpr ⟨0,h⟩

theorem flip_mem {a : K} (ha : a ∈ u) (h : f ∈ hull u X) : flip a f ∈ hull u X := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
  exact Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inr ⟨(a,f),⟨ha,hn⟩,rfl⟩)⟩

theorem paste_mem (s : W) (h : f ∈ hull u X) (k : g ∈ hull u X) :
    paste s f g ∈ hull u X := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp k
  refine Set.mem_iUnion.mpr ⟨max i j+1,Or.inr ?_⟩
  exact ⟨(s,f,g),⟨Set.mem_univ _,layers_mono (le_max_left _ _) hi,
    layers_mono (le_max_right _ _) hj⟩,rfl⟩

theorem hull_induct {H : Row K → Prop} (hf : f ∈ hull u X)
    (init : ∀ f ∈ X, H f)
    (inv : ∀ i ∈ u, ∀ f, H f → H (flip i f))
    (mix : ∀ s f g, H f → H g → H (paste s f g)) : H f := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hf
  clear hf
  induction n generalizing f with
  | zero => exact init f hn
  | succ n ih =>
    change f ∈ step u (layers u X n) at hn
    rcases hn with (h | ⟨⟨i,b⟩,⟨hi,hb⟩,rfl⟩) | ⟨⟨s,b,c⟩,⟨_,hb,hc⟩,rfl⟩
    · exact ih h
    · exact inv i hi _ (ih hb)
    · exact mix s _ _ (ih hb) (ih hc)

theorem small_hull (hu : u.Countable) (hx : X.Countable) : (hull u X).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact (ih.union ((hu.prod ih).image _)).union
      (((Set.countable_univ (α := W)).prod (ih.prod ih)).image _)

def Legal (u : Set K) (f : Row K) : Prop :=
  (∀ i ∉ u, ∀ x, f i x = false) ∧ ∀ i, Settles (f i)

theorem legal_hull (hf : f ∈ hull u X) (h : ∀ g ∈ X, Legal u g) : Legal u f := by
  refine hull_induct hf h ?_ ?_
  · intro i hi g hg
    refine ⟨?_,flip_stable i hg.2⟩
    intro j hj x
    have e : j ≠ i := fun e => hj (e.symm ▸ hi)
    simp [flip,e,hg.1 j hj x]
  · intro s g r hg hr
    refine ⟨?_,paste_stable s hg.2 hr.2⟩
    intro i hi x
    simp [paste,hg.1 i hi x,hr.1 i hi x]

def closeRows (u : Set K) (X : Set (Row K)) (hu : u.Countable) (hx : X.Countable)
    (hne : X.Nonempty) (h : ∀ g ∈ X, Legal u g) : Level K where
  u := u
  small := hu
  rows := hull u X
  many := small_hull hu hx
  has := hne.imp fun _ hf => start_mem hf
  off := fun _ hf => (legal_hull hf h).1
  stable := fun _ hf => (legal_hull hf h).2
  change := fun _ hi _ hf => flip_mem hi hf
  combine := fun s _ hf _ hg => paste_mem s hf hg

theorem close_ref {q : Level K} (hp : q.rows = hull u X) (he : q.u = u)
    (p : Level K) (hu : p.u ⊆ u)
    (down : ∀ f ∈ X, ∃ g ∈ p.rows, Same p.u f g)
    (up : ∀ g ∈ p.rows, ∃ f ∈ X, Same p.u f g) : Ref q p := by
  unfold Ref
  rw [hp,he]
  refine ⟨hu,?_,?_⟩
  · intro f hf
    refine hull_induct hf down ?_ ?_
    · rintro i _ g ⟨k,hk,h⟩
      by_cases hi : i ∈ p.u
      · exact ⟨flip i k,p.change i hi k hk,flip_same h i⟩
      · exact ⟨k,hk,(flip_same_out hi g).trans h⟩
    · rintro s g l ⟨k,hk,h⟩ ⟨r,hr,e⟩
      exact ⟨paste s k r,p.combine s _ hk _ hr,paste_same h e s⟩
  · intro f hf
    obtain ⟨g,hg,h⟩ := up f hf
    exact ⟨g,start_mem hg,h⟩

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


theorem init_level (K : Type) : Nonempty (Level K) := by
  let f : Row K := fun _ _ => false
  refine ⟨closeRows ∅ {f} Set.countable_empty (Set.countable_singleton _)
    ⟨f,rfl⟩ ?_⟩
  rintro g rfl'
  have e : g = f := rfl'
  subst g
  exact ⟨fun _ _ _ => rfl, fun _ => const_stable _⟩

theorem widen (p : Level K) (u : Set K) (hu : u.Countable) :
    ∃ q, Ref q p ∧ u ⊆ q.u := by
  have ok : ∀ f ∈ p.rows, Legal (p.u ∪ u) f :=
    fun f hf => ⟨fun i h => p.off f hf i (fun hi => h (Or.inl hi)),p.stable f hf⟩
  let q := closeRows _ p.rows (p.small.union hu) p.many p.has ok
  refine ⟨q,?_,fun _ h => Or.inr h⟩
  exact close_ref (X := p.rows) (u := p.u ∪ u) rfl rfl p (fun _ h => Or.inl h)
    (fun f hf => ⟨f,hf,Same.refl _ _⟩) (fun f hf => ⟨f,hf,Same.refl _ _⟩)

noncomputable def glue (u : Set K) (f g : Row K) : Row K := by
  classical
  exact fun i => if i ∈ u then f i else g i

theorem glue_left (u : Set K) (f g : Row K) : Same u (glue u f g) f := by
  intro i hi
  simp [glue,hi]

theorem glue_right {u v : Set K} {f g : Row K} (h : Same (u ∩ v) f g) :
    Same v (glue u f g) g := by
  intro i hi
  by_cases ht : i ∈ u
  · simp [glue,ht,h i ⟨ht,hi⟩]
  · simp [glue,ht]

theorem join_twins (p q : Level K) (h : Twins p q) : ∃ r, Ref r p ∧ Ref r q := by
  let pairs : Set (Row K × Row K) :=
    {t | t.1 ∈ p.rows ∧ t.2 ∈ q.rows ∧ Same (p.u ∩ q.u) t.1 t.2}
  let X := (fun t : Row K × Row K => glue p.u t.1 t.2) '' pairs
  have sm : X.Countable :=
    ((p.many.prod q.many).mono (show pairs ⊆ p.rows ×ˢ q.rows from fun _ ht => ⟨ht.1,ht.2.1⟩)).image _
  have left (f) (hf : f ∈ p.rows) : ∃ k ∈ X, Same p.u k f := by
    obtain ⟨g,hg,e⟩ := h.1 f hf
    exact ⟨_,⟨(f,g),⟨hf,hg,e⟩,rfl⟩,glue_left _ _ _⟩
  obtain ⟨f,hf⟩ := p.has
  obtain ⟨k,hk,_⟩ := left f hf
  have ok : ∀ g ∈ X, Legal (p.u ∪ q.u) g := by
    rintro _ ⟨⟨r,s⟩,⟨hr,hs,_⟩,rfl⟩
    change Legal _ (glue p.u r s)
    constructor
    · intro i hi x
      have hn : i ∉ p.u := fun e => hi (Or.inl e)
      have hm : i ∉ q.u := fun e => hi (Or.inr e)
      simp [glue,hn,q.off s hs i hm x]
    · intro i
      by_cases hi : i ∈ p.u
      · simpa [glue,hi] using p.stable r hr i
      · simpa [glue,hi] using q.stable s hs i
  let r := closeRows _ X (p.small.union q.small) sm ⟨k,hk⟩ ok
  have ext := close_ref (q := r) (u := p.u ∪ q.u) (X := X) rfl rfl
  refine ⟨r,ext p (fun _ ht => Or.inl ht) ?_ left,ext q (fun _ ht => Or.inr ht) ?_ ?_⟩
  · rintro _ ⟨⟨a,b⟩,⟨ha,_,_⟩,rfl⟩
    exact ⟨a,ha,glue_left _ a b⟩
  · rintro _ ⟨⟨a,b⟩,⟨_,hb,e⟩,rfl⟩
    exact ⟨b,hb,glue_right e⟩
  · intro b hb
    obtain ⟨a,ha,e⟩ := h.2 b hb
    exact ⟨_,⟨(a,b),⟨ha,hb,e⟩,rfl⟩,glue_right e⟩

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


abbrev Idx := ℕ × ℕ

structure Crew (p : Level K) (n : ℕ) where
  f : Idx → Row K
  mem : ∀ t, f t ∈ p.rows
  all : ∀ g ∈ p.rows, ∃ t : Idx, t.1 ≤ n ∧ f t = g

theorem newCrew (p : Level K) (n : ℕ) (a : Idx → Row K) (ha : ∀ t, a t ∈ p.rows) :
    ∃ c : Crew p n, ∀ t : Idx, t.1 < n → c.f t = a t := by
  obtain ⟨e,he⟩ := p.many.exists_eq_range p.has
  let f := fun t : Idx => if t.1 < n then a t else e t.2
  have hmem (t) : f t ∈ p.rows := by
    unfold f
    split
    · exact ha t
    · rw [he]
      exact Set.mem_range_self _
  have hs (g) (hg : g ∈ p.rows) : ∃ t : Idx, t.1 ≤ n ∧ f t = g := by
    rw [he] at hg
    obtain ⟨k,rfl⟩ := hg
    exact ⟨(n,k),le_rfl,by simp [f]⟩
  exact ⟨⟨f,hmem,hs⟩,fun t ht => if_pos ht⟩

theorem initial (p : Level K) : Nonempty (Crew p 0) := by
  obtain ⟨f,hf⟩ := p.has
  obtain ⟨x,_⟩ := newCrew p 0 (fun _ => f) (fun _ => hf)
  exact ⟨x⟩

variable {p : ℕ → Level K}

theorem earlier (hp : ∀ n, Ref (p (n+1)) (p n)) {n j : ℕ} (h : n ≤ j) :
    Ref (p j) (p n) := by
  induction j, h using Nat.le_induction with
  | base => exact Ref.refl _
  | succ j _ ih => exact (hp j).trans ih

def Coherent (p : ℕ → Level K) (z : ∀ n, Crew (p n) n) : Prop :=
  ∀ n (t : Idx), t.1 ≤ n → Same (p n).u ((z (n+1)).f t) ((z n).f t)

theorem earlier_row (hp : ∀ n, Ref (p (n+1)) (p n)) {z : ∀ n, Crew (p n) n}
    (hz : Coherent p z) {n j : ℕ} (h : n ≤ j) (t : Idx) (ht : t.1 ≤ n) :
    Same (p n).u ((z j).f t) ((z n).f t) := by
  induction j, h using Nat.le_induction with
  | base => exact Same.refl _ _
  | succ j hj ih => exact ((hz j t (ht.trans hj)).sub (earlier hp hj).1).trans ih

def carrier (p : ℕ → Level K) : Set K := ⋃ n, (p n).u

theorem to_carrier (p : ℕ → Level K) (n : ℕ) : (p n).u ⊆ carrier p :=
  fun _ hi => Set.mem_iUnion.mpr ⟨n,hi⟩

theorem limit_value (hp : ∀ n, Ref (p (n+1)) (p n)) {z : ∀ n, Crew (p n) n}
    (hz : Coherent p z) (t : Idx) (i : K) :
    ∃ f : W → Bool, (i ∉ carrier p → ∀ x, f x = false) ∧ Settles f ∧
      ∀ n, t.1 ≤ n → i ∈ (p n).u → f = (z n).f t i := by
  by_cases hi : i ∈ carrier p
  · obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hi
    let k := max r t.1
    have hk : t.1 ≤ k := le_max_right _ _
    have hik : i ∈ (p k).u := (earlier hp (le_max_left r t.1)).1 hr
    refine ⟨(z k).f t i,fun hn => (hn hi).elim,(p k).stable _ ((z k).mem t) i,?_⟩
    intro n hn hin
    exact (earlier_row hp hz (le_max_left k n) t hk i hik).symm.trans
      (earlier_row hp hz (le_max_right k n) t hn i hin)
  · exact ⟨fun _ => false,fun _ _ => rfl,const_stable _,
      fun n _ h => (hi (to_carrier p n h)).elim⟩

theorem fusion (hp : ∀ n, Ref (p (n+1)) (p n)) {z : ∀ n, Crew (p n) n}
    (hz : Coherent p z) :
    ∃ (q : Level K) (F : Idx → Row K), (∀ n, Ref q (p n)) ∧ q.u = carrier p ∧
      q.rows = hull (carrier p) (Set.range F) ∧
      ∀ n (t : Idx), t.1 ≤ n → Same (p n).u (F t) ((z n).f t) := by
  choose F hf using limit_value hp hz
  have ok : ∀ f ∈ Set.range F, Legal (carrier p) f := by
    rintro _ ⟨t,rfl⟩
    exact ⟨fun i => (hf t i).1,fun i => (hf t i).2.1⟩
  let q := closeRows _ _ (Set.countable_iUnion fun n => (p n).small)
    (Set.countable_range F) (Set.range_nonempty F) ok
  have agree (n) (t : Idx) (ht : t.1 ≤ n) : Same (p n).u (F t) ((z n).f t) :=
    fun i => (hf t i).2.2 n ht
  refine ⟨q,F,?_,rfl,rfl,agree⟩
  intro n
  apply close_ref (u := carrier p) (X := Set.range F) rfl rfl _ (to_carrier p n)
  · rintro _ ⟨t,rfl⟩
    let k := max n t.1
    have h := earlier hp (le_max_left n t.1)
    obtain ⟨g,hg,e⟩ := h.2.1 _ ((z k).mem t)
    exact ⟨g,hg,((agree k t (le_max_right _ _)).sub h.1).trans e⟩
  · intro f hf
    obtain ⟨t,ht,rfl⟩ := (z n).all _ hf
    exact ⟨F t,Set.mem_range_self _,agree n t ht⟩

theorem closed (p : ℕ → Level K) (hp : ∀ n, Ref (p (n+1)) (p n)) :
    ∃ q, ∀ n, Ref q (p n) := by
  have next (n) (a : Crew (p n) n) :
      ∃ b : Crew (p (n+1)) (n+1), ∀ t : Idx, t.1 ≤ n → Same (p n).u (b.f t) (a.f t) := by
    choose g hg he using fun t => (hp n).2.2 _ (a.mem t)
    obtain ⟨b,hb⟩ := newCrew _ (n+1) g hg
    exact ⟨b,fun t ht => by rw [hb t (Nat.lt_succ_of_le ht)];exact he t⟩
  choose f hf using next
  obtain ⟨a⟩ := initial (p 0)
  let z : ∀ n, Crew (p n) n := Nat.rec a f
  have hz : Coherent p z := fun n => hf n (z n)
  obtain ⟨q,_,hq,_⟩ := fusion hp hz
  exact ⟨q,hq⟩

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


def Separated (s : Fin m → W) : Prop :=
  ∀ i j, s i <+: s j → i = j

def mark (n : ℕ) : W := List.replicate n true ++ [false]

theorem mark_inj {i j : ℕ} (h : mark i <+: mark j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [mark,List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [mark,List.replicate_succ] at h
    | succ j =>
      have e : mark i <+: mark j := by simpa [mark,List.replicate_succ] using h
      exact congrArg Nat.succ (ih e)

theorem bounded_fin (f : Fin m → ℕ) : ∃ n, ∀ i, f i ≤ n :=
  ⟨Finset.univ.sup f,fun i => Finset.le_sup (Finset.mem_univ i)⟩

theorem separate (s : Fin m → W) :
    ∃ t : Fin m → W, (∀ i, s i <+: t i) ∧ Separated t := by
  obtain ⟨n,hn⟩ := bounded_fin fun i => (s i).length
  let b := fun i => s i ++ List.replicate (n - (s i).length) false
  have hb (i) : (b i).length = n := by simp [b,Nat.add_sub_of_le (hn i)]
  refine ⟨fun i => b i ++ mark i.val,
    fun i => List.prefix_append_of_prefix (List.prefix_append _ _),?_⟩
  intro i j h
  change b i ++ mark i.val <+: b j ++ mark j.val at h
  have he : b i = b j := by
    have le := (List.prefix_append (b i) _).trans h
    have hi := List.prefix_of_prefix_length_le le (List.prefix_append (b j) _)
      (le_of_eq ((hb i).trans (hb j).symm))
    exact hi.eq_of_length ((hb i).trans (hb j).symm)
  rw [he] at h
  exact Fin.ext (mark_inj ((List.prefix_append_right_inj _).mp h))

theorem Separated.extend {s t : Fin m → W} (h : Separated s)
    (ht : ∀ i, s i <+: t i) : Separated t := by
  intro i j e
  rcases List.prefix_or_prefix_of_prefix ((ht i).trans e) (ht j) with a | a
  · exact h i j a
  · exact (h j i a).symm

theorem Separated.unique {s : Fin m → W} (h : Separated s) (i j : Fin m) (x : W)
    (hi : s i <+: x) (hj : s j <+: x) : i = j :=
  (List.prefix_or_prefix_of_prefix hi hj).elim (h i j) (fun e => (h j i e).symm)

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


noncomputable def mask (l : List K) (i : K) : Bool := by
  classical
  exact l.foldr (fun a b => if i = a then !b else b) false

noncomputable def edit (l : List K) (f : Row K) : Row K :=
  fun i x => if mask l i then !(f i x) else f i x

theorem edit_cons (a : K) (l : List K) (f : Row K) :
    edit (a :: l) f = flip a (edit l f) := by
  classical
  funext i x
  by_cases h : i = a
  · subst i
    cases e : mask l a <;> simp [edit,flip,mask] at e ⊢ <;> simp [e]
  · simp [edit,mask,flip,h]
    rfl

theorem undo (l : List K) (f : Row K) : edit l (edit l f) = f := by
  funext i x
  cases e : mask l i <;> simp [edit,e]

theorem edit_val {f g : Row K} {i : K} {x : W} (l : List K) (h : f i x = g i x) :
    edit l f i x = edit l g i x := by simp [edit,h]

theorem edit_mem {p : Level K} {f : Row K} (hf : f ∈ p.rows) (l : List K)
    (h : ∀ i ∈ l, i ∈ p.u) : edit l f ∈ p.rows := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    rw [edit_cons]
    exact p.change i (h i (by simp)) _ (ih (fun a ha => h a (by simp [ha])))

def OnCone (s : W) (f g : Row K) : Prop :=
  ∀ i x, s <+: x → f i x = g i x

def LocalRow (u : Set K) (F : Idx → Row K) (f : Row K) : Prop :=
  ∀ s : W, ∃ t : W, s <+: t ∧ ∃ (a : Idx) (l : List K),
    (∀ i ∈ l, i ∈ u) ∧ OnCone t f (edit l (F a))

/-- Finite pasting after taking the limit adds no new local possibilities. -/
theorem local_hull {u : Set K} {F : Idx → Row K} {f : Row K}
    (hf : f ∈ hull u (Set.range F)) : LocalRow u F f := by
  refine hull_induct hf ?_ ?_ ?_
  · rintro _ ⟨a,rfl⟩ s
    exact ⟨s,List.prefix_rfl,a,[],by simp,fun _ _ _ => rfl⟩
  · intro i hi g h s
    obtain ⟨t,ht,a,l,hl,e⟩ := h s
    refine ⟨t,ht,a,i :: l,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h'
      · exact hi
      · exact hl j h'
    · rw [edit_cons]
      intro j x hx
      simp [flip,e j x hx]
  · intro w g k hg hk s
    by_cases h : w <+: s ∨ s <+: w
    · obtain ⟨v,hv,hw⟩ : ∃ v : W, s <+: v ∧ w <+: v :=
        h.elim (fun e => ⟨s,List.prefix_rfl,e⟩) (fun e => ⟨w,e,List.prefix_rfl⟩)
      obtain ⟨t,ht,a,l,hl,e⟩ := hg v
      refine ⟨t,hv.trans ht,a,l,hl,?_⟩
      intro i x hx
      simp [paste,hw.trans (ht.trans hx),e i x hx]
    · obtain ⟨t,ht,a,l,hl,e⟩ := hk s
      refine ⟨t,ht,a,l,hl,?_⟩
      intro i x hx
      have hn : ¬ w <+: x := fun d => h (List.prefix_or_prefix_of_prefix d (ht.trans hx))
      simp [paste,hn,e i x hx]

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


/-- A single row can satisfy different lifting requests on separated cones. -/
theorem joint {p q : Level K} (h : Ref q p) {g : Row K} (hg : g ∈ p.rows)
    {s : Fin m → W} (sep : Separated s) (X : Fin m → Row K) (J : Finset (Fin m))
    (valid : ∀ j ∈ J, X j ∈ q.rows)
    (fits : ∀ j ∈ J, ∀ a ∈ p.u, ∀ x, s j <+: x → X j a x = g a x) :
    ∃ f ∈ q.rows, Same p.u f g ∧ ∀ j ∈ J, OnCone (s j) f (X j) := by
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨f,hf,he⟩ := h.2.2 g hg
    exact ⟨f,hf,he,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨f,hf,he,ha⟩ := ih (fun j hj => valid j (Finset.mem_insert_of_mem hj))
      (fun j hj => fits j (Finset.mem_insert_of_mem hj))
    have hh : i ∈ insert i J := Finset.mem_insert_self _ _
    refine ⟨paste (s i) (X i) f,q.combine _ _ (valid i hh) _ hf,?_,?_⟩
    · intro a hu
      funext x
      by_cases hx : s i <+: x
      · simp [paste,hx,fits i hh a hu x hx]
      · simp [paste,hx,he a hu]
    · intro j hj a x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [paste,hx]
      · have hn : ¬ s i <+: x := fun e => hi ((sep.unique i j x e hx).symm ▸ hj)
        simp [paste,hn,ha j hj a x hx]

structure Request (K : Type) (m : ℕ) where
  t : Fin m → Idx
  l : Fin m → List K
  s : Fin m → W

def Eligible (p : Level K) (n : ℕ) (T : Request K m) : Prop :=
  Separated T.s ∧ (∀ j, (T.t j).1 ≤ n) ∧ ∀ j, ∀ i ∈ T.l j, i ∈ p.u

def Reached (F : Idx → Row K) (T : Request K m) (b : Power K m) : Prop :=
  ∀ j, T.s j <+: (b j).s ∧ ∀ i ∈ (b j).u, ∀ x, (b j).s <+: x →
    edit (T.l j) (F (T.t j)) i x = (b j).f i x

theorem Reached.mono {F H : Idx → Row K} {T : Request K m} {b : Power K m}
    {p : Level K} (e : Reached F T b) (hb : Here p b)
    (h : ∀ j, Same p.u (H (T.t j)) (F (T.t j))) : Reached H T b := by
  intro j
  refine ⟨(e j).1,?_⟩
  intro i hi x hx
  exact (edit_val _ (congrFun (h j i ((hb j).1 hi)) x)).trans ((e j).2 i hi x hx)

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


/-- Meet one dense requirement, including when several components refer
to the same tracked row with different finite changes. -/
theorem meet_one (D : DenseName K m) {p : Level K} {n : ℕ} (a : Crew p n)
    (T : Request K m) (hT : Eligible p n T) :
    ∃ (q : Level K) (c : Crew q (n+1)) (b : Power K m), Ref q p ∧
      (∀ t : Idx, t.1 ≤ n → Same p.u (c.f t) (a.f t)) ∧ D.yes q b ∧ Reached c.f T b := by
  classical
  let A := fun j => node p _ (edit_mem (a.mem (T.t j)) (T.l j) (hT.2.2 j)) (T.s j)
  have hA : Here p A := fun j => node_on _ _ _ _
  obtain ⟨q,hq,b,hb,hle⟩ := D.dense p A hA
  have valid := D.valid q b hb
  let s := fun j => (b j).s
  have hs : Separated s := hT.1.extend (fun j => (hle j).1)
  choose r hr he using fun j => (valid j).2
  let X := fun j => edit (T.l j) (r j)
  have mem (j) : X j ∈ q.rows :=
    edit_mem (hr j) _ (fun i hi => hq.1 (hT.2.2 j i hi))
  have agree (j) (i) (hi : i ∈ p.u) (x) (hx : s j <+: x) :
      X j i x = a.f (T.t j) i x := by
    have e : r j i x = edit (T.l j) (a.f (T.t j)) i x :=
      (congrFun (he j i ((hle j).2.1 hi)) x).trans ((hle j).2.2 i hi x hx)
    have h := edit_val (T.l j) e
    rw [undo] at h
    exact h
  let J := fun t => Finset.univ.filter (fun j => T.t j = t)
  have fit (t : Idx) (j) (hj : j ∈ J t) (i) (hi : i ∈ p.u) (x) (hx : s j <+: x) :
      X j i x = a.f t i x := by
    rw [← (Finset.mem_filter.mp hj).2]
    exact agree _ _ hi _ hx
  choose g hg hg' hcone using
    fun t => joint hq (a.mem t) hs X (J t) (fun j _ => mem j) (fit t)
  obtain ⟨c,hc⟩ := newCrew q (n+1) g hg
  refine ⟨q,c,b,hq,?_,hb,?_⟩
  · intro t ht
    rw [hc t (Nat.lt_succ_of_le ht)]
    exact hg' t
  · intro j
    refine ⟨(hle j).1,?_⟩
    intro i hi x hx
    rw [hc _ (Nat.lt_succ_of_le (hT.2.1 j))]
    have hj : j ∈ J (T.t j) := Finset.mem_filter.mpr ⟨Finset.mem_univ j,rfl⟩
    have e := edit_val (T.l j) (hcone _ j hj i x hx)
    unfold X at e
    rw [undo] at e
    exact e.trans (congrFun (he j i hi) x)

structure Stage (K : Type) (n : ℕ) where
  p : Level K
  crew : Crew p n

def Progress {n : ℕ} (a : Stage K n) (c : Stage K (n+1)) : Prop :=
  Ref c.p a.p ∧ ∀ t : Idx, t.1 ≤ n → Same a.p.u (c.crew.f t) (a.crew.f t)

theorem advance (D : DenseName K m) {n : ℕ} (a : Stage K n) (T : Request K m) :
    ∃ c : Stage K (n+1), Progress a c ∧
      (Eligible a.p n T → ∃ b, D.yes c.p b ∧ Reached c.crew.f T b) := by
  by_cases h : Eligible a.p n T
  · obtain ⟨q,d,b,hq,hc,hb,e⟩ := meet_one D a.crew T h
    exact ⟨⟨q,d⟩,⟨hq,hc⟩,fun _ => ⟨b,hb,e⟩⟩
  · obtain ⟨d,hd⟩ := newCrew a.p (n+1) a.crew.f a.crew.mem
    refine ⟨⟨a.p,d⟩,⟨Ref.refl _,?_⟩,fun e => (h e).elim⟩
    intro t ht
    change Same _ (d.f t) _
    rw [hd t (Nat.lt_succ_of_le ht)]
    exact Same.refl _ _

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


def Uses (u : Set K) (T : Request K m) : Prop := ∀ j, ∀ i ∈ T.l j, i ∈ u

theorem agenda (u : Set K) (hu : u.Countable) (m : ℕ) :
    ∃ a : ℕ → Request K m, ∀ T : Request K m, Uses u T → ∃ n, a n = T := by
  let : Countable u := hu
  let X := (Fin m → Idx) × (Fin m → List u) × (Fin m → W)
  let f : X → Request K m := fun v =>
    ⟨v.1,fun j => (v.2.1 j).map Subtype.val,v.2.2⟩
  obtain ⟨a,ha⟩ := (Set.countable_range f).exists_eq_range (Set.range_nonempty _)
  refine ⟨a,?_⟩
  rintro ⟨t,l,s⟩ h
  change ∀ j, ∀ i ∈ l j, i ∈ u at h
  change Request.mk t l s ∈ Set.range a
  rw [← ha]
  let g := fun j => (l j).attachWith (fun i => i ∈ u) (h j)
  have e : (fun j => (g j).map Subtype.val) = l := by
    funext j
    simp [g]
  exact ⟨(t,g,s),congrArg (fun l => Request.mk t l s) e⟩

theorem schedule {S : ℕ → Type} (a : S 0)
    (g : ∀ n, S n → S (Nat.unpair n).1 → S (n+1)) :
    ∃ z : ∀ n, S n, z 0 = a ∧ ∀ n, z (n+1) = g n (z n) (z (Nat.unpair n).1) := by
  let go : (n : ℕ) → ((j : ℕ) → j < n → S j) → S n
    | 0, _ => a
    | n+1, h => g n (h n (Nat.lt_succ_self _))
        (h (Nat.unpair n).1 (Nat.lt_succ_of_le (Nat.unpair_left_le n)))
  let z : ∀ n, S n := fun n => Nat.strongRecOn (motive := S) n go
  refine ⟨z,?_,?_⟩
  · exact Nat.strongRecOn_eq (motive := S) go 0
  · intro n
    exact Nat.strongRecOn_eq (motive := S) go (n+1)

theorem build (D : DenseName K m) (p : Level K) :
    ∃ z : ∀ n, Stage K n, (z 0).p = p ∧ (∀ n, Progress (z n) (z (n+1))) ∧
      ∀ (k : ℕ) (T : Request K m), Eligible (z k).p k T →
        ∃ n ≥ k, ∃ b, D.yes (z (n+1)).p b ∧ Reached (z (n+1)).crew.f T b := by
  obtain ⟨a⟩ := initial p
  choose book hbook using fun (q : Level K) => agenda q.u q.small m
  choose step hstep using fun (n : ℕ) (x : Stage K n) (T : Request K m) => advance D x T
  let g := fun n (x : Stage K n) (y : Stage K (Nat.unpair n).1) =>
    step n x (book y.p (Nat.unpair n).2)
  obtain ⟨z,hz,hs⟩ := schedule (S := Stage K) ⟨p,a⟩ g
  have prog (n) : Progress (z n) (z (n+1)) := by
    rw [hs n]
    exact (hstep _ _ _).1
  refine ⟨z,by rw [hz],prog,?_⟩
  intro k T hT
  obtain ⟨j,hj⟩ := hbook (z k).p T hT.2.2
  let n := Nat.pair k j
  have hn : k ≤ n := Nat.left_le_pair _ _
  have he : Ref (z n).p (z k).p :=
    earlier (p := fun i => (z i).p) (fun i => (prog i).1) hn
  have el : Eligible (z n).p n T :=
    ⟨hT.1,fun i => (hT.2.1 i).trans hn,fun i r hr => he.1 (hT.2.2 i r hr)⟩
  refine ⟨n,hn,?_⟩
  have h : z (n+1) = step n (z n) T := by
    rw [hs n]
    unfold g
    have e : book (z (Nat.unpair n).1).p (Nat.unpair n).2 = T := by
      exact (congrArg (fun a : Idx => book (z a.1).p a.2) (Nat.unpair_pair k j)).trans hj
    rw [e]
  rw [h]
  exact (hstep n (z n) T).2 el

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


variable {p : ℕ → Level K}

theorem list_stage (hp : ∀ n, Ref (p (n+1)) (p n)) (l : List K)
    (h : ∀ i ∈ l, i ∈ carrier p) : ∃ n, ∀ i ∈ l, i ∈ (p n).u := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (h a (by simp))
    obtain ⟨n,hn⟩ := ih (fun i hi => h i (by simp [hi]))
    refine ⟨max k n,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (earlier hp (le_max_left _ _)).1 hk
    · exact (earlier hp (le_max_right _ _)).1 (hn i hi)

theorem appears (hp : ∀ n, Ref (p (n+1)) (p n)) {T : Request K m}
    (hs : Separated T.s) (hu : Uses (carrier p) T) :
    ∃ k, Eligible (p k) k T := by
  choose f hf using fun j => list_stage hp (T.l j) (hu j)
  obtain ⟨k,hk⟩ := bounded_fin fun i => max (f i) (T.t i).1
  refine ⟨k,hs,fun j => (le_max_right _ _).trans (hk j),?_⟩
  intro j i hi
  exact (earlier hp ((le_max_left _ _).trans (hk j))).1 (hf j i hi)

/-- A level whose every local request is met by a name decision already
made there. This includes requests for arbitrarily late finite changes. -/
theorem seal_level (D : DenseName K m) (a : Level K) :
    ∃ (q : Level K) (F : Idx → Row K) (B : Set (Power K m)), Ref q a ∧
      q.rows = hull q.u (Set.range F) ∧ B.Countable ∧ (∀ b ∈ B, D.yes q b) ∧
      ∀ T : Request K m, Separated T.s → Uses q.u T → ∃ b ∈ B, Reached F T b := by
  obtain ⟨z,hz,hp,hb⟩ := build D a
  let p := fun n => (z n).p
  have hp' : ∀ n, Ref (p (n+1)) (p n) := fun n => (hp n).1
  have hc : Coherent p (fun n => (z n).crew) := fun n => (hp n).2
  obtain ⟨q,F,hq,hu,he,hF⟩ := fusion hp' hc
  let Y := {T : Request K m // Separated T.s ∧ Uses q.u T}
  have meet (y : Y) : ∃ b, D.yes q b ∧ Reached F y.val b := by
    have uses : Uses (carrier p) y.val := fun j i hi => (show i ∈ q.u from y.property.2 j i hi) |> fun h => by rw [← hu]; exact h
    obtain ⟨k,hk⟩ := appears hp' y.property.1 uses
    obtain ⟨n,hkn,b,hy,hr⟩ := hb k y.val hk
    exact ⟨b,D.mono _ _ _ (hq (n+1)) hy,hr.mono (D.valid _ _ hy)
      (fun j => hF (n+1) _ (((hk.2.1 j).trans hkn).trans (Nat.le_succ _)))⟩
  choose b hy hr using meet
  obtain ⟨e,h⟩ := agenda q.u q.small m
  have sm : {t : Request K m | Separated t.s ∧ Uses q.u t}.Countable :=
    (Set.countable_range e).mono fun t ht => h t ht.2
  let : Countable Y := sm.to_subtype
  have h0 : Ref q a := by rw [← hz];exact hq 0
  refine ⟨q,F,Set.range b,h0,by rw [hu];exact he,Set.countable_range _,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact hy t
  · intro t hs ht
    let y : Y := ⟨t,hs,ht⟩
    exact ⟨b y,Set.mem_range_self _,hr y⟩

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


/-- Refining first to local rows and then to pairwise disjoint word
cones works even when all the original rows and stems coincide. -/
theorem powers (K : Type) : PoweredCCC K := by
  intro m D p
  obtain ⟨q,F,B,hq,he,hs,hb,hreach⟩ := seal_level D p
  refine ⟨q,hq,B,hs,hb,?_⟩
  intro r hr a ha
  choose f hf ef using fun j => (ha j).2
  choose g hg eg using fun j => hr.2.1 (f j) (hf j)
  have loc (j) : LocalRow q.u F (g j) := local_hull (he ▸ hg j)
  choose v hv k l hl hl' using fun j => loc j (a j).s
  obtain ⟨s,hsv,sep⟩ := separate v
  let T : Request K m := ⟨k,l,s⟩
  obtain ⟨b,hB,h⟩ := hreach T sep hl
  have hvb := D.valid q b (hb b hB)
  let c := fun j => node r (f j) (hf j) (b j).s
  refine ⟨b,hB,c,fun j => node_on _ _ _ _,?_,?_⟩
  · intro j
    exact ⟨(hv j).trans ((hsv j).trans (h j).1),(ha j).1,
      fun i hi x _ => congrFun (ef j i hi) x⟩
  · intro j
    refine ⟨List.prefix_rfl,(hvb j).1.trans hr.1,?_⟩
    intro i hi x hx
    have hle : v j <+: (b j).s := (hsv j).trans (h j).1
    exact (congrFun (eg j i ((hvb j).1 hi)) x).trans
      ((hl' j i x (hle.trans hx)).trans ((h j).2 i hi x hx))

end OMA.S_mo_500330

namespace OMA.S_mo_500330

variable {K : Type} {m : ℕ}


variable {G : Set (Level K)}

theorem small_node {a : Node K} (h : Q G a) : a.u.Countable := by
  obtain ⟨p,_,ha⟩ := h
  exact p.small.mono ha.1

theorem real_read (hg : Covered G) : CohenReading G := by
  intro d a ha
  let S := fun n => ⋃₀ (Node.u '' d.A n)
  have sm (n) : (S n).Countable := by
    apply ((d.small n).image Node.u).sUnion
    rintro _ ⟨b,hb,rfl⟩
    exact small_node (d.valid n b hb)
  obtain ⟨p,hp,hap⟩ := ha
  obtain ⟨q,hq,hS⟩ := hg.1 _ (Set.countable_iUnion sm)
  obtain ⟨r,hr,hrp,hrq⟩ := hg.2 _ hp _ hq
  obtain ⟨hu,f,hf,he⟩ := hap.mono hrp
  let b := node r f hf a.s
  have hb : On r b := node_on r f hf _
  refine ⟨b,⟨r,hr,hb⟩,⟨List.prefix_rfl,hu,fun i hi x _ => congrFun (he i hi) x⟩,?_⟩
  intro n s _
  have hs' : Q G (stem b s) := ⟨r,hr,hb⟩
  obtain ⟨c,hc,z,_,hzb,hzc⟩ := d.predense n _ hs'
  have hcu : c.u ⊆ b.u := by
    intro i hi
    exact hrq.1 (hS (Set.mem_iUnion.mpr ⟨n,Set.mem_sUnion.mpr
      ⟨c.u,⟨c,hc,rfl⟩,hi⟩⟩))
  refine ⟨z.s,hzb.1,d.val n c,c,hc,rfl,hzc.1,hcu,?_⟩
  intro i hi x hx
  exact (hzb.2.2 i (hcu hi) x hx).symm.trans (hzc.2.2 i hi x hx)

theorem set_bit {p : Level K} {f : Row K} (hf : f ∈ p.rows) {i : K} (hi : i ∈ p.u)
    (s : W) (v : Bool) : ∃ g ∈ p.rows, ∃ t : W, s <+: t ∧
      (∀ x, t <+: x → g i x = v) ∧ ∀ j, j ≠ i → g j = f j := by
  obtain ⟨t,ht,b,hb⟩ := p.stable _ hf i s
  by_cases h : b = v
  · exact ⟨f,hf,t,ht,fun x hx => (hb x hx).trans h,fun _ _ => rfl⟩
  · refine ⟨flip i f,p.change i hi f hf,t,ht,?_,?_⟩
    · intro x hx
      have e : (!b) = v := by cases b <;> cases v <;> simp_all
      simp [flip,hb x hx,e]
    · intro j hj
      funext x
      simp [flip,hj]

theorem distinct_bits (hg : Covered G) (i j : K) (h : i ≠ j) :
    ∃ a, Q G a ∧ Says a i true ∧ Says a j false := by
  obtain ⟨p,hp,hu⟩ := hg.1 {i,j} (Set.countable_insert.mpr (Set.countable_singleton _))
  have hi : i ∈ p.u := hu (by simp)
  have hj : j ∈ p.u := hu (by simp)
  obtain ⟨f,hf⟩ := p.has
  obtain ⟨g,hg,s,_,hs,_⟩ := set_bit hf hi [] true
  obtain ⟨r,hr,t,ht,he,hkeep⟩ := set_bit hg hj s false
  refine ⟨node p r hr t,⟨p,hp,node_on _ _ _ _⟩,⟨hi,?_⟩,hj,he⟩
  intro x hx
  exact (congrFun (hkeep i h) x).trans (hs x (ht.trans hx))

end OMA.S_mo_500330

open OMA.S_mo_500330

theorem OMA.solution : type_of% @OMA.S_mo_500330.main := by
  refine ⟨init_level,fun _ => widen,fun _ => join_twins,fun _ => closed,powers,?_⟩
  intro K G h
  exact ⟨real_read h, distinct_bits h⟩
