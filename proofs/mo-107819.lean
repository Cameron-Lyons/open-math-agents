import OMAStatements.S_mo_107819

/-!
# The direct summand theorem under countable choice and well-ordered countable covers

First rank the indices of the original components so that each rank is
countable and an idempotent sends each component into ranks at most its
own. A piece at t consists of the fixed points through t killed by
projecting their strictly lower coordinates back into the summand.
The transformation x ↦ p x - p (c (p x)), with c the lower coordinate
cut, maps the exact rank onto that piece. The largest rank controls
independence and a least counterexample gives spanning.
-/

namespace OMA.S_mo_107819

variable {R M I : Type} [Ring R] [AddCommGroup M] [Module R M]

lemma Sums.zero (F : I → Submodule R M) (S : I → Prop) : Sums F S 0 :=
  fun _ h _ => h

variable {F : I → Submodule R M} {S T : I → Prop} {x y : M}

lemma Sums.single {i : I} (hi : S i) (hx : x ∈ F i) : Sums F S x := by
  intro P p h
  have a := h i hi _ hx _ p
  rwa [add_zero] at a

lemma Sums.add (hx : Sums F S x) (hy : Sums F S y) : Sums F S (x+y) := by
  intro P p h
  apply hx (fun v => P (v+y))
  · rw [zero_add]
    exact hy _ p h
  · intro i hi v hv u hu
    rw [add_assoc]
    exact h i hi v hv _ hu

lemma Sums.neg (hx : Sums F S x) : Sums F S (-x) := by
  apply hx (fun v => Sums F S (-v))
  · rw [neg_zero]
    exact .zero _ _
  · intro i hi v hv u hu
    rw [neg_add]
    exact (Sums.single hi ((F i).neg_mem hv)).add hu

lemma Sums.sub (hx : Sums F S x) (hy : Sums F S y) : Sums F S (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Sums.smul (hx : Sums F S x) (a : R) : Sums F S (a • x) := by
  apply hx (fun v => Sums F S (a • v))
  · rw [smul_zero]
    exact .zero _ _
  · intro i hi v hv u hu
    rw [smul_add]
    exact (Sums.single hi ((F i).smul_mem a hv)).add hu

lemma Sums.mono (hx : Sums F S x) (sub : ∀ i, S i → T i) : Sums F T x :=
  fun P hp h => hx P hp (fun i hi => h i (sub i hi))

def block (F : I → Submodule R M) (S : I → Prop) : Submodule R M where
  carrier := {x | Sums F S x}
  add_mem' := fun hx hy => Sums.add hx hy
  zero_mem' := Sums.zero _ _
  smul_mem' := fun a _ hx => Sums.smul hx a

lemma Sums.into (hx : Sums F S x) {N : Submodule R M} (h : ∀ i, S i → F i ≤ N) :
    x ∈ N := hx (fun y => y ∈ N) N.zero_mem
      (fun i hi _ hv _ hu => N.add_mem (h i hi hv) hu)

end OMA.S_mo_107819

namespace OMA.S_mo_107819

/-- Visit the diagonals of the grid, starting at the horizontal axis. -/
def grid : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => match grid n with
    | (0,j) => (j+1,0)
    | (i+1,j) => (i,j+1)

lemma grid_onto (a b : ℕ) : ∃ n, grid n = (a,b) := by
  have slide (i j : ℕ) : (∃ n, grid n = (i+j,0)) → ∃ n, grid n = (i,j) := by
    induction j generalizing i with
    | zero => exact id
    | succ j ih =>
      intro h
      rw [Nat.add_succ, ← Nat.succ_add] at h
      obtain ⟨n,hn⟩ := ih (i+1) h
      exact ⟨n+1,by rw [grid,hn]⟩
  have start (k : ℕ) : ∃ n, grid n = (k,0) := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := slide 0 k (by rw [Nat.zero_add];exact ih)
      exact ⟨n+1,by rw [grid,hn]⟩
  exact slide a b (start _)

lemma countUnion (cc : CC) {I : Type} (S : ℕ → I → Prop)
    (small : ∀ n, Count (S n)) : Count (fun i => ∃ n, S n i) := by
  obtain ⟨f,hf⟩ := cc (ℕ → Option I)
    (fun n g => ∀ i, S n i → ∃ k, g k = some i) small
  refine ⟨fun t => f (grid t).1 (grid t).2, ?_⟩
  rintro i ⟨n,hi⟩
  obtain ⟨k,hk⟩ := hf n i hi
  obtain ⟨t,ht⟩ := grid_onto n k
  exact ⟨t,by change f (grid t).1 (grid t).2 = some i; rw [ht]; exact hk⟩

lemma countBind (dec : ∀ p : Prop, Decidable p) (cc : CC) {I J : Type}
    {S : I → Prop} {F : I → J → Prop} (h : Count S)
    (hs : ∀ i, S i → Count (F i)) : Count (fun j => ∃ i, S i ∧ F i j) := by
  let inst (p : Prop) : Decidable p := dec p
  obtain ⟨f,hf⟩ := h
  let row := fun n j => ∃ i, f n = some i ∧ S i ∧ F i j
  have small (n : ℕ) : Count (row n) := by
    by_cases h : ∃ i, f n = some i ∧ S i
    · obtain ⟨i,hi,hS⟩ := h
      obtain ⟨g,hg⟩ := hs i hS
      refine ⟨g,?_⟩
      rintro j ⟨u,hu,_,huj⟩
      have e := Option.some.inj (hi.symm.trans hu)
      subst u
      exact hg j huj
    · refine ⟨fun _ => none,?_⟩
      rintro j ⟨i,hi,hS,_⟩
      exact False.elim (h ⟨i,hi,hS⟩)
  obtain ⟨g,hg⟩ := countUnion cc row small
  refine ⟨g,?_⟩
  rintro j ⟨i,hi,hij⟩
  obtain ⟨n,hn⟩ := hf i hi
  exact hg j ⟨n,i,hn,hi,hij⟩

/-- Use the least cover index from which a point is reachable by a
finite directed path. An edge can only decrease this index. -/
lemma ranking (dec : ∀ p : Prop, Decidable p) (uc : UC) (cc : CC)
    (cover : WCC) : Ranking := by
  intro I D small
  obtain ⟨T,le,b,order,fib⟩ := cover I
  let step := fun (S : I → Prop) j => ∃ i, S i ∧ D i j
  let layer := fun (t : T) (n : ℕ) =>
    Nat.rec (motive := fun _ => I → Prop) (fun i => b i = t) (fun _ S => step S) n
  have bound (t : T) (n : ℕ) : Count (layer t n) := by
    induction n with
    | zero => exact fib t
    | succ n ih => exact countBind dec cc (F := D) ih (fun i _ => small i)
  let reach := fun i t => ∃ n, layer t n i
  let least := fun i t => reach i t ∧ ∀ s, reach i s → le t s
  have unique (i : I) : ∃! t, least i t := by
    obtain ⟨t,ht,hmin⟩ := order.2.2.2.2 (reach i) ⟨b i,0,rfl⟩
    refine ⟨t,⟨ht,hmin⟩,?_⟩
    intro s hs
    exact order.2.2.1 _ _ (hs.2 t ht) (hmin s hs.1)
  obtain ⟨r,hr⟩ := uc I T least unique
  refine ⟨T,le,r,order,?_,?_⟩
  · intro t
    obtain ⟨f,hf⟩ := countUnion cc (layer t) (bound t)
    refine ⟨f,?_⟩
    rintro i rfl
    exact hf i (hr i).1
  · intro i j hij
    apply (hr j).2
    obtain ⟨n,hn⟩ := (hr i).1
    exact ⟨n+1,i,hn,hij⟩

end OMA.S_mo_107819

namespace OMA.S_mo_107819

variable {R M I : Type} [Ring R] [AddCommGroup M] [Module R M]
variable {F : I → Submodule R M}

private lemma split_unique (ind : Independent F) {S : I → Prop} {x a b : M}
    (ha : Sums F S a ∧ Sums F (fun i => ¬ S i) (x-a))
    (hb : Sums F S b ∧ Sums F (fun i => ¬ S i) (x-b)) : a = b := by
  have he := hb.2.sub ha.2
  rw [sub_sub_sub_cancel_left] at he
  exact sub_eq_zero.mp (ind S _ (ha.1.sub hb.1) he)

/-- Split each finite sum according to its indices. Uniqueness assembles
these splittings into a family of linear maps using only functional
replacement. -/
lemma cuts (dec : ∀ p : Prop, Decidable p) (uc : UC) (ind : Independent F)
    (all : ∀ x, Sums F (fun _ => True) x) :
    ∃ c : (I → Prop) → M →ₗ[R] M, ∀ S x,
      Sums F S (c S x) ∧ Sums F (fun i => ¬ S i) (x - c S x) := by
  let P (t : (I → Prop) × M) (a : M) :=
    Sums F t.1 a ∧ Sums F (fun i => ¬ t.1 i) (t.2 - a)
  have ex (S : I → Prop) (x : M) : ∃ a, P (S,x) a := by
    apply all x (fun y => ∃ a, P (S,y) a)
    · exact ⟨0,Sums.zero F S,by change Sums F _ (0-0); rw [sub_self]; exact Sums.zero F _⟩
    · intro i _ v hv y hy
      obtain ⟨a,h1,h2⟩ := hy
      cases dec (S i) with
      | isTrue hi =>
        refine ⟨v+a,(Sums.single hi hv).add h1,?_⟩
        change Sums F (fun i => ¬ S i) (v+y - (v+a))
        rw [add_sub_add_left_eq_sub]
        exact h2
      | isFalse hi =>
        refine ⟨a,h1,?_⟩
        change Sums F (fun i => ¬ S i) (v+y-a)
        rw [add_sub_assoc]
        exact (Sums.single (S := fun i => ¬ S i) hi hv).add h2
  have one (t : (I → Prop) × M) : ∃! a, P t a := by
    obtain ⟨a,ha⟩ := ex t.1 t.2
    exact ⟨a,ha,fun _ hb => split_unique ind hb ha⟩
  obtain ⟨f,hf⟩ := uc _ _ P one
  have add (S : I → Prop) (x y : M) : f (S,x+y) = f (S,x) + f (S,y) := by
    refine split_unique ind (hf (S,x+y)) ⟨(hf (S,x)).1.add (hf (S,y)).1,?_⟩
    change Sums F _ (x+y-(f (S,x)+f (S,y)))
    rw [← sub_add_sub_comm]
    exact (hf (S,x)).2.add (hf (S,y)).2
  have mul (S : I → Prop) (a : R) (x : M) : f (S,a • x) = a • f (S,x) := by
    refine split_unique ind (hf (S,a • x)) ⟨(hf (S,x)).1.smul a,?_⟩
    change Sums F _ (a • x - a • f (S,x))
    rw [← smul_sub]
    exact (hf (S,x)).2.smul a
  exact ⟨fun S => { toFun := fun x => f (S,x), map_add' := add S, map_smul' := mul S },
    fun S x => hf (S,x)⟩

lemma onSum {S : I → Prop} {c : M →ₗ[R] M} (ind : Independent F)
    (h : ∀ x, Sums F S (c x) ∧ Sums F (fun i => ¬ S i) (x - c x))
    {x : M} (hs : Sums F S x) : c x = x := by
  exact split_unique ind (h x) ⟨hs,by rw [sub_self]; exact Sums.zero _ _⟩

lemma offSum {S : I → Prop} {c : M →ₗ[R] M} (ind : Independent F)
    (h : ∀ x, Sums F S (c x) ∧ Sums F (fun i => ¬ S i) (x - c x))
    {x : M} (hs : Sums F (fun i => ¬ S i) x) : c x = 0 := by
  have e := hs.sub (h x).2
  rw [sub_sub_cancel] at e
  exact ind S _ (h x).1 e

private lemma sum_meet (dec : ∀ p : Prop, Decidable p)
    (ind : Independent F) {T : I → Prop} {c : M →ₗ[R] M}
    (h : ∀ x, Sums F T (c x) ∧ Sums F (fun i => ¬ T i) (x - c x))
    {S : I → Prop} {x : M} (hs : Sums F S x) (ht : Sums F T x) :
    Sums F (fun i => S i ∧ T i) x := by
  rw [← onSum ind h ht]
  apply hs (fun y => Sums F (fun i => S i ∧ T i) (c y))
  · rw [map_zero]
    exact .zero _ _
  · intro i hi v hv u hu
    rw [map_add]
    cases dec (T i) with
    | isTrue yes =>
      rw [onSum ind h (Sums.single yes hv)]
      exact (Sums.single (S := fun j => S j ∧ T j) ⟨hi,yes⟩ hv).add hu
    | isFalse no =>
      rw [offSum ind h (Sums.single (S := fun j => ¬ T j) no hv),zero_add]
      exact hu

/-- Adding one summand can change membership of only its own index
in the least support. Intersections remove that index on cancellation. -/
lemma support (dec : ∀ p : Prop, Decidable p) (uc : UC) (ind : Independent F)
    (all : ∀ x, Sums F (fun _ => True) x) (x : M) :
    ∃ S : I → Prop, Count S ∧ Sums F S x ∧ ∀ T, Sums F T x → ∀ i, S i → T i := by
  obtain ⟨c,hc⟩ := cuts dec uc ind all
  apply all x (fun y => ∃ S : I → Prop, Count S ∧ Sums F S y ∧
    ∀ T, Sums F T y → ∀ i, S i → T i)
  · exact ⟨fun _ => False,⟨fun _ => none,fun _ e => False.elim e⟩,
      Sums.zero _ _,fun _ _ _ e => False.elim e⟩
  · intro i _ v hv u hu
    obtain ⟨S,⟨f,hf⟩,hs,minimal⟩ := hu
    let W (j : I) := j = i ∨ S j
    have hw : Sums F W (v+u) :=
      (Sums.single (S := W) (i := i) (Or.inl rfl) hv).add (hs.mono fun _ e => Or.inr e)
    have count : Count W := by
      refine ⟨fun n => Nat.casesOn n (some i) f,?_⟩
      intro j hj
      rcases hj with rfl | h
      · exact ⟨0,rfl⟩
      · obtain ⟨n,hn⟩ := hf j h
        exact ⟨n+1,hn⟩
    have keep (T : I → Prop) (ht : Sums F T (v+u)) (j : I) (hj : W j) (ne : j ≠ i) :
        T j := by
      let V (k : I) := k = i ∨ T k
      have a : Sums F V (v+u) := ht.mono fun _ e => Or.inr e
      have b := a.sub (Sums.single (S := V) (i := i) (Or.inl rfl) hv)
      rw [add_sub_cancel_left] at b
      exact (minimal V b j (hj.resolve_left ne)).resolve_left ne
    cases dec (∃ U : I → Prop, Sums F U (v+u) ∧ ¬ U i) with
    | isTrue yes =>
      obtain ⟨U,hU,omitI⟩ := yes
      obtain ⟨g,hg⟩ := count
      refine ⟨fun j => W j ∧ U j,⟨g,fun j hj => hg j hj.1⟩,
        sum_meet dec ind (hc U) hw hU,?_⟩
      intro T ht j hj
      exact keep T ht j hj.1 (fun he => omitI (he ▸ hj.2))
    | isFalse no =>
      refine ⟨W,count,hw,?_⟩
      intro T ht j hj
      cases dec (j = i) with
      | isTrue e =>
        subst j
        cases dec (T i) with
        | isTrue yes => exact yes
        | isFalse h => exact False.elim (no ⟨T,ht,h⟩)
      | isFalse ne => exact keep T ht j hj ne

end OMA.S_mo_107819

namespace OMA.S_mo_107819

variable {R M I : Type} [Ring R] [AddCommGroup M] [Module R M]
    {F : I → Submodule R M} {S : I → Prop}

/-- Combine the generating lists only on a single countable level at a time. -/
lemma cgBlock (dec : ∀ p : Prop, Decidable p) (cc : CC)
    (cg : ∀ i, CG (F i)) (small : Count S) : CG (block F S) := by
  obtain ⟨f,hf⟩ := small
  let valid := fun n (g : ℕ → M) => (∀ k, g k ∈ block F S) ∧
    ∀ i, S i → f n = some i → ∀ L : Submodule R M, (∀ k, g k ∈ L) → F i ≤ L
  have chooseOne (n : ℕ) : ∃ g, valid n g := by
    cases dec (∃ i, S i ∧ f n = some i) with
    | isFalse missing =>
      exact ⟨fun _ => 0, fun _ => (block F S).zero_mem,
        fun i hi e => (missing ⟨i,hi,e⟩).elim⟩
    | isTrue ok =>
      obtain ⟨i,hi,eq⟩ := ok
      obtain ⟨g,mem,gen⟩ := cg i
      refine ⟨g,fun k => Sums.single hi (mem k),?_⟩
      intro j _ eq'
      have ij := Option.some.inj (eq.symm.trans eq')
      subst j
      exact gen
  obtain ⟨g,hg⟩ := cc _ valid chooseOne
  refine ⟨fun n => g (grid n).1 (grid n).2, fun n => (hg _).1 _, ?_⟩
  intro L hl x hx
  apply Sums.into (show Sums F S x from hx)
  intro i hi
  obtain ⟨n,eq⟩ := hf i hi
  apply (hg n).2 i hi eq L
  intro k
  obtain ⟨t,ht⟩ := grid_onto n k
  have h := hl t
  change g (grid t).1 (grid t).2 ∈ L at h
  rw [ht] at h
  exact h

def pull (p : M →ₗ[R] M) (N : Submodule R M) : Submodule R M where
  carrier := {x | p x ∈ N}
  zero_mem' := by change p 0 ∈ N; rw [map_zero]; exact N.zero_mem
  add_mem' := by
    intro x y hx hy
    change p (x+y) ∈ N
    rw [map_add]
    exact N.add_mem hx hy
  smul_mem' := by
    intro a x hx
    change p (a • x) ∈ N
    rw [map_smul]
    exact N.smul_mem _ hx

lemma cgImage {L N : Submodule R M} (q : M →ₗ[R] M) (cg : CG L)
    (into : ∀ x, x ∈ L → q x ∈ N) (onto : ∀ y, y ∈ N → ∃ x ∈ L, q x = y) :
    CG N := by
  obtain ⟨f,mem,gen⟩ := cg
  refine ⟨fun n => q (f n),fun n => into _ (mem n),?_⟩
  intro D hd y hy
  obtain ⟨x,hx,e⟩ := onto y hy
  rw [← e]
  exact gen (pull q D) hd hx

def coords (F : I → Submodule R M) (x : M) (i : I) : Prop :=
  ∀ T, Sums F T x → T i

def edges (F : I → Submodule R M) (p : M →ₗ[R] M) (i j : I) : Prop :=
  ∃ x ∈ F i, coords F (p x) j

lemma coordFacts (dec : ∀ p : Prop, Decidable p) (uc : UC) (ind : Independent F)
    (all : ∀ x, Sums F (fun _ => True) x) (x : M) :
    Count (coords F x) ∧ Sums F (coords F x) x := by
  obtain ⟨S,⟨f,hf⟩,hx,minS⟩ := support dec uc ind all x
  exact ⟨⟨f,fun i hi => hf i (hi S hx)⟩,hx.mono (fun i hi T hT => minS T hT i hi)⟩

lemma countEdges (dec : ∀ p : Prop, Decidable p) (uc : UC) (cc : CC)
    (ind : Independent F) (all : ∀ x, Sums F (fun _ => True) x)
    (cg : ∀ i, CG (F i)) (p : M →ₗ[R] M) (i : I) : Count (edges F p i) := by
  obtain ⟨g,_,gen⟩ := cg i
  let S := fun j => ∃ n, coords F (p (g n)) j
  have cf := coordFacts dec uc ind all
  obtain ⟨f,hf⟩ := countUnion cc (fun n => coords F (p (g n))) (fun n => (cf _).1)
  have sub : F i ≤ pull p (block F S) :=
    gen _ (fun n => (cf (p (g n))).2.mono (fun _ hj => ⟨n,hj⟩))
  refine ⟨f,?_⟩
  rintro j ⟨x,hx,hj⟩
  exact hf j (hj S (sub hx))

lemma invariant (dec : ∀ p : Prop, Decidable p) (uc : UC) (ind : Independent F)
    (all : ∀ x, Sums F (fun _ => True) x) (p : M →ₗ[R] M)
    (closed : ∀ i j, S i → edges F p i j → S j) (x : M) (hx : Sums F S x) :
    Sums F S (p x) := by
  change p x ∈ block F S
  apply hx.into (N := pull p (block F S))
  intro i hi y hy
  exact (coordFacts dec uc ind all (p y)).2.mono (fun j hj => closed i j hi ⟨y,hy,hj⟩)

end OMA.S_mo_107819

namespace OMA.S_mo_107819

variable {R M I T : Type} [Ring R] [AddCommGroup M] [Module R M]
  {F : I → Submodule R M} {G : T → Submodule R M} {le : T → T → Prop}
  {S : I → Prop} {x : M} {t : T}

def Below (le : T → T → Prop) (s t : T) : Prop := le s t ∧ s ≠ t

lemma down (o : Ordered le) {a b c : T} (h : le a b) (lt : Below le b c) :
    Below le a c := by
  refine ⟨o.2.1 _ _ _ h lt.1, ?_⟩
  rintro rfl
  exact lt.2 (o.2.2.1 _ _ lt.1 h)

/-- A nonzero finite sum is bounded by a rank from its allowed indices. -/
lemma finiteTop (o : Ordered le) (b : I → T) (hx : Sums F S x) (ne : x ≠ 0) :
    ∃ i, S i ∧ Sums F (fun j => S j ∧ le (b j) (b i)) x := by
  have main : x = 0 ∨ ∃ i, S i ∧ Sums F (fun j => S j ∧ le (b j) (b i)) x := by
    apply hx (fun y => y = 0 ∨ ∃ i, S i ∧ Sums F (fun j => S j ∧ le (b j) (b i)) y)
    · exact Or.inl rfl
    · rintro i hi v hv u (hu|⟨k,hk,hu⟩)
      · rw [hu,add_zero]
        exact Or.inr ⟨i,hi,Sums.single ⟨hi,o.1 _⟩ hv⟩
      · rcases o.2.2.2.1 (b i) (b k) with ik|ki
        · exact Or.inr ⟨k,hk,(Sums.single (S := fun j => S j ∧ le (b j) (b k))
            ⟨hi,ik⟩ hv).add hu⟩
        · refine Or.inr ⟨i,hi,Sums.add (Sums.single ⟨hi,o.1 _⟩ hv) ?_⟩
          exact hu.mono (fun j hj => ⟨hj.1,o.2.1 _ _ _ hj.2 ki⟩)
  exact main.resolve_left ne

lemma splitSums (d : ∀ p : Prop, Decidable p) (hx : Sums F S x)
    (P : I → Prop) :
    ∃ v u, Sums F (fun i => S i ∧ P i) v ∧
      Sums F (fun i => S i ∧ ¬ P i) u ∧ x = v+u := by
  apply hx (fun x => ∃ v u, Sums F (fun i => S i ∧ P i) v ∧
      Sums F (fun i => S i ∧ ¬ P i) u ∧ x = v+u)
  · exact ⟨0,0,.zero _ _,.zero _ _,(zero_add _).symm⟩
  · rintro i hi w hw _ ⟨v,u,hv,hu,rfl⟩
    cases d (P i) with
    | isTrue yes =>
      exact ⟨w+v,u,Sums.add (Sums.single ⟨hi,yes⟩ hw) hv,hu,(add_assoc _ _ _).symm⟩
    | isFalse no =>
      exact ⟨v,w+u,hv,Sums.add (Sums.single ⟨hi,no⟩ hw) hu,add_left_comm _ _ _⟩

def ThinLevel (F : I → Submodule R M) (G : T → Submodule R M)
    (le : T → T → Prop) (b : I → T) : Prop :=
  ∀ t, (∀ x, x ∈ G t → Sums F (fun i => le (b i) t) x) ∧
    ∀ x, x ∈ G t → Sums F (fun i => Below le (b i) t) x → x = 0

variable {b : I → T} {U V : T → Prop}

/-- A sum of strictly lower levels has only strictly lower coordinates. -/
lemma lower (o : Ordered le) (h : ThinLevel F G le b)
    (hx : Sums G U x) (lt : ∀ i, U i → Below le i t) :
    Sums F (fun i => Below le (b i) t) x := by
  apply hx (fun y => Sums F (fun i => Below le (b i) t) y) (Sums.zero _ _)
  intro i hi v hv u hu
  exact Sums.add (((h i).1 v hv).mono (fun _ a => down o a (lt i hi))) hu

lemma bothLower (d : ∀ p : Prop, Decidable p) (o : Ordered le) (h : ThinLevel F G le b)
    (hx : Sums G (fun i => U i ∧ le i t) x)
    (hy : Sums G (fun i => V i ∧ le i t) x) (miss : ¬ V t) :
    Sums G (fun i => U i ∧ Below le i t) x ∧ Sums G (fun i => V i ∧ Below le i t) x := by
  have lo : Sums G (fun i => V i ∧ Below le i t) x :=
    hy.mono (fun _ a => ⟨a.1,a.2,fun e => miss (e ▸ a.1)⟩)
  obtain ⟨v,u,hv,hu,eq⟩ := splitSums d hx (fun i => i = t)
  have hu' : Sums G (fun i => U i ∧ Below le i t) u :=
    hu.mono (fun _ a => ⟨a.1.1,a.1.2,a.2⟩)
  have vg : v ∈ G t := hv.into (fun _ a => a.2 ▸ le_rfl)
  have xv := lower o h lo (fun _ a => a.2)
  have uv := lower o h hu' (fun _ a => a.2)
  have sub := xv.sub uv
  rw [eq,add_sub_cancel_right] at sub
  have vz := (h t).2 v vg sub
  rw [vz,zero_add] at eq
  exact ⟨eq.symm ▸ hu',lo⟩

lemma triangularIndependent (d : ∀ p : Prop, Decidable p) (o : Ordered le)
    (h : ThinLevel F G le b) : Independent G := by
  intro S x a z
  cases d (x = 0) with
  | isTrue e => exact e
  | isFalse ne =>
    let V := fun i => ¬ S i
    let common := fun t => Sums G (fun i => S i ∧ le i t) x ∧
      Sums G (fun i => V i ∧ le i t) x
    have merge {i j : T} (ai : Sums G (fun s => S s ∧ le s i) x)
        (zj : Sums G (fun s => V s ∧ le s j) x) : common i ∨ common j := by
      rcases o.2.2.2.1 i j with ij|ji
      · exact Or.inr ⟨ai.mono (fun _ f => ⟨f.1,o.2.1 _ _ _ f.2 ij⟩),zj⟩
      · exact Or.inl ⟨ai,zj.mono (fun _ f => ⟨f.1,o.2.1 _ _ _ f.2 ji⟩)⟩
    have occ : ∃ t, common t := by
      obtain ⟨i,_,ai⟩ := finiteTop o id a ne
      obtain ⟨j,_,zj⟩ := finiteTop o id z ne
      rcases merge ai zj with yes|yes
      · exact ⟨i,yes⟩
      · exact ⟨j,yes⟩
    obtain ⟨t,⟨atop,ztop⟩,mn⟩ := o.2.2.2.2 common occ
    have low : Sums G (fun i => S i ∧ Below le i t) x ∧
        Sums G (fun i => V i ∧ Below le i t) x := by
      cases d (S t) with
      | isTrue st => exact bothLower d o h atop ztop (fun ns => ns st)
      | isFalse ns => exact (bothLower d o h ztop atop ns).symm
    obtain ⟨i,hi,ai⟩ := finiteTop o id low.1 ne
    obtain ⟨j,hj,zj⟩ := finiteTop o id low.2 ne
    rcases merge (i := i) (j := j) (ai.mono (fun _ f => ⟨f.1.1,f.2⟩))
      (zj.mono (fun _ f => ⟨f.1.1,f.2⟩)) with ci|cj
    · exact (hi.2.2 (o.2.2.1 _ _ hi.2.1 (mn _ ci))).elim
    · exact (hj.2.2 (o.2.2.1 _ _ hj.2.1 (mn _ cj))).elim

end OMA.S_mo_107819

namespace OMA.S_mo_107819

variable {R M I : Type} [Ring R] [AddCommGroup M] [Module R M]
  {F : I → Submodule R M} {A B : I → Prop} {p c : M →ₗ[R] M}

/-- Fixed vectors through the current level, killed by the projected lower cut. -/
def piece (F : I → Submodule R M) (A : I → Prop) (p c : M →ₗ[R] M) :
    Submodule R M where
  carrier := {x | Sums F A x ∧ p x = x ∧ p (c x) = 0}
  zero_mem' := ⟨Sums.zero _ _,map_zero _,by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,px,cx⟩ ⟨hy,py,cy⟩
    exact ⟨hx.add hy,by rw [map_add,px,py],by rw [map_add,map_add,cx,cy,zero_add]⟩
  smul_mem' := by
    rintro a x ⟨hx,px,cx⟩
    exact ⟨hx.smul a,by rw [map_smul,px],by rw [map_smul,map_smul,cx,smul_zero]⟩

def transform (p c : M →ₗ[R] M) : M →ₗ[R] M where
  toFun x := p x - p (c (p x))
  map_add' x y := by rw [map_add,map_add,map_add,add_sub_add_comm]
  map_smul' a x := by
    change p (a • x) - p (c (p (a • x))) = a • (p x - p (c (p x)))
    rw [map_smul,map_smul,map_smul,smul_sub]

def Stable (F : I → Submodule R M) (p : M →ₗ[R] M) (A : I → Prop) : Prop :=
  ∀ x, Sums F A x → Sums F A (p x)

lemma linearSub (q : M →ₗ[R] M) (x y : M) : q (x-y) = q x - q y := by
  apply eq_sub_of_add_eq
  rw [← map_add,sub_add_cancel]

lemma transform_into (idem : ∀ x, p (p x) = p x) (sub : ∀ i, B i → A i)
    (upper : Stable F p A) (low : Stable F p B) (cutLow : ∀ x, Sums F B (c x))
    (onLow : ∀ x, Sums F B x → c x = x) {x : M} (hx : Sums F A x) :
    transform p c x ∈ piece F A p c := by
  have hl := low _ (cutLow (p x))
  change p x - p (c (p x)) ∈ piece F A p c
  refine ⟨(upper x hx).sub (hl.mono sub),?_,?_⟩
  · rw [linearSub,idem,idem]
  · rw [linearSub,onLow _ hl,linearSub,idem,sub_self]

lemma cgPiece (d : ∀ a : Prop, Decidable a) (idem : ∀ x, p (p x) = p x)
    (sub : ∀ i, B i → A i) (upper : Stable F p A) (low : Stable F p B)
    (cutLow : ∀ x, Sums F B (c x)) (onLow : ∀ x, Sums F B x → c x = x)
    (cg : CG (block F (fun i => A i ∧ ¬ B i))) : CG (piece F A p c) := by
  apply cgImage (transform p c) cg
  · intro x hx
    exact transform_into idem sub upper low cutLow onLow
      (Sums.mono (show Sums F (fun i => A i ∧ ¬ B i) x from hx) (fun _ a => a.1))
  · rintro y ⟨hy,py,cy⟩
    obtain ⟨v,u,hv,hu,eq⟩ := splitSums d hy B
    have z : transform p c v = 0 := by
      change p v - p (c (p v)) = 0
      rw [onLow _ (low v (hv.mono (fun _ a => a.2))),idem,sub_self]
    have e : transform p c y = y := by
      change p y - p (c (p y)) = y
      rw [py,cy,sub_zero]
    rw [eq,map_add,z,zero_add,← eq] at e
    exact ⟨u,hu,e⟩

end OMA.S_mo_107819

namespace OMA.S_mo_107819

variable {R M I T : Type} [Ring R] [AddCommGroup M] [Module R M]
  {F : I → Submodule R M} {G : T → Submodule R M} {p : M →ₗ[R] M}
  {le : T → T → Prop} {b : I → T}

/-- No nonzero fixed vector can be a counterexample with least upper rank. -/
lemma spanLevels (d : ∀ a : Prop, Decidable a) (o : Ordered le)
    (all : ∀ x, Sums F (fun _ => True) x)
    (reduce : ∀ t x, Sums F (fun i => le (b i) t) x → p x = x →
      ∃ w, Sums F (fun i => Below le (b i) t) w ∧ p w = w ∧ x - w ∈ G t)
    (x : M) (px : p x = x) : Sums G (fun _ => True) x := by
  let Good := fun y => Sums G (fun _ => True) y
  let Bad := fun t => ∃ y, Sums F (fun i => le (b i) t) y ∧ p y = y ∧ ¬ Good y
  have nz (y : M) (hy : ¬ Good y) : y ≠ 0 := by
    rintro rfl
    exact hy (Sums.zero _ _)
  cases d (Good x) with
  | isTrue yes => exact yes
  | isFalse no =>
    obtain ⟨k,_,bound⟩ := finiteTop o b (all x) (nz x no)
    have bad : Bad (b k) := ⟨x,bound.mono (fun _ a => a.2),px,no⟩
    obtain ⟨t,⟨y,hy,py,fail⟩,mn⟩ := o.2.2.2.2 Bad ⟨b k,bad⟩
    obtain ⟨w,low,pw,step⟩ := reduce t y hy py
    have nw : ¬ Good w := by
      intro hw
      have g := Sums.add (Sums.single (S := fun _ => True) trivial step) hw
      rw [sub_add_cancel] at g
      exact fail g
    obtain ⟨i,hi,ib⟩ := finiteTop o b low (nz w nw)
    have small : Bad (b i) := ⟨w,ib.mono (fun _ h => h.2),pw,nw⟩
    exact (hi.2 (o.2.2.1 _ _ hi.1 (mn _ small))).elim

end OMA.S_mo_107819

open OMA.S_mo_107819

theorem OMA.solution : type_of% @OMA.S_mo_107819.main := by
  intro d uc cc cover R M I _ _ _ F hF all p idem
  obtain ⟨T,le,b,o,small,weak⟩ :=
    ranking d uc cc cover I (edges F p) (countEdges d uc cc hF.1 all hF.2 p)
  obtain ⟨proj,hc⟩ := cuts d uc hF.1 all
  let A := fun t i => le (b i) t
  let B := fun t i => Below le (b i) t
  let c := fun t => proj (B t)
  let G := fun t => piece F (A t) p (c t)
  have sub (t : T) : ∀ i, B t i → A t i := fun _ h => h.1
  have upper (t : T) : Stable F p (A t) :=
    invariant d uc hF.1 all p (fun i j a e => o.2.1 _ _ _ (weak i j e) a)
  have low (t : T) : Stable F p (B t) :=
    invariant d uc hF.1 all p (fun i j a e => down o (weak i j e) a)
  have cutLow (t : T) (x : M) : Sums F (B t) (c t x) := (hc (B t) x).1
  have onLow (t : T) (x : M) (hx : Sums F (B t) x) : c t x = x :=
    onSum hF.1 (hc (B t)) hx
  have thin : ThinLevel F G le b := by
    intro t
    refine ⟨fun _ h => h.1,?_⟩
    rintro x ⟨_,px,cx⟩ hx
    rw [onLow t x hx,px] at cx
    exact cx
  refine ⟨T,G,⟨triangularIndependent d o thin,?_⟩,?_⟩
  · intro t
    apply cgPiece d idem (sub t) (upper t) (low t) (cutLow t) (onLow t)
    apply cgBlock d cc hF.2
    obtain ⟨f,hf⟩ := small t
    refine ⟨f,?_⟩
    rintro i ⟨hi,hn⟩
    apply hf i
    cases d (b i = t) with
    | isTrue eq => exact eq
    | isFalse ne => exact (hn ⟨hi,ne⟩).elim
  · intro x
    constructor
    · intro hx
      apply hx (fun y => p y = y) (map_zero p)
      intro t _ v hv u hu
      rw [map_add,hv.2.1,hu]
    · apply spanLevels (b := b) d o all _ x
      intro t y hy py
      have step := transform_into idem (sub t) (upper t) (low t) (cutLow t) (onLow t) hy
      change p y - p (c t (p y)) ∈ G t at step
      rw [py] at step
      exact ⟨p (c t y),low t _ (cutLow t y),idem _,step⟩
