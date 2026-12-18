import OMAStatements.S_mo_236234

namespace OMA.S_mo_236234

variable {M : Type} {E : M → M → Prop} {D : Set M} {m n : ℕ}

theorem in_iff (i : Fin n) (φ : Fm (n+1)) (v : Fin n → M) :
    ev E D (within i φ) v ↔ ∃ x ∈ elt E D (v i), ev E D φ (Fin.cons x v) := by
  simp only [within,ev,Fin.cons_zero,Fin.cons_succ,elt,Set.mem_ofPred_eq,and_assoc]

def rel : {k : ℕ} → Fm k → {l : ℕ} → (Fin k → Fin l) → Fin l → Fm l
  | _, .eq i j, _, f, _ => .eq (f i) (f j)
  | _, .mem i j, _, f, _ => .mem (f i) (f j)
  | _, .neg p, _, f, b => .neg (rel p f b)
  | _, .both p q, _, f, b => .both (rel p f b) (rel q f b)
  | _, .ex p, _, f, b => within b (rel p (Fin.cons 0 (Fin.succ ∘ f)) b.succ)

theorem rel_bdd (φ : Fm n) (f : Fin n → Fin m) (b : Fin m) : Bounded (rel φ f b) := by
  induction φ generalizing m with
  | eq i j => exact Bounded.eq _ _
  | mem i j => exact Bounded.mem _ _
  | neg _ h => exact Bounded.neg (h _ _)
  | both _ _ h g => exact Bounded.both (h _ _) (g _ _)
  | ex _ h => exact Bounded.quant b (h _ _)

theorem rel_iff (φ : Fm n) (f : Fin n → Fin m) (b : Fin m) (v : Fin m → M) :
    ev E D (rel φ f b) v ↔ ev E (elt E D (v b)) φ (v ∘ f) := by
  induction φ generalizing m with
  | eq i j => rfl
  | mem i j => rfl
  | neg _ h => exact not_congr (h _ _ _)
  | both _ _ h g => exact and_congr (h _ _ _) (g _ _ _)
  | ex p h =>
    rw [rel,in_iff,ev]
    apply exists_congr
    intro x
    have comp : (Fin.cons x v) ∘ (Fin.cons 0 (Fin.succ ∘ f)) =
        Fin.cons x (v ∘ f) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [h,Fin.cons_succ,comp]

end OMA.S_mo_236234

namespace OMA.S_mo_236234

variable {M : Type} {E : M → M → Prop} {D : Set M} {m n : ℕ}

def transTest : Fm 1 := .neg (within 0 (within 0 (.neg (.mem 0 2))))

def checkSet (T : Sent) : Fm 1 :=
  .both transTest (.both (within 0 (.eq 0 0)) (rel T Fin.elim0 0))

theorem check_bdd (T : Sent) : Bounded (checkSet T) :=
  .both (.neg (.quant 0 (.quant 0 (.neg (.mem 0 2))))) (.both (.quant 0 (.eq 0 0))
    (rel_bdd _ _ _))

theorem trans_iff (a : M) :
    ev E D transTest (fun _ => a) ↔ ∀ x ∈ elt E D a, elt E D x ⊆ elt E D a := by
  rw [transTest,ev,in_iff]
  constructor
  · intro h x hx y hy
    refine ⟨hy.1,?_⟩
    by_contra bad
    refine h ⟨x,hx,(in_iff _ _ _).mpr ⟨y,hy,?_⟩⟩
    exact bad
  · rintro h ⟨x,hx,he⟩
    obtain ⟨y,hy,bad⟩ := (in_iff _ _ _).mp he
    exact bad (h _ hx hy).2

theorem check_iff (T : Sent) (a : M) :
    ev E D (checkSet T) (fun _ => a) ↔ Good E D T a := by
  have nil : ((fun _ : Fin 1 => a) ∘ (Fin.elim0 : Fin 0 → Fin 1)) =
      (Fin.elim0 : Fin 0 → M) := by funext i; exact Fin.elim0 i
  rw [checkSet,ev,trans_iff,ev,in_iff,rel_iff,nil]
  unfold Good Models Holds
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact ⟨fun ⟨x,hx,_⟩ => ⟨x,hx⟩,fun ⟨x,hx⟩ => ⟨x,hx,rfl⟩⟩

end OMA.S_mo_236234

namespace OMA.S_mo_236234

variable {M : Type} {E : M → M → Prop} {D : Set M} {m n : ℕ}

theorem same_cut {a x : M} (ht : ∀ y ∈ elt E D a, elt E D y ⊆ elt E D a)
    (hx : x ∈ elt E D a) :
    elt E (elt E D a) x = elt E D x := by
  ext z
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨ht x hx h,h.2⟩⟩

theorem lift_model {T : Sent} {a b : M} (ha : Good E D T a)
    (hb : b ∈ elt E D a) (h : Good E (elt E D a) T b) : Good E D T b := by
  unfold Good at h
  rw [same_cut ha.1 hb] at h
  refine ⟨fun x hx => ?_,h.2⟩
  rw [←same_cut ha.1 (ha.1 b hb hx)]
  exact h.1 x hx

theorem no_inside {T : Sent} (h : Models E D T) (reg : Regular E D) :
    ∃ B ⊆ D, Models E B T ∧ ¬Inside E B T := by
  by_cases inside : Inside E D T
  · obtain ⟨a,ha,sa,ga⟩ := inside
    by_cases inner : Inside E (elt E D a) T
    · obtain ⟨b,hb,_,gb⟩ := inner
      have seed := (check_iff T b).mpr (lift_model ga hb gb)
      obtain ⟨x,⟨hx,cx⟩,minimal⟩ := reg a ha sa (checkSet T) (check_bdd T) ⟨b,hb,seed⟩
      have gx := (check_iff T x).mp cx
      refine ⟨elt E D x,fun _ hy => hy.1,gx.2,?_⟩
      rintro ⟨y,hy,_,gy⟩
      exact minimal y ⟨ga.1 x hx hy,(check_iff T y).mpr (lift_model gx hy gy)⟩ hy.2
    · exact ⟨elt E D a,fun _ hx => hx.1,ga.2,inner⟩
  · exact ⟨D,Set.Subset.rfl,h,inside⟩

end OMA.S_mo_236234

namespace OMA.S_mo_236234

variable {M : Type} {E : M → M → Prop} {D : Set M} {m n : ℕ}

theorem imp_iff {p q : Sent} :
    Holds E D (imp p q) ↔ (Holds E D p → Holds E D q) := by
  simp [Holds,imp,ev]

theorem mp {p q : Sent} (h : Holds E D (imp p q)) (g : Holds E D p) :
    Holds E D q := imp_iff.mp h g

theorem box_obstruction {T : Sent} (model : Models E D T) (box : Sent → Sent)
    (g : Sent) (laws : Derivability T box g) : ¬Consequence T (box falsity).neg := by
  rintro consistency
  obtain ⟨necess,distrib,positive,forward,back⟩ := laws
  have taut : Consequence T (imp (box g).neg (imp (box g) falsity)) :=
    fun _ _ _ _ => imp_iff.mpr fun h => imp_iff.mpr fun k => False.elim (h k)
  have G : Consequence T g := by
    intro U R A mod
    apply mp (back U R A mod)
    change ¬Holds R A (box g)
    intro bg
    have bng := mp (mp (distrib _ _ U R A mod) (necess _ forward U R A mod)) bg
    have bbf := mp (mp (distrib _ _ U R A mod) (necess _ taut U R A mod)) bng
    have bbg := mp (positive _ U R A mod) bg
    exact consistency U R A mod (mp (mp (distrib _ _ U R A mod) bbf) bbg)
  exact mp (forward M E D model) (G M E D model) (necess _ G M E D model)

end OMA.S_mo_236234

namespace OMA.S_mo_236234

open Order

variable {P N : Type} [Preorder P] {a : Atomic P N} {G : Ideal P} {n : ℕ}

def nameSetoid (a : Atomic P N) (G : Ideal P) : Setoid N where
  r x y := ∃ p ∈ G, a.eqAt p x y
  iseqv := by
    refine ⟨fun x => ?_,?_,?_⟩
    · obtain ⟨p,hp⟩ := G.nonempty
      exact ⟨p,hp,(a.equiv p).refl x⟩
    · rintro x y ⟨p,hp,e⟩
      exact ⟨p,hp,(a.equiv p).symm e⟩
    · rintro x y z ⟨p,hp,e⟩ ⟨q,hq,f⟩
      obtain ⟨r,hr,u,v⟩ := G.directed _ hp _ hq
      exact ⟨r,hr,(a.equiv r).trans (a.monoEq u e) (a.monoEq v f)⟩

theorem transport {x x' y y' : N} (hx : (nameSetoid a G).r x x')
    (hy : (nameSetoid a G).r y y') (h : ∃ p ∈ G, a.memAt p x y) :
    ∃ p ∈ G, a.memAt p x' y' := by
  obtain ⟨p,hp,e⟩ := hx
  obtain ⟨q,hq,f⟩ := hy
  obtain ⟨r,hr,m⟩ := h
  obtain ⟨s,hs,ps,qs⟩ := G.directed _ hp _ hq
  obtain ⟨t,ht,st,rt⟩ := G.directed _ hs _ hr
  exact ⟨t,ht,a.congr (a.monoEq (le_trans ps st) e) (a.monoEq (le_trans qs st) f)
    (a.monoMem rt m)⟩

abbrev Extension (a : Atomic P N) (G : Ideal P) := Quotient (nameSetoid a G)

def val (a : Atomic P N) (G : Ideal P) := Quotient.mk (nameSetoid a G)

def member (a : Atomic P N) (G : Ideal P) : Extension a G → Extension a G → Prop :=
  Quotient.lift₂ (fun x y => ∃ p ∈ G, a.memAt p x y) fun _ _ _ _ hx hy =>
    propext ⟨transport (a := a) (G := G) hx hy,
      transport ((nameSetoid a G).symm hx) ((nameSetoid a G).symm hy)⟩

theorem stronger (φ : Fm n) (v : Fin n → N) {p q : P}
    (h : p ≤ q) (hp : Forces a φ v p) : Forces a φ v q := by
  induction φ with
  | eq i j => exact a.monoEq h hp
  | mem i j => exact a.monoMem h hp
  | neg φ _ => exact fun r hr => hp r (le_trans h hr)
  | both _ _ ih jh => exact ⟨ih v hp.1,jh v hp.2⟩
  | ex φ _ => exact fun r hr => hp r (le_trans h hr)

end OMA.S_mo_236234

namespace OMA.S_mo_236234

open Order

variable {P N : Type} [Preorder P] {a : Atomic P N} {G : Ideal P} {n : ℕ}

def decideSet (R : P → Prop) : Cofinal P where
  carrier := {p | R p ∨ ∀ q ≥ p, ¬R q}
  isCofinal := by
    intro p
    by_cases h : ∃ q ≥ p, R q
    · obtain ⟨q,hq,r⟩ := h
      exact ⟨q,Or.inl r,hq⟩
    · exact ⟨p,Or.inr (fun q hq r => h ⟨q,hq,r⟩),le_rfl⟩

def Decides (G : Ideal P) (R : P → Prop) :=
  ∃ p ∈ G, R p ∨ ∀ q ≥ p, ¬R q

def Ready (a : Atomic P N) (G : Ideal P) :=
  (∀ (k : ℕ) (φ : Fm k) (v : Fin k → N), Decides G (Forces a φ v)) ∧
  ∀ (k : ℕ) (φ : Fm (k+1)) (v : Fin k → N),
    Decides G (fun p => ∃ x, Forces a φ (Fin.cons x v) p)

abbrev Tasks (N : Type) := ℕ ⊕ (Σ k, Fm k × (Fin k → N)) ⊕ (Σ k, Fm (k+1) × (Fin k → N))

def job (a : Atomic P N) (d : ℕ → Cofinal P) : Tasks N → Cofinal P
  | .inl i => d i
  | .inr (.inl ⟨_,φ,v⟩) => decideSet (Forces a φ v)
  | .inr (.inr ⟨_,φ,v⟩) => decideSet (fun p => ∃ x, Forces a φ (Fin.cons x v) p)

theorem build_ideal [Countable N] (a : Atomic P N) (p : P) (d : ℕ → Cofinal P) :
    ∃ G : Ideal P, p ∈ G ∧ (∀ i, ∃ q ∈ G, q ∈ d i) ∧ Ready a G := by
  let _ := Encodable.ofCountable (Tasks N)
  let G := idealOfCofinals p (job a d)
  have meet (i : Tasks N) : ∃ q ∈ G, q ∈ job a d i := by
    obtain ⟨q,hq,qg⟩ := cofinal_meets_idealOfCofinals p (job a d) i
    exact ⟨q,qg,hq⟩
  exact ⟨G,mem_idealOfCofinals p (job a d),fun i => meet (.inl i),
    fun k φ v => meet (.inr (.inl ⟨k,φ,v⟩)),fun k φ v => meet (.inr (.inr ⟨k,φ,v⟩))⟩

end OMA.S_mo_236234

namespace OMA.S_mo_236234

open Order

variable {P N : Type} [Preorder P] {a : Atomic P N} {G : Ideal P} {n : ℕ}

theorem push_cons (a : Atomic P N) (G : Ideal P) (x : N) (v : Fin n → N) :
    Fin.cons (val a G x) (val a G ∘ v) = val a G ∘ Fin.cons x v := by
  funext i
  cases i using Fin.cases <;> simp

theorem truth (ready : Ready a G) (φ : Fm n) (v : Fin n → N) :
    ev (member a G) Set.univ φ (val a G ∘ v) ↔ ∃ p ∈ G, Forces a φ v p := by
  induction φ with
  | eq i j => exact Quotient.eq
  | mem i j => rfl
  | both φ ψ ih jh =>
    rw [ev,ih,jh]
    constructor
    · rintro ⟨⟨p,hp,f⟩,⟨q,hq,g⟩⟩
      obtain ⟨r,hr,u,w⟩ := G.directed _ hp _ hq
      exact ⟨r,hr,stronger _ v u f,stronger _ v w g⟩
    · rintro ⟨p,hp,f,g⟩
      exact ⟨⟨p,hp,f⟩,⟨p,hp,g⟩⟩
  | neg φ ih =>
    rw [ev,ih]
    constructor
    · intro nope
      obtain ⟨p,hp,h|h⟩ := ready.1 _ φ v
      · exact (nope ⟨p,hp,h⟩).elim
      · exact ⟨p,hp,h⟩
    · rintro ⟨p,hp,h⟩ ⟨q,hq,f⟩
      obtain ⟨r,_,u,w⟩ := G.directed _ hp _ hq
      exact h r u (stronger φ v w f)
  | ex φ ih =>
    rw [ev]
    constructor
    · rintro ⟨z,_,hz⟩
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
      change ev (member a G) Set.univ φ (Fin.cons (val a G x) (val a G ∘ v)) at hz
      rw [push_cons,ih] at hz
      obtain ⟨p,hp,f⟩ := hz
      exact ⟨p,hp,fun q hq => ⟨q,le_rfl,x,stronger φ _ hq f⟩⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨q,hq,⟨x,f⟩|no⟩ := ready.2 _ φ v
      · refine ⟨val a G x,Set.mem_univ _,?_⟩
        rw [push_cons,ih]
        exact ⟨q,hq,f⟩
      · obtain ⟨r,_,u,w⟩ := G.directed _ hp _ hq
        obtain ⟨s,hs,y,f⟩ := h r u
        exact (no s (le_trans w hs) ⟨y,f⟩).elim

theorem quotient_model [Nonempty N] (ready : Ready a G) (T : Sent) {p : P} (hp : p ∈ G)
    (h : Forces a T Fin.elim0 p) : Result a G T := by
  have nil : val a G ∘ (Fin.elim0 : Fin 0 → N) =
      (Fin.elim0 : Fin 0 → Extension a G) := by funext i; exact Fin.elim0 i
  have t := (truth ready T Fin.elim0).mpr ⟨p,hp,h⟩
  rw [nil] at t
  obtain ⟨x⟩ := (inferInstance : Nonempty N)
  exact ⟨Extension a G,member a G,val a G,Quotient.mk_surjective,
    fun _ _ => Quotient.eq,fun _ _ => Iff.rfl,⟨val a G x,Set.mem_univ _⟩,t⟩

end OMA.S_mo_236234

open OMA.S_mo_236234

theorem OMA.solution : type_of% @OMA.S_mo_236234.main := by
  refine ⟨fun _ _ _ _ => no_inside,fun _ _ _ _ => box_obstruction,?_⟩
  intro P N po ne ct a p T h d
  obtain ⟨G,hp,hd,r⟩ := build_ideal a p d
  exact ⟨G,hp,hd,quotient_model r T hp h⟩
