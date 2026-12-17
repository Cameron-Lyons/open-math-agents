import OMAStatements.S_mo_491111

namespace OMA.S_mo_491111

variable {X Y Z : Type} {G H J : Table}

theorem Same.symm (h : Same X Y) : Same Y X := h.elim fun e => ⟨e.symm⟩
theorem Same.trans (h : Same X Y) (g : Same Y Z) : Same X Z :=
  h.elim fun e => g.elim fun f => ⟨e.trans f⟩
theorem Same.finite (h : Same X Y) (b : Small Y) : Small X :=
  b.elim fun n hn => ⟨n,h.trans hn⟩

theorem bijSame (uc : UniqueValues) (f : X → Y) (inj : Function.Injective f)
    (onto : Function.Surjective f) : Same X Y := by
  obtain ⟨g,hg⟩ := uc Y X (fun y x => f x = y) (fun y => by
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x,hx,fun z hz => inj (hz.trans hx.symm)⟩)
  exact ⟨⟨f,g,fun x => inj (hg (f x)),hg⟩⟩

theorem logic_em (dec : Logic) (p : Prop) : p ∨ ¬p := by
  cases dec p with
  | isTrue h => exact Or.inl h
  | isFalse h => exact Or.inr h

private theorem trim (dec : Logic) (l : List X) :
    ∃ m : List X, m.Nodup ∧ ∀ x, x ∈ l → x ∈ m := by
  induction l with
  | nil => exact ⟨[],List.nodup_nil,fun _ h => h⟩
  | cons x xs ih =>
    obtain ⟨m,nd,hm⟩ := ih
    rcases logic_em dec (x ∈ m) with hx|no
    · refine ⟨m,nd,?_⟩
      intro y hy
      exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx) (hm y)
    · refine ⟨x::m,List.nodup_cons.mpr ⟨no,nd⟩,?_⟩
      exact fun y hy => List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (hm y))

theorem outside (dec : Logic) (uc : UniqueValues) (inf : ¬ Small X) (l : List X) :
    ∃ x : X, x ∉ l := by
  rcases logic_em dec (∃ x, x ∉ l) with ex|no
  · exact ex
  apply False.elim
  apply inf
  obtain ⟨m,nd,hm⟩ := trim dec l
  refine ⟨m.length,(bijSame uc m.get (fun _ _ e => nd.get_inj_iff.mp e) ?_).symm⟩
  exact fun y => List.mem_iff_get.mp
    (hm y ((logic_em dec (y ∈ l)).resolve_right (fun h => no ⟨y,h⟩)))

def Iso.refl (G : Table) : Iso G G := ⟨Equiv.refl _,rfl,fun _ _ => rfl⟩

def Iso.comp (e : Iso G H) (f : Iso H J) : Iso G J where
  iso := e.iso.trans f.iso
  unit := (congrArg f.iso e.unit).trans f.unit
  op x y := (congrArg f.iso (e.op x y)).trans (f.op _ _)

def Iso.rev (e : Iso G H) : Iso H G where
  iso := e.iso.symm
  unit := e.iso.injective ((e.iso.apply_symm_apply H.unit).trans e.unit.symm)
  op x y := by
    apply e.iso.injective
    rw [e.iso.apply_symm_apply,e.op,e.iso.apply_symm_apply,e.iso.apply_symm_apply]

def send (e : X ≃ Y) (p : Equiv.Perm X) : Equiv.Perm Y :=
  (e.symm.trans p).trans e

theorem sendBack (e : X ≃ Y) (p : Equiv.Perm X) : send e.symm (send e p) = p := by
  apply Equiv.Perm.ext
  intro x
  change e.symm (e (p (e.symm (e x)))) = p x
  rw [e.symm_apply_apply,e.symm_apply_apply]

def fullIso (e : X ≃ Y) : Iso (full X) (full Y) where
  iso := ⟨send e,send e.symm,sendBack e,sendBack e.symm⟩
  unit := Equiv.Perm.ext (fun y => e.apply_symm_apply y)
  op p q := by
    change Equiv.Perm X at p q
    change send e (p * q : Equiv.Perm X) = send e p * send e q
    apply Equiv.Perm.ext
    intro y
    change e (p (q (e.symm y))) = e (p (e.symm (e (q (e.symm y)))))
    rw [e.symm_apply_apply]

end OMA.S_mo_491111

namespace OMA.S_mo_491111

def cross (G : Table) (p q : G.D) := G.op p q ≠ G.op q p
def touch (G : Table) (p q : G.D) := p = q ∨ cross G p q

def edge (G : Table) (p : G.D) :=
  p ≠ G.unit ∧ G.op p p = G.unit ∧
  ∀ u q, G.op u p = G.op q u →
    G.op p q = G.op q p ∨ G.op (G.op p q) p = G.op (G.op q p) q

def incident (G : Table) (p q : G.D) : Set G.D :=
  {t | edge G t ∧ touch G p t ∧ touch G q t ∧ t ≠ G.op (G.op p q) p}

def vertex (G : Table) (S : Set G.D) :=
  ∃ p q, edge G p ∧ edge G q ∧ cross G p q ∧ S = incident G p q

abbrev Points (G : Table) := {S : Set G.D // vertex G S}

variable {G H : Table}

theorem Iso.edge_fwd (e : Iso G H) {p} (hp : edge G p) : edge H (e.iso p) := by
  refine ⟨fun eq => hp.1 (e.iso.injective (eq.trans e.unit.symm)),?_,?_⟩
  · rw [← e.op,hp.2.1,e.unit]
  intro a b
  obtain ⟨u,rfl⟩ := e.iso.surjective a
  obtain ⟨q,rfl⟩ := e.iso.surjective b
  rw [← e.op,← e.op,← e.op,← e.op,← e.op,← e.op]
  intro h
  exact (hp.2.2 u q (e.iso.injective h)).imp (congrArg e.iso) (congrArg e.iso)

theorem Iso.edge_iff (e : Iso G H) (p) : edge H (e.iso p) ↔ edge G p := by
  constructor
  · intro h
    have k : edge G (e.iso.symm (e.iso p)) := e.rev.edge_fwd h
    rwa [e.iso.symm_apply_apply] at k
  · exact e.edge_fwd

theorem Iso.cross_iff (e : Iso G H) (p q) : cross H (e.iso p) (e.iso q) ↔ cross G p q := by
  unfold cross
  rw [← e.op,← e.op,ne_eq,e.iso.injective.eq_iff]

theorem Iso.touch_iff (e : Iso G H) (p q) : touch H (e.iso p) (e.iso q) ↔ touch G p q := by
  unfold touch
  rw [e.iso.injective.eq_iff,e.cross_iff]

def Iso.relabel (e : Iso G H) (S : Points G) : Points H :=
  ⟨{t | e.iso.symm t ∈ S.val},by
    obtain ⟨p,q,hp,hq,hc,hs⟩ := S.property
    refine ⟨e.iso p,e.iso q,e.edge_fwd hp,e.edge_fwd hq,(e.cross_iff p q).mpr hc,?_⟩
    apply Set.ext
    intro t
    obtain ⟨u,rfl⟩ := e.iso.surjective t
    change e.iso.symm (e.iso u) ∈ S.val ↔ _
    rw [e.iso.symm_apply_apply,hs]
    change (edge G u ∧ touch G p u ∧ touch G q u ∧ u ≠ G.op (G.op p q) p) ↔
      (edge H (e.iso u) ∧ touch H (e.iso p) (e.iso u) ∧ touch H (e.iso q) (e.iso u) ∧
        e.iso u ≠ H.op (H.op (e.iso p) (e.iso q)) (e.iso p))
    rw [e.edge_iff,e.touch_iff,e.touch_iff,← e.op,← e.op,ne_eq,ne_eq,e.iso.injective.eq_iff]⟩

theorem Iso.undo (e : Iso G H) (S : Points G) : e.rev.relabel (e.relabel S) = S := by
  apply Subtype.ext
  apply Set.ext
  intro t
  change e.iso.symm (e.iso t) ∈ S.val ↔ t ∈ S.val
  rw [e.iso.symm_apply_apply]

theorem Iso.points (e : Iso G H) : Same (Points G) (Points H) :=
  ⟨⟨e.relabel,e.rev.relabel,e.undo,e.rev.undo⟩⟩

end OMA.S_mo_491111

namespace OMA.S_mo_491111

open Equiv

variable {X : Type} [DecidableEq X] {a b c d x y z : X}

def raw (a b z : X) := if z = a then b else if z = b then a else z

theorem rawL (a b : X) : raw a b a = b := if_pos rfl

theorem rawR (a b : X) : raw a b b = a := by
  unfold raw
  split
  · assumption
  · exact if_pos rfl

theorem rawTwice (a b z : X) : raw a b (raw a b z) = z := by
  by_cases ha : z = a
  · subst z
    rw [rawL,rawR]
  by_cases hb : z = b
  · subst z
    rw [rawR,rawL]
  have h : raw a b z = z := (if_neg ha).trans (if_neg hb)
  rw [h,h]

def sw (a b : X) : Perm X := ⟨raw a b,raw a b,rawTwice a b,rawTwice a b⟩

theorem swL (a b : X) : sw a b a = b := rawL a b
theorem swR (a b : X) : sw a b b = a := rawR a b
theorem away (ha : z ≠ a) (hb : z ≠ b) : sw a b z = z := (if_neg ha).trans (if_neg hb)

theorem swRev (a b : X) : sw a b = sw b a := by
  apply Perm.ext
  intro z
  by_cases ha : z = a
  · subst z
    rw [swL,swR]
  by_cases hb : z = b
  · subst z
    rw [swR,swL]
  rw [away ha hb,away hb ha]

theorem twice (a b : X) : sw a b * sw a b = 1 := Perm.ext (rawTwice a b)

theorem nontriv (hab : a ≠ b) : sw a b ≠ 1 := by
  intro h
  have e : sw a b a = a := DFunLike.congr_fun h a
  exact hab (e.symm.trans (swL a b))

theorem moved (h : sw a b z ≠ z) : z = a ∨ z = b := by
  by_cases ha : z = a
  · exact Or.inl ha
  by_cases hb : z = b
  · exact Or.inr hb
  exact (h (away ha hb)).elim

theorem moveSwap (f : Perm X) (x y : X) :
    f * sw x y = sw (f x) (f y) * f := by
  apply Perm.ext
  intro z
  rw [Perm.mul_apply,Perm.mul_apply]
  by_cases hx : z = x
  · subst z
    rw [swL,swL]
  by_cases hy : z = y
  · subst z
    rw [swR,swR]
  rw [away hx hy,away (fun e => hx (f.injective e)) (fun e => hy (f.injective e))]

theorem outer (x a b : X) (nb : b ≠ x) (na : b ≠ a) :
    sw x a * sw x b * sw x a = sw a b := by
  rw [moveSwap (sw x a) x b,swL,away nb na]
  apply Perm.ext
  intro i
  exact congrArg (sw a b) (rawTwice x a i)

theorem commonCross (hx : a ≠ x) (hy : b ≠ x) (ne : a ≠ b) :
    cross (full X) (sw x a) (sw x b) := by
  intro h
  have eq : (sw x a * sw x b) x = (sw x b * sw x a) x := DFunLike.congr_fun
    (show sw x a * sw x b = sw x b * sw x a from h) x
  rw [Perm.mul_apply,Perm.mul_apply,swL,swL,away hy ne.symm,away hx ne] at eq
  exact ne eq.symm

theorem disjointCommute (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) :
    sw a b * sw c d = sw c d * sw a b := by
  rw [moveSwap,away ca cb,away da db]

theorem align (ab : a ≠ b) (cd : c ≠ d)
    (h : cross (full X) (sw a b) (sw c d)) :
    ∃ x y z : X, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ sw a b = sw x y ∧ sw c d = sw x z := by
  have differ {u v t : X} (e : sw a b = sw u v) (f : sw c d = sw u t) : v ≠ t := by
    intro eq
    subst t
    rw [e,f] at h
    exact h rfl
  by_cases ca : c = a
  · subst c
    exact ⟨a,b,d,ab.symm,cd.symm,differ rfl rfl,rfl,rfl⟩
  by_cases cb : c = b
  · subst c
    exact ⟨b,a,d,ab,cd.symm,differ (swRev a b) rfl,swRev a b,rfl⟩
  by_cases da : d = a
  · subst d
    exact ⟨a,b,c,ab.symm,cd,differ rfl (swRev c a),rfl,swRev c a⟩
  by_cases db : d = b
  · subst d
    exact ⟨b,a,c,ab,cd,differ (swRev a b) (swRev c b),swRev a b,swRev c b⟩
  exact (h (disjointCommute ca cb da db)).elim

end OMA.S_mo_491111

namespace OMA.S_mo_491111

open Equiv
variable {X : Type} [DecidableEq X]

theorem swEdge (dec : Logic) {a b : X} (ab : a ≠ b) : edge (full X) (sw a b) := by
  refine ⟨nontriv ab,twice a b,?_⟩
  intro u q
  change Perm X at u q
  change u * sw a b = q * u → sw a b * q = q * sw a b ∨
    sw a b * q * sw a b = q * sw a b * q
  intro h
  have eq : q = sw (u a) (u b) := by
    apply Perm.ext
    intro z
    obtain ⟨x,rfl⟩ := u.surjective z
    exact DFunLike.congr_fun (h.symm.trans (moveSwap u a b)) x
  subst q
  rcases logic_em dec (sw a b * sw (u a) (u b) = sw (u a) (u b) * sw a b) with e|ne
  · exact Or.inl e
  obtain ⟨x,y,z,hy,hz,diff,ep,eq⟩ := align ab (fun e => ab (u.injective e)) ne
  right
  rw [ep,eq,outer x y z hz diff.symm,outer x z y hy diff,swRev y z]

/-- A five-cycle, assembled using four swaps. -/
def cycle (b c d e g : X) := sw b g * (sw b e * (sw b d * sw b c))

theorem cycleActs {b c d e g : X} (cb : c ≠ b) (db : d ≠ b) (dc : d ≠ c)
    (eb : e ≠ b) (ec : e ≠ c) (ed : e ≠ d)
    (gb : g ≠ b) (gc : g ≠ c) (gd : g ≠ d) (ge : g ≠ e) :
    let f := cycle b c d e g
    f b = c ∧ f c = d ∧ f d = e ∧ f g = b ∧
    ∀ x, x ≠ b → x ≠ c → x ≠ d → x ≠ e → x ≠ g → f x = x := by
  dsimp only [cycle]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Perm.mul_apply,Perm.mul_apply,Perm.mul_apply,swL,
      away cb dc.symm,away cb ec.symm,away cb gc.symm]
  · rw [Perm.mul_apply,Perm.mul_apply,Perm.mul_apply,swR,swL,away db ed.symm,away db gd.symm]
  · rw [Perm.mul_apply,Perm.mul_apply,Perm.mul_apply,away db dc,swR,swL,away eb ge.symm]
  · rw [Perm.mul_apply,Perm.mul_apply,Perm.mul_apply,away gb gc,away gb gd,away gb ge,swR]
  · intro x xb xc xd xe xg
    rw [Perm.mul_apply,Perm.mul_apply,Perm.mul_apply,away xb xc,away xb xd,away xb xe,away xb xg]

/-- A second disjoint two-cycle leads to a conjugate with which the
involution neither commutes nor satisfies the braid relation. -/
theorem forbidTwo (dec : Logic) (uc : UniqueValues) (inf : ¬ Small X)
    {p : Perm X} (hp : edge (full X) p) {a b c d : X}
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (cd : c ≠ d)
    (pa : p a = b) (pc : p c = d) : False := by
  have inv (x : X) : p (p x) = x := DFunLike.congr_fun (show p * p = 1 from hp.2.1) x
  have pb : p b = a := by rw [← pa,inv]
  have pd : p d = c := by rw [← pc,inv]
  have da : d ≠ a := fun h => cb (pd.symm.trans ((congrArg p h).trans pa))
  have db : d ≠ b := fun h => ca (pd.symm.trans ((congrArg p h).trans pb))
  obtain ⟨e,he⟩ := outside dec uc inf [a,b,c,d]
  obtain ⟨g,hg⟩ := outside dec uc inf [a,b,c,d,e,p e]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at he hg
  obtain ⟨ea,eb,ec,ed⟩ := he
  obtain ⟨ga,gb,gc,gd,ge,gf⟩ := hg
  let u := cycle b c d e g
  obtain ⟨ub,uc',ud,ug,other⟩ := cycleActs cb db cd.symm eb ec ed gb gc gd ge
  have ua : u a = a := other a ab ca.symm da.symm (Ne.symm ea) (Ne.symm ga)
  let q := send u p
  have conj (x) : q (u x) = u (p x) := congrArg u (congrArg p (u.symm_apply_apply x))
  have qa : q a = c := by rw [← ua,conj,pa];exact ub
  have qb : q b = u (p g) := by rw [← show u g = b from ug,conj]
  have qd : q d = e := by rw [← show u c = d from uc',conj,pc];exact ud
  have notC : p g ≠ c := fun eq => gd (p.injective (eq.trans pd.symm))
  have qbd : q b ≠ d := by
    rw [qb]
    exact fun eq => notC (u.injective (eq.trans uc'.symm))
  have qbf : q b ≠ p e := by
    rw [qb]
    by_cases gg : p g = g
    · rw [gg,show u g = b from ug]
      exact fun eq => ea (p.injective (eq.symm.trans pa.symm))
    have notB : p g ≠ b := fun eq => ga (p.injective (eq.trans pa.symm))
    have notD : p g ≠ d := fun eq => gc (p.injective (eq.trans pc.symm))
    have notE : p g ≠ e := fun eq => gf (p.injective (eq.trans (inv e).symm))
    rw [show u (p g) = p g from other _ notB notC notD notE gg]
    exact fun eq => ge (p.injective eq)
  have rel : u * p = q * u := Perm.ext (fun z => (conj z).symm)
  rcases hp.2.2 u q rel with comm|braid
  · have h : p (q a) = q (p a) := DFunLike.congr_fun (show p * q = q * p from comm) a
    rw [qa,pc,pa] at h
    exact qbd h.symm
  · have h : p (q (p a)) = q (p (q a)) :=
      DFunLike.congr_fun (show p * q * p = q * p * q from braid) a
    rw [pa,qa,pc,qd] at h
    exact qbf ((inv (q b)).symm.trans (congrArg p h))

theorem isolate (dec : Logic) (uc : UniqueValues) (inf : ¬ Small X)
    {p : Perm X} (hp : edge (full X) p) :
    ∃ a b : X, a ≠ b ∧ p = sw a b := by
  have move : ∃ a : X, p a ≠ a := by
    rcases logic_em dec (∃ a : X, p a ≠ a) with ex|no
    · exact ex
    exact (hp.1 (show p = 1 from Perm.ext (fun a =>
      (logic_em dec (p a = a)).resolve_right (fun hn => no ⟨a,hn⟩)))).elim
  obtain ⟨a,ha⟩ := move
  refine ⟨a,p a,ha.symm,?_⟩
  apply Perm.ext
  intro c
  by_cases ca : c = a
  · subst c
    exact (swL _ _).symm
  by_cases cb : c = p a
  · subst c
    rw [swR]
    exact DFunLike.congr_fun (show p * p = 1 from hp.2.1) a
  rw [away ca cb]
  rcases logic_em dec (p c = c) with eq|ne
  · exact eq
  · exact (forbidTwo dec uc inf hp ha.symm ca cb (Ne.symm ne) rfl rfl).elim

end OMA.S_mo_491111

namespace OMA.S_mo_491111

open Equiv
variable {X : Type}

section
variable [DecidableEq X]

private theorem atMoved (dec : Logic) (uc : UniqueValues) (inf : ¬ Small X)
    {t : Perm X} (ht : edge (full X) t) {x : X} (h : t x ≠ x) :
    ∃ a : X, a ≠ x ∧ t = sw x a := by
  obtain ⟨u,v,uv,rfl⟩ := isolate dec uc inf ht
  rcases moved h with rfl|rfl
  · exact ⟨_,uv.symm,rfl⟩
  · exact ⟨_,uv,swRev _ _⟩

private theorem mustMove {x a : X} (ax : a ≠ x) (t : Perm X)
    (h : touch (full X) (sw x a) t) (fix : t x = x) : t a ≠ a := by
  intro he
  rcases h with eq|ne
  · change sw x a = t at eq
    rw [← eq,swL] at fix
    exact ax fix
  · apply ne
    change sw x a * t = t * sw x a
    rw [moveSwap t,fix,he]

private theorem doesTouch (dec : Logic) (uc : UniqueValues) (inf : ¬ Small X)
    {t : Perm X} (ht : edge (full X) t) {x a : X} (ax : a ≠ x) (h : t x ≠ x) :
    touch (full X) (sw x a) t := by
  obtain ⟨z,hz,rfl⟩ := atMoved dec uc inf ht h
  by_cases az : a = z
  · exact Or.inl (congrArg (sw x) az)
  · exact Or.inr (commonCross ax hz az)

def star (x : X) : Set (Perm X) := {t | edge (full X) t ∧ t x ≠ x}

/-- Of the swaps meeting both xy and xz, remove only the third
side yz. The remainder is precisely the star at x. -/
theorem recover (dec : Logic) (uc : UniqueValues) (inf : ¬ Small X)
    {x y z : X} (hy : y ≠ x) (hz : z ≠ x) (ne : y ≠ z) :
    incident (full X) (sw x y) (sw x z) = star x := by
  apply Set.ext
  intro t
  change Perm X at t
  change (edge (full X) t ∧ touch (full X) (sw x y) t ∧ touch (full X) (sw x z) t ∧
    t ≠ sw x y * sw x z * sw x y) ↔ edge (full X) t ∧ t x ≠ x
  rw [outer x y z hz ne.symm]
  constructor
  · rintro ⟨ht,ty,tz,no⟩
    refine ⟨ht,?_⟩
    intro fix
    have my := mustMove hy _ ty fix
    have mz := mustMove hz _ tz fix
    obtain ⟨u,_,hu⟩ := atMoved dec uc inf ht my
    rw [hu] at mz
    have eu := (moved mz).resolve_left ne.symm
    exact no (hu.trans (congrArg (sw y) eu.symm))
  · rintro ⟨ht,h⟩
    refine ⟨ht,doesTouch dec uc inf ht hy h,doesTouch dec uc inf ht hz h,?_⟩
    intro eq
    rw [eq] at h
    exact h (away hy.symm hz.symm)

end

theorem fullPoints (dec : Logic) (uc : UniqueValues) (inf : ¬ Small X) :
    Same X (Points (full X)) := by
  let _ : DecidableEq X := fun x y => dec (x = y)
  have valid (x : X) : vertex (full X) (star x) := by
    obtain ⟨y,hy⟩ := outside dec uc inf [x]
    obtain ⟨z,hz⟩ := outside dec uc inf [x,y]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hy hz
    have ne : y ≠ z := Ne.symm hz.2
    exact ⟨sw x y,sw x z,swEdge dec (Ne.symm hy),swEdge dec (Ne.symm hz.1),
      commonCross hy hz.1 ne,(recover dec uc inf hy hz.1 ne).symm⟩
  let f (x : X) : Points (full X) := ⟨star x,valid x⟩
  apply bijSame uc f
  · intro x y eq
    by_cases he : x = y
    · exact he
    obtain ⟨z,hz⟩ := outside dec uc inf [x,y]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hz
    have m : sw x z ∈ star x :=
      ⟨swEdge dec (Ne.symm hz.1),fun h => hz.1 ((swL x z).symm.trans h)⟩
    have n : sw x z ∈ star y := show sw x z ∈ (f y).val from eq ▸
      (show sw x z ∈ (f x).val from m)
    exact (n.2 (away (Ne.symm he) (Ne.symm hz.2))).elim
  · intro S
    obtain ⟨p,q,hp,hq,hc,eq⟩ := S.property
    obtain ⟨a,b,ab,h1⟩ := isolate dec uc inf hp
    obtain ⟨c,d,cd,h2⟩ := isolate dec uc inf hq
    change Perm X at p q
    subst p q
    obtain ⟨x,y,z,hy,hz,ne,e1,e2⟩ := align ab cd hc
    rw [e1,e2,recover dec uc inf hy hz ne] at eq
    exact ⟨x,Subtype.ext eq.symm⟩

end OMA.S_mo_491111

namespace OMA.S_mo_491111

theorem chooseGroups (dec : Logic) (uc : UniqueValues) (rep : Representatives) : GroupChoice := by
  obtain ⟨R,hR,eq⟩ := rep
  refine ⟨fun G => full (R (Points G)),?_,?_⟩
  · rintro G ⟨X,inf,⟨e⟩⟩
    have same := ((fullPoints dec uc inf).trans e.points).trans (hR _)
    obtain ⟨f⟩ := same
    exact ⟨e.rev.comp (fullIso f)⟩
  · rintro G H _ _ ⟨e⟩
    exact congrArg full (eq _ _ e.points)

private def modelSet (dec : Logic) (R : Table → Table) (X : Type) : Type :=
  let _ : Decidable (Small X) := dec _
  let _ : DecidablePred (fun n => Same X (Fin n)) := fun _ => dec _
  if h : Small X then Fin (Nat.find h) else Points (R (full X))

theorem chooseSets (dec : Logic) (uc : UniqueValues) (sel : GroupChoice) : Representatives := by
  obtain ⟨R,hR,eq⟩ := sel
  have valid (X : Type) (h : ¬ Small X) : Symmetric (full X) := ⟨X,h,⟨Iso.refl _⟩⟩
  have sm (X : Type) (h : Small X) :
      ∃ n, modelSet dec R X = Fin n ∧ Same X (Fin n) ∧ ∀ m, Same X (Fin m) → n ≤ m := by
    unfold modelSet
    dsimp only
    rw [dif_pos h]
    let _ : DecidablePred (fun n => Same X (Fin n)) := fun _ => dec _
    exact ⟨_,rfl,Nat.find_spec h,fun _ hm => Nat.find_min' h hm⟩
  have big (X : Type) (h : ¬ Small X) : modelSet dec R X = Points (R (full X)) := by
    unfold modelSet
    dsimp only
    exact dif_neg h
  refine ⟨modelSet dec R,?_,?_⟩
  · intro X
    rcases logic_em dec (Small X) with h|h
    · obtain ⟨n,e,s,_⟩ := sm X h
      rwa [e]
    obtain ⟨f⟩ := hR _ (valid X h)
    rw [big X h]
    exact (fullPoints dec uc h).trans f.points
  · intro X Y same
    rcases logic_em dec (Small X) with h|h
    · obtain ⟨n,ex,sx,mx⟩ := sm X h
      obtain ⟨m,ey,sy,my⟩ := sm Y (same.symm.finite h)
      have he := Nat.le_antisymm (mx _ (same.trans sy)) (my _ (same.symm.trans sx))
      rw [ex,ey,he]
    have hy : ¬ Small Y := fun b => h (same.finite b)
    obtain ⟨f⟩ := same
    rw [big X h,big Y hy,eq _ _ (valid X h) (valid Y hy) ⟨fullIso f⟩]

end OMA.S_mo_491111

open OMA.S_mo_491111

theorem OMA.solution : type_of% @OMA.S_mo_491111.main := by
  intro dec uc
  exact ⟨chooseGroups dec uc,chooseSets dec uc⟩
