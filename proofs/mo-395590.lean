import OMAStatements.S_mo_395590
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Filter.Germ.Basic

/-!
# A diagonal type and a coheir construction

For definable Morley sequences, remove the finite support of a
putative code one variable at a time, retaining a free numeral
argument. This makes its standard trace definable, which is
incompatible with one computable diagonal type.

For the positive answer build an ultrapower with the prescribed
finite joint distributions. In each central interval the leftmost
new point will supply a table and the rightmost new point a cutoff.
Use one nonprincipal ultrafilter coding answers for all the finite
requests. The proof checks transfer, agreement on overlapping
intervals, definability of the candidate in the hull and realization
of the whole type over arbitrary finite tuples from the hull.
-/

namespace OMA.S_mo_395590

open Encodable (encode)
open Nat.Partrec (Code)

theorem tmInj : Function.Injective Tm.code := by
  intro s
  induction s <;> intro t h <;> cases t <;>
    simp only [Tm.code,Nat.pair_eq_pair] at h <;> simp at h <;> grind

theorem fmInj : Function.Injective Fm.code := by
  intro p
  induction p <;> intro q h <;> cases q <;>
    simp only [Fm.code,Nat.pair_eq_pair,tmInj.eq_iff] at h <;> simp at h <;> grind

instance : Countable Fm := fmInj.countable

abbrev Scheme := {F : Fm → Fm // Effective F}

theorem countSchemes : Countable Scheme := by
  have h : ∀ F : Scheme, ∃ c : Code, ∀ p, (F.val p).code ∈ c.eval p.code := fun F => F.property
  choose f hf using h
  have hi : Function.Injective f := by
    intro F G he
    apply Subtype.ext
    funext p
    apply fmInj
    have hF := hf F p
    rw [he] at hF
    exact Part.mem_unique hF (hf G p)
  exact hi.countable

def pack (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.pair n (encode ((List.range n).map f))

theorem packRead (f : ℕ → ℕ) {j n : ℕ} (h : j < n) : table (pack f n) j = f j := by
  simp [table,pack,List.getElem?_map,List.getElem?_range h]

theorem packLarge (f : ℕ → ℕ) (n : ℕ) : n ≤ pack f n := Nat.left_le_pair _ _

theorem finiteCodes (k : ℕ) : {p : Fm | p.code < k}.Finite := by
  let f := fun p : {p : Fm | p.code < k} => (⟨p.val.code,p.property⟩ : Fin k)
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (fmInj (congrArg Fin.val h)))

end OMA.S_mo_395590

namespace OMA.S_mo_395590

open Primrec₂ (natPair)
open Primrec (const)
open Nat.Partrec (Code)

def opposite (p q : Fm) : Fm :=
  .conj (.neg (.conj p q)) (.neg (.conj (.neg p) (.neg q)))

def diag (p : Fm) : Fm :=
  opposite (.eq (.read (.var 0) (.lit p.code)) (.lit 1)) (.one p.code p)

theorem effectiveDiag : Effective diag := by
  let a := fun i => Nat.pair 0 (Nat.pair (Nat.pair 5
    (Nat.pair (Nat.pair 0 0) (Nat.pair 1 i))) (Nat.pair 1 1))
  let b := fun i => Nat.pair 4 (Nat.pair i i)
  let nn := fun j => Nat.pair 1 j
  let cc := fun j k => Nat.pair 2 (Nat.pair j k)
  let f := fun i => cc (nn (cc (a i) (b i))) (nn (cc (nn (a i)) (nn (b i))))
  have pa : Primrec a := natPair.comp (const _) (natPair.comp (natPair.comp (const _)
    (natPair.comp (const _) (natPair.comp (const _) Primrec.id))) (const _))
  have pb : Primrec b := natPair.comp (const _) (natPair.comp Primrec.id Primrec.id)
  have pn : Primrec nn := natPair.comp (const _) Primrec.id
  have pc : Primrec₂ cc := natPair.comp (const _) natPair
  have pf : Primrec f := pc.comp (pn.comp (pc.comp pa pb))
    (pn.comp (pc.comp (pn.comp pa) (pn.comp pb)))
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp pf.to_comp.partrec)
  refine ⟨c,fun p => ?_⟩
  rw [hc]
  exact Part.mem_some _

variable {A : Type} {M : Arithmetic A} {V : Set (List A)}

theorem diagIff (M : Arithmetic A) (p : Fm) (y : A) :
    holds M (diag p) [y] ↔
      (M.read y (M.num p.code) = M.num 1 ↔ ¬ holds M p [M.num p.code]) := by
  by_cases h : holds M p [M.num p.code] <;> simp [diag,opposite,holds,Tm.val,h]

theorem finiteDiag (hm : StandardTables M) (k : ℕ) :
    ∃ y, ∀ p : Fm, p.code < k → holds M (diag p) [y] := by
  classical
  let f := fun i => if ∃ p : Fm, p.code = i ∧ holds M p [M.num i] then 0 else 1
  refine ⟨M.num (pack f k),?_⟩
  intro p hp
  rw [diagIff,hm.2,hm.1.eq_iff,packRead f hp]
  simp [f,fmInj.eq_iff]

/-- Remove the reversed tuple one point at a time, retaining the
numerals as free arguments of one uniform formula. -/
theorem removeTuple (hv : DefSteps M V) {u : List A} (hu : u ∈ V) (p : Fm) :
    ∃ q, ∀ a : List ℕ, holds M p (u ++ a.map M.num) ↔ holds M q (a.map M.num) := by
  induction u generalizing p with
  | nil => exact ⟨p,fun _ => Iff.rfl⟩
  | cons x u ih =>
    obtain ⟨r,hr⟩ := hv.2 p
    obtain ⟨q,hq⟩ := ih (hv.1 _ _ hu) r
    exact ⟨q,fun a => (hr x u hu a).trans (hq a)⟩

theorem definableTrace (hv : DefSteps M V) {y} (hy : y ∈ Hull M V) :
    ∃ q, ∀ n, M.read y (M.num n) = M.num 1 ↔ holds M q [M.num n] := by
  obtain ⟨v,hv',p,hp⟩ := hy
  let test : Fm := .ex (.conj (.take (v.length+1) p)
    (.eq (.read (.var 0) (.var (v.length+1))) (.lit 1)))
  obtain ⟨q,hq⟩ := removeTuple hv hv' test
  refine ⟨q,fun n => ?_⟩
  have h := hq [n]
  simp only [List.map_cons,List.map_nil] at h
  rw [← h]
  simp [test,holds,Tm.val,hp]

theorem negative (A : Type) (M : Arithmetic A) (V : Set (List A))
    (hm : StandardTables M) (hv : DefSteps M V) : ¬ Saturated M V := by
  intro h
  obtain ⟨y,hy,hd⟩ := h diag effectiveDiag [] (by simp) (finiteDiag hm)
  obtain ⟨q,hq⟩ := definableTrace hv hy
  exact iff_not_self ((hq q.code).symm.trans ((diagIff M q y).mp (hd q)))

end OMA.S_mo_395590

namespace OMA.S_mo_395590

open Filter

abbrev Sample := ℕ → ℕ × ℕ
abbrev RandomNat := Sample → ℕ
abbrev Ultra := Ultrafilter Sample
abbrev World (L : Ultra) := Germ L.toFilter ℕ

def point (L : Ultra) (f : RandomNat) : World L := (f : Germ L.toFilter ℕ)

def model (L : Ultra) : Arithmetic (World L) where
  num := fun n => point L (fun _ => n)
  plus := Germ.map₂ Nat.add
  times := Germ.map₂ Nat.mul
  pair := Germ.map₂ Nat.pair
  read := Germ.map₂ table

def values (v : List RandomNat) (s : Sample) : List ℕ := v.map (fun f => f s)

theorem pointEq {L : Ultra} {f g : RandomNat} :
    point L f = point L g ↔ ∀ᶠ s in L, f s = g s := Germ.coe_eq

theorem standardUp (L : Ultra) : StandardTables (model L) := by
  refine ⟨fun x y h => ?_,fun _ _ => rfl⟩
  exact eventually_const.mp (pointEq.mp h)

theorem termTransfer (L : Ultra) (v : List RandomNat) (t : Tm) :
    t.val (model L) (v.map (point L)) = point L (fun s => t.val std (values v s)) := by
  induction t with
  | var i =>
    simp only [Tm.val,values,List.getElem?_map]
    cases v[i]? <;> rfl
  | lit n => rfl
  | add x y hx hy | mul x y hx hy | pair x y hx hy | read x y hx hy =>
    simp only [Tm.val,hx,hy]
    rfl

noncomputable def select (p : Fm) (v : List ℕ) : ℕ := by
  classical
  exact if h : ∃ y, holds std p (y :: v) then Nat.find h else 0

theorem selectSpec {p : Fm} {v : List ℕ} (h : ∃ y, holds std p (y :: v)) :
    holds std p (select p v :: v) := by
  classical
  rw [select,dif_pos h]
  exact Nat.find_spec h

/-- Transfer for every formula, including both substitution conventions. -/
theorem transfer (L : Ultra) (p : Fm) (v : List RandomNat) :
    holds (model L) p (v.map (point L)) ↔ ∀ᶠ s in L, holds std p (values v s) := by
  induction p generalizing v with
  | eq a b =>
    simp only [holds,termTransfer,pointEq]
  | neg p ih =>
    simp only [holds,ih,Ultrafilter.eventually_not]
  | conj p q hp hq =>
    simp only [holds,hp,hq,eventually_and]
  | ex p ih =>
    simp only [holds]
    constructor
    · rintro ⟨y,hy⟩
      induction y using Germ.inductionOn with
      | h f =>
        have ht := (ih (f :: v)).mp hy
        exact ht.mono (fun s h => ⟨f s,h⟩)
    · intro h
      let f := fun s => select p (values v s)
      exact ⟨point L f,(ih (f :: v)).mpr (h.mono (fun _ hs => selectSpec hs))⟩
  | one n p ih =>
    simp only [holds,eventually_const]
    have h := ih [fun _ => n]
    simp only [values,List.map_cons,List.map_nil,eventually_const] at h
    exact h
  | take k p ih =>
    simp only [holds]
    simpa only [values,List.map_take] using ih (v.take k)

end OMA.S_mo_395590

namespace OMA.S_mo_395590

open Filter

def put (s : Sample) (n b c : ℕ) : Sample :=
  fun i => if i = n then (b,c) else s i

theorem putOld (s : Sample) (b c : ℕ) {k n : ℕ} (hle : k ≤ n) :
    window (put s n b c) k = window s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : k ≠ n := (Nat.lt_of_succ_le hle).ne
    rw [window,window,ih (Nat.le_of_succ_le hle)]
    simp [put,hn]

theorem windowLen {A : Type} (a : ℕ → A × A) (n : ℕ) : (window a n).length = n+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [window,ih]; omega

def blocks (U : Ultrafilter ℕ) : ℕ → Ultra
  | 0 => pure (fun _ => (0,0))
  | n+1 => U.bind (fun c => (blocks U n).bind fun s =>
      Ultrafilter.map (fun b => put s n b c) U)

theorem blocksHere (U : Ultrafilter ℕ) (n : ℕ) (P : List ℕ → Prop) :
    (∀ᶠ s in blocks U n, P (window s n)) ↔ product U n P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    change (∀ᶠ c in U, ∀ᶠ s in blocks U n, ∀ᶠ b in U,
      P (window (put s n b c) (n+1))) ↔ _
    have h (c : ℕ) := ih (fun v => ∀ᶠ b in U, P (b :: (v ++ [c])))
    have eq (s) (b c) : window (put s n b c) (n+1) = b :: (window s n ++ [c]) := by
      rw [window,putOld _ _ _ le_rfl]
      simp [put]
    simp only [eq,h,product]

theorem blocksLater (U : Ultrafilter ℕ) {n m : ℕ} (hle : n ≤ m) (P : List ℕ → Prop) :
    (∀ᶠ s in blocks U m, P (window s n)) ↔ product U n P := by
  induction m,hle using Nat.le_induction with
  | base => exact blocksHere _ _ _
  | succ m h ih =>
    change (∀ᶠ c in U, ∀ᶠ s in blocks U m, ∀ᶠ b in U,
      P (window (put s m b c) n)) ↔ _
    simp only [putOld _ _ _ h,eventually_const,ih]

noncomputable def samples (U : Ultrafilter ℕ) : Ultra := (hyperfilter ℕ).bind (blocks U)

theorem law (U : Ultrafilter ℕ) (n : ℕ) (P : List ℕ → Prop) :
    (∀ᶠ s in samples U, P (window s n)) ↔ product U n P := by
  change (∀ᶠ m in hyperfilter ℕ, ∀ᶠ s in blocks U m, P (window s n)) ↔ _
  exact (eventually_congr (((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono
    (fun _ h => blocksLater U h P))).trans eventually_const

def raw (i : ℕ) : RandomNat × RandomNat := (fun s => (s i).1,fun s => (s i).2)

def seq (L : Ultra) (n : ℕ) : World L × World L :=
  (point L (raw n).1,point L (raw n).2)

theorem rawVals (s : Sample) (n : ℕ) : values (window raw n) s = window s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [window,window]
    simp only [values,List.map_cons,List.map_append,List.map_nil] at ih ⊢
    rw [ih]
    rfl

theorem rawUp (L : Ultra) (n : ℕ) : (window raw n).map (point L) = window (seq L) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [window,window]
    simp only [List.map_cons,List.map_append,List.map_nil,ih]
    rfl

theorem correctPattern (U : Ultrafilter ℕ) : Pattern U (model (samples U)) (seq (samples U)) := by
  intro n p
  rw [← rawUp,transfer]
  simp only [rawVals,law]

end OMA.S_mo_395590

namespace OMA.S_mo_395590

open Filter

abbrev Param := ℕ × Fm

def shrink : ℕ → List ℕ → List ℕ
  | 0,v => v
  | n+1,v => shrink n v.tail.dropLast

noncomputable def arg (p : Param) (v : List ℕ) : ℕ := select p.2 (shrink p.1 v)

noncomputable def params (d : List Param) (v : List ℕ) : List ℕ :=
  d.map (fun p => arg p v)

noncomputable def variableAt (n : ℕ) (d : Param) : RandomNat :=
  fun s => arg d (window s n)

def domain (L : Ultra) := Hull (model L) (Set.range (window (seq L)))

def fromBlock (L : Ultra) (n : ℕ) : Set (World L) :=
  Set.range (fun d => point L (variableAt n d))

theorem onBlock {L : Ultra} {y : World L} (hy : y ∈ domain L) :
    y ∈ ⋃ n, fromBlock L n := by
  obtain ⟨_,⟨n,rfl⟩,p,hp⟩ := hy
  apply Set.mem_iUnion.mpr
  refine ⟨n,(0,p),?_⟩
  apply (hp _).mp
  rw [← rawUp]
  apply (transfer L p (variableAt n (0,p) :: window raw n)).mpr
  have hex : holds (model L) (.ex p) (window (seq L) n) := by
    rw [holds]
    exact ⟨y,(hp y).mpr rfl⟩
  rw [← rawUp,transfer] at hex
  simp only [values,List.map_cons]
  have eq (s) : List.map (fun f : RandomNat => f s) (window raw n) = window s n := rawVals _ _
  simp only [eq]
  simp only [rawVals,holds] at hex
  exact hex.mono (fun _ h => selectSpec h)

theorem increasing (L : Ultra) : Monotone (fromBlock L) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨⟨k,p⟩,rfl⟩
  refine ⟨(k+1,p),congrArg (point L) ?_⟩
  funext s
  simp [variableAt,arg,window,shrink,List.dropLast_append_of_ne_nil]

theorem jointBlock {L : Ultra} {a : List (World L)} (ha : ∀ x ∈ a, x ∈ domain L) :
    ∃ n, ∀ x ∈ a, x ∈ fromBlock L n := by
  induction a with
  | nil => exact ⟨0,by simp⟩
  | cons x a ih =>
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (onBlock (ha x (by simp)))
    obtain ⟨m,hm⟩ := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    refine ⟨max n m,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact increasing L (le_max_left _ _) hn
    · exact increasing L (le_max_right _ _) (hm y hy)

theorem represent {L : Ultra} {a : List (World L)} {n : ℕ} (ha : ∀ x ∈ a, x ∈ fromBlock L n) :
    ∃ d : List Param, (d.map (variableAt n)).map (point L) = a := by
  induction a with
  | nil => exact ⟨[],rfl⟩
  | cons x a ih =>
    obtain ⟨p,rfl⟩ := ha x (by simp)
    obtain ⟨d,rfl⟩ := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    exact ⟨p::d,rfl⟩

theorem withParams (L : Ultra) (p : Fm) (f : RandomNat) (n : ℕ) (d : List Param) :
    holds (model L) p (point L f :: (d.map (variableAt n)).map (point L)) ↔
      ∀ᶠ s in L, holds std p (f s :: params d (window s n)) := by
  have h := transfer L p (f :: d.map (variableAt n))
  simp only [values,List.map_cons,List.map_map] at h
  simpa only [List.map_map] using! h

end OMA.S_mo_395590

namespace OMA.S_mo_395590

open Filter
open Encodable (encode)

abbrev Request := Scheme × List Param

def ask (j : Request) (v : List ℕ) (k y : ℕ) : Prop :=
  ∀ p : Fm, p.code < k → holds std (j.1.val p) (y :: params j.2 v)

def address (t : ℕ) (v : List ℕ) (c : ℕ) := Nat.pair t (Nat.pair (encode v) c)

def fetch (t : ℕ) (b : ℕ) (v : List ℕ) (c : ℕ) := table b (address t v c)

/-- The table stored in a typical first point can solve each fixed
standard finite request at each fixed standard parameter tuple. -/
def Ready (U : Ultrafilter ℕ) (tag : Request → ℕ) : Prop :=
  ∀ j v c, (∃ y, ask j v c y) → ∀ᶠ b in U, ask j v c (fetch (tag j) b v c)

theorem packFilter (f : ℕ → ℕ) :
    ∃ U : Ultrafilter ℕ, U.toFilter ≤ atTop ∧ ∀ j, ∀ᶠ b in U, table b j = f j := by
  let U := Ultrafilter.map (pack f) (hyperfilter ℕ)
  refine ⟨U,?_,?_⟩
  · change Tendsto (pack f) (hyperfilter ℕ).toFilter atTop
    apply tendsto_atTop_mono (f := id) (fun n => packLarge f n)
    exact Nat.hyperfilter_le_atTop
  · intro j
    change ∀ᶠ n in hyperfilter ℕ, table (pack f n) j = f j
    exact ((eventually_ge_atTop (j+1)).filter_mono Nat.hyperfilter_le_atTop).mono
      (fun _ hn => packRead f hn)

theorem readyFilter : ∃ (U : Ultrafilter ℕ) (tag : Request → ℕ),
    U.toFilter ≤ atTop ∧ Ready U tag := by
  classical
  let := countSchemes
  obtain ⟨tag,ht⟩ := Countable.exists_injective_nat Request
  let index := fun q : Request × List ℕ × ℕ => address (tag q.1) q.2.1 q.2.2
  have hi : Function.Injective index := by
    rintro ⟨j,v,c⟩ ⟨j',v',c'⟩ h
    simpa only [index,address,Nat.pair_eq_pair,ht.eq_iff,Encodable.encode_injective.eq_iff,
      Prod.mk.injEq] using h
  have ex : ∀ q : Request × List ℕ × ℕ, ∃ a, (∃ y, ask q.1 q.2.1 q.2.2 y) →
      ask q.1 q.2.1 q.2.2 a := by
    intro q
    by_cases h : ∃ y, ask q.1 q.2.1 q.2.2 y
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose answer ha using ex
  obtain ⟨U,hu,hf⟩ := packFilter (Function.extend index answer (fun _ => 0))
  refine ⟨U,tag,hu,?_⟩
  intro j v c h
  apply (hf (index (j,v,c))).mono
  intro b hb
  rw [hi.extend_apply] at hb
  change ask j v c (table b (index (j,v,c)))
  rw [hb]
  exact ha (j,v,c) h

end OMA.S_mo_395590

namespace OMA.S_mo_395590

open Filter
open Encodable (encode)

/-- Term coding a consecutive subtuple, starting at position i. -/
def line : ℕ → ℕ → Tm
  | 0,_ => .lit 0
  | k+1,i => .add (.pair (.var i) (line k (i+1))) (.lit 1)

theorem lineAt (v a d : List ℕ) : (line v.length a.length).val std (a ++ (v ++ d)) =
    encode v := by
  induction v generalizing a with
  | nil => rfl
  | cons x v ih =>
    have he := ih (a ++ [x])
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,List.append_assoc,
      List.cons_append,List.nil_append] at he
    simp only [List.length_cons,line,Tm.val,List.cons_append,List.getElem?_append_right le_rfl,
      Nat.sub_self,he]
    rfl

def lookup (t k : ℕ) : Tm :=
  .read (.var 1) (.pair (.lit t) (.pair (line k 2) (.var (k+2))))

theorem lookupAt (t y b : ℕ) (v : List ℕ) (c : ℕ) :
    (lookup t v.length).val std (y :: b :: (v ++ [c])) = fetch t b v c := by
  have h := lineAt v [y,b] [c]
  change (line v.length 2).val std (y :: b :: (v ++ [c])) = encode v at h
  simp [lookup,Tm.val,h]
  rfl

def candidate (t n : ℕ) : RandomNat :=
  fun s => fetch t (s n).1 (window s n) (s n).2

theorem member (L : Ultra) (t n : ℕ) : point L (candidate t n) ∈ domain L := by
  let p : Fm := .eq (.var 0) (lookup t (n+n))
  refine ⟨_,Set.mem_range_self (n+1),p,?_⟩
  intro x
  induction x using Germ.inductionOn with
  | h f =>
    rw [← rawUp]
    change holds (model L) p ((f :: window raw (n+1)).map (point L)) ↔
      point L f = point L (candidate t n)
    rw [transfer,pointEq]
    have test (s : Sample) :
        holds std p (values (f :: window raw (n+1)) s) ↔ f s = candidate t n s := by
      change holds std p (f s :: values (window raw (n+1)) s) ↔ _
      rw [rawVals,window]
      have h := lookupAt t (f s) (s n).1 (window s n) (s n).2
      rw [windowLen] at h
      simp only [p,holds,h]
      exact Iff.rfl
    simp only [test]

end OMA.S_mo_395590

namespace OMA.S_mo_395590

open Filter

theorem lawPair (U : Ultrafilter ℕ) (n : ℕ) (P : ℕ → List ℕ → ℕ → Prop) :
    (∀ᶠ s in samples U, P (s n).1 (window s n) (s n).2) ↔
      ∀ᶠ c in U, product U n (fun v => ∀ᶠ b in U, P b v c) := by
  let R := fun w : List ℕ => P (w.headD 0) w.tail.dropLast (w.reverse.headD 0)
  have eq (b v c) : R (b :: (v ++ [c])) = P b v c := by
    unfold R
    rw [List.reverse_cons,List.reverse_append]
    simp [List.dropLast_append_of_ne_nil]
  have law' := law U (n+1) R
  simp only [product,window,eq] at law'
  exact law'

theorem finiteTests (U : Ultrafilter ℕ) (n : ℕ) (j : Request)
    (h : ∀ k : ℕ, ∃ y, ∀ p : Fm, p.code < k →
      holds (model (samples U)) (j.1.val p)
        (y :: (j.2.map (variableAt n)).map (point (samples U)))) :
    ∀ k, product U n (fun v => ∃ y, ask j v k y) := by
  intro k
  rw [← law]
  obtain ⟨y,hy⟩ := h k
  induction y using Germ.inductionOn with
  | h f =>
    have he : ∀ᶠ s in samples U, ∀ p ∈ {p : Fm | p.code < k},
        holds std (j.1.val p) (f s :: params j.2 (window s n)) := by
      rw [eventually_all_finite (finiteCodes k)]
      exact fun p hp => (withParams _ _ _ _ _).mp (hy p hp)
    exact he.mono (fun s hs => ⟨f s,hs⟩)

/-- Keep the cutoff c fixed first. For almost every middle tuple it
is possible to meet that finite part of the type. The earliest point b
then supplies a table entry meeting it. Finally c can tend to infinity. -/
theorem realize (U : Ultrafilter ℕ) (tag : Request → ℕ)
    (hu : U.toFilter ≤ atTop) (ht : Ready U tag) (n : ℕ) (j : Request)
    (h : ∀ c, product U n (fun v => ∃ y, ask j v c y)) (p : Fm) :
    holds (model (samples U)) (j.1.val p)
      (point (samples U) (candidate (tag j) n) ::
        (j.2.map (variableAt n)).map (point (samples U))) := by
  rw [withParams]
  let P := fun (b : ℕ) (v : List ℕ) (c : ℕ) =>
    holds std (j.1.val p) (fetch (tag j) b v c :: params j.2 v)
  apply (lawPair U n P).mpr
  apply ((eventually_ge_atTop (p.code+1)).filter_mono hu).mono
  intro c hc
  apply (law U n _).mp
  apply ((law U n _).mpr (h c)).mono
  intro s hs
  exact (ht j (window s n) c hs).mono (fun _ hb => hb p hc)

theorem positive (U : Ultrafilter ℕ) (tag : Request → ℕ)
    (hu : U.toFilter ≤ atTop) (ht : Ready U tag) :
    Saturated (model (samples U)) (Set.range (window (seq (samples U)))) := by
  intro F hf a ha h
  obtain ⟨n,hn⟩ := jointBlock ha
  obtain ⟨d,rfl⟩ := represent hn
  let j : Request := (⟨F,hf⟩,d)
  exact ⟨_,member (samples U) (tag j) n,realize U tag hu ht n j (finiteTests U n j h)⟩

end OMA.S_mo_395590

open OMA.S_mo_395590

theorem OMA.solution : type_of% @OMA.S_mo_395590.main := by
  obtain ⟨U,tag,hu,ht⟩ := readyFilter
  exact ⟨negative,U,hu,_,model (samples U),seq (samples U),standardUp _,
    correctPattern U,positive U tag hu ht⟩
