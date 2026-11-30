import research.KotzigPathSwitchCoordinates

/-! # Choosing the three increments of a two-colour path switcher

There are 27 fixed forbidden affine equalities: twelve for internal vertices,
three for repeated consecutive partial sums, and twelve for equal signed
colours. Avoiding a further signed forbidden set F costs 4 |F| constraints.
Every equality fixes one coordinate, so 27 + 4 |F| < |G| suffices.
-/
namespace KotzigPathSwitchAvoidance
open Finset KotzigAffineAvoidance KotzigPathSwitchCoordinates
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def coefficients : Fin 27 → ℤ × ℤ × ℤ :=
  ![(1,0,0),(1,0,0),(1,0,0),(1,0,0),
    (1,1,0),(1,1,0),(1,1,0),(1,1,0),
    (1,1,-1),(1,1,-1),(1,1,-1),(1,1,-1),
    (0,1,0),(0,0,1),(0,1,-1),
    (1,-1,0),(1,1,0),(1,0,-1),(1,0,1),(0,-1,1),(2,1,-1),
    (0,1,-1),(0,1,1),(-1,0,1),(1,2,-1),(-1,-1,2),(1,1,0)]

def offsets (c k : G) : Fin 27 → G :=
  ![0,-k,c,c+k,0,-k,c,c+k,0,-k,c,c+k,0,0,0,
    0,0,0,0,k,-k,0,0,k,-k,k,-k]

def constraint (c k : G) (i : Fin 27) (x : G × G × G) : G :=
  linear (coefficients i).1 (coefficients i).2.1 (coefficients i).2.2 (offsets c k i) x

theorem fiber_bound (c k : G) (i : Fin 27) :
    (univ.filter (fun x => constraint c k i x=0)).card ≤ (Fintype.card G)^2 := by
  apply fiber
  fin_cases i <;> norm_num [coefficients]

theorem increment_fiber (k v : G) (i : Fin 4) :
    (univ.filter (fun x => increments k x i=v)).card ≤ (Fintype.card G)^2 := by
  fin_cases i
  · apply first; intro b c a a' eq; simpa [increments] using eq
  · apply second; intro a c b b' eq; simpa [increments] using eq
  · apply third; intro a b c c' eq; simpa [increments] using eq
  · apply first; intro b c a a' eq; simpa [increments] using eq

theorem choose (c k : G) (F : Finset G)
    (room : 27+4*F.card < Fintype.card G) :
    ∃ x : G × G × G, (∀ i, constraint c k i x ≠ 0) ∧
      ∀ i, increments k x i ∉ F := by
  classical
  let f : Fin 27 ⊕ (Fin 4 × F) → G × G × G → G :=
    Sum.elim (constraint c k) (fun t x => increments k x t.1)
  let v : Fin 27 ⊕ (Fin 4 × F) → G := Sum.elim (fun _ => 0) (fun t => t.2.val)
  have bound (i) : (univ.filter (fun x => f i x=v i)).card ≤ (Fintype.card G)^2 := by
    rcases i with i|⟨i,z⟩
    · exact fiber_bound c k i
    · exact increment_fiber k z i
  have size : Fintype.card (Fin 27 ⊕ (Fin 4 × F)) < Fintype.card G := by
    simpa using room
  obtain ⟨x,h⟩ := avoid f v bound size
  refine ⟨x,fun i => h (.inl i),?_⟩
  intro i hi
  exact h (.inr (i,⟨_,hi⟩)) rfl

def pairs : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

omit [Fintype G] [DecidableEq G] in
theorem pair_constraints (c k : G) (x : G × G × G) (i : Fin 6) :
    constraint c k ⟨15+2*i.val,by omega⟩ x =
      increments k x (pairs i).1-increments k x (pairs i).2 ∧
    constraint c k ⟨16+2*i.val,by omega⟩ x =
      increments k x (pairs i).1+increments k x (pairs i).2 := by
  fin_cases i <;> constructor <;>
    simp [constraint,coefficients,offsets,linear,pairs,increments] <;> abel

omit [Fintype G] [DecidableEq G] in
theorem signed_pairs (c k : G) (x : G × G × G)
    (h : ∀ i, constraint c k i x ≠ 0) (i : Fin 6) :
    increments k x (pairs i).1 ≠ increments k x (pairs i).2 ∧
    increments k x (pairs i).1 ≠ -increments k x (pairs i).2 := by
  obtain ⟨diff,sum⟩ := pair_constraints c k x i
  constructor
  · intro eq
    apply h ⟨15+2*i.val,by omega⟩
    rw [diff,eq,sub_self]
  · intro eq
    apply h ⟨16+2*i.val,by omega⟩
    rw [sum,eq,neg_add_cancel]

def partials (x : G × G × G) : Fin 3 → G :=
  ![x.1,x.1+x.2.1,x.1+x.2.1-x.2.2]

def forbidden (c k : G) : Fin 4 → G := ![0,k,-c,-(c+k)]

omit [Fintype G] [DecidableEq G] in
theorem vertex_constraint (c k : G) (x : G × G × G) (i : Fin 3) (j : Fin 4) :
    constraint c k ⟨4*i.val+j.val,by omega⟩ x = partials x i-forbidden c k j := by
  fin_cases i <;> fin_cases j <;>
    simp [constraint,coefficients,offsets,linear,partials,forbidden] <;> abel

omit [Fintype G] [DecidableEq G] in
theorem levels (c k : G) (x : G × G × G)
    (h : ∀ i, constraint c k i x ≠ 0) :
    ∀ i j, partials x i ≠ forbidden c k j := by
  intro i j eq
  apply h ⟨4*i.val+j.val,by omega⟩
  rw [vertex_constraint,eq,sub_self]

omit [Fintype G] [DecidableEq G] in
theorem partials_injective (c k : G) (x : G × G × G)
    (h : ∀ i, constraint c k i x ≠ 0) : Function.Injective (partials x) := by
  have hb := h 12
  have hc := h 13
  have hbc := h 14
  simp [constraint,coefficients,offsets,linear] at hb hc hbc
  intro i j eq
  fin_cases i <;> fin_cases j <;>
    simp_all [partials,sub_eq_iff_eq_add,eq_sub_iff_add_eq]

omit [Fintype G] [DecidableEq G] in
theorem path_simple (c k : G) (x : G × G × G)
    (c0 : c ≠ 0) (k0 : k ≠ 0) (end0 : c+k ≠ 0)
    (h : ∀ i, constraint c k i x ≠ 0) : Function.Injective (path c k x) := by
  have hp := partials_injective c k x h
  have hl := levels c k x h
  have zero (i) : c+partials x i ≠ 0 := by
    intro eq
    apply hl i 2
    change partials x i = -c
    apply add_left_cancel (a:=c)
    simpa using eq
  have start (i) : c+partials x i ≠ c := by
    intro eq
    apply hl i 0
    change partials x i = 0
    apply add_left_cancel (a:=c)
    simpa using eq
  have finish (i) : c+partials x i ≠ c+k :=
    fun eq => hl i 1 (add_left_cancel eq)
  have inj : Function.Injective (fun i => c+partials x i) :=
    fun _ _ eq => hp (add_left_cancel eq)
  have form : path c k x =
      ![0,c,c+partials x 0,c+partials x 1,c+partials x 2,c+k] := by
    funext i; fin_cases i <;> simp [path,partials,add_assoc,sub_eq_add_neg]
  rw [form]
  clear h hp hl form
  simp_all [Function.Injective,Fin.forall_fin_succ]
  exact ⟨⟨(fun eq => c0 eq.symm),(fun eq => zero.1 eq.symm),(fun eq => zero.2.1 eq.symm),(fun eq => zero.2.2 eq.symm),(fun eq => end0 eq.symm)⟩,
    (fun eq => finish.1 eq.symm),(fun eq => finish.2.1 eq.symm),(fun eq => finish.2.2 eq.symm)⟩

omit [Fintype G] [DecidableEq G] in
theorem alternative_simple (c k : G) (x : G × G × G)
    (c0 : c+k+k ≠ 0) (k0 : k ≠ 0) (end0 : c+k ≠ 0)
    (h : ∀ i, constraint c k i x ≠ 0) : Function.Injective (alternative c k x) := by
  have hp := partials_injective c k x h
  have hl := levels c k x h
  have zero (i) : c+k+partials x i ≠ 0 := by
    intro eq
    apply hl i 3
    change partials x i = -(c+k)
    apply add_left_cancel (a:=c+k)
    simpa using eq
  have start (i) : c+k+partials x i ≠ c+k+k :=
    fun eq => hl i 1 (add_left_cancel eq)
  have finish (i) : c+k+partials x i ≠ c+k := by
    intro eq
    apply hl i 0
    change partials x i = 0
    apply add_left_cancel (a:=c+k)
    simpa using eq
  have inj : Function.Injective (fun i => c+k+partials x i) :=
    fun _ _ eq => hp (add_left_cancel eq)
  have form : alternative c k x =
      ![0,c+k+k,c+k+partials x 2,c+k+partials x 1,c+k+partials x 0,c+k] := by
    funext i; fin_cases i <;> simp [alternative,partials,add_assoc,sub_eq_add_neg]
  rw [form]
  clear h hp hl form
  simp_all [Function.Injective,Fin.forall_fin_succ]
  exact ⟨⟨(fun eq => c0 eq.symm),(fun eq => zero.2.2 eq.symm),
    (fun eq => zero.2.1 eq.symm),(fun eq => zero.1 eq.symm),(fun eq => end0 eq.symm)⟩,
    (fun eq => start.2.2 eq.symm),(fun eq => start.2.1 eq.symm),(fun eq => start.1 eq.symm)⟩

theorem pair_cover (i j : Fin 4) (ne : i ≠ j) :
    (∃ t, pairs t=(i,j)) ∨ (∃ t, pairs t=(j,i)) := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | decide

omit [Fintype G] [DecidableEq G] in
theorem signed_distinct (c k : G) (x : G × G × G)
    (h : ∀ i, constraint c k i x ≠ 0) (i j : Fin 4) (ne : i ≠ j) :
    increments k x i ≠ increments k x j ∧
    increments k x i ≠ -increments k x j := by
  rcases pair_cover i j ne with ⟨t,eq⟩|⟨t,eq⟩
  · have ht := signed_pairs c k x h t
    simpa only [eq] using ht
  · have ht := signed_pairs c k x h t
    rw [eq] at ht
    refine ⟨fun e => ht.1 e.symm,?_⟩
    intro e
    apply ht.2
    simpa using (congrArg Neg.neg e).symm

end KotzigPathSwitchAvoidance
