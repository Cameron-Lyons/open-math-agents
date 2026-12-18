import OMAStatements.S_mo_455722

namespace OMA.S_mo_455722

open FirstOrder Filter

variable {L : Language.{0,0}} {M : Type*} [L.Structure M]
variable {o : L.Formula (Fin 1)} {r : L.Formula (Fin 2)}
variable {k : ℕ → M} {j : ℕ → M ↪ₑ[L] M}

theorem localObstruction {U : Type*} {E : U → U → Prop} {C : Set (Set U)} {a : ℕ → U}
    (h : OrderedBelow E C (a 0)) (hc : Set.range (fun n => a (n+1)) ∈ C)
    (lt : ∀ n, E (a (n+1)) (a n)) : False := by
  have all (n : ℕ) : E (a (n+1)) (a 0) := by
    induction n with
    | zero => exact lt 0
    | succ n ih => exact h.1 _ _ (lt _) ih
  obtain ⟨_,⟨i,rfl⟩,least⟩ := h.2 _ hc (by rintro _ ⟨n,rfl⟩;exact all n) ⟨_,0,rfl⟩
  exact least _ ⟨i+1,rfl⟩ (lt _)

def powerE (f : M ↪ₑ[L] M) : ℕ → M ↪ₑ[L] M
  | 0 => Language.ElementaryEmbedding.refl L M
  | n+1 => f.comp (powerE f n)

def stage (j : ℕ → M ↪ₑ[L] M) (i d : ℕ) := powerE (j i) (2*(d+1-i))

theorem shifted (h : Shifts o r k j) (i t : ℕ) :
    powerE (j i) t (k i) = k (i+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change j i (powerE (j i) t (k i)) = _
    rw [ih]
    exact h.2.2 i (i+t) (Nat.le_add_right _ _)

theorem fixesBelow (h : Shifts o r k j) (i : ℕ) (x : M)
    (hx : OrdAt o x) (lt : Before r x (k i)) (t : ℕ) :
    powerE (j i) t x = x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change j i (powerE (j i) t x) = _
    rw [ih]
    exact (h.2.1 i).2.2.2 x hx lt

theorem stageCrit (h : Shifts o r k j) {i d : ℕ} (hi : i ≤ d) :
    Critical o r (stage j i d) (k i) := by
  have lt : i < i+2*(d+1-i) := by omega
  refine ⟨(h.2.1 i).1,?_,?_,fun x hx hlt => fixesBelow h _ x hx hlt _⟩
  · rw [stage,shifted h]
    intro e
    have bad := (h.1 _ _).mpr lt
    rw [e] at bad
    exact (Nat.lt_irrefl i) ((h.1 _ _).mp bad)
  · rw [stage,shifted h]
    exact (h.1 _ _).mpr lt

theorem opposite (h : Shifts o r k j) {i t d : ℕ} (e : i < t) (ht : t ≤ d) :
    Before r (stage j t d (k t)) (stage j i d (k i)) := by
  rw [stage,stage,shifted h,shifted h,h.1]
  omega

theorem everyLength (h : Shifts o r k j) (n : ℕ) :
    ∃ g : Fin n → M ↪ₑ[L] M, Pattern o r (fun i => k i.val) g :=
  ⟨fun i => stage j i.val n,fun i => stageCrit h i.isLt.le,
    fun _i t e => ⟨(h.1 _ _).mpr e,opposite h e t.isLt.le⟩⟩

end OMA.S_mo_455722

namespace OMA.S_mo_455722

open FirstOrder Filter

variable {L : Language.{0,0}} {M : Type*} [L.Structure M]
variable {o : L.Formula (Fin 1)} {r : L.Formula (Fin 2)}
variable {k : ℕ → M} {j : ℕ → M ↪ₑ[L] M}

noncomputable def u : Ultrafilter ℕ := Ultrafilter.of atTop

abbrev Up (M : Type*) := (u : Filter ℕ).Product (fun _ => M)

noncomputable def mkU (a : ℕ → M) : Up M := Quotient.mk ((u : Filter ℕ).productSetoid (fun _ => M)) a

theorem eqU (a b : ℕ → M) : mkU a = mkU b ↔ ∀ᶠ n in (u : Filter ℕ), a n = b n :=
  Quotient.eq

noncomputable def norm (x : Up M) := Quotient.out (s := (u : Filter ℕ).productSetoid (fun _ => M)) x

theorem rep (x : Up M) : mkU (norm x) = x :=
  Quotient.out_eq (s := (u : Filter ℕ).productSetoid (fun _ => M)) x

variable [Nonempty M]

theorem ultr {n : ℕ} (p : L.Formula (Fin n)) (v : Fin n → ℕ → M) :
    p.Realize (fun i => mkU (v i)) ↔ ∀ᶠ d in (u : Filter ℕ), p.Realize (fun i => v i d) :=
  Language.Ultraproduct.realize_formula_cast (u := u) (M := fun _ : ℕ => M) p v

noncomputable def diagonal (L : Language.{0,0}) (M : Type*) [L.Structure M] [Nonempty M] : M ↪ₑ[L] Up M where
  toFun x := mkU (fun _ => x)
  map_formula' := by
    intro n p v
    exact (ultr p (fun i _ => v i)).trans eventually_const

noncomputable def move (g : ℕ → M ↪ₑ[L] M) (a : Up M) := mkU (fun d => g d (norm a d))

omit [Nonempty M] in
theorem move_mk (g : ℕ → M ↪ₑ[L] M) (a : ℕ → M) :
    move g (mkU a) = mkU (fun d => g d (a d)) :=
  (eqU _ _).mpr (((eqU _ _).mp (rep (mkU a))).mono fun d hd => congrArg (g d) hd)

noncomputable def productE (g : ℕ → M ↪ₑ[L] M) : Up M ↪ₑ[L] Up M where
  toFun := move g
  map_formula' := by
    intro n p v
    let a := fun i => norm (v i)
    have ve : v = fun i => mkU (a i) := funext fun i => (rep _).symm
    rw [ve]
    simp only [Function.comp_def,move_mk]
    rw [ultr p (fun i d => g d (a i d)),ultr p a]
    apply eventually_congr
    exact Eventually.of_forall fun d => (g d).map_formula p (fun i => a i d)

theorem product_mk (g : ℕ → M ↪ₑ[L] M) (a : ℕ → M) :
    productE g (mkU a) = mkU (fun d => g d (a d)) :=
  move_mk g a

theorem ultrOrd (a : ℕ → M) :
    OrdAt o (mkU a) ↔ ∀ᶠ d in (u : Filter ℕ), OrdAt o (a d) :=
  ultr o (fun _ => a)

theorem ultrBefore (a b : ℕ → M) :
    Before r (mkU a) (mkU b) ↔ ∀ᶠ d in (u : Filter ℕ), Before r (a d) (b d) := by
  have e : (fun i : Fin 2 => if i = 0 then mkU a else mkU b) =
      fun i => mkU (fun d => if i = 0 then a d else b d) := by
    funext i
    by_cases t : i = 0 <;> simp [t]
  rw [Before,e]
  exact ultr r (fun i d => if i = 0 then a d else b d)

end OMA.S_mo_455722

namespace OMA.S_mo_455722

open FirstOrder Filter

variable {L : Language.{0,0}} {M : Type*} [L.Structure M]
variable {o : L.Formula (Fin 1)} {r : L.Formula (Fin 2)}
variable {k : ℕ → M} {j : ℕ → M ↪ₑ[L] M}

variable [Nonempty M]

theorem liftCrit (g : ℕ → M ↪ₑ[L] M) (a : ℕ → M)
    (ha : ∀ᶠ d in (u : Filter ℕ), Critical o r (g d) (a d)) :
    Critical o r (productE g) (mkU a) := by
  refine ⟨(ultrOrd a).mpr (ha.mono fun _ h => h.1),?_,?_,?_⟩
  · rw [product_mk,ne_eq,eqU]
    intro eq
    obtain ⟨_,hc,he⟩ := (ha.and eq).exists
    exact hc.2.1 he
  · rw [product_mk,ultrBefore]
    exact ha.mono fun _ h => h.2.2.1
  · intro y
    rw [← rep y,ultrOrd,ultrBefore,product_mk,eqU]
    intro hy lt
    exact (ha.and (hy.and lt)).mono fun _ ⟨h,p,q⟩ => h.2.2.2 _ p q

theorem large (i : ℕ) : ∀ᶠ d in (u : Filter ℕ), i ≤ d :=
  (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le atTop)

theorem external (h : Shifts o r k j) :
    Pattern o r (diagonal L M ∘ k) (fun i => productE (stage j i)) := by
  constructor
  · intro i
    exact liftCrit (stage j i) (fun _ => k i) ((large i).mono fun _ hi => stageCrit h hi)
  · intro i t e
    change Before r (mkU (fun _ => k i)) (mkU (fun _ => k t)) ∧
      Before r (productE (stage j t) (mkU (fun _ => k t)))
        (productE (stage j i) (mkU (fun _ => k i)))
    rw [product_mk,product_mk,ultrBefore,ultrBefore]
    exact ⟨Eventually.of_forall fun _ => (h.1 _ _).mpr e,
      (large t).mono fun _ ht => opposite h e ht⟩

end OMA.S_mo_455722

open FirstOrder OMA.S_mo_455722

theorem OMA.solution : type_of% @OMA.S_mo_455722.main := by
  refine ⟨fun _ _ _ _ h hc => localObstruction h hc,?_⟩
  intro L o r M inst k j h
  let _ : Nonempty M := ⟨k 0⟩
  exact ⟨everyLength h,Up M,inferInstance,diagonal L M,_,external h⟩
