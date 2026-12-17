import OMAStatements.S_mo_512638

namespace OMA.S_mo_512638

section Translate

variable {T X : Type} [Monoid T]

lemma extension_by_values (nx : Nonempty X) {I : Type} (u : I → T) (x : I → T → X)
    (agree : ∀ i j a b, u i * a = u j * b → x i a = x j b) :
    ∃ z : T → X, ∀ i, readAt z (u i) = x i := by
  classical
  obtain ⟨x₀⟩ := nx
  have h : ∀ t : T, ∃ v : X, ∀ i a, t = u i * a → v = x i a := by
    intro t
    by_cases ht : ∃ i a, t = u i * a
    · obtain ⟨i,a,hi⟩ := ht
      exact ⟨x i a,fun j b hj => agree i j a b (hi.symm.trans hj)⟩
    · exact ⟨x₀,fun i a hi => (ht ⟨i,a,hi⟩).elim⟩
  choose z hz using h
  exact ⟨z,fun i => funext (fun a => hz _ i a rfl)⟩

/-- The fixed cone eT can be filled arbitrarily. Its complement is
invariant under left multiplication by s in both directions. -/
lemma stable_extension (nx : Nonempty X) (lc : ∀ a b c : T, a*b = a*c → b = c)
    (s e : T) (se : s*e = e) (y : T → X) :
    ∃ z, readAt z s = z ∧ readAt z e = y := by
  classical
  obtain ⟨x₀⟩ := nx
  let z : T → X := fun u =>
    if h : ∃ t, u = e*t then y h.choose else x₀
  have at_e : ∀ t, z (e*t) = y t := by
    intro t
    have he : ∃ v, e*t = e*v := ⟨t,rfl⟩
    dsimp only [z]
    rw [dif_pos he, ← lc e _ _ he.choose_spec]
  refine ⟨z,?_, funext at_e⟩
  funext u
  change z (s*u) = z u
  by_cases hu : ∃ t, u = e*t
  · obtain ⟨t,rfl⟩ := hu
    rw [← mul_assoc,se]
  · have hs : ¬∃ t, s*u = e*t := by
      rintro ⟨t,ht⟩
      exact hu ⟨t, lc s _ _ (by rw [ht, ← mul_assoc,se])⟩
    dsimp only [z]
    rw [dif_neg hu,dif_neg hs]

theorem stateSolutions : StateTools := by
  intro T X inst nx lc
  exact ⟨fun _ u x h => extension_by_values nx u x h, stable_extension nx lc⟩

end Translate

end OMA.S_mo_512638

namespace OMA.S_mo_512638.ProbeInput

variable (W : ProbeInput)

lemma same_refl (x : W.X) (i : ℕ) : W.same x i x i := ⟨0,fun _ _ => rfl⟩

lemma same_symm {x y : W.X} {i j : ℕ} (h : W.same x i y j) : W.same y j x i := by
  obtain ⟨N,h⟩ := h
  exact ⟨N,fun k hk => (h k hk).symm⟩

lemma same_trans {x y z : W.X} {i j k : ℕ}
    (h₁ : W.same x i y j) (h₂ : W.same y j z k) : W.same x i z k := by
  obtain ⟨N,h₁⟩ := h₁
  obtain ⟨L,h₂⟩ := h₂
  exact ⟨max N L, fun t ht =>
    (h₁ t (le_trans (le_max_left _ _) ht)).trans (h₂ t (le_trans (le_max_right _ _) ht))⟩

lemma step_same (i j : ℕ) (hij : i ≤ j) (x : W.X) :
    W.same x i (W.run x (W.d i j)) j := by
  refine ⟨j,fun k hk => ?_⟩
  rw [W.mul,W.chain i j k hij hk]

lemma same_anchor {x y : W.X} {i j : ℕ} (h : W.same x i y j) :
    W.run x (W.c i) = W.run y (W.c j) := by
  obtain ⟨N,h⟩ := h
  let k := max N (max i j)
  have hi : i ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hj : j ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have ht := congrArg (fun z => W.run z (W.c k)) (h k (le_max_left _ _))
  simpa only [W.mul, W.anchor i k hi, W.anchor j k hj] using ht

/-- Every class of the state limit has a representative at the first
stage, by surjectivity of the action of d(0,i). -/
lemma reachZero (x : W.X) (i : ℕ) : ∃ z, W.same x i z 0 := by
  obtain ⟨z,hz⟩ := W.onto (W.d 0 i) x
  change W.run z (W.d 0 i) = x at hz
  subst x
  exact ⟨z,W.same_symm (W.step_same 0 i (Nat.zero_le _) z)⟩

/-- Candidate representatives for the orbit of a letter in the state
limit. No action on X itself by the germ group is assumed. -/
def choices (x : W.X) (i : ℕ) : Set W.X :=
  {z | ∃ h, W.same (W.run x (W.leg h i)) (W.idx h i) z 0}

lemma identity_same (x : W.X) (i : ℕ) :
    W.same (W.run x (W.leg 1 i)) (W.idx 1 i) x i := by
  obtain ⟨N,hN⟩ := W.identity i
  refine ⟨N,fun k hk => ?_⟩
  rw [W.mul,hN k hk]

lemma compose_same (x : W.X) (i : ℕ) (h g : W.H) :
    W.same (W.run (W.run x (W.leg h i)) (W.leg g (W.idx h i))) (W.idx g (W.idx h i))
      (W.run x (W.leg (h*g) i)) (W.idx (h*g) i) := by
  obtain ⟨N,hN⟩ := W.compose h g i
  refine ⟨N,fun k hk => ?_⟩
  rw [W.mul,W.mul,W.mul,hN k hk]

lemma continue_same (x : W.X) (h : W.H) {i j : ℕ} (hij : i ≤ j) :
    W.same (W.run x (W.leg h i)) (W.idx h i)
      (W.run (W.run x (W.d i j)) (W.leg h j)) (W.idx h j) := by
  obtain ⟨N,hN⟩ := W.compatible h i j hij
  refine ⟨N,fun k hk => ?_⟩
  rw [W.mul,W.mul,W.mul,hN k hk]

lemma choices_nonempty (x : W.X) (i : ℕ) : (W.choices x i).Nonempty := by
  obtain ⟨z,hz⟩ := W.reachZero x i
  exact ⟨z,1,W.same_trans (W.identity_same x i) hz⟩

lemma choices_zero (i : ℕ) : W.zero ∈ W.choices W.zero i := by
  refine ⟨1,W.same_trans (W.identity_same W.zero i) ?_⟩
  exact ⟨0,fun k _ => by rw [W.base,W.base]⟩

lemma choices_step (x : W.X) {i j : ℕ} (hij : i ≤ j) :
    W.choices x i = W.choices (W.run x (W.d i j)) j := by
  ext z
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h,W.same_trans (W.same_symm (W.continue_same x h hij)) hh⟩
  · rintro ⟨h,hh⟩
    exact ⟨h,W.same_trans (W.continue_same x h hij) hh⟩

lemma choices_leg (x : W.X) (i : ℕ) (h : W.H) :
    W.choices x i = W.choices (W.run x (W.leg h i)) (W.idx h i) := by
  ext z
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨h⁻¹*g, W.same_trans (W.compose_same x i h (h⁻¹*g)) ?_⟩
    rwa [← mul_assoc,mul_inv_cancel,one_mul]
  · rintro ⟨g,hg⟩
    exact ⟨h*g, W.same_trans (W.same_symm (W.compose_same x i h g)) hg⟩

lemma chosen_anchor (x : W.X) (i : ℕ) {z : W.X} (hz : z ∈ W.choices x i) :
    W.run z (W.c 0) = W.run x (W.c i) := by
  obtain ⟨h,hz⟩ := hz
  rw [← W.same_anchor hz,W.mul,W.kept]

lemma chosen_fixed (x : W.X) (hx : W.fixed x) {z : W.X} (hz : z ∈ W.choices x 0) :
    W.same z 0 x 0 := by
  obtain ⟨h,hz⟩ := hz
  exact W.same_trans (W.same_symm hz) (hx h)

/-- Choose once per orbit, including at all the transported stages.
Exits agree as actual states, even when the two states on entering a
copy need only agree eventually. -/
theorem build : ∃ p, W.ExtendsAction p := by
  classical
  have select : ∀ A : Set W.X, ∃ z : W.X,
      (A.Nonempty → z ∈ A) ∧ (W.zero ∈ A → z = W.zero) := by
    intro A
    by_cases hz : W.zero ∈ A
    · exact ⟨_,fun _ => hz,fun _ => rfl⟩
    by_cases ha : A.Nonempty
    · obtain ⟨z,hz'⟩ := ha
      exact ⟨_,fun _ => hz',fun h => (hz h).elim⟩
    · exact ⟨W.zero,fun h => (ha h).elim,fun _ => rfl⟩
  choose f hf using select
  have good : ∀ i x, f (W.choices x i) ∈ W.choices x i :=
    fun i x => (hf _).1 (W.choices_nonempty x i)
  refine ⟨fun i x => f (W.choices x i), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i j hij x => congrArg f (W.choices_step x hij)
  · exact fun h i x => congrArg f (W.choices_leg x i h)
  · intro i x
    rw [← W.mul, ← W.mul x, W.chosen_anchor x i (good i x)]
  · exact fun i => (hf _).2 (W.choices_zero i)
  · exact fun x hx => W.chosen_fixed x hx (good 0 x)

end OMA.S_mo_512638.ProbeInput

namespace OMA.S_mo_512638

variable {U : Type} {M : Universe U} {X B : U}

lemma single_up {x y z : U} (h : M.up x x = M.up y z) : x = y := by
  have hy := (M.pair y z y).mpr (Or.inl rfl)
  rw [← h, M.pair] at hy
  exact (hy.elim id id).symm

lemma opair_left {x y z w : U} (h : opair M x y = opair M z w) : x = z := by
  have hx : M.mem (M.up x x) (opair M x y) :=
    (M.pair _ _ _).mpr (Or.inl rfl)
  rw [h, opair, M.pair] at hx
  exact hx.elim single_up single_up

lemma opair_right_cases {x y z w : U} (h : opair M x y = opair M z w) :
    y = z ∨ y = w := by
  have hs : M.mem (M.up x y) (opair M x y) :=
    (M.pair _ _ _).mpr (Or.inr rfl)
  rw [h, opair, M.pair] at hs
  have hy := (M.pair x y y).mpr (Or.inr rfl)
  rcases hs with h' | h'
  · rw [h', M.pair] at hy
    exact Or.inl (hy.elim id id)
  · rw [h', M.pair] at hy
    exact hy

lemma opair_eq {x y z w : U} (h : opair M x y = opair M z w) :
    x = z ∧ y = w := by
  have hx := opair_left h
  refine ⟨hx, ?_⟩
  rcases opair_right_cases h with hy | hy
  · rcases opair_right_cases h.symm with hw | hw
    · exact hy.trans (hx.symm.trans hw.symm)
    · exact hw.symm
  · exact hy

lemma fromChoice (h : ACfin M) : FPP M := by
  intro X B hp
  obtain ⟨f, hfun, hs⟩ := h B hp.1
  refine ⟨f, hfun, fun b z hb hf => hp.2.1 z b hb (hs b z hb hf), ?_⟩
  intro b c z hb hc hfb hfc
  have hz := hs b z hb hfb
  exact (hp.2.2 z (hp.2.1 z b hb hz)).unique ⟨hb, hz⟩ ⟨hc, hs c z hc hfc⟩

lemma fromFinite (h : ACfin M) : ACtwo M := by
  intro B h2
  apply h
  intro b hb
  obtain ⟨v,w,_,rfl⟩ := h2 b hb
  refine ⟨⟨v, (M.pair _ _ _).mpr (Or.inl rfl)⟩, ?_⟩
  apply ((Set.finite_singleton w).insert v).subset
  intro z hz
  exact (M.pair _ _ _).mp hz

end OMA.S_mo_512638

namespace OMA.S_mo_512638

namespace Shift

variable (C : Shift)

lemma orbit_formula (z : C.D) (n : ℕ) :
    C.step^[n] z = C.root z (C.s ^ n) := by
  induction n with
  | zero => rw [pow_zero, C.one]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, C.mul]
    rfl

lemma strict {i j : ℕ} (h : i < j) : C.s ^ i ≠ C.s ^ j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  intro he
  rw [show i.succ + k = i + (k+1) by omega, pow_add] at he
  have ht : (C.s ^ i) * 1 = C.s ^ i * (C.s ^ (k+1)) := by
    rw [mul_one]
    exact he
  have h1 := (C.left _ _ _ ht).symm
  rw [pow_succ'] at h1
  exact C.proper (C.cone _ _ h1)

lemma no_loop (z : C.D) : Function.Injective (fun i : ℕ => C.step^[i] z) := by
  intro i j h
  change C.step^[i] z = C.step^[j] z at h
  rw [C.orbit_formula, C.orbit_formula] at h
  have he := C.inj z h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (C.strict h' he).elim
  · exact h'
  · exact (C.strict h' he.symm).elim

lemma two (z : C.D) (i : ℕ) :
    C.step^[2*(i+1)] z = C.step^[2*i] (C.step (C.step z)) := by
  rw [show 2*(i+1) = 2*i+2 by omega, Function.iterate_add_apply]
  rfl

lemma evenTail_step (z w : C.D) :
    EvenTail C (C.step (C.step z)) w ↔ EvenTail C z w := by
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i+1,j, (C.two z i).trans h⟩
  · rintro ⟨i,j,h⟩
    refine ⟨i, j+1, ?_⟩
    rw [← C.two, show 2*(i+1) = 2+2*i by omega, show 2*(j+1) = 2+2*j by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, h]

lemma odd (z : C.D) : ¬EvenTail C (C.step z) z := by
  rintro ⟨i,j,h⟩
  rw [← Function.iterate_succ_apply] at h
  have : (2*i).succ = 2*j := C.no_loop z h
  omega

/-- A chart on which the distinguished shift is invisible to all
specified columns, with the old root in position e at both centers. -/
lemma hide (p : C.D) (L : Finset C.Col) :
    ∃ r, C.root r C.e = p ∧ C.root (C.step r) C.e = p ∧
      ∀ l ∈ L, C.see r l = C.see (C.step r) l := by
  choose v hv hs using fun l => C.lift (C.see p l)
  obtain ⟨r, hr, h⟩ := C.dense p L v (fun l _ => hv l)
  refine ⟨r, hr, ?_, ?_⟩
  · rw [step, ← C.mul, C.se]
    exact hr
  · intro l hl
    rw [step, C.read, h l hl, hs l]

end Shift

namespace Labels

variable {U : Type} {M : Universe U} {C : Shift} (Y : Labels M C)

def block (z : C.D) := M.up (Y.cls z) (Y.cls (C.step z))

lemma neq (z : C.D) : Y.cls z ≠ Y.cls (C.step z) := by
  intro he
  have hy := (Y.members z (Y.label z)).mpr ⟨z,rfl,0,0,rfl⟩
  rw [he] at hy
  obtain ⟨w, hw, heven⟩ := (Y.members _ _).mp hy
  rw [← Y.inj hw] at heven
  exact C.odd z heven

lemma periodic (z : C.D) : Y.cls (C.step (C.step z)) = Y.cls z := by
  apply M.ext
  intro u
  simp only [Y.members, C.evenTail_step]

lemma same (z : C.D) : Y.block (C.step z) = Y.block z := by
  apply M.ext
  intro u
  rw [block, block, Y.periodic, M.pair, M.pair, or_comm]

lemma constant_somewhere (S : U) :
    ∃ z, M.mem (Y.label z) S ↔ M.mem (Y.label (C.step z)) S := by
  obtain ⟨p,L,hs⟩ := Y.decision S
  obtain ⟨z,hz,hstep,hcol⟩ := C.hide p L
  exact ⟨z, hs z (C.step z) C.e hz hstep hcol⟩

lemma impossible (g : U) (hg : Selects M g Y.pairs) : False := by
  obtain ⟨S,hS⟩ := Y.sep g
  obtain ⟨z,he⟩ := Y.constant_somewhere S
  rw [hS, hS] at he
  change app M g (Y.block z) (Y.cls z) ↔
    app M g (Y.block (C.step z)) (Y.cls (C.step z)) at he
  rw [Y.same] at he
  have hb : M.mem (Y.block z) Y.pairs := (Y.blocks _).mpr ⟨z,rfl⟩
  obtain ⟨w, h, _⟩ := hg.1.1 _ hb
  have hi := hg.2 _ _ hb h
  have hz : app M g (Y.block z) (Y.cls z) := by
    rcases (M.pair _ _ _).mp hi with hw|hw
    · exact hw ▸ h
    · exact he.mpr (hw ▸ h)
  exact Y.neq z ((hg.1.1 _ hb).unique hz (he.mp hz))

include Y in
theorem failure : ¬ACtwo M ∧ ¬ACfin M := by
  have hn : ¬ACtwo M := by
    intro h
    obtain ⟨g,hg⟩ := h Y.pairs (by
      intro b hb
      obtain ⟨z,hz⟩ := (Y.blocks _).mp hb
      exact ⟨_,_,Y.neq z,hz⟩)
    exact Y.impossible g hg
  exact ⟨hn, fun h => hn (fromFinite h)⟩

end Labels

end OMA.S_mo_512638

namespace OMA.S_mo_512638

variable {U : Type} {M : Universe U} {D : Frame U} {B X : U}

/-- Only the actual block is counted. The argument imposes no common
upper bound on all blocks, and it never enumerates the family. -/
lemma finiteLifting (hp : Partition M X B) (h : D.Local M X B)
    {b z : U} (hb : M.mem b B) (hz : M.mem z b) {v : D.T}
    (hv : v ∣ D.a) (hy : D.available v b) : D.available v z := by
  let T := {w | M.mem w b}
  have hf : T.Finite := (hp.1 b hb).2
  let _ := hf.fintype
  obtain ⟨w, hw, same, lower⟩ := h.repeatOver b z hb hz v hv hy (Fintype.card T + 1)
  by_contra hn
  let q : Fin (Fintype.card T + 1) → T := fun i => ⟨w i, hw i⟩
  have inj : Function.Injective q := by
    intro i j he
    by_contra ne
    exact hn (lower i (same i j ne (congrArg Subtype.val he)))
  have hc := Fintype.card_le_of_injective q inj
  rw [Fintype.card_fin] at hc
  exact Nat.not_succ_le_self _ hc

lemma exactLift (hp : Partition M X B) (h : D.Local M X B)
    {b z : U} (hb : Block M B D b) (hz : M.mem z b) : Point M X D z := by
  refine ⟨hp.2.1 z b hb.1 hz, ?_⟩
  intro v hv
  have he := hb.2 v hv
  exact ⟨fun av => he.mp (h.image b z hb.1 hz v hv av),
    fun hc => finiteLifting hp h hb.1 hz hv (he.mpr hc)⟩

lemma onBlock (h : D.Local M X B) {b : U} (hb : Block M B D b)
    (g : D.G) : Block M B D (D.move g b) := by
  obtain ⟨h',_,he⟩ := h.transport g b hb.2 (.inr hb.1)
  exact ⟨he.mpr hb.1,h'⟩

lemma onPoint (h : D.Local M X B) {z : U} (hz : Point M X D z)
    (g : D.G) : Point M X D (D.move g z) := by
  obtain ⟨h',he,_⟩ := h.transport g z hz.2 (.inl hz.1)
  exact ⟨he.mpr hz.1,h'⟩

namespace Frame
variable {b z : U} {g k : D.G}

lemma invMove (D : Frame U) (g : D.G) (z : U) : D.move g⁻¹ (D.move g z) = z := by
  rw [← D.prod, inv_mul_cancel, D.ident]

lemma moveInv (D : Frame U) (g : D.G) (z : U) : D.move g (D.move g⁻¹ z) = z := by
  rw [← D.prod, mul_inv_cancel, D.ident]

lemma moveInjective (D : Frame U) (g : D.G) : Function.Injective (D.move g) :=
  Function.LeftInverse.injective (D.invMove g)

lemma fixesGroup (D : Frame U) (b : U) : D.groupLike (D.fixes b) := by
  refine ⟨D.ident b, ?_, ?_, b, rfl⟩
  · intro g k hg hk
    change D.move g b = b at hg
    change D.move k b = b at hk
    change D.move (g*k) b = b
    rw [D.prod, hk, hg]
  · intro g hg
    change D.move g b = b at hg
    change D.move g⁻¹ b = b
    calc
      _ = D.move g⁻¹ (D.move g b) := congrArg _ hg.symm
      _ = b := D.invMove g b

lemma together_iff : D.together (D.fixes b) g k ↔ D.move g b = D.move k b := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    change D.move r b = b at hr
    rw [D.prod, hr]
  · intro he
    refine ⟨g⁻¹*k, ?_, ?_⟩
    · change D.move (g⁻¹*k) b = b
      rw [D.prod, ← he, D.invMove]
    · rw [← mul_assoc, mul_inv_cancel, one_mul]

lemma slot_iff (h : D.Probe) {H : Set D.G} (hg : D.groupLike H) :
    D.slot H g = D.slot H k ↔ D.together H g k := by
  unfold slot
  rw [h.classEq H hg]
  constructor
  · rintro ⟨r,hr,he⟩
    rw [D.compose] at he
    exact ⟨r, hr, D.free he⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r, hr, D.compose _ _ _⟩

lemma fixes_slot (h : D.Probe) :
    D.slot (D.fixes b) g = D.slot (D.fixes b) k ↔ D.move g b = D.move k b :=
  (slot_iff h (D.fixesGroup b)).trans together_iff

/-- Passage from a chosen orbit representative in the state limit to
one stage working simultaneously for all visible columns. -/
lemma match_tail (h : D.Probe) {H : Set D.G} (hH : D.groupLike H) :
    ∃ i, ∀ j ≥ i, D.copies (D.slot H 1) j := by
  classical
  have hh : ∀ l, ∃ i, ∀ j ≥ i,
      D.paint (D.slot H 1 * D.n j) l = D.paint (D.n j) l := by
    intro l
    obtain ⟨g,_,hg⟩ := h.orbit H hH l
    rw [h.fixed] at hg
    obtain ⟨i,hi⟩ := h.directLimit l _ _ hg
    exact ⟨i, fun j hj => by simpa only [one_mul] using hi j hj⟩
  choose m hm using hh
  let _ := Fintype.ofFinite D.L
  obtain ⟨i,hi⟩ := (Finset.univ.image m).exists_nat_subset_range
  refine ⟨i, ?_⟩
  intro j hj
  funext l
  have ht : m l < i :=
    Finset.mem_range.mp (hi (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩))
  exact hm l j (ht.le.trans hj)

lemma firstMatch (h : D.Probe) (b : U) :
    ∃ i, First (D.copies (D.slot (D.fixes b) 1)) i := by
  classical
  obtain ⟨i,hi⟩ := match_tail h (D.fixesGroup b)
  have hx : ∃ k, D.copies (D.slot (D.fixes b) 1) k := ⟨i,hi i le_rfl⟩
  exact ⟨Nat.find hx, Nat.find_spec hx, fun _ he => Nat.find_min' hx he⟩

end Frame

end OMA.S_mo_512638

namespace OMA.S_mo_512638

variable {U : Type} {M : Universe U} {D : Frame U} {B X : U}
  {b c z w y v : U} {g k : D.G}

lemma First.unique {P : ℕ → Prop} {i j : ℕ} (hi : First P i) (hj : First P j) : i = j :=
  Nat.le_antisymm (hi.2 _ hj.1) (hj.2 _ hi.1)

namespace Frame

lemma a_base (D : Frame U) : D.a ∣ D.p := dvd_mul_right _ _

lemma unavailable (h : D.Local M X B) (hn : ¬D.quiet) (hz : D.exactAt z) :
    ¬D.available D.p z := by
  intro ha
  exact hn ((hz _ (dvd_refl _)).mp (h.upward _ _ _ D.a_base (dvd_refl _) ha))

lemma stage (h : D.Local M X B) (hz : D.exactAt z) (i : ℕ) :
    D.available (D.n i) z := (hz _ (h.bounded i)).mpr ⟨i,dvd_refl _⟩

lemma slot_base (h : D.Probe) (H : Set D.G) (hH : D.groupLike H) (g : D.G) :
    D.slot H g ∣ D.p := ⟨D.p,(h.gate H hH g).symm⟩

lemma deep_base (h : D.Local M X B) (b : U) (i : ℕ) :
    (D.slot (D.fixes b) 1 * D.n i) ∣ D.p := by
  obtain ⟨r,hr⟩ := dvd_trans (h.bounded i) D.a_base
  refine ⟨r, ?_⟩
  rw [mul_assoc, ← hr, h.gate _ (D.fixesGroup b)]

/-- Exact availability of the copied value. In the downward direction
use only the cone equations of the probe. In the other direction use
descent to rule out a representation at any excluded position. -/
lemma copied (h : D.Local M X B) (hn : ¬D.quiet) (b : U) {i : ℕ}
    (hi : D.copies (D.slot (D.fixes b) 1) i) (hz : Point M X D z) :
    Point M X D (D.paste (D.slot (D.fixes b) 1) i z) ∧
    D.available (D.slot (D.fixes b) 1) (D.paste (D.slot (D.fixes b) 1) i z) := by
  have hg := D.fixesGroup b
  obtain ⟨hx,ha,href⟩ := h.copyTo _ (h.gate _ hg 1) i hi z hz.1 (stage h hz.2 i)
  have ht := h.upward _ _ _ (dvd_mul_right _ _) (deep_base h b i) ha
  refine ⟨⟨hx, ?_⟩, ht⟩
  intro v hv
  constructor
  · intro hc
    by_contra hout
    have hm := h.exitCone _ hg 1 v hv hout
    exact unavailable h hn hz.2 (href (h.descent _ _ _ hm ht hc))
  · rintro ⟨j,hj⟩
    exact h.upward _ _ _ (dvd_trans hj (h.path _ hg 1 j)) (slot_base h.toProbe _ hg 1) ht

end Frame

lemma makeMarker (h : D.Local M X B) (b : U) (hz : Point M X D z) :
    ∃ w, Point M X D w ∧ Marked D b z w := by
  by_cases hq : D.quiet
  · exact ⟨z, hz, .inl ⟨hq, rfl⟩⟩
  obtain ⟨i,hi⟩ := Frame.firstMatch h.toProbe b
  exact ⟨_,(Frame.copied h hq b hi.1 hz).1,.inr ⟨hq,i,hi,rfl⟩⟩

namespace Marked

lemma single (hw : Marked D b z w) (hv : Marked D b z v) : w = v := by
  rcases hw with ⟨hq,rfl⟩ | ⟨hn,i,hi,rfl⟩ <;>
    rcases hv with ⟨hq',rfl⟩ | ⟨hn',j,hj,rfl⟩
  · rfl
  · exact (hn' hq).elim
  · exact (hn hq').elim
  · rw [hi.unique hj]

lemma atSlot (h : D.Local M X B) (hn : ¬D.quiet) (hz : Point M X D z)
    (hw : Marked D b z w) : D.available (D.slot (D.fixes b) 1) w := by
  rcases hw with ⟨hq,_⟩|⟨_,_,hi,rfl⟩
  · exact (hn hq).elim
  · exact (Frame.copied h hn b hi.1 hz).2

lemma onCopy (h : D.Local M X B) (hn : ¬D.quiet)
    (hz : Point M X D z) (hw : Point M X D w) (ht : Marked D b z w) (g : D.G) :
    D.available (D.slot (D.fixes b) g) (D.move g w) :=
  h.shifted _ (D.fixesGroup b) _ _ hw.2 hw.1 (ht.atSlot h hn hz)

lemma coherence (h : D.Local M X B) (hz : Point M X D z) (hw : Point M X D w)
    (ht : Marked D b z w) (he : D.move g b = D.move k b) :
    D.move g w = D.move k w := by
  by_cases hq : D.quiet
  · rw [h.quietGroup hq g, h.quietGroup hq k]
  have he' : D.move (k⁻¹*g) b = D.move 1 b := by
    rw [D.prod, he, D.invMove, D.ident]
  have hslot := (Frame.fixes_slot h.toProbe).mpr he'
  have hfixed := h.pointwise _ (D.fixesGroup b) _ _ hw.2 hw.1 (ht.atSlot h hq hz) hslot
  apply D.moveInjective k⁻¹
  rw [← D.prod, D.invMove]
  exact hfixed

lemma sameBirth (h : D.Local M X B) (hz : Point M X D z) (hy : Point M X D y)
    (ht : Marked D b z w) (hu : Marked D c y w) (hH : D.fixes b = D.fixes c) :
    z = y := by
  rcases ht with ⟨hq,hw⟩ | ⟨hn,i,hi,hw⟩ <;>
    rcases hu with ⟨hq',hv⟩ | ⟨hn',j,hj,hv⟩
  · exact hw.symm.trans hv
  · exact (hn' hq).elim
  · exact (hn hq').elim
  · rw [hH] at hi hw
    have hij := hi.unique hj
    subst j
    exact h.reflectEq _ (h.gate _ (D.fixesGroup c) 1) _ hi.1 z y hz.1 hy.1
      (Frame.stage h hz.2 _) (Frame.stage h hy.2 _) (hw.symm.trans hv)

/-- If outputs agree after transport, the lifted inputs agree and the
two transporters have the same coset at the first block. -/
lemma separation (h : D.Local M X B) (hz : Point M X D z) (hy : Point M X D y)
    (hw : Point M X D w) (hv : Point M X D v)
    (ht : Marked D b z w) (hu : Marked D c y v) (he : D.move g w = D.move k v) :
    z = y ∧ D.move g b = D.move k b := by
  by_cases hq : D.quiet
  · simp only [h.quietGroup hq g, h.quietGroup hq k, D.ident] at he
    rw [h.quietGroup hq g, h.quietGroup hq k]
    have hw' : w = z := ht.elim And.right (fun hr => (hr.1 hq).elim)
    have hv' : v = y := hu.elim And.right (fun hr => (hr.1 hq).elim)
    exact ⟨hw'.symm.trans (he.trans hv'),rfl⟩
  have hg := D.fixesGroup b
  have hk := D.fixesGroup c
  have notBase : ¬D.meetBase (D.slot (D.fixes b) g) (D.slot (D.fixes c) k) := by
    intro hm
    have ha := ht.onCopy h hq hz hw g
    have ha' := hu.onCopy h hq hy hv k
    rw [← he] at ha'
    exact Frame.unavailable h hq (onPoint h hw g).2 (h.descent _ _ _ hm ha ha')
  have hH : D.fixes b = D.fixes c := by
    by_contra hn
    exact notBase (h.births _ _ hg hk hn g k)
  rw [← hH] at notBase
  have hslot : D.slot (D.fixes b) g = D.slot (D.fixes b) k := by
    by_contra hn
    exact notBase (h.letters _ hg _ _ hn)
  have hb := (Frame.fixes_slot h.toProbe).mp hslot
  have hsame := ht.coherence h hz hw hb
  have hwv := D.moveInjective k (hsame.symm.trans he)
  subst v
  exact ⟨ht.sameBirth h hz hy hu hH, hb⟩

end Marked

end OMA.S_mo_512638

namespace OMA.S_mo_512638

variable {U : Type} {M : Universe U} {D : Frame U} {B X : U}
  {b c z w y v : U} {g k : D.G}

/-- Make the same choices at a fixed vertex in each orbit of components,
then take the group closure. -/
def strategy : Rule :=
  .translate (.representativeRows (.leastInRow .membership))

def Minimal (D : Frame U) (b : U) :=
  ∀ g, D.before b (D.move g b)

def Lift (M : Universe U) (X B : U) (D : Frame U) (b z : U) :=
  (Block M B D b ∧ Point M X D z ∧ M.mem z b) ∧
    ∀ w, (Block M B D b ∧ Point M X D w ∧ M.mem w b) → D.before z w

lemma strategy_iff : strategy.eval M X B D b w ↔
    Point M X D w ∧ ∃ z, (Lift M X B D b z ∧ Minimal D b) ∧ Marked D b z w := by
  simp only [strategy, Rule.eval, Lift, Minimal]

lemma liftExists (hp : Partition M X B) (h : D.Local M X B) (hb : Block M B D b) :
    ∃! z, Lift M X B D b z := by
  obtain ⟨z,hz⟩ := (hp.1 b hb.1).1
  exact h.order (fun z => Block M B D b ∧ Point M X D z ∧ M.mem z b)
    ⟨z, hb, exactLift hp h hb hz, hz⟩

lemma repExists (h : D.Local M X B) (b : U) :
    ∃ c g, b = D.move g c ∧ Minimal D c := by
  obtain ⟨c, ⟨⟨g,hg⟩,hmin⟩,_⟩ := h.order (fun z => ∃ g, z = D.move g b)
    ⟨b,1,(D.ident b).symm⟩
  refine ⟨c,g⁻¹,?_,?_⟩
  · rw [hg, D.invMove]
  · intro k
    exact hmin _ ⟨k*g, by rw [hg, D.prod]⟩

lemma repUnique (h : D.Local M X B) (hb : Minimal D b) (hc : Minimal D c)
    (he : D.move g b = D.move k c) : b = c := by
  have uniq := h.order (fun z => ∃ g, z = D.move g b) ⟨b,1,(D.ident b).symm⟩
  have hcb : c = D.move (k⁻¹*g) b := by rw [D.prod, he, D.invMove]
  apply uniq.unique
  · refine ⟨⟨1,(D.ident b).symm⟩,?_⟩
    rintro _ ⟨r,rfl⟩
    exact hb r
  · refine ⟨⟨_,hcb⟩,?_⟩
    rintro _ ⟨r,rfl⟩
    have hb' : b = D.move (g⁻¹*k) c := by rw [D.prod, ← he, D.invMove]
    rw [hb', ← D.prod]
    apply hc

namespace Close

lemma types (h : D.Local M X B) (he : Close M X B D strategy b w) :
    Block M B D b ∧ Point M X D w := by
  obtain ⟨c,v,g,hr,rfl,rfl⟩ := he
  obtain ⟨hv,_,⟨hz,_⟩,_⟩ := strategy_iff.mp hr
  exact ⟨onBlock h hz.1.1 g, onPoint h hv g⟩

lemma total (hp : Partition M X B) (h : D.Local M X B) (hb : Block M B D b) :
    ∃ w, Close M X B D strategy b w := by
  obtain ⟨c,g,hg,hc⟩ := repExists h b
  have hc' : Block M B D c := by
    have ht := onBlock h hb g⁻¹
    rwa [hg,D.invMove] at ht
  obtain ⟨z,hz,_⟩ := liftExists hp h hc'
  obtain ⟨w,hw,ht⟩ := makeMarker h c hz.1.2.1
  exact ⟨D.move g w,c,w,g,strategy_iff.mpr ⟨hw,z,⟨hz,hc⟩,ht⟩,hg,rfl⟩

lemma functional (hp : Partition M X B) (h : D.Local M X B)
    (h₁ : Close M X B D strategy b w) (h₂ : Close M X B D strategy b v) : w = v := by
  obtain ⟨b₁,w₁,g,r₁,hg,rfl⟩ := h₁
  obtain ⟨b₂,w₂,k,r₂,hk,rfl⟩ := h₂
  obtain ⟨hw₁,z₁,⟨hz₁,hb₁⟩,ht₁⟩ := strategy_iff.mp r₁
  obtain ⟨_,z₂,⟨hz₂,hb₂⟩,ht₂⟩ := strategy_iff.mp r₂
  have he := hg.symm.trans hk
  have hrep := repUnique h hb₁ hb₂ he
  subst b₂
  have hlift := (liftExists hp h hz₁.1.1).unique hz₁ hz₂
  subst z₂
  have hm := ht₁.single ht₂
  subst w₂
  exact ht₁.coherence h hz₁.1.2.1 hw₁ he

lemma injective (hp : Partition M X B) (h : D.Local M X B)
    (h₁ : Close M X B D strategy b w) (h₂ : Close M X B D strategy c w) : b = c := by
  obtain ⟨b₁,w₁,g,r₁,rfl,hg⟩ := h₁
  obtain ⟨b₂,w₂,k,r₂,rfl,hk⟩ := h₂
  obtain ⟨hw₁,z₁,⟨hz₁,_⟩,ht₁⟩ := strategy_iff.mp r₁
  obtain ⟨hw₂,z₂,⟨hz₂,_⟩,ht₂⟩ := strategy_iff.mp r₂
  obtain ⟨he,hs⟩ := Marked.separation h hz₁.1.2.1 hz₂.1.2.1 hw₁ hw₂ ht₁ ht₂
    (hg.symm.trans hk)
  subst z₂
  have hb := (hp.2.2 z₁ hz₁.1.2.1.1).unique
    ⟨hz₁.1.1.1,hz₁.1.2.2⟩ ⟨hz₂.1.1.1,hz₂.1.2.2⟩
  subst b₂
  exact hs

end Close

namespace Charts

variable (C : Charts M X B)

def R (b z : U) := ∃ i, Close M X B (C.chart i) strategy b z

lemma R_types (he : C.R b z) : M.mem b B ∧ M.mem z X := by
  obtain ⟨i, hi⟩ := he
  obtain ⟨hb,hz⟩ := hi.types (C.data i)
  exact ⟨hb.1,hz.1⟩

lemma R_unique (hp : Partition M X B) (h₁ : C.R b w) (h₂ : C.R b v) : w = v := by
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  have hb := (hi.types (C.data i)).1
  have hij := C.unique b (.inr hb.1) i j hb.2 (hj.types (C.data j)).1.2
  subst j
  exact Close.functional hp (C.data i) hi hj

lemma R_inj (hp : Partition M X B) (h₁ : C.R b w) (h₂ : C.R c w) : b = c := by
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  have hw := (hi.types (C.data i)).2
  have hij := C.unique w (.inl hw.1) i j hw.2 (hj.types (C.data j)).2.2
  subst j
  exact Close.injective hp (C.data i) hi hj

lemma applyRule : ∃ g, (∀ b z, app M g b z ↔ C.R b z) ∧
    ∀ p, M.mem p g → ∃ b z, M.mem b B ∧ p = opair M b z := by
  obtain ⟨g,hg⟩ := C.graph strategy
  refine ⟨g, ?_, ?_⟩
  · intro b z
    rw [app,hg]
    constructor
    · rintro ⟨i,c,w,he,h⟩
      obtain ⟨rfl,rfl⟩ := opair_eq he
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨i,b,z,rfl,h⟩
  · intro p hp
    obtain ⟨i,b,z,he,h⟩ := (hg p).mp hp
    exact ⟨b,z,(h.types (C.data i)).1.1,he⟩

end Charts

theorem comparison (h : Presented M) : FPP M := by
  intro X B hp
  obtain ⟨C⟩ := h X B hp
  obtain ⟨g,hgraph,hmap⟩ := C.applyRule
  refine ⟨g, ⟨?_,hmap⟩, ?_, ?_⟩
  · intro b hb
    obtain ⟨i,hi⟩ := C.cover b hb
    obtain ⟨z,hz⟩ := Close.total hp (C.data i) ⟨hb,hi⟩
    exact ⟨z,(hgraph b z).mpr ⟨i,hz⟩,
      fun w hw => C.R_unique hp ((hgraph b w).mp hw) ⟨i,hz⟩⟩
  · intro b z _ hz
    exact (C.R_types ((hgraph b z).mp hz)).2
  · intro b c z _ _ hb hc
    exact C.R_inj hp ((hgraph b z).mp hb) ((hgraph c z).mp hc)

end OMA.S_mo_512638

open OMA.S_mo_512638

theorem OMA.solution : type_of% @OMA.S_mo_512638.main := by
  exact ⟨stateSolutions, ProbeInput.build, fun _ _ h => fromChoice h,
    fun _ _ h => comparison h, fun _ _ _ Y => Y.failure,
    fun _ _ _ h Y => ⟨comparison h, Y.failure⟩⟩
