import research.KotzigCorrelationTail
import research.KotzigLeafMatching

/-! # Uniform shift regularity for cyclic vertex and colour reservoirs

A colour coin occurs at opposite offsets in the cyclic host. The diagonal
is assigned an arbitrary colour, so a fibre contains at most three points.
At any nonzero shift there are at most three coincident-coordinate terms.
-/
namespace KotzigCyclicRegularity
open Finset KotzigLeaf KotzigReservoir KotzigCyclicPrescribed KotzigRandomSwitcher KotzigShiftEnergy
open KotzigCorrelationTail KotzigFinishingLaw

noncomputable def offset {n : ℕ} (hn : 0 < n) (x : Host n) := nd n hn 0 x

theorem colour_fibre {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (univ.filter (fun x => offset hn x = i)).card ≤ 3 := by
  have sub : univ.filter (fun x => offset hn x = i) ⊆ insert 0 (endpoints 0 i) := by
    intro x hx
    by_cases e : x = 0
    · simp [e]
    · exact mem_insert_of_mem ((nd_eq_iff hn (fun h => e h.symm) i).mp (mem_filter.mp hx).2)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by rw [endpoints_card]))

private theorem opposite {n : ℕ} (hn : 0 < n) {x y : Host n} (hx : x ≠ 0) (hy : y ≠ 0)
    (eq : offset hn x = offset hn y) : x = y ∨ x = -y := by
  let i := offset hn y
  have a : x ∈ endpoints 0 i := (nd_eq_iff hn hx.symm i).mp eq
  have b : y ∈ endpoints 0 i := (nd_eq_iff hn hy.symm i).mp rfl
  simp only [endpoints,zero_add,zero_sub,mem_insert,mem_singleton] at a b
  rcases a with a|a <;> rcases b with b|b <;> simp [a,b]

theorem colour_collision {n : ℕ} (hn : 0 < n) (d : Host n) (ne : d ≠ 0) :
    (univ.filter (fun x => offset hn x = offset hn (x+d))).card ≤ 3 := by
  let F := univ.filter (fun x : Host n => x+x = -d)
  have one : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact midpoint_injective ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have sub : univ.filter (fun x => offset hn x = offset hn (x+d)) ⊆ insert 0 (insert (-d) F) := by
    intro x hx
    by_cases h : x = 0
    · simp [h]
    by_cases h' : x+d = 0
    · have eq : x = -d := eq_neg_of_add_eq_zero_left h'
      simp [eq]
    obtain e|e := opposite hn h h' (mem_filter.mp hx).2
    · exact (ne (by simpa using e.symm)).elim
    · apply mem_insert_of_mem; apply mem_insert_of_mem
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      calc x+x = -(x+d)+x := congrArg (fun y => y+x) e
           _ = -d := by abel
  have a := card_insert_le (0:Host n) (insert (-d) F)
  have b := card_insert_le (-d) F
  exact (card_le_card sub).trans (by omega)

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}

omit [DecidableEq G] in
private theorem translated (label : G → Fin m) (d : G) (i : Fin m) :
    (univ.filter (fun x => label (x+d) = i)).card = (univ.filter (fun x => label x = i)).card := by
  let T := univ.filter (fun x => label (x+d) = i)
  let f := Equiv.addRight d
  have eq : T.map f.toEmbedding = univ.filter (fun x => label x = i) := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · intro h
      refine mem_map.mpr ⟨y-d,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa using (mem_filter.mp h).2
      · simp [f]
  simpa [T] using congrArg Finset.card eq

private theorem load (label : G → Fin m) (fibre : ∀ i, (univ.filter (fun x => label x = i)).card ≤ 3)
    (d : G) (i : Fin m) : (univ.filter (fun x => label x = i ∨ label (x+d) = i)).card ≤ 6 := by
  rw [filter_or]
  have h := card_union_le (univ.filter (fun x => label x = i)) (univ.filter (fun x => label (x+d) = i))
  rw [translated] at h
  exact h.trans (by have := fibre i; omega)

def Regular (label : G → Fin m) (p κ : ℝ) (w : Fin m → Bool) : Prop :=
  ∀ d : G, d ≠ 0 → |corr (fun x => centred p (w (label x))) d| < κ*Fintype.card G

/-- A nonzero shift correlation rarely exceeds κ|G|. This union bound is
exponentially small even after multiplication by |G|. -/
theorem failure (label : G → Fin m) (size : m ≤ Fintype.card G)
    (fibre : ∀ i, (univ.filter (fun x => label x = i)).card ≤ 3)
    (collide : ∀ d : G, d ≠ 0 → (univ.filter (fun x => label x = label (x+d))).card ≤ 3)
    (p κ : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1) :
    prob (bitMass p) (fun w => ¬Regular label p κ w) ≤
      Fintype.card G*(2*Real.exp (κ/96-κ^2*Fintype.card G/576)) := by
  classical
  let N : ℝ := Fintype.card G
  let t := κ/288
  let B (d : G) (w : Fin m → Bool) := d ≠ 0 ∧ κ*N ≤ |corr (fun x => centred p (w (label x))) d|
  have each (d : G) : prob (bitMass p) (B d) ≤ 2*Real.exp (κ/96-κ^2*N/576) := by
    by_cases ne : d = 0
    · simp [ne,B,prob]; positivity
    have h := KotzigCorrelationTail.tail label (fun x => label (x+d)) 6 (load label fibre d)
      p t (κ*N-3) p0 p1 (by dsimp [t]; positivity) (by dsimp [t]; norm_num; linarith)
    apply le_trans (prob_mono _ (fun w => bitMass_nonneg p0 p1 w) ?_) (le_trans h ?_)
    · intro w hw
      change κ*N-3+_ ≤ |corr (fun x => centred p (w (label x))) d|
      have b : ((univ.filter (fun x => label x = label (x+d))).card:ℝ) ≤ 3 := by exact_mod_cast collide d ne
      linarith [hw.2]
    · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have h := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ N by dsimp [N]; exact_mod_cast size) (sq_nonneg (t*12))
      dsimp [t] at *
      linarith
  have union : prob (bitMass p) (fun w => ¬Regular label p κ w) ≤ ∑ d, prob (bitMass p) (B d) := by
    unfold prob
    rw [sum_comm]
    apply sum_le_sum
    intro w _
    by_cases bad : ¬Regular label p κ w
    · rw [if_pos bad]
      unfold Regular at bad
      push Not at bad
      obtain ⟨d,ne,high⟩ := bad
      have ok : B d w := ⟨ne,high⟩
      have z := single_le_sum (s:=univ) (f:=fun d => if B d w then bitMass p w else 0)
        (fun i _ => by split <;> first | exact bitMass_nonneg p0 p1 w | exact le_rfl) (mem_univ d)
      rw [if_pos ok] at z
      apply z.trans
      apply sum_le_sum
      intro j _
      by_cases b : B j w <;> simp [b]
    · rw [if_neg bad]
      apply sum_nonneg; intro d _; split <;> first | exact bitMass_nonneg p0 p1 w | exact le_rfl
  exact union.trans (by simpa [N] using sum_le_sum (s:=univ) (fun d _ => each d))

theorem vertex_failure {n : ℕ} (p κ : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1) :
    prob (bitMass p) (fun w => ¬Regular (id : Host n → Host n) p κ w) ≤
      (2*n+1:ℕ)*(2*Real.exp (κ/96-κ^2*(2*n+1:ℕ)/576)) := by
  apply (failure (id : Host n → Host n) (by simp [Host]) (by
    intro i
    have eq : univ.filter (fun x : Host n => id x = i) = {i} := by ext x; simp
    rw [eq,card_singleton]; decide)
    (by intro d ne; simp [ne]) p κ p0 p1 κ0 κ1).trans_eq
  simp [Host]

theorem colour_failure {n : ℕ} (hn : 0 < n) (p κ : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (κ0 : 0 < κ) (κ1 : κ ≤ 1) :
    prob (bitMass p) (fun w => ¬Regular (offset hn) p κ w) ≤
      (2*n+1:ℕ)*(2*Real.exp (κ/96-κ^2*(2*n+1:ℕ)/576)) := by
  apply (failure (offset hn) (by simp [Host]; omega) (colour_fibre hn) (colour_collision hn)
    p κ p0 p1 κ0 κ1).trans_eq
  simp [Host]

/-- Uniform exceptional-shift count for any set chosen after seeing the sample. -/
theorem exceptional (label : G → Fin m) (p κ τ : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (κ0 : 0 ≤ κ) (τ0 : 0 ≤ τ) (w : Fin m → Bool) (good : Regular label p κ w) (A : Finset G) :
    let f := fun x => centred p (w (label x))
    let B := univ.filter (fun d => τ ≤ |∑ a ∈ A, f (a+d)|)
    (B.card:ℝ)*τ^2 ≤ A.card*(Fintype.card G+κ*(Fintype.card G:ℝ)^2) := by
  classical
  intro f B
  let N : ℝ := Fintype.card G
  have diag : |corr f 0| ≤ N := by
    apply (abs_sum_le_sum_abs ..).trans
    have each (x : G) : |f x*f (x+0)| ≤ 1 := by
      rw [add_zero,abs_mul]
      exact (mul_le_mul (centre_abs p p0 p1 _) (centre_abs p p0 p1 _) (abs_nonneg _) zero_le_one).trans_eq (by ring)
    simpa [N] using sum_le_sum (s:=univ) (fun x _ => each x)
  have corrSum : (∑ d, |corr f d|) ≤ N+κ*N^2 := by
    calc
      _ ≤ ∑ d : G, ((if d = 0 then N else 0)+κ*N) := by
        apply sum_le_sum
        intro d _
        by_cases eq : d = 0
        · subst d; simp; linarith [mul_nonneg κ0 (show 0 ≤ N by dsimp [N]; positivity)]
        · simpa [eq] using (good d eq).le
      _ = _ := by simp [sum_add_distrib,N]; ring
  have out : (B.card:ℝ)*τ^2 ≤ ∑ d, (∑ a ∈ A, f (a+d))^2 := by
    calc
      _ = ∑ _d ∈ B, τ^2 := by simp
      _ ≤ ∑ d ∈ B, (∑ a ∈ A, f (a+d))^2 := by
        apply sum_le_sum; intro d hd
        simpa only [sq_abs] using pow_le_pow_left₀ τ0 (mem_filter.mp hd).2 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact out.trans ((row_bound f A).trans (mul_le_mul_of_nonneg_left corrSum (Nat.cast_nonneg _)))

end KotzigCyclicRegularity
