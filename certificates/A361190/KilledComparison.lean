import FreeEndpointLimit

/-! Domination of the registered R2 killed kernel by the unrestricted walk.
The map from intermediate sites to the summation indices of the free
convolution is injective on feasible paths. -/
namespace A361190Block
open Finset Filter
noncomputable section
abbrev Site := ℕ × ℕ
def feasible (n : ℕ) (x y : Site) : Prop := x.1 ≤ y.1+n ∧ y.2 ≤ x.2+2*n
instance (n : ℕ) (x y : Site) : Decidable (feasible n x y) := by unfold feasible; infer_instance
def ups (n : ℕ) (x y : Site) := y.1+n-x.1
def lefts (n : ℕ) (x y : Site) := x.2+2*n-y.2
def between (n : ℕ) (x y : Site) :=
  if feasible n x y then free n (ups n x y+lefts n x y) (ups n x y) else 0
def edge (x y : Site) : ℝ :=
  if feasible 1 x y then mass (ups 1 x y,lefts 1 x y) else 0

theorem free_nonneg (n k u : ℕ) : 0≤free n k u := by
  cases n with
  | zero => simp only [free]; split <;> norm_num
  | succ n => rw [free_formula]; unfold scale; positivity

private theorem edge_nn (x y : Site) : 0≤edge x y := by
  unfold edge; split; exact nonneg _; rfl

private theorem free_step (n k u : ℕ) :
    free (n+1) k u = ∑ q ∈ range (k+1) ×ˢ antidiagonal u,
      free n q.1 q.2.1 * single (k-q.1) q.2.2 := by
  rw [sum_product]
  cases n with
  | zero =>
    simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [free, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', ite_mul]
  | succ n => rfl

private theorem compatible {n : ℕ} {x z y : Site} (p : feasible 1 x z) (q : feasible n z y) :
    feasible (n+1) x y ∧ ups 1 x z + ups n z y = ups (n+1) x y ∧
    lefts 1 x z + lefts n z y = lefts (n+1) x y := by
  unfold feasible at *; unfold ups lefts
  omega

theorem between_plane (n : ℕ) (x y : Site) :
    between n x y = plane n ((y.1:ℤ)-x.1) ((y.2:ℤ)-x.2) := by
  have crit : feasible n x y ↔ 0≤(n:ℤ)+(y.1-x.1:ℤ) ∧ 0≤2*(n:ℤ)-(y.2-x.2:ℤ) := by
    unfold feasible; omega
  by_cases h : feasible n x y
  · rw [between,if_pos h,plane,if_pos (crit.mp h)]
    unfold ups lefts
    have hp := crit.mp h
    congr 1 <;> omega
  · rw [between,if_neg h,plane,if_neg (mt crit.mpr h)]

/-- One step through any finite set of allowed intermediate sites can only
decrease the unconstrained transition probability. -/
theorem restrict_step (n : ℕ) (x y : Site) (S : Finset Site) :
    ∑ z ∈ S, edge x z * between n z y ≤ between (n+1) x y := by
  classical
  let T := S.filter (fun z => feasible 1 x z ∧ feasible n z y)
  have active : (∑ z ∈ T, edge x z * between n z y) = ∑ z ∈ S, edge x z * between n z y := by
    apply sum_filter_of_ne
    intro z _ hz
    constructor
    · by_contra h; simp [edge,h] at hz
    · by_contra h; simp [between,h] at hz
  rw [←active]
  by_cases poss : feasible (n+1) x y
  · rw [between, if_pos poss]
    let k := ups (n+1) x y + lefts (n+1) x y
    let u := ups (n+1) x y
    let idx (z : Site) := (ups n z y+lefts n z y, ups n z y, ups 1 x z)
    let F (q : ℕ × ℕ × ℕ) := free n q.1 q.2.1 * single (k-q.1) q.2.2
    have ok {z : Site} (hz : z∈T) := (mem_filter.mp hz).2
    have inj : Set.InjOn idx (↑T) := by
      intro z hz w hw e
      have a := congrArg (fun q : ℕ × ℕ × ℕ => q.2.1) e
      have b := congrArg (fun q : ℕ × ℕ × ℕ => q.1) e
      have p := (ok hz).2
      have q := (ok hw).2
      dsimp [idx,ups,lefts] at a b
      unfold feasible at p q
      exact Prod.ext (by omega) (by omega)
    have sub : T.image idx ⊆ range (k+1) ×ˢ antidiagonal u := by
      intro q hq
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
      have ⟨_,a,b⟩ := compatible (ok hz).1 (ok hz).2
      rw [mem_product,mem_antidiagonal,mem_range]
      dsimp only [idx,k,u]; omega
    calc
      _ = ∑ z ∈ T, F (idx z) := by
        refine sum_congr rfl (fun z hz => ?_)
        have ⟨_,a,b⟩ := compatible (ok hz).1 (ok hz).2
        dsimp only [F,idx,k,Prod.fst,Prod.snd]
        rw [edge,if_pos (ok hz).1,between,if_pos (ok hz).2,
          show ups (n+1) x y+lefts (n+1) x y-(ups n z y+lefts n z y) =
            ups 1 x z + lefts 1 x z by omega,single_mass,mul_comm]
      _ = ∑ q ∈ T.image idx,F q := (sum_image inj).symm
      _ ≤ ∑ q ∈ range (k+1) ×ˢ antidiagonal u,F q := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro q _ _
        exact mul_nonneg (free_nonneg _ _ _) (by dsimp [single,scale]; positivity)
      _ = _ := (free_step n k u).symm
  · have empty : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have p := (mem_filter.mp hz).2
      exact poss (compatible p.1 p.2).1
    simp [empty,between,poss]

/-- Exact finite ranges and transition law from the A361190 R2 definition. -/
def killed : ℕ → Site → Site → ℝ
  | 0,x,y => if x=y then 1 else 0
  | n+1,x,y => ∑ i ∈ range (y.1+n+1), ∑ j ∈ range (x.2+3),
      edge x (i,j)*killed n (i,j) y

theorem killed_le (n : ℕ) (x y : Site) : killed n x y ≤ between n x y := by
  induction n generalizing x y with
  | zero =>
    by_cases e : x=y
    · subst y; simp [killed,between,feasible,ups,lefts,free]
    · simp only [killed,if_neg e]; unfold between; split; exact free_nonneg _ _ _; rfl
  | succ n ih =>
    let S := range (y.1+n+1) ×ˢ range (x.2+3)
    calc
      _ = ∑ z ∈ S, edge x z*killed n z y := (sum_product ..).symm
      _ ≤ ∑ z ∈ S, edge x z*between n z y :=
        sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih _ _) (edge_nn _ _))
      _ ≤ _ := restrict_step n x y S

/-- Every fixed-endpoint R2 kernel is eventually bounded by (C+ε)/n,
where C is the unrestricted local-limit constant. -/
theorem killed_upper (x y : Site) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*killed n x y < 1/(4*Real.sqrt 2*Real.pi)+ε := by
  have t := (plane_limit ((y.1:ℤ)-x.1) ((y.2:ℤ)-x.2)).eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [t] with n hn
  apply lt_of_le_of_lt _ hn
  rw [←between_plane]
  exact mul_le_mul_of_nonneg_left (killed_le _ _ _) (Nat.cast_nonneg _)

/-- Compatibility with the literal let-bound kernel of the project R2 target. -/
theorem registered_kernel (n : ℕ) :
    let stepW (x y : ℕ × ℕ) : ℝ :=
      if x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2 then
        let u := y.1+1-x.1
        let l := x.2+2-y.2
        ((u+l).choose u : ℝ)/(4:ℝ)^(u+1)/(2:ℝ)^l
      else 0
    Nat.rec (fun x y : ℕ × ℕ => if x=y then (1:ℝ) else 0)
      (fun t tail x y => ∑ i ∈ range (y.1+t+1), ∑ j ∈ range (x.2+3),
        stepW x (i,j)*tail (i,j) y) n = killed n := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [Nat.rec] at *; rw [ih]; rfl

#print axioms registered_kernel
#print axioms killed_le
#print axioms killed_upper
end
end A361190Block
