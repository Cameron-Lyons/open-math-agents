import BlockUniformMode
import BlockMoments
import EmbeddedKernel

/-! Horizontal survival estimates for the A361190 killed walk. EmbeddedKernel
is the unchanged finite-box semigroup by @kumagi, research/OeisA361190 at
9e9c9939f7b992d58417b51dc4b5d15c2c1fc9b4. -/
namespace A361190Block
open Finset Filter Topology
noncomputable section

theorem peer_kernel (n : ℕ) (x y : Site) : A361190.kernel n x y = killed n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [A361190.kernel_succ,killed]
    simp_rw [ih]
    rfl

theorem partial_le (S : Finset Site) (n : ℕ) (x y : Site) :
    A361190.partialKernel S n x y ≤ between n x y := by
  induction n generalizing x y with
  | zero => exact killed_le 0 x y
  | succ n ih =>
    rw [A361190.partialKernel]
    exact (sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih z y)
      (A361190.stepWeight_nonneg x z))).trans (restrict_step n x y S)

private theorem nb_total (n : ℕ) : HasSum (nb n) 1 := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one n (r:=(1/2:ℝ)) (by norm_num)).mul_left ((1/2:ℝ)^(n+1))
  convert! h using 1
  · funext k; unfold nb; rw [Nat.add_comm k n,show n+k+1=(n+1)+k by omega,pow_add]; ring
  · rw [show 1-(1/2:ℝ)=1/2 by norm_num, mul_one_div_cancel (by positivity)]

private theorem one_moment (S : Finset Site) (x : Site) :
    ∑ y ∈ S, edge x y * ((y.1:ℝ)+1) ≤ (x.1:ℝ)+1 := by
  classical
  let T := S.filter (feasible 1 x)
  let f (q : ℕ × ℕ) := mass q * ((x.1:ℝ)+q.1)
  let idx (y : Site) := (ups 1 x y,lefts 1 x y)
  have expected : HasSum f ((x.1:ℝ)+1) := by
    convert! (probability.mul_right (x.1:ℝ)).add moments.1 using 1
    · funext q; dsimp [f]; ring
    · ring
  have eq : (∑ y∈T, edge x y * ((y.1:ℝ)+1)) = ∑ y∈S, edge x y * ((y.1:ℝ)+1) := by
    apply sum_filter_of_ne
    intro y _ n; by_contra h; simp [edge,h] at n
  have inj : Set.InjOn idx (↑T) := by
    intro y hy z hz e
    have a := congrArg Prod.fst e; have b := congrArg Prod.snd e
    have h₁ := (mem_filter.mp hy).2; have h₂ := (mem_filter.mp hz).2
    dsimp [idx,ups,lefts] at a b; unfold feasible at h₁ h₂
    exact Prod.ext (by omega) (by omega)
  rw [←eq,←expected.tsum_eq]
  calc
    _ = ∑ y∈T, f (idx y) := by
      refine sum_congr rfl (fun y hy => ?_)
      have p := (mem_filter.mp hy).2
      rw [edge,if_pos p]
      dsimp [f,idx]; congr 1
      have a : y.1+1 = x.1+ups 1 x y := by unfold ups; unfold feasible at p; omega
      exact_mod_cast a
    _ = ∑ q∈T.image idx, f q := (sum_image inj).symm
    _ ≤ _ := expected.summable.sum_le_tsum _ (fun q _ => mul_nonneg (nonneg _) (by positivity))

theorem moment_bound (S : Finset Site) (n : ℕ) (x : Site) :
    ∑ y∈S, A361190.partialKernel S n x y * ((y.1:ℝ)+1) ≤ (x.1:ℝ)+1 := by
  induction n generalizing x with
  | zero =>
    by_cases h : x ∈ S <;> simp [A361190.partialKernel,ite_mul,h] <;> positivity
  | succ n ih =>
    calc
      _ = ∑ z∈S, A361190.stepWeight x z *
            ∑ y∈S, A361190.partialKernel S n z y * ((y.1:ℝ)+1) := by
        simp_rw [A361190.partialKernel.eq_2,sum_mul,mul_assoc,mul_sum]; exact sum_comm
      _ ≤ ∑ z∈S, A361190.stepWeight x z * ((z.1:ℝ)+1) :=
        sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (ih z) (A361190.stepWeight_nonneg _ _))
      _ ≤ _ := one_moment S x

private theorem line_bound (S : Finset Site) (n : ℕ) (x : Site) (h : ℕ) :
    ∑ y∈S with y.1=h, between (n+1) x y ≤ nb n n := by
  classical
  let V := S.filter (fun y : Site => y.1=h)
  let T := V.filter (feasible (n+1) x)
  let u := h+(n+1)-x.1
  let idx (y : Site) := lefts (n+1) x y
  have ok {y : Site} (hy : y∈T) : y.1=h ∧ feasible (n+1) x y :=
    ⟨(mem_filter.mp (mem_filter.mp hy).1).2,(mem_filter.mp hy).2⟩
  have same : (∑ y∈T, between (n+1) x y) = ∑ y∈V, between (n+1) x y := by
    apply sum_filter_of_ne; intro y _ e; by_contra p; simp [between,p] at e
  have inj : Set.InjOn idx (↑T) := by
    intro y hy z hz e; have a := ok hy; have b := ok hz
    dsimp [idx,lefts] at e; unfold feasible at a b; exact Prod.ext (by omega) (by omega)
  change (∑ y∈V, between (n+1) x y) ≤ _
  rw [←same]
  calc
    _ = ∑ y∈T, nb n u * nb (n+u) (idx y) := by
      apply sum_congr rfl; intro y hy
      rw [between,if_pos (ok hy).2,factor,show ups (n+1) x y=u by simp [ups,u,(ok hy).1]]
    _ = nb n u * ∑ l∈T.image idx, nb (n+u) l := by rw [←mul_sum,sum_image inj]
    _ ≤ nb n u * 1 := by
      apply mul_le_mul_of_nonneg_left _ (nb_nonneg _ _)
      rw [←(nb_total (n+u)).tsum_eq]
      exact (nb_total _).summable.sum_le_tsum _ (fun _ _ => nb_nonneg _ _)
    _ ≤ _ := by rw [mul_one]; exact nb_max _ _

theorem survival_bound (S : Finset Site) (n M : ℕ) (x : Site) :
    ∑ y∈S, A361190.partialKernel S (n+1) x y ≤
      (M:ℝ)*nb n n + ((x.1:ℝ)+1)/(M+1) := by
  let p := A361190.partialKernel S (n+1) x
  have low : (∑ y∈S with y.1∈range M, p y) ≤ (M:ℝ)*nb n n := by
    rw [←sum_fiberwise_eq_sum_filter S (range M) Prod.fst p]
    calc
      _ ≤ ∑ _h ∈ range M, nb n n := sum_le_sum (fun h _ =>
        (sum_le_sum (fun y _ => partial_le S (n+1) x y)).trans (line_bound S n x h))
      _ = _ := by simp
  have high : (∑ y∈S with ¬ y.1∈range M, p y) ≤ ((x.1:ℝ)+1)/(M+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [sum_mul]
    refine le_trans (sum_le_sum (g:=fun y : Site => p y*((y.1:ℝ)+1)) ?_) ?_
    · intro y hy
      have h : M ≤ y.1 := by have := (mem_filter.mp hy).2; simpa using this
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ h) (A361190.partial_nonneg _ _ _ _)
    · apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ =>
        mul_nonneg (A361190.partial_nonneg _ _ _ _) (by positivity))) (moment_bound S (n+1) x)
  rw [←sum_filter_add_sum_filter_not S (fun y : Site => y.1∈range M)]
  exact add_le_add low high

#print axioms moment_bound
#print axioms survival_bound
end
end A361190Block
