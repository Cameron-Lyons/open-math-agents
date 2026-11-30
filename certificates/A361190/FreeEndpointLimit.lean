import BlockReturnLimit
import FreeKernelRatios

/-! The unrestricted A361190 embedded walk has the sharp local limit at every
fixed lattice displacement. This includes arbitrary signed displacements. -/
namespace A361190Block
open Filter Topology
noncomputable section

private lemma ratio_one (d s t : ℝ) (hd : 0<d) :
    Tendsto (fun n : ℕ => (d*n+s)/(d*n+t)) atTop (𝓝 1) := by
  have top := (tendsto_const_div_atTop_nhds_zero_nat s).const_add d
  have bot := (tendsto_const_div_atTop_nhds_zero_nat t).const_add d
  simp only [add_zero] at top bot
  have h := top.div bot hd.ne'
  rw [div_self hd.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (d+s/n)/(d+t/n) = _
  rw [show d+s/n = (d*n+s)/n by field_simp,
    show d+t/n = (d*n+t)/n by field_simp, div_div_div_cancel_right₀ nz]

private lemma transfer {g f : ℕ → ℝ} {v : ℝ} (hg : Tendsto g atTop (𝓝 v))
    (d s t : ℝ) (hd : 0<d)
    (h : ∀ᶠ n : ℕ in atTop, (d*n+t)*f n = (d*n+s)*g n) : Tendsto f atTop (𝓝 v) := by
  have r := (ratio_one d s t hd).mul hg
  rw [one_mul] at r
  apply r.congr'
  have large := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (-t/d))
  filter_upwards [large,h] with n hn eq
  have ne : d*n+t ≠ 0 := by have hp := (div_lt_iff₀ hd).mp hn; linarith
  change (d*n+s)/(d*n+t)*g n = f n
  rw [div_mul_eq_mul_div, div_eq_iff ne]
  linarith only [eq, mul_comm (f n) (d*n+t)]

private def good (c i j : ℕ) : Prop := Tendsto
    (fun n : ℕ => (n:ℝ)*free (n+c) (3*n+i) (n+j)) atTop (𝓝 (1/(4*Real.sqrt 2*Real.pi)))

private lemma next_time {c i j : ℕ} (h : good c i j) : good (c+1) i j := by
  apply transfer h 4 (i+c) (4*c) (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have e := time_ratio (n+c) (3*n+i) (n+j) (by omega)
  push_cast at e
  change _ * ((n:ℝ)*free (n+(c+1)) _ _) = _ * ((n:ℝ)*free _ _ _)
  rw [←Nat.add_assoc n c 1]
  linear_combination (n:ℝ)*e

private lemma next_length {c i j : ℕ} (h : good c i j) : good c (i+1) j := by
  apply transfer h 4 (i+c) (2*((i:ℝ)+1-j)) (by norm_num)
  filter_upwards [eventually_gt_atTop j] with n hn
  have e := length_ratio (n+c) (3*n+i) (n+j) (by omega)
  rw [Nat.cast_sub (show n+j≤3*n+i+1 by omega)] at e
  push_cast at e
  change _ * ((n:ℝ)*free _ (3*n+(i+1)) _) = _ * ((n:ℝ)*free _ _ _)
  rw [←Nat.add_assoc (3*n) i 1]
  linear_combination (n:ℝ)*e

private lemma next_up {c i j : ℕ} (h : good c i j) : good c i (j+1) := by
  apply transfer h 2 ((i:ℝ)-j) (2*((j:ℝ)+1)) (by norm_num)
  filter_upwards [eventually_gt_atTop j] with n hn
  have e := up_ratio (n+c) (3*n+i) (n+j) (by omega)
  rw [Nat.cast_sub (show n+j≤3*n+i by omega)] at e
  push_cast at e
  change _ * ((n:ℝ)*free _ _ (n+(j+1))) = _ * ((n:ℝ)*free _ _ _)
  rw [←Nat.add_assoc n j 1]
  linear_combination (n:ℝ)*e

private theorem all_shifts (c i j : ℕ) : good c i j := by
  have t : ∀ c, good c 0 0 := by
    intro k; induction k with
    | zero => simpa only [good,Nat.add_zero] using free_return_limit
    | succ k ih => exact next_time ih
  have k : ∀ i, good c i 0 := by
    intro s; induction s with
    | zero => exact t c
    | succ s ih => exact next_length ih
  induction j with
  | zero => exact k i
  | succ j ih => exact next_up ih

/-- Probability of the net slack displacement (dx,dy) after n unrestricted
blocks, whose increment from a block (U,L) is (U−1,2−L). -/
def plane (n : ℕ) (dx dy : ℤ) : ℝ :=
  let u := (n:ℤ)+dx
  let l := 2*(n:ℤ)-dy
  if 0≤u ∧ 0≤l then free n (u.toNat+l.toNat) u.toNat else 0

theorem plane_limit (dx dy : ℤ) :
    Tendsto (fun n : ℕ => (n:ℝ)*plane n dx dy) atTop (𝓝 (1/(4*Real.sqrt 2*Real.pi))) := by
  let c := dx.natAbs + dy.natAbs
  have cu : (0:ℤ) ≤ c+dx := by dsimp [c]; omega
  have cl : (0:ℤ) ≤ 2*(c:ℤ)-dy := by dsimp [c]; omega
  let j := ((c:ℤ)+dx).toNat
  let l := (2*(c:ℤ)-dy).toNat
  have step (n : ℕ) : plane (n+c) dx dy = free (n+c) (3*n+(j+l)) (n+j) := by
    have a : (n+c:ℕ)+dx = ((n+j:ℕ):ℤ) := by dsimp [j]; omega
    have b : (2:ℤ)*(n+c:ℕ)-dy = ((2*n+l:ℕ):ℤ) := by dsimp [l]; omega
    unfold plane
    simp only [a,b,Int.natCast_nonneg,true_and,if_true,Int.toNat_natCast]
    congr 1 <;> omega
  have base := all_shifts c (j+l) j
  have ratio := ratio_one 1 c 0 (by norm_num)
  have product := ratio.mul base
  rw [one_mul] at product
  apply (tendsto_add_atTop_iff_nat c).mp
  apply product.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (1*n+c)/(1*n+0)*((n:ℝ)*free _ _ _) = ((n+c:ℕ):ℝ)*plane _ _ _
  rw [step, Nat.cast_add,one_mul,add_zero, div_mul_eq_mul_div]
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  dsimp only [c]; push_cast; ring
end
#print axioms A361190Block.plane_limit
end A361190Block
