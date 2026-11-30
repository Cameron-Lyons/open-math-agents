import KilledComparison

/-! Sharp uniform bound: for at least two blocks a global mode is the fixed
displacement (−2,3), independent of time. -/
namespace A361190Block
open Filter Topology
noncomputable section

def nb (n k : ℕ) : ℝ := ((n+k).choose n : ℝ)*(1/2:ℝ)^(n+k+1)
private def peak (n k : ℕ) := nb n k * nb (n+k) (n+k)
theorem nb_nonneg (n k : ℕ) : 0≤nb n k := by unfold nb; positivity

theorem factor (n u l : ℕ) :
    free (n+1) (u+l) u = nb n u * nb (n+u) l := by
  have comb := Nat.choose_mul (n:=n+u+l) (k:=n+u) (s:=n) (by omega)
  rw [show n+u+l-n=u+l by omega,show n+u-n=u by omega] at comb
  have w : scale (n+1) (u+l) u = (1/2:ℝ)^(n+u+1)*(1/2:ℝ)^(n+u+l+1) := by
    unfold scale; rw [show (1/4:ℝ)=(1/2)^2 by norm_num,←pow_mul,←pow_add,←pow_add]; congr 1; omega
  have e : ((u+l+n).choose n:ℝ)*((u+l).choose u:ℝ) =
      ((n+u).choose n:ℝ)*((n+u+l).choose (n+u):ℝ) := by
    rw [show u+l+n=n+u+l by omega,mul_comm (((n+u).choose n):ℝ)]
    exact_mod_cast comb.symm
  rw [free_formula,w,e]; dsimp [nb]; ring

private theorem nb_step (n k : ℕ) :
    2*((k:ℝ)+1)*nb n (k+1)=((n:ℝ)+k+1)*nb n k := by
  have h := Nat.choose_mul_succ_eq (n+k) n
  rw [show n+k+1-n=k+1 by omega] at h
  have e : ((n+k+1).choose n:ℝ)*(k+1:ℝ) = (n+k+1:ℝ)*((n+k).choose n:ℝ) := by
    rw [mul_comm (n+k+1:ℝ)]; exact_mod_cast h.symm
  dsimp [nb]; rw [←Nat.add_assoc n k 1,pow_succ (1/2:ℝ) (n+k+1)]
  linear_combination (1/2:ℝ)^(n+k+1)*e

private theorem at_mode (f : ℕ → ℝ) (m : ℕ)
    (up : ∀ i<m, f i ≤ f (i+1)) (down : ∀ i≥m, f (i+1) ≤ f i) (i : ℕ) : f i ≤ f m := by
  have lo : MonotoneOn f (Set.Iic m) :=
    monotoneOn_of_le_succ Set.ordConnected_Iic (fun a _ _ ha => up a (by exact ha))
  by_cases h : i≤m
  · exact lo h (le_refl m) h
  · exact (antitoneOn_nat_Ici_of_succ_le down) (show m ≤ m from le_rfl) (show m ≤ i by omega) (show m ≤ i by omega)

theorem nb_max (n k : ℕ) : nb n k ≤ nb n n := by
  apply at_mode (nb n) n _ _ k
  · intro i hi
    have pos : (0:ℝ)<2*(i+1:ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [nb_step]; apply mul_le_mul_of_nonneg_right _ (nb_nonneg _ _)
    have := (show (i:ℝ)+1≤n by exact_mod_cast hi); linarith
  · intro i hi
    have pos : (0:ℝ)<2*(i+1:ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [nb_step]; apply mul_le_mul_of_nonneg_right _ (nb_nonneg _ _)
    have := (show (n:ℝ) ≤ (i:ℝ) by exact_mod_cast hi); linarith

private theorem diag_step (k : ℕ) :
    2*((k:ℝ)+1)*nb (k+1) (k+1)=(2*k+1:ℝ)*nb k k := by
  have h : (k+1:ℝ)*((k+1).centralBinom:ℝ) =
      2*(2*k+1:ℝ)*(k.centralBinom:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have diag (j : ℕ) : nb j j = (j.centralBinom:ℝ)*(1/2:ℝ)^(2*j+1) := by
    simp only [nb,Nat.centralBinom_eq_two_mul_choose,two_mul]
  rw [diag,diag,show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
  linear_combination ((1/2:ℝ)^(2*k+1)/2)*h

private theorem peak_step (n k : ℕ) :
    4*((k:ℝ)+1)*peak n (k+1)=(2*((n:ℝ)+k)+1)*peak n k := by
  dsimp only [peak]; rw [←Nat.add_assoc n k 1]
  calc
    _ = 2*(2*((k:ℝ)+1)*nb n (k+1))*nb (n+k+1) (n+k+1) := by ring
    _ = nb n k * (2*((n+k:ℕ)+1:ℝ)*nb (n+k+1) (n+k+1)) := by rw [nb_step]; push_cast; ring
    _ = _ := by rw [diag_step]; push_cast; ring

private theorem peak_max (n k : ℕ) : peak (n+1) k ≤ peak (n+1) n := by
  apply at_mode (peak (n+1)) n _ _ k
  · intro i hi
    have pos : (0:ℝ)<4*(i+1:ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [peak_step]; apply mul_le_mul_of_nonneg_right _ (mul_nonneg (nb_nonneg _ _) (nb_nonneg _ _))
    push_cast; have := (show (i:ℝ)+1≤n by exact_mod_cast hi); linarith
  · intro i hi
    have pos : (0:ℝ)<4*(i+1:ℝ) := by positivity
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [peak_step]; apply mul_le_mul_of_nonneg_right _ (mul_nonneg (nb_nonneg _ _) (nb_nonneg _ _))
    push_cast; have := (show (n:ℝ) ≤ (i:ℝ) by exact_mod_cast hi); linarith

theorem global_mode (m : ℕ) (hm : 2 ≤ m) (dx dy : ℤ) :
    plane m dx dy ≤ plane m (-2) 3 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hm
  have hm' : m=n+2 := by omega
  rw [hm']
  have center : plane (n+2) (-2) 3 = peak (n+1) n := by
    unfold plane
    have u : (n+2:ℕ)+(-2:ℤ) = (n:ℤ) := by omega
    have l : (2:ℤ)*(n+2:ℕ)-3 = ((n+1+n:ℕ):ℤ) := by omega
    rw [u,l,if_pos ⟨by positivity,by positivity⟩]
    simp only [Int.toNat_natCast]
    exact factor (n+1) n (n+1+n)
  rw [center]
  unfold plane
  dsimp only
  split
  · rw [factor (n+1)]
    exact (mul_le_mul_of_nonneg_left (nb_max _ _) (nb_nonneg _ _)).trans (peak_max _ _)
  · exact mul_nonneg (nb_nonneg _ _) (nb_nonneg _ _)

/-- One O(1/n) estimate with the optimal unrestricted constant works
simultaneously for every starting and ending site of the killed walk. -/
theorem uniform_upper (ε : ℝ) (hε : 0<ε) : ∀ᶠ n : ℕ in atTop, ∀ x y : Site,
    (n:ℝ)*killed n x y < 1/(4*Real.sqrt 2*Real.pi)+ε := by
  have lim := (plane_limit (-2) 3).eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [lim,eventually_ge_atTop 2] with n h hn
  intro x y
  apply lt_of_le_of_lt _ h
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (killed_le n x y).trans ((between_plane n x y).le.trans (global_mode _ hn _ _))

#print axioms global_mode
#print axioms uniform_upper
end
end A361190Block
