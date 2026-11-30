import OMAReductions.R_oeis_a053001_R2
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Slice the A053001 R2.H4 sum by its smaller divisor, keeping the strict
square endpoints and the 30-coprimality conditions. -/
namespace LiouvilleSlices
open Finset ArithmeticFunction
noncomputable section

def window (N : ℕ) := (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30)
def small (N : ℕ) := (Icc 1 N).filter (fun a => a.Coprime 30)
def slice (N a : ℕ) := (Ioc (N^2/a) ((N^2+2*N)/a)).filter (fun b => b.Coprime 30)
def raw (N : ℕ) (w : ℕ → ℕ → ℝ) := ∑ k ∈ window N,
  ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1<p.2), w p.1 p.2

theorem membership (N a b : ℕ) :
    a*b∈window N ∧ a<b ↔ a∈small N ∧ b∈slice N a := by
  simp only [window,small,slice,mem_filter,mem_Ioo,mem_Icc,mem_Ioc,Nat.coprime_mul_iff_left]
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,ca,cb⟩,lt⟩
    have ha : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp at lo)
    have aN : a≤N := by
      by_contra! h
      have big := Nat.mul_le_mul (show N+1≤a by omega) (show N+1≤b by omega)
      nlinarith
    refine ⟨⟨⟨ha,aN⟩,ca⟩,⟨(Nat.div_lt_iff_lt_mul ha).mpr (by simpa [Nat.mul_comm] using lo),
      (Nat.le_div_iff_mul_le ha).mpr ?_⟩,cb⟩
    rw [Nat.mul_comm b a]; nlinarith
  · rintro ⟨⟨⟨ha,aN⟩,ca⟩,⟨⟨lo,hi⟩,cb⟩⟩
    have L := (Nat.div_lt_iff_lt_mul ha).mp lo
    have H := (Nat.le_div_iff_mul_le ha).mp hi
    have ab : a<b := by
      by_contra! h
      have bad := Nat.mul_le_mul (h.trans aN) aN
      nlinarith
    exact ⟨⟨⟨by nlinarith,by nlinarith⟩,ca,cb⟩,ab⟩

theorem reindex (N : ℕ) (w : ℕ → ℕ → ℝ) :
    raw N w = ∑ a∈small N,∑ b∈slice N a, w a b := by
  unfold raw
  rw [sum_sigma',sum_sigma']
  apply sum_bij (fun q _ => ⟨q.2.1,q.2.2⟩)
  · rintro ⟨k,a,b⟩ h
    rcases mem_sigma.mp h with ⟨hw,hp⟩
    rcases mem_filter.mp hp with ⟨hp,lt⟩
    have eq : a*b=k := (Nat.mem_divisorsAntidiagonal.mp hp).1
    subst k
    exact mem_sigma.mpr ((membership _ _ _).mp ⟨hw,lt⟩)
  · rintro ⟨k,a,b⟩ hk ⟨l,c,d⟩ hl e
    have p := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hk).2).1).1
    have q := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hl).2).1).1
    change (⟨a,b⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨c,d⟩ at e
    cases e; dsimp at p q; subst k; subst l; rfl
  · rintro ⟨a,b⟩ h
    obtain ⟨hw,lt⟩ := (membership N a b).mpr (mem_sigma.mp h)
    refine ⟨⟨a*b,(a,b)⟩,mem_sigma.mpr ⟨hw,mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,?_⟩,lt⟩⟩,rfl⟩
    exact ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioo.mp (mem_filter.mp hw).1).1)
  · intros; rfl

theorem slice_size {N a : ℕ} (ha : 0<a) : ((slice N a).card : ℝ) ≤ 2*(N:ℝ)/a+1 := by
  have hcard := card_le_card (filter_subset (fun b : ℕ => b.Coprime 30)
    (Ioc (N^2/a) ((N^2+2*N)/a)))
  rw [Nat.card_Ioc] at hcard
  have le : N^2/a ≤ (N^2+2*N)/a := Nat.div_le_div_right (by omega)
  have hi := Nat.div_mul_le_self (N^2+2*N) a
  have lo := Nat.lt_mul_div_succ (N^2) ha
  have cnt : ((slice N a).card : ℝ) ≤ (((N^2+2*N)/a:ℕ):ℝ)-((N^2/a:ℕ):ℝ) := by
    rw [←Nat.cast_sub le]; exact_mod_cast hcard
  have up : (((N^2+2*N)/a:ℕ):ℝ)*(a:ℝ) ≤ (N:ℝ)^2+2*N := by exact_mod_cast hi
  have down : (N:ℝ)^2 < (a:ℝ)*(((N^2/a:ℕ):ℝ)+1) := by exact_mod_cast lo
  have ap : 0<(a:ℝ) := by exact_mod_cast ha
  apply cnt.trans
  rw [div_add_one ap.ne', le_div_iff₀ ap]; nlinarith

theorem weight_error {N a b : ℕ} (h : a*b∈window N) :
    |(Real.log b-Real.log a)/2 - Real.log ((N:ℝ)/a)| ≤ 1/(N:ℝ) := by
  obtain ⟨lo,hi⟩ := mem_Ioo.mp (mem_filter.mp h).1
  have hn : 0<N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lo hi <;> omega)
  have ha : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp at lo)
  have hb : 0<b := Nat.pos_of_ne_zero (by rintro rfl; simp at lo)
  have n : 0<(N:ℝ) := by exact_mod_cast hn
  have A : 0<(a:ℝ) := by exact_mod_cast ha
  have B : 0<(b:ℝ) := by exact_mod_cast hb
  have l := Real.log_le_log (sq_pos_of_pos n) (by exact_mod_cast lo.le : (N:ℝ)^2 ≤ (a:ℝ)*b)
  have u := Real.log_le_log (mul_pos A B) (by exact_mod_cast hi.le : (a:ℝ)*b ≤ ((N:ℝ)+1)^2)
  rw [Real.log_pow,Real.log_mul A.ne' B.ne'] at l
  rw [Real.log_pow,Real.log_mul A.ne' B.ne'] at u
  have inc := Real.log_le_sub_one_of_pos (div_pos (show 0<(N:ℝ)+1 by positivity) n)
  rw [Real.log_div (by positivity) n.ne'] at inc
  rw [show ((N:ℝ)+1)/N-1=1/N by field_simp; ring] at inc
  rw [Real.log_div n.ne' A.ne',abs_of_nonneg (by push_cast at l; linarith)]
  push_cast at u; linarith

#print axioms reindex
#print axioms slice_size
#print axioms weight_error
end
end LiouvilleSlices
