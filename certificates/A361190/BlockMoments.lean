import BlockGeneratingFunction

/-! Geometric marginals, centering, and covariance of the embedded increments
(U-1,2-L) for the A361190 lattice-walk model. -/
namespace A361190Block
open Finset
noncomputable section

theorem row (u : ℕ) : HasSum (fun l => mass (u,l)) ((1-1/2)*(1/2:ℝ)^u) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one u (r:=(1/2:ℝ)) (by norm_num)).mul_left (1/(4:ℝ)^(u+1))
  convert! h using 1
  · funext l
    dsimp [mass]; rw [Nat.add_comm u l, div_pow]; ring
  · rw [← one_div_pow, ← one_div_pow, ← mul_pow, show 1/4*(1/(1-1/2:ℝ))=1/2 by norm_num,
      pow_succ, show 1-(1/2:ℝ)=1/2 by norm_num]
    ring

theorem col (l : ℕ) : HasSum (fun u => mass (u,l)) ((1-2/3)*(2/3:ℝ)^l) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one l (r:=(1/4:ℝ)) (by norm_num)).mul_left (1/4/(2:ℝ)^l)
  convert! h using 1
  · funext u
    dsimp [mass]; rw [Nat.choose_symm_add, div_pow, pow_succ]; ring
  · rw [show (1-(1/4:ℝ))=3/4 by norm_num, pow_succ, div_pow, div_pow,
      show (4:ℝ)^l = (2^l)^2 by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    field_simp
    <;> ring

private def geo (r : ℝ) (n : ℕ) := (1-r)*r^n

private theorem geo1 {r : ℝ} (hr : ‖r‖<1) :
    HasSum (fun n : ℕ => geo r n * n) (r/(1-r)) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (1-r)
  have ne : 1-r ≠ 0 := by have := le_abs_self r; rw [Real.norm_eq_abs] at hr; linarith
  convert! h using 1
  · funext n; dsimp [geo]; ring
  · field_simp

private theorem geo2 {r : ℝ} (hr : ‖r‖<1) :
    HasSum (fun n : ℕ => geo r n * n^2) (r*(1+r)/(1-r)^2) := by
  have h0 := hasSum_geometric_of_norm_lt_one hr
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have h := (((h2.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2)).mul_left (1-r)
  have ne : 1-r ≠ 0 := by have := le_abs_self r; rw [Real.norm_eq_abs] at hr; linarith
  convert! h using 1
  · funext n
    have hp := Nat.descFactorial_eq_factorial_mul_choose (n+2) 2
    simp [Nat.descFactorial, Nat.factorial] at hp
    have poly : ((n:ℝ)+1)*((n:ℝ)+2) = 2*((n+2).choose 2:ℝ) := by exact_mod_cast hp
    dsimp [geo]; linear_combination (1-r)*r^n*poly
  · field_simp
    <;> ring

private theorem rows {m : ℕ × ℕ → ℝ} (hm : ∀ q, 0 ≤ m q) {r : ℝ}
    (hr : ∀ k, HasSum (fun l => m (k,l)) (geo r k))
    {w : ℕ → ℝ} (hw : ∀ k,0 ≤ w k) {v : ℝ} (hs : HasSum (fun k => geo r k * w k) v) :
    HasSum (fun q : ℕ × ℕ => m q * w q.1) v := by
  have part k := (hr k).mul_right (w k)
  have a : Summable (fun q : ℕ × ℕ => m q * w q.1) := by
    apply (summable_prod_of_nonneg fun q => mul_nonneg (hm q) (hw _)).mpr
    exact ⟨fun k => (part k).summable, (hs.congr_fun (fun k => (part k).tsum_eq)).summable⟩
  exact a.hasSum_iff.mpr <| a.tsum_prod.trans (by simpa only [(part _).tsum_eq] using hs.tsum_eq)

private theorem lengths {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) {v : ℝ}
    (hs : HasSum (fun k => geo (3/4) k * w k) v) :
    HasSum (fun q : ℕ × ℕ => mass q * w (q.1+q.2)) v := by
  let E := HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ)
  let g (q : ℕ × ℕ) := mass q * w (q.1+q.2)
  have inner (k : ℕ) : (∑' q : antidiagonal k, g q.val) = geo (3/4) k * w k := by
    rw [tsum_fintype]
    refine (Finset.sum_finset_coe g (antidiagonal k)).trans ?_
    calc
      ∑ q ∈ antidiagonal k, g q = ∑ q ∈ antidiagonal k, mass q * w k :=
        sum_congr rfl (fun q hq => by dsimp [g]; rw [mem_antidiagonal.mp hq])
      _ = _ := by
        rw [← sum_mul]
        congr 1
        have h := shell 1 1 k
        norm_num [geo] at h ⊢; exact h
  have a : Summable (fun q : Σ k : ℕ, antidiagonal k => g q.2.val) := by
    apply (summable_sigma_of_nonneg (fun q => mul_nonneg (nonneg _) (hw _))).mpr
    exact ⟨fun _ => (hasSum_fintype _).summable,(hs.congr_fun fun k => inner k).summable⟩
  apply (E.summable_iff.mp a : Summable g).hasSum_iff.mpr
  rw [← E.tsum_eq g]
  exact (a.tsum_sigma' (fun _ => (hasSum_fintype _).summable)).trans <| by simpa only [inner] using hs.tsum_eq

theorem moments :
    HasSum (fun q : ℕ × ℕ => mass q * q.1) 1 ∧
    HasSum (fun q : ℕ × ℕ => mass q * q.2) 2 ∧
    HasSum (fun q : ℕ × ℕ => mass q * q.1^2) 3 ∧
    HasSum (fun q : ℕ × ℕ => mass q * q.2^2) 10 ∧
    HasSum (fun q : ℕ × ℕ => mass q * (q.1:ℝ) * q.2) 4 := by
  have fst₁ := rows nonneg row (w:=fun k => (k:ℝ)) (fun _ => by positivity)
    (geo1 (r:=1/2) (by norm_num))
  have fst₂ := rows nonneg row (w:=fun k => (k:ℝ)^2) (fun _ => by positivity)
    (geo2 (r:=1/2) (by norm_num))
  have swap {w : ℕ → ℝ} (hw : ∀ k,0 ≤ w k) {v} (hs : HasSum (fun k => geo (2/3) k * w k) v) :
      HasSum (fun q : ℕ × ℕ => mass q * w q.2) v :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mp (rows (m:=fun q => mass q.swap) (fun _ => nonneg _) col hw hs)
  have snd₁ := swap (w:=fun k => (k:ℝ)) (fun _ => by positivity) (geo1 (r:=2/3) (by norm_num))
  have snd₂ := swap (w:=fun k => (k:ℝ)^2) (fun _ => by positivity) (geo2 (r:=2/3) (by norm_num))
  have len := lengths (w:=fun k => (k:ℝ)^2) (fun _ => by positivity) (geo2 (r:=3/4) (by norm_num))
  norm_num at fst₁ snd₁ fst₂ snd₂ len
  refine ⟨fst₁,snd₁,fst₂,snd₂,?_⟩
  convert! (((len.sub fst₂).sub snd₂).mul_left (1/2)) using 1
  · funext q; ring
  · norm_num

/-- Centered increment vector and the three entries of its covariance matrix. -/
theorem covariance :
    HasSum (fun q : ℕ × ℕ => mass q * ((q.1:ℝ)-1)) 0 ∧
    HasSum (fun q : ℕ × ℕ => mass q * (2-(q.2:ℝ))) 0 ∧
    HasSum (fun q : ℕ × ℕ => mass q * ((q.1:ℝ)-1)^2) 2 ∧
    HasSum (fun q : ℕ × ℕ => mass q * (2-(q.2:ℝ))^2) 6 ∧
    HasSum (fun q : ℕ × ℕ => mass q * ((q.1:ℝ)-1)*(2-(q.2:ℝ))) (-2) := by
  obtain ⟨u,l,uu,ll,ul⟩ := moments
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert! u.sub probability using 1 <;> first | (funext q; ring) | norm_num
  · convert! (probability.mul_left 2).sub l using 1 <;> first | (funext q; ring) | norm_num
  · convert! (uu.sub (u.mul_left 2)).add probability using 1 <;> first | (funext q; ring) | norm_num
  · convert! (ll.sub (l.mul_left 4)).add (probability.mul_left 4) using 1 <;> first | (funext q; ring) | norm_num
  · convert! (((u.mul_left 2).sub ul).add l).sub (probability.mul_left 2) using 1 <;> first | (funext q; ring) | norm_num

#print axioms moments
#print axioms covariance
end
end A361190Block
