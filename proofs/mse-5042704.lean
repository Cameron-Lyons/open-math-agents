import OMAStatements.S_mse_5042704

open OMA.S_mse_5042704

namespace CharacterBlocks


private theorem independent (d : ℕ) :
    LinearIndependent ℂ (fun j : Fin (d+1) => mon (d-j) j) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have hz : (∑ j : Fin (d+1), Polynomial.C (g j) * Polynomial.X^j.val) = 0 := by
    apply Polynomial.funext
    intro y
    have hy := congrFun (congrFun h 1) y
    simpa [Finset.sum_apply, mon, Polynomial.eval_finsetSum] using hy
  have hc := congrArg (fun P : Polynomial ℂ => P.coeff i.val) hz
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, ← Fin.ext_iff] using hc

private theorem torus (b p q : ℕ) (u v : ℂ) :
    act b (diagonal u v) (mon p q) = ((u*v)^b*u^p*v^q) • mon p q := by
  funext x y
  simp [act, mon, diagonal, Matrix.det_fin_two, mul_pow]
  ring

private theorem tensor_mul {n k : ℕ} (A B : Square n) :
    tensor k (A*B) = tensor k A * tensor k B := by
  ext u v
  simp only [tensor, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem tensor_place {n k : ℕ} (A : Square n) (u v : Word n k) (σ : Equiv.Perm (Fin k)) :
    tensor k A (u ∘ σ) (v ∘ σ) = tensor k A u v :=
  Equiv.prod_comp σ (fun i => A (u i) (v i))

private theorem tensor_derivative {n k : ℕ} (H : Square n) (u v : Word n k) :
    HasDerivAt (fun z : ℂ => tensor k (1 + z • H) u v) (insertion H u v) 0 := by
  have h (i : Fin k) : HasDerivAt
      (fun z : ℂ => (1 : Square n) (u i) (v i) + z * H (u i) (v i)) (H (u i) (v i)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const (H (u i) (v i))).const_add ((1 : Square n) (u i) (v i)))
  simpa [tensor, insertion, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using
    (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h i)

private theorem tensor_one (n k : ℕ) : tensor k (1 : Square n) = 1 := by
  classical
  ext u v
  by_cases h : u = v
  · subst v
    simp [tensor]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := Classical.not_forall.mp (fun e => h (funext e))
    simp only [tensor, Matrix.one_apply, h, if_false]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

private theorem tensor_star {n k : ℕ} (A : Square n) :
    (tensor k A).conjTranspose = tensor k A.conjTranspose := by
  ext u v
  simp [tensor, Matrix.conjTranspose_apply]

private theorem commutes {n k : ℕ} (A : Square n) (a : Equiv.Perm (Fin k) → ℂ) :
    tensor k A * slotSum a = slotSum a * tensor k A := by
  classical
  simp only [slotSum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  ext u v
  have key (w : Word n k) : w ∘ σ = v ↔ w = v ∘ σ.symm := by
    constructor
    · intro h; funext i; simpa using congrFun h (σ.symm i)
    · rintro rfl; simp [Function.comp_def]
  simp only [Matrix.mul_apply, place, key, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simpa [Function.comp_def] using (tensor_place A u (v ∘ σ.symm) σ).symm

private theorem full_lie (b p q : ℕ) (H : Square 2) (x y : ℂ) :
    HasDerivAt (fun z : ℂ => act b ((1 : Square 2)+z • H) (mon p q) x y)
      (b*(H 0 0+H 1 1)*x^p*y^q +
       p*x^(p-1)*y^q*(H 0 0*x+H 1 0*y) +
       q*x^p*y^(q-1)*(H 0 1*x+H 1 1*y)) 0 := by
  have h (a w : ℂ) : HasDerivAt (fun z : ℂ => a+z*w) w 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const w).const_add a)
  have det : HasDerivAt (fun z : ℂ => ((1 : Square 2)+z • H).det) (H 0 0+H 1 1) 0 := by
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    apply ((((h _ (H 0 0)).mul (h _ (H 1 1))).sub ((h _ (H 0 1)).mul (h _ (H 1 0)))).congr_deriv)
    simp
  have linear (j : Fin 2) : HasDerivAt
      (fun z : ℂ => ((1 : Square 2)+z • H) 0 j*x + ((1 : Square 2)+z • H) 1 j*y)
      (H 0 j*x + H 1 j*y) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      (((h ((1 : Square 2) 0 j) (H 0 j)).mul_const x).fun_add
        ((h ((1 : Square 2) 1 j) (H 1 j)).mul_const y))
  apply ((det.pow b).mul (((linear 0).pow p).mul ((linear 1).pow q))).congr_deriv
  simp
  ring

private theorem tensor_diag {n : ℕ} (k : ℕ) (z : Fin n → ℂ) :
    tensor k (Matrix.diagonal z) = Matrix.diagonal (fun w : Word n k => ∏ i, z (w i)) := by
  classical
  ext u v
  by_cases h : u = v
  · subst v
    simp [tensor]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ v i := Classical.not_forall.mp (fun e => h (funext e))
    rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.diagonal_apply_ne _ hi

private theorem trace_formula {n k r : ℕ} (a : Equiv.Perm (Fin k) → ℂ)
    (Q : Matrix (Word n k) (Fin r) ℂ)
    (imQ : (Q*Q.conjTranspose)*slotSum a = slotSum a)
    (h : ℂ) (scalar : slotSum a*Q = h • Q) (z : Fin n → ℂ) :
    h*(Q.conjTranspose*tensor k (Matrix.diagonal z)*Q).trace =
      ∑ u : Word n k, (∏ i, z (u i)) * ∑ σ : Equiv.Perm (Fin k),
        (if u ∘ σ = u then a σ else 0) := by
  classical
  let T := tensor k (Matrix.diagonal z)
  let C := slotSum (n := n) a
  have cm : T*C = C*T := commutes _ _
  have hm : C*Q = h • Q := scalar
  have hi : (Q*Q.conjTranspose)*C = C := imQ
  change h*(Q.conjTranspose*T*Q).trace = _
  calc
    _ = (Q.conjTranspose*T*(h • Q)).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    _ = (Q.conjTranspose*(T*(C*Q))).trace := by rw [hm, Matrix.mul_assoc]
    _ = ((Q.conjTranspose*C*T)*Q).trace := by
      rw [← Matrix.mul_assoc T C, cm]
      simp only [Matrix.mul_assoc]
    _ = (Q*((Q.conjTranspose*C)*T)).trace := Matrix.trace_mul_comm _ _
    _ = (C*T).trace := by simp only [← Matrix.mul_assoc, hi]
    _ = (T*C).trace := by rw [cm]
    _ = _ := by
      rw [show T = Matrix.diagonal (fun w : Word n k => ∏ i, z (w i)) from tensor_diag k z]
      simp [Matrix.trace, Matrix.diag, C, slotSum, place, Matrix.diagonal_mul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, mul_ite]

private theorem result : type_of% @OMA.S_mse_5042704.main := by
  classical
  refine ⟨@tensor_mul, @tensor_place, @tensor_derivative, ?_, ?_, ?_, independent, ?_, torus, ?_, full_lie, ?_⟩
  · intro n k r a Q D hQ hIm hOrth
    have active (B : Square n) : Q*(Q.conjTranspose*(tensor k B*Q)) = tensor k B*Q := by
      have form : tensor k B*Q = slotSum (n := n) a*(tensor k B*D) := by
        calc
          tensor k B*Q = tensor k B*(slotSum (n := n) a*D) :=
            congrArg (fun M : Matrix (Word n k) (Fin r) ℂ => tensor k B*M) hQ.symm
          _ = (tensor k B*slotSum (n := n) a)*D := (Matrix.mul_assoc _ _ _).symm
          _ = (slotSum (n := n) a*tensor k B)*D := by rw [commutes]
          _ = _ := Matrix.mul_assoc _ _ _
      rw [form]
      simp only [← Matrix.mul_assoc, hIm]
    have prod (A B : Square n) : Q.conjTranspose*tensor k (A*B)*Q =
        (Q.conjTranspose*tensor k A*Q)*(Q.conjTranspose*tensor k B*Q) := by
      rw [tensor_mul]
      simp only [Matrix.mul_assoc, active]
    have one : Q.conjTranspose*tensor k (1 : Square n)*Q = 1 := by simp [tensor_one, hOrth]
    refine ⟨one, prod, ?_, trace_formula a Q hIm, ?_⟩
    · intro H i j
      simpa only [Matrix.mul_apply] using
        (HasDerivAt.fun_sum (u := Finset.univ) fun v _ =>
          (HasDerivAt.fun_sum (u := Finset.univ) fun u _ =>
            (tensor_derivative H u v).const_mul (Q.conjTranspose i u)).mul_const (Q v j))
    · intro U hU
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        tensor_star, ← Matrix.mul_assoc Q.conjTranspose (tensor k U.conjTranspose) Q, ← prod, hU, one]
  · intro b A B f
    funext x y
    simp only [act, Matrix.det_mul, mul_pow, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
  · intro b f
    funext x y
    simp [act]
  · intro b p q A x y
    simp only [act, mon]
    congr 1
    rw [add_pow, add_pow, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    simp only [weight, mul_pow, pow_add]
    ring
  · intro b p q
    funext x y
    simp [swap, act, mon, Matrix.det_fin_two, mul_comm]
  · intro b p q u v x y
    have h (w : ℂ) : HasDerivAt (fun z : ℂ => 1+z*w) w 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).mul_const w).const_add 1)
    simp_rw [torus, Pi.smul_apply, smul_eq_mul]
    apply ((((((h u).mul (h v)).pow b).mul ((h u).pow p)).mul ((h v).pow q)).mul_const (mon p q x y)).congr_deriv
    simp
    left
    ring

end CharacterBlocks

theorem OMA.solution : type_of% @OMA.S_mse_5042704.main := CharacterBlocks.result
