import OMAReductions.R_oeis_a269904_R1_H2_R1

/-!
# Normal magic squares of singly even order

For order 4k+2, first form the odd square of order m=2k+1 using two
orthogonal affine coordinates modulo m. Place four copies in quadrants.
Adding 0, 2, 3, 1 multiples of m² distinguishes the copies. Swapping
selected cells between the top and bottom halves, including the special
middle-row swap, makes every row, column and both diagonals magic.

Original problem: https://oeis.org/A269904
Construction: Donald L. Kreher, Combinatorics and Graph Theory, §§6.2–6.3.
https://pages.mtu.edu/~kreher/ABOUTME/syllabus/MA4209notes.pdf
-/

namespace SinglyEven

open scoped Fin.CommRing

private abbrev order (k : ℕ) := 2*k+1

/-- The two base digits are affine coordinates on the odd cyclic group. -/
private theorem odd_square (k : ℕ) : ∃ A : Fin (order k) → Fin (order k) → ℕ, ∃ s : ℕ,
    (∀ i j, A i j < (order k)^2) ∧
    Function.Injective (fun p : Fin (order k) × Fin (order k) => A p.1 p.2) ∧ OMA.S_oeis_a269904.IsMagic _ A s := by
  let m := order k
  let c : Fin m := k
  have hm : 0 < m := by dsimp [m,order]; omega
  have hk : k < m := by dsimp [m,order]; omega
  have hunit : 2*(c+1)=1 := by
    have h : (m : Fin m)=0 := ZMod.natCast_self m
    dsimp [m,order] at h
    push_cast at h
    dsimp [c,m,order]
    linear_combination h
  have twice : Function.Injective (fun z : Fin m => 2*z) := by
    intro a b h
    change 2*a=2*b at h
    calc a = (2*(c+1))*a := by rw [hunit,one_mul]
         _ = (c+1)*(2*a) := by ring
         _ = (c+1)*(2*b) := by rw [h]
         _ = (2*(c+1))*b := by ring
         _ = b := by rw [hunit,one_mul]
  have rev_eq (i : Fin m) : (i.rev : Fin m) = -1-(i : Fin m) := by
    have e : i.val + i.rev.val + 1 = m := by rw [Fin.val_rev]; have := i.isLt; omega
    have h := congrArg (fun v : ℕ => (v : Fin m)) e
    have hm0 : (m : Fin m)=0 := ZMod.natCast_self m
    simp only [Nat.cast_add,Nat.cast_one,hm0] at h
    have h1 : (i.val : Fin m) = (i : Fin m) := ZMod.natCast_zmod_val (n := m) i
    have h2 : (i.rev.val : Fin m) = (i.rev : Fin m) := ZMod.natCast_zmod_val (n := m) i.rev
    rw [h1,h2] at h
    change (i : Fin m)+(i.rev : Fin m)+1=0 at h
    linear_combination h
  let total := m*k
  have ordinary : (∑ i : Fin m,i.val)=total := by
    have pair (i : Fin m) : i.val + i.rev.val = 2*k := by
      rw [Fin.val_rev]; have := i.isLt; dsimp [m,order] at *; omega
    have h : (∑ i : Fin m,i.val)+(∑ i : Fin m,i.val)=m*(2*k) := by
      conv_lhs => rhs; rw [← Equiv.sum_comp Fin.revPerm Fin.val]
      rw [←Finset.sum_add_distrib]
      change (∑ i : Fin m, (i.val+(Fin.rev i).val)) = m*(2*k)
      simp only [pair,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    dsimp [total]; nlinarith only [h]
  have perm_sum (f : Fin m → Fin m) (hf : Function.Injective f) :
      (∑ i,(f i).val)=total := by
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    exact (Equiv.sum_comp e Fin.val).trans ordinary
  let hi (i j : Fin m) := i+j+c+1
  let lo (i j : Fin m) := i-j+c
  let N (i j : Fin m) : ℕ := (finProdFinEquiv ((hi i j,lo i j) : Fin m × Fin m)).val
  have line (r q : Fin m → Fin m) (hr : (∑ i,(r i).val)=total)
      (hq : (∑ i,(q i).val)=total) :
      (∑ i, (finProdFinEquiv (r i,q i)).val)=total+m*total := by
    change (∑ i,((q i).val+m*(r i).val))=_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hr,hq]
  have hc : (c : Fin m).val=k := ZMod.val_natCast_of_lt hk
  have csum : (∑ _i : Fin m,(c : Fin m).val)=total := by simp [hc,total]
  refine ⟨N,total+m*total,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    simpa [N,sq] using (finProdFinEquiv ((hi i j,lo i j) : Fin m × Fin m)).isLt
  · rintro ⟨i,j⟩ ⟨a,b⟩ h
    have eq := finProdFinEquiv.injective (Fin.ext h : finProdFinEquiv ((hi i j,lo i j) : Fin m × Fin m)
      = finProdFinEquiv ((hi a b,lo a b) : Fin m × Fin m))
    have hp : hi i j = hi a b := congrArg Prod.fst eq
    have hq : lo i j = lo a b := congrArg Prod.snd eq
    dsimp [hi,lo] at hp hq
    have ei : (i : Fin m)=a := twice (by dsimp; linear_combination hp+hq)
    have ej : (j : Fin m)=b := by rw [ei] at hp; linear_combination hp
    exact Prod.ext ei ej
  · intro i
    apply line <;> apply perm_sum <;> intro a b h <;> dsimp [hi,lo] at h
    · exact add_left_cancel (add_right_cancel (add_right_cancel h))
    · linear_combination -h
  · intro j
    apply line <;> apply perm_sum <;> intro a b h <;> dsimp [hi,lo] at h
    all_goals linear_combination h
  · apply line
    · apply perm_sum
      intro a b h
      apply twice
      change (a:Fin m)+a+c+1=b+b+c+1 at h
      dsimp; linear_combination h
    · simpa [lo] using csum
  · apply line
    · have hw (i : Fin m) : hi i i.rev = c := by dsimp [hi]; rw [rev_eq]; ring
      simpa [hw] using csum
    · apply perm_sum
      intro a b h
      apply twice
      change (a:Fin m)-a.rev+c=b-b.rev+c at h
      rw [rev_eq,rev_eq] at h
      dsimp; linear_combination h

/-- Indicator of an initial segment of the column indices. -/
private def cut {m : ℕ} (t : ℕ) (j : Fin m) : ℕ := if j.val<t then 1 else 0

private theorem count_cut {m t : ℕ} (ht : t ≤ m) : (∑ j : Fin m,cut t j)=t := by
  unfold cut
  rw [Fin.sum_univ_eq_sum_range (fun a => if a<t then 1 else 0)]
  rw [← Finset.sum_filter]
  have h : (Finset.range m).filter (·<t) = Finset.range t := by
    ext j; simp; omega
  simp [h]

/-- In the middle row exchange the boundary column and the first column. -/
private def leftBit (k : ℕ) (i j : Fin (order k)) :=
  if i.val=k then (if 0<j.val ∧ j.val≤k then 1 else 0) else cut k j

private theorem left_count (k : ℕ) (i : Fin (order k)) :
    (∑ j,leftBit k i j)=k := by
  have hk : k ≤ order k := by dsimp [order]; omega
  by_cases h : i.val=k
  · have eqn (j : Fin (order k)) :
        leftBit k i j + (if j=0 then 1 else 0) = cut (k+1) j := by
      have hz : j=0 ↔ j.val=0 := Fin.ext_iff
      simp only [hz,leftBit,if_pos h,cut]
      split_ifs <;> omega
    have e := congrArg (fun f : Fin (order k) → ℕ => ∑ j,f j) (funext eqn)
    have hsum : (∑ j : Fin (order k),cut (k+1) j)=k+1 := count_cut (by dsimp [order];omega)
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,hsum] at e
    omega
  · simpa [leftBit,h] using (count_cut hk)

private theorem left_diag (k : ℕ) (hk : 0 < k) (i : Fin (order k)) :
    leftBit k i i = cut (k+1) i := by
  simp only [leftBit,cut]; split_ifs <;> omega

private theorem left_anti (k : ℕ) (hk : 0 < k) (i : Fin (order k)) :
    leftBit k i i.rev = cut (k+1) i.rev := by
  have := i.isLt
  simp only [leftBit,cut,Fin.val_rev]
  dsimp [order] at *
  split_ifs <;> omega

/-- The upper left quadrant uses digits 0 and 3; the upper right uses 1 and 2. -/
private def topDigit (k : ℕ) (right : Bool) (i j : Fin (order k)) :=
  if right then 1+cut (k+2) j else 3*leftBit k i j

private def quadrantDigit (k : ℕ) (bottom right : Bool) (i j : Fin (order k)) :=
  if bottom then 3-topDigit k right i j else topDigit k right i j

private theorem top_bound (k : ℕ) (d : Bool) (i j : Fin (order k)) : topDigit k d i j ≤ 3 := by
  cases d <;> simp only [topDigit,leftBit,cut,Bool.false_eq_true,if_false,if_true] <;> split_ifs <;> decide

private theorem comp_sum {m t : ℕ} (f : Fin m → ℕ) (hf : ∀ i, f i ≤ t) :
    (∑ i,(t-f i))+(∑ i,f i)=m*t := by
  rw [←Finset.sum_add_distrib]
  simp [Nat.sub_add_cancel (hf _)]

private theorem row_count (k : ℕ) (hk : 0 < k) (b : Bool) (i : Fin (order k)) :
    (∑ j,quadrantDigit k b false i j)+(∑ j,quadrantDigit k b true i j)=3*order k := by
  have hleft : (∑ j,topDigit k false i j)=3*k := by
    simp [topDigit,←Finset.mul_sum,left_count]
  have hright : (∑ j,topDigit k true i j)=order k+(k+2) := by
    simp [topDigit,Finset.sum_add_distrib,count_cut (show k+2 ≤ order k by dsimp [order];omega)]
  have h1 := comp_sum _ (top_bound k false i)
  have h2 := comp_sum _ (top_bound k true i)
  cases b <;> simp only [quadrantDigit,Bool.false_eq_true,if_false,if_true] <;>
    dsimp [order] at hleft hright h1 h2 ⊢ <;> omega

private theorem col_count (k : ℕ) (d : Bool) (j : Fin (order k)) :
    (∑ i,quadrantDigit k false d i j)+(∑ i,quadrantDigit k true d i j)=3*order k := by
  rw [add_comm]
  simpa only [quadrantDigit,Bool.false_eq_true,if_false,if_true,Nat.mul_comm] using
    (comp_sum _ (fun i => top_bound k d i j))

private theorem diag_count (k : ℕ) (hk : 0 < k) :
    (∑ i,quadrantDigit k false false i i)+(∑ i,quadrantDigit k true true i i)=3*order k := by
  have hleft : (∑ i,topDigit k false i i)=3*(k+1) := by
    simp [topDigit,left_diag k hk,←Finset.mul_sum,count_cut (show k+1 ≤ order k by dsimp [order];omega)]
  have hright : (∑ i,topDigit k true i i)=order k+(k+2) := by
    simp [topDigit,Finset.sum_add_distrib,count_cut (show k+2 ≤ order k by dsimp [order];omega)]
  have h := comp_sum _ (fun i => top_bound k true i i)
  simp only [quadrantDigit,Bool.false_eq_true,if_false,if_true]
  dsimp [order] at hleft hright h ⊢; omega

private theorem anti_count (k : ℕ) (hk : 0 < k) :
    (∑ i,quadrantDigit k false true i i.rev)+(∑ i,quadrantDigit k true false i i.rev)=3*order k := by
  have reversed (t : ℕ) : (∑ i : Fin (order k),cut t i.rev) = ∑ i : Fin (order k),cut t i :=
    Equiv.sum_comp Fin.revPerm (cut t)
  have hleft : (∑ i,topDigit k false i i.rev)=3*(k+1) := by
    simp [topDigit,left_anti k hk,←Finset.mul_sum,reversed,count_cut (show k+1 ≤ order k by dsimp [order];omega)]
  have hright : (∑ i,topDigit k true i i.rev)=order k+(k+2) := by
    simp [topDigit,Finset.sum_add_distrib,reversed,count_cut (show k+2 ≤ order k by dsimp [order];omega)]
  have h := comp_sum _ (fun i => top_bound k false i i.rev)
  simp only [quadrantDigit,Bool.false_eq_true,if_false,if_true]
  dsimp [order] at hleft hright h ⊢; omega


private def axis {m : ℕ} : Fin (m+m) → Fin m := Fin.addCases id id

private def half {m : ℕ} : Fin (m+m) → Bool := Fin.addCases (fun _ => false) (fun _ => true)

private theorem axis_top {m : ℕ} (i : Fin m) : axis (Fin.castAdd m i)=i := Fin.addCases_left i
private theorem axis_bot {m : ℕ} (i : Fin m) : axis (Fin.natAdd m i)=i := Fin.addCases_right i
private theorem half_top {m : ℕ} (i : Fin m) : half (Fin.castAdd m i)=false := Fin.addCases_left i
private theorem half_bot {m : ℕ} (i : Fin m) : half (Fin.natAdd m i)=true := Fin.addCases_right i

private theorem join_inj {m : ℕ} (i j : Fin (m+m)) (h : axis i=axis j) (h' : half i=half j) : i=j := by
  revert h h'
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [axis_top,axis_bot,half_top,half_bot] <;> rintro rfl h <;> first | rfl | contradiction

private theorem rev_top {m : ℕ} (i : Fin m) :
    (Fin.castAdd m i).rev=Fin.natAdd m i.rev := by
  apply Fin.ext; simp only [Fin.val_rev,Fin.val_castAdd,Fin.val_natAdd]; have := i.isLt; omega

private theorem rev_bot {m : ℕ} (i : Fin m) :
    (Fin.natAdd m i).rev=Fin.castAdd m i.rev := by
  rw [← Fin.rev_inj,Fin.rev_rev,rev_top,Fin.rev_rev]

/-- The four digits are distinct in each cell of the odd square. -/
private theorem quadrant_inj (k : ℕ) (i j : Fin (order k)) (a b c d : Bool)
    (h : quadrantDigit k a b i j=quadrantDigit k c d i j) : a=c ∧ b=d := by
  have hx : leftBit k i j=0 ∨ leftBit k i j=1 := by
    simp only [leftBit,cut]; split_ifs <;> simp
  have hy : cut (k+2) j=0 ∨ cut (k+2) j=1 := by
    unfold cut; split <;> simp
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [quadrantDigit,topDigit]

private theorem square (k : ℕ) (hk : 0 < k) :
    let n := order k+order k
    ∃ N : Fin n → Fin n → ℕ, ∃ s : ℕ, (∀ i j, N i j < n^2) ∧
      Function.Injective (fun c : Fin n × Fin n => N c.1 c.2) ∧ OMA.S_oeis_a269904.IsMagic _ N s := by
  let m := order k
  let n := m+m
  have hm : 0 < m := by dsimp [m,order];omega
  obtain ⟨A,s,hlt,hinj,hr,hc,hd,ha⟩ := odd_square k
  let D (i j : Fin n) := quadrantDigit k (half i) (half j) (axis i) (axis j)
  let M (i j : Fin n) := A (axis i) (axis j)+m^2*D i j
  have dlt (i j : Fin n) : D i j ≤ 3 := by
    have := top_bound k (half j) (axis i) (axis j)
    dsimp [D,quadrantDigit]
    split <;> omega
  have line (f g : Fin n → ℕ) (hf : (∑ i,f i)=2*s) (hg : (∑ i,g i)=3*m) :
      (∑ i,(f i+m^2*g i)) = 2*s+m^2*(3*m) := by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hf,hg]
  refine ⟨M,2*s+m^2*(3*m),?_,?_,?_,?_,?_,?_⟩
  · intro i j
    have h1 := hlt (axis i) (axis j)
    have h2 := Nat.mul_le_mul_left (m^2) (dlt i j)
    change A (axis i) (axis j) + m^2*D i j < (m+m)^2
    change A (axis i) (axis j) < m^2 at h1
    nlinarith only [h1,h2]
  · rintro ⟨i,j⟩ ⟨a,b⟩ h
    change M i j=M a b at h
    have modM (i j : Fin n) : M i j % m^2=A (axis i) (axis j) := by
      dsimp only [M]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hlt _ _)]
    have divM (i j : Fin n) : M i j / m^2=D i j := by
      dsimp only [M]
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (hlt _ _),Nat.zero_add]
    have hA := congrArg (· % m^2) h
    simp only [modM] at hA
    have haxis := hinj (a₁ := (axis i,axis j)) (a₂ := (axis a,axis b)) hA
    have hi : axis i=axis a := congrArg Prod.fst haxis
    have hj : axis j=axis b := congrArg Prod.snd haxis
    have hD := congrArg (· / m^2) h
    simp only [divM,D,hi,hj] at hD
    obtain ⟨h₁,h₂⟩ := quadrant_inj _ _ _ _ _ _ _ hD
    exact Prod.ext (join_inj i a hi h₁) (join_inj j b hj h₂)
  · intro i
    apply line
    · rw [Fin.sum_univ_add]
      simp only [m,axis_top,axis_bot,hr,two_mul]
    · rw [Fin.sum_univ_add]
      simpa only [m,D,half_top,half_bot,axis_top,axis_bot] using row_count k hk (half i) (axis i)
  · intro j
    apply line
    · rw [Fin.sum_univ_add]
      simp only [m,axis_top,axis_bot,hc,two_mul]
    · rw [Fin.sum_univ_add]
      simpa only [m,D,half_top,half_bot,axis_top,axis_bot] using col_count k (half j) (axis j)
  · apply line
    · rw [Fin.sum_univ_add]
      simp only [m,axis_top,axis_bot,hd,two_mul]
    · rw [Fin.sum_univ_add]
      simpa only [m,D,half_top,half_bot,axis_top,axis_bot] using diag_count k hk
  · apply line
    · rw [Fin.sum_univ_add]
      simp only [m,rev_top,rev_bot,axis_top,axis_bot,ha,two_mul]
    · rw [Fin.sum_univ_add]
      simpa only [m,rev_top,rev_bot,D,half_top,half_bot,axis_top,axis_bot] using anti_count k hk

end SinglyEven

open SinglyEven in
theorem OMA.solution : OMA.R_oeis_a269904_R1_H2_R1.H2 := by
  intro k hk
  dsimp only
  have h : 4*k+2=order k+order k := by dsimp [order]; omega
  rw [h]
  exact square k hk
