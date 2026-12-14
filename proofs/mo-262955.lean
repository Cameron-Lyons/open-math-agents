import OMAStatements.S_mo_262955
import Mathlib

namespace OMA262955

open OMA.S_mo_262955

theorem add_zero_r (M : IntMod) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem neg_add_l (M : IntMod) (x : M.carrier) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg_cancel]

instance instZero (M : IntMod) : Zero M.carrier := ⟨M.zero⟩
instance instAdd (M : IntMod) : Add M.carrier := ⟨M.add⟩
instance instNeg (M : IntMod) : Neg M.carrier := ⟨M.neg⟩

instance instACG (M : IntMod) : AddCommGroup M.carrier :=
  { add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := add_zero_r M
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := neg_add_l M
    add_comm := M.add_comm }

theorem add_def (M : IntMod) (x y : M.carrier) : M.add x y = x + y := rfl
theorem zero_def (M : IntMod) : M.zero = 0 := rfl
theorem neg_def (M : IntMod) (x : M.carrier) : M.neg x = -x := rfl

theorem smul_zero_int (M : IntMod) (x : M.carrier) : M.smul 0 x = 0 := by
  have h := M.add_smul 0 0 x
  rw [add_zero, add_def] at h
  have h2 : M.smul 0 x + M.smul 0 x = M.smul 0 x + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem smul_succ_int (M : IntMod) (a : ℤ) (x : M.carrier) :
    M.smul (a + 1) x = M.smul a x + x := by
  rw [M.add_smul, M.one_smul, add_def]

theorem smul_neg_int (M : IntMod) (a : ℤ) (x : M.carrier) :
    M.smul (-a) x = -M.smul a x := by
  have h := M.add_smul a (-a) x
  rw [add_neg_cancel, smul_zero_int, add_def] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem smul_def (M : IntMod) (a : ℤ) (x : M.carrier) : M.smul a x = a • x := by
  refine Int.induction_on a ?_ ?_ ?_
  · rw [zero_smul]; exact smul_zero_int M x
  · intro n ih
    rw [smul_succ_int, ih, add_smul, one_smul]
  · intro n ih
    rw [sub_eq_add_neg, M.add_smul, ih, add_smul, smul_neg_int, M.one_smul, neg_one_smul,
      add_def]

section
variable (L : HTypeLieAlg)

theorem ipV_add_l (x₁ x₂ y : L.V.carrier) :
    L.ipV (x₁ + x₂) y = L.ipV x₁ y + L.ipV x₂ y :=
  L.ipV_add_left x₁ x₂ y

theorem ipV_smul_l (a : ℤ) (x y : L.V.carrier) : L.ipV (a • x) y = a * L.ipV x y := by
  have h := L.ipV_smul_left a x y
  simp only [smul_def] at h
  exact h

theorem ipV_add_r (x y₁ y₂ : L.V.carrier) :
    L.ipV x (y₁ + y₂) = L.ipV x y₁ + L.ipV x y₂ := by
  rw [L.ipV_symm x (y₁ + y₂), ipV_add_l, L.ipV_symm y₁ x, L.ipV_symm y₂ x]

theorem ipV_smul_r (a : ℤ) (x y : L.V.carrier) : L.ipV x (a • y) = a * L.ipV x y := by
  rw [L.ipV_symm x (a • y), ipV_smul_l, L.ipV_symm y x]

theorem ipZ_add_l (z₁ z₂ w : L.Z.carrier) :
    L.ipZ (z₁ + z₂) w = L.ipZ z₁ w + L.ipZ z₂ w :=
  L.ipZ_add_left z₁ z₂ w

theorem ipZ_smul_l (a : ℤ) (z w : L.Z.carrier) : L.ipZ (a • z) w = a * L.ipZ z w := by
  have h := L.ipZ_smul_left a z w
  simp only [smul_def] at h
  exact h

theorem ipZ_add_r (z w₁ w₂ : L.Z.carrier) :
    L.ipZ z (w₁ + w₂) = L.ipZ z w₁ + L.ipZ z w₂ := by
  rw [L.ipZ_symm z (w₁ + w₂), ipZ_add_l, L.ipZ_symm w₁ z, L.ipZ_symm w₂ z]

theorem ipZ_smul_r (a : ℤ) (z w : L.Z.carrier) : L.ipZ z (a • w) = a * L.ipZ z w := by
  rw [L.ipZ_symm z (a • w), ipZ_smul_l, L.ipZ_symm w z]

theorem ipZ_zero_l (w : L.Z.carrier) : L.ipZ 0 w = 0 := by
  have h := ipZ_smul_l L 0 w w
  rwa [zero_smul, zero_mul] at h

theorem ipZ_zero_r (z : L.Z.carrier) : L.ipZ z 0 = 0 := by
  rw [L.ipZ_symm z 0, ipZ_zero_l]

theorem ipZ_neg_l (z w : L.Z.carrier) : L.ipZ (-z) w = -L.ipZ z w := by
  have h := ipZ_smul_l L (-1) z w
  rwa [neg_one_smul, neg_one_mul] at h

theorem ipZ_neg_r (z w : L.Z.carrier) : L.ipZ z (-w) = -L.ipZ z w := by
  rw [L.ipZ_symm z (-w), ipZ_neg_l, L.ipZ_symm w z]

theorem br_self (x : L.V.carrier) : L.bracket x x = 0 := L.bracket_self x

theorem br_add_l (x₁ x₂ y : L.V.carrier) :
    L.bracket (x₁ + x₂) y = L.bracket x₁ y + L.bracket x₂ y :=
  L.bracket_add_left x₁ x₂ y

theorem br_add_r (x y₁ y₂ : L.V.carrier) :
    L.bracket x (y₁ + y₂) = L.bracket x y₁ + L.bracket x y₂ :=
  L.bracket_add_right x y₁ y₂

theorem br_smul_l (a : ℤ) (x y : L.V.carrier) :
    L.bracket (a • x) y = a • L.bracket x y := by
  have h := L.bracket_smul_left a x y
  simp only [smul_def] at h
  exact h

theorem br_anti (x y : L.V.carrier) : L.bracket x y = -L.bracket y x := by
  have h := br_self L (x + y)
  rw [br_add_l, br_add_r, br_add_r, br_self, br_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem br_zero_l (y : L.V.carrier) : L.bracket 0 y = 0 := by
  have h := br_smul_l L 0 y y
  rwa [zero_smul, zero_smul] at h

theorem br_zero_r (x : L.V.carrier) : L.bracket x 0 = 0 := by
  rw [br_anti L x 0, br_zero_l, neg_zero]

theorem br_neg_l (x y : L.V.carrier) : L.bracket (-x) y = -L.bracket x y := by
  have h := br_smul_l L (-1) x y
  rwa [neg_one_smul, neg_one_smul] at h

theorem br_neg_r (x y : L.V.carrier) : L.bracket x (-y) = -L.bracket x y := by
  rw [br_anti L x (-y), br_neg_l, br_anti L y x, neg_neg]

theorem br_smul_r (a : ℤ) (x y : L.V.carrier) :
    L.bracket x (a • y) = a • L.bracket x y := by
  rw [br_anti L x (a • y), br_smul_l, br_anti L y x, smul_neg, neg_neg]

theorem J_add_l (z w : L.Z.carrier) (x : L.V.carrier) :
    L.J (z + w) x = L.J z x + L.J w x :=
  L.J_add_left z w x

theorem J_add_r (z : L.Z.carrier) (x y : L.V.carrier) :
    L.J z (x + y) = L.J z x + L.J z y :=
  L.J_add_right z x y

theorem J_sq' (z : L.Z.carrier) (x : L.V.carrier) :
    L.J z (L.J z x) = (-(L.ipZ z z)) • x := by
  have h := L.J_sq z x
  simp only [smul_def] at h
  exact h

theorem J_skew (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) y = -(L.ipV x (L.J z y)) := by
  rw [L.J_adj z x y, L.ipV_symm x (L.J z y), L.J_adj z y x, br_anti L y x, ipZ_neg_r, neg_neg]

theorem clifford (z w : L.Z.carrier) (x : L.V.carrier) :
    L.V.add (L.J z (L.J w x)) (L.J w (L.J z x)) = L.V.smul (-(2 * L.ipZ z w)) x := by
  rw [add_def, smul_def]
  have h := J_sq' L (z + w) x
  simp only [J_add_l, J_add_r, J_sq', ipZ_add_l, ipZ_add_r] at h
  rw [L.ipZ_symm w z] at h
  refine sub_eq_zero.mp (Eq.trans ?_ (sub_eq_zero.mpr h))
  module

theorem J_comp (z : L.Z.carrier) (x y : L.V.carrier) :
    L.ipV (L.J z x) (L.J z y) = L.ipZ z z * L.ipV x y := by
  rw [J_skew L z x (L.J z y), J_sq', ipV_smul_r]
  ring

theorem br_nondeg (z : L.Z.carrier) (x : L.V.carrier) :
    L.ipZ (L.bracket x (L.J z x)) z = L.ipZ z z * L.ipV x x := by
  rw [L.ipZ_symm (L.bracket x (L.J z x)) z, ← L.J_adj z x (L.J z x), J_comp]

theorem J_perp (z : L.Z.carrier) (x : L.V.carrier) : L.ipV (L.J z x) x = 0 := by
  rw [L.J_adj z x x, br_self, ipZ_zero_r]

theorem J_perp' (z : L.Z.carrier) (x : L.V.carrier) : L.ipV x (L.J z x) = 0 := by
  rw [L.ipV_symm x (L.J z x), J_perp]

theorem hMul_assoc' (p q r : HTypeElem L) :
    hMul L (hMul L p q) r = hMul L p (hMul L q r) := by
  refine Prod.ext ?_ ?_
  · simp only [hMul, add_def]
    abel
  · simp only [hMul, add_def, br_add_l, br_add_r]
    abel

theorem hOne_mul' (p : HTypeElem L) : hMul L (hOne L) p = p := by
  refine Prod.ext ?_ ?_
  · simp only [hMul, hOne, add_def, zero_def, zero_add]
  · simp only [hMul, hOne, add_def, zero_def, zero_add, br_zero_l, add_zero]

theorem hMul_one' (p : HTypeElem L) : hMul L p (hOne L) = p := by
  refine Prod.ext ?_ ?_
  · simp only [hMul, hOne, add_def, zero_def, add_zero]
  · simp only [hMul, hOne, add_def, zero_def, add_zero, br_zero_r]

theorem hMul_inv' (p : HTypeElem L) : hMul L p (hInv L p) = hOne L := by
  refine Prod.ext ?_ ?_
  · simp only [hMul, hOne, hInv, add_def, zero_def, neg_def, add_neg_cancel]
  · simp only [hMul, hOne, hInv, add_def, zero_def, neg_def, add_neg_cancel, br_neg_r,
      br_self, neg_zero, add_zero]

theorem hInv_mul' (p : HTypeElem L) : hMul L (hInv L p) p = hOne L := by
  refine Prod.ext ?_ ?_
  · simp only [hMul, hOne, hInv, add_def, zero_def, neg_def, neg_add_cancel]
  · simp only [hMul, hOne, hInv, add_def, zero_def, neg_def, neg_add_cancel, br_neg_l,
      br_self, neg_zero, add_zero]

theorem hComm_eq (p q : HTypeElem L) :
    hComm L p q = (L.V.zero, L.Z.smul 2 (L.bracket p.1 q.1)) := by
  refine Prod.ext ?_ ?_
  · simp only [hComm, hMul, hInv, add_def, zero_def, neg_def]
    abel
  · simp only [hComm, hMul, hInv, add_def, neg_def, smul_def, br_add_l, br_add_r, br_neg_l,
      br_neg_r, br_self]
    rw [br_anti L q.1 p.1]
    abel

theorem hComm_hComm (p q r : HTypeElem L) : hComm L (hComm L p q) r = hOne L := by
  rw [hComm_eq L (hComm L p q) r, hComm_eq L p q]
  simp only [hOne, zero_def, smul_def, br_zero_l, smul_zero]

theorem center_iff (hpd : IsPosDef L) (z₀ : L.Z.carrier) (hz₀ : z₀ ≠ L.Z.zero)
    (p : HTypeElem L) :
    (∀ q : HTypeElem L, hMul L p q = hMul L q p) ↔ p.1 = L.V.zero := by
  have hpd' : (∀ x : L.V.carrier, L.ipV x x = 0 → x = L.V.zero) ∧
      (∀ z : L.Z.carrier, L.ipZ z z = 0 → z = L.Z.zero) := hpd
  obtain ⟨hV, hZ⟩ := hpd'
  constructor
  · intro h
    have h1 := congrArg Prod.snd (h (L.J z₀ p.1, L.Z.zero))
    simp only [hMul, add_def, zero_def] at h1
    rw [br_anti L (L.J z₀ p.1) p.1] at h1
    have h2 := congrArg (fun t => L.ipZ t z₀) h1
    simp only [ipZ_add_l, ipZ_zero_l, ipZ_neg_l, br_nondeg] at h2
    have h3 : L.ipZ z₀ z₀ * L.ipV p.1 p.1 = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd (hZ z₀ h4) hz₀
    · exact hV p.1 h4
  · intro h q
    refine Prod.ext ?_ ?_
    · simp only [hMul, h, add_def, zero_def, zero_add, add_zero]
    · simp only [hMul, h, add_def, zero_def, br_zero_l, br_zero_r, add_zero]
      abel

theorem dil_mul (t : ℤ) (p q : HTypeElem L) :
    hDilate L t (hMul L p q) = hMul L (hDilate L t p) (hDilate L t q) := by
  refine Prod.ext ?_ ?_
  · simp only [hDilate, hMul, add_def, smul_def, smul_add]
  · simp only [hDilate, hMul, add_def, smul_def, br_smul_l, br_smul_r]
    module

theorem kor_dil (t : ℤ) (p : HTypeElem L) :
    koranyi4 L (hDilate L t p) = (t * t) * (t * t) * koranyi4 L p := by
  simp only [koranyi4, hDilate, smul_def, ipV_smul_l, ipV_smul_r, ipZ_smul_l, ipZ_smul_r]
  ring

theorem grad_id (p : HTypeElem L) :
    L.ipV (kaplanGrad L p) (kaplanGrad L p) = L.ipV p.1 p.1 * koranyi4 L p := by
  simp only [kaplanGrad, koranyi4, add_def, smul_def, ipV_add_l, ipV_add_r, ipV_smul_l,
    ipV_smul_r, J_comp, J_perp, J_perp']
  ring

end

abbrev intM : IntMod where
  carrier := ℤ
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  smul := fun a x => a * x
  add_comm := fun x y => add_comm x y
  add_assoc := fun x y z => add_assoc x y z
  zero_add := fun x => zero_add x
  add_neg_cancel := fun x => add_neg_cancel x
  smul_add := fun a x y => mul_add a x y
  add_smul := fun a b x => add_mul a b x
  mul_smul := fun a b x => mul_assoc a b x
  one_smul := fun x => one_mul x

abbrev prodM (A B : IntMod) : IntMod where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add := fun x y => (A.add x.1 y.1, B.add x.2 y.2)
  neg := fun x => (A.neg x.1, B.neg x.2)
  smul := fun a x => (A.smul a x.1, B.smul a x.2)
  add_comm := fun x y => Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)
  add_assoc := fun x y z => Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_neg_cancel := fun x => Prod.ext (A.add_neg_cancel x.1) (B.add_neg_cancel x.2)
  smul_add := fun a x y => Prod.ext (A.smul_add a x.1 y.1) (B.smul_add a x.2 y.2)
  add_smul := fun a b x => Prod.ext (A.add_smul a b x.1) (B.add_smul a b x.2)
  mul_smul := fun a b x => Prod.ext (A.mul_smul a b x.1) (B.mul_smul a b x.2)
  one_smul := fun x => Prod.ext (A.one_smul x.1) (B.one_smul x.2)

def a2 (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def s2 (a : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (a * x.1, a * x.2)
def hIpV (x y : ℤ × ℤ) : ℤ := x.1 * y.1 + x.2 * y.2
def hIpZ (z w : ℤ) : ℤ := z * w
def hBr (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1
def hJ (z : ℤ) (x : ℤ × ℤ) : ℤ × ℤ := (-(z * x.2), z * x.1)

theorem h_ipV_symm (x y : ℤ × ℤ) : hIpV x y = hIpV y x := by
  simp only [hIpV] <;> ring
theorem h_ipV_add (x₁ x₂ y : ℤ × ℤ) : hIpV (a2 x₁ x₂) y = hIpV x₁ y + hIpV x₂ y := by
  simp only [hIpV, a2] <;> ring
theorem h_ipV_smul (a : ℤ) (x y : ℤ × ℤ) : hIpV (s2 a x) y = a * hIpV x y := by
  simp only [hIpV, s2] <;> ring
theorem h_ipZ_symm (z w : ℤ) : hIpZ z w = hIpZ w z := by
  simp only [hIpZ] <;> ring
theorem h_ipZ_add (z₁ z₂ w : ℤ) : hIpZ (z₁ + z₂) w = hIpZ z₁ w + hIpZ z₂ w := by
  simp only [hIpZ] <;> ring
theorem h_ipZ_smul (a z w : ℤ) : hIpZ (a * z) w = a * hIpZ z w := by
  simp only [hIpZ] <;> ring
theorem h_br_self (x : ℤ × ℤ) : hBr x x = 0 := by
  simp only [hBr] <;> ring
theorem h_br_add_l (x₁ x₂ y : ℤ × ℤ) : hBr (a2 x₁ x₂) y = hBr x₁ y + hBr x₂ y := by
  simp only [hBr, a2] <;> ring
theorem h_br_add_r (x y₁ y₂ : ℤ × ℤ) : hBr x (a2 y₁ y₂) = hBr x y₁ + hBr x y₂ := by
  simp only [hBr, a2] <;> ring
theorem h_br_smul (a : ℤ) (x y : ℤ × ℤ) : hBr (s2 a x) y = a * hBr x y := by
  simp only [hBr, s2] <;> ring
theorem h_J_add_l (z w : ℤ) (x : ℤ × ℤ) : hJ (z + w) x = a2 (hJ z x) (hJ w x) := by
  refine Prod.ext ?_ ?_ <;> simp only [hJ, a2] <;> ring
theorem h_J_add_r (z : ℤ) (x y : ℤ × ℤ) : hJ z (a2 x y) = a2 (hJ z x) (hJ z y) := by
  refine Prod.ext ?_ ?_ <;> simp only [hJ, a2] <;> ring
theorem h_J_smul (z a : ℤ) (x : ℤ × ℤ) : hJ z (s2 a x) = s2 a (hJ z x) := by
  refine Prod.ext ?_ ?_ <;> simp only [hJ, s2] <;> ring
theorem h_J_adj (z : ℤ) (x y : ℤ × ℤ) : hIpV (hJ z x) y = hIpZ z (hBr x y) := by
  simp only [hIpV, hJ, hIpZ, hBr] <;> ring
theorem h_J_sq (z : ℤ) (x : ℤ × ℤ) : hJ z (hJ z x) = s2 (-(hIpZ z z)) x := by
  refine Prod.ext ?_ ?_ <;> simp only [hJ, s2, hIpZ] <;> ring

def Hw : HTypeLieAlg where
  V := prodM intM intM
  Z := intM
  ipV := hIpV
  ipZ := hIpZ
  ipV_symm := h_ipV_symm
  ipV_add_left := h_ipV_add
  ipV_smul_left := h_ipV_smul
  ipZ_symm := h_ipZ_symm
  ipZ_add_left := h_ipZ_add
  ipZ_smul_left := h_ipZ_smul
  bracket := hBr
  bracket_self := h_br_self
  bracket_add_left := h_br_add_l
  bracket_add_right := h_br_add_r
  bracket_smul_left := h_br_smul
  J := hJ
  J_add_left := h_J_add_l
  J_add_right := h_J_add_r
  J_smul_right := h_J_smul
  J_adj := h_J_adj
  J_sq := h_J_sq

theorem h_pos (x : ℤ × ℤ) (h : hIpV x x = 0) : x = (0, 0) := by
  simp only [hIpV] at h
  have h1 : x.1 * x.1 = 0 := by nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2]
  have h2 : x.2 * x.2 = 0 := by nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2]
  exact Prod.ext (mul_self_eq_zero.mp h1) (mul_self_eq_zero.mp h2)

theorem hz_pos (z : ℤ) (h : hIpZ z z = 0) : z = 0 := by
  simp only [hIpZ] at h
  exact mul_self_eq_zero.mp h

theorem Hw_pos : IsPosDef Hw := by
  unfold IsPosDef
  exact ⟨fun x hx => h_pos x hx, fun z hz => hz_pos z hz⟩

theorem Hw_gen : ∃ e : Hw.Z.carrier, e ≠ Hw.Z.zero ∧
    ∀ z : Hw.Z.carrier, ∃ c : Int, z = Hw.Z.smul c e := by
  have hne : (1 : ℤ) ≠ 0 := one_ne_zero
  have hg : ∀ z : ℤ, z = z * 1 := fun z => (mul_one z).symm
  exact ⟨(1 : ℤ), hne, fun z => ⟨z, hg z⟩⟩

def a3 (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def s3 (a : ℤ) (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (a * x.1, a * x.2.1, a * x.2.2)
def a4 (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
def s4 (a : ℤ) (x : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a * x.1, a * x.2.1, a * x.2.2.1, a * x.2.2.2)
def qIpV (x y : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2
def qIpZ (z w : ℤ × ℤ × ℤ) : ℤ := z.1 * w.1 + z.2.1 * w.2.1 + z.2.2 * w.2.2
def qBr (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-(x.2.1 * y.1) + x.1 * y.2.1 - x.2.2.2 * y.2.2.1 + x.2.2.1 * y.2.2.2,
   -(x.2.2.1 * y.1) + x.2.2.2 * y.2.1 + x.1 * y.2.2.1 - x.2.1 * y.2.2.2,
   -(x.2.2.2 * y.1) - x.2.2.1 * y.2.1 + x.2.1 * y.2.2.1 + x.1 * y.2.2.2)
def qJ (z : ℤ × ℤ × ℤ) (x : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (-(z.1 * x.2.1) - z.2.1 * x.2.2.1 - z.2.2 * x.2.2.2,
   z.1 * x.1 + z.2.1 * x.2.2.2 - z.2.2 * x.2.2.1,
   -(z.1 * x.2.2.2) + z.2.1 * x.1 + z.2.2 * x.2.1,
   z.1 * x.2.2.1 - z.2.1 * x.2.1 + z.2.2 * x.1)

theorem q_ipV_symm (x y : ℤ × ℤ × ℤ × ℤ) : qIpV x y = qIpV y x := by
  simp only [qIpV] <;> ring
theorem q_ipV_add (x₁ x₂ y : ℤ × ℤ × ℤ × ℤ) :
    qIpV (a4 x₁ x₂) y = qIpV x₁ y + qIpV x₂ y := by
  simp only [qIpV, a4] <;> ring
theorem q_ipV_smul (a : ℤ) (x y : ℤ × ℤ × ℤ × ℤ) : qIpV (s4 a x) y = a * qIpV x y := by
  simp only [qIpV, s4] <;> ring
theorem q_ipZ_symm (z w : ℤ × ℤ × ℤ) : qIpZ z w = qIpZ w z := by
  simp only [qIpZ] <;> ring
theorem q_ipZ_add (z₁ z₂ w : ℤ × ℤ × ℤ) : qIpZ (a3 z₁ z₂) w = qIpZ z₁ w + qIpZ z₂ w := by
  simp only [qIpZ, a3] <;> ring
theorem q_ipZ_smul (a : ℤ) (z w : ℤ × ℤ × ℤ) : qIpZ (s3 a z) w = a * qIpZ z w := by
  simp only [qIpZ, s3] <;> ring
theorem q_br_self (x : ℤ × ℤ × ℤ × ℤ) : qBr x x = (0, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [qBr] <;> ring
theorem q_br_add_l (x₁ x₂ y : ℤ × ℤ × ℤ × ℤ) :
    qBr (a4 x₁ x₂) y = a3 (qBr x₁ y) (qBr x₂ y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [qBr, a4, a3] <;> ring
theorem q_br_add_r (x y₁ y₂ : ℤ × ℤ × ℤ × ℤ) :
    qBr x (a4 y₁ y₂) = a3 (qBr x y₁) (qBr x y₂) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [qBr, a4, a3] <;> ring
theorem q_br_smul (a : ℤ) (x y : ℤ × ℤ × ℤ × ℤ) : qBr (s4 a x) y = s3 a (qBr x y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [qBr, s4, s3] <;> ring
theorem q_J_add_l (z w : ℤ × ℤ × ℤ) (x : ℤ × ℤ × ℤ × ℤ) :
    qJ (a3 z w) x = a4 (qJ z x) (qJ w x) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [qJ, a3, a4] <;> ring
theorem q_J_add_r (z : ℤ × ℤ × ℤ) (x y : ℤ × ℤ × ℤ × ℤ) :
    qJ z (a4 x y) = a4 (qJ z x) (qJ z y) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [qJ, a4] <;> ring
theorem q_J_smul (z : ℤ × ℤ × ℤ) (a : ℤ) (x : ℤ × ℤ × ℤ × ℤ) :
    qJ z (s4 a x) = s4 a (qJ z x) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [qJ, s4] <;> ring
theorem q_J_adj (z : ℤ × ℤ × ℤ) (x y : ℤ × ℤ × ℤ × ℤ) :
    qIpV (qJ z x) y = qIpZ z (qBr x y) := by
  simp only [qIpV, qJ, qIpZ, qBr] <;> ring
theorem q_J_sq (z : ℤ × ℤ × ℤ) (x : ℤ × ℤ × ℤ × ℤ) :
    qJ z (qJ z x) = s4 (-(qIpZ z z)) x := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [qJ, s4, qIpZ] <;> ring

def Qw : HTypeLieAlg where
  V := prodM intM (prodM intM (prodM intM intM))
  Z := prodM intM (prodM intM intM)
  ipV := qIpV
  ipZ := qIpZ
  ipV_symm := q_ipV_symm
  ipV_add_left := q_ipV_add
  ipV_smul_left := q_ipV_smul
  ipZ_symm := q_ipZ_symm
  ipZ_add_left := q_ipZ_add
  ipZ_smul_left := q_ipZ_smul
  bracket := qBr
  bracket_self := q_br_self
  bracket_add_left := q_br_add_l
  bracket_add_right := q_br_add_r
  bracket_smul_left := q_br_smul
  J := qJ
  J_add_left := q_J_add_l
  J_add_right := q_J_add_r
  J_smul_right := q_J_smul
  J_adj := q_J_adj
  J_sq := q_J_sq

theorem q_pos (x : ℤ × ℤ × ℤ × ℤ) (h : qIpV x x = 0) : x = (0, 0, 0, 0) := by
  simp only [qIpV] at h
  have h1 : x.1 * x.1 = 0 := by
    nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2.1, mul_self_nonneg x.2.2.1,
      mul_self_nonneg x.2.2.2]
  have h2 : x.2.1 * x.2.1 = 0 := by
    nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2.1, mul_self_nonneg x.2.2.1,
      mul_self_nonneg x.2.2.2]
  have h3 : x.2.2.1 * x.2.2.1 = 0 := by
    nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2.1, mul_self_nonneg x.2.2.1,
      mul_self_nonneg x.2.2.2]
  have h4 : x.2.2.2 * x.2.2.2 = 0 := by
    nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2.1, mul_self_nonneg x.2.2.1,
      mul_self_nonneg x.2.2.2]
  exact Prod.ext (mul_self_eq_zero.mp h1) (Prod.ext (mul_self_eq_zero.mp h2)
    (Prod.ext (mul_self_eq_zero.mp h3) (mul_self_eq_zero.mp h4)))

theorem qz_pos (z : ℤ × ℤ × ℤ) (h : qIpZ z z = 0) : z = (0, 0, 0) := by
  simp only [qIpZ] at h
  have h1 : z.1 * z.1 = 0 := by
    nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2.1, mul_self_nonneg z.2.2]
  have h2 : z.2.1 * z.2.1 = 0 := by
    nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2.1, mul_self_nonneg z.2.2]
  have h3 : z.2.2 * z.2.2 = 0 := by
    nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2.1, mul_self_nonneg z.2.2]
  exact Prod.ext (mul_self_eq_zero.mp h1) (Prod.ext (mul_self_eq_zero.mp h2)
    (mul_self_eq_zero.mp h3))

theorem Qw_pos : IsPosDef Qw := by
  unfold IsPosDef
  exact ⟨fun x hx => q_pos x hx, fun z hz => qz_pos z hz⟩

theorem Qw_frame : ∃ (e₁ e₂ e₃ : Qw.Z.carrier),
    Qw.ipZ e₁ e₁ = 1 ∧ Qw.ipZ e₂ e₂ = 1 ∧ Qw.ipZ e₃ e₃ = 1 ∧
    Qw.ipZ e₁ e₂ = 0 ∧ Qw.ipZ e₁ e₃ = 0 ∧ Qw.ipZ e₂ e₃ = 0 ∧
    ∀ (c₁ c₂ c₃ : Int),
      Qw.Z.add (Qw.Z.add (Qw.Z.smul c₁ e₁) (Qw.Z.smul c₂ e₂)) (Qw.Z.smul c₃ e₃) = Qw.Z.zero →
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  refine ⟨((1 : ℤ), (0 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ), (0 : ℤ)), ((0 : ℤ), (0 : ℤ), (1 : ℤ)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · first | rfl | decide
  · first | rfl | decide
  · first | rfl | decide
  · first | rfl | decide
  · first | rfl | decide
  · first | rfl | decide
  · intro c₁ c₂ c₃ h
    have h' : ((c₁ * 1 + c₂ * 0 + c₃ * 0, c₁ * 0 + c₂ * 1 + c₃ * 0,
        c₁ * 0 + c₂ * 0 + c₃ * 1) : ℤ × ℤ × ℤ) = (0, 0, 0) := h
    simp only [Prod.mk.injEq] at h'
    omega

end OMA262955

open OMA262955 OMA.S_mo_262955

theorem OMA.solution : type_of% @OMA.S_mo_262955.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L
    exact ⟨J_skew L, clifford L, J_comp L, br_nondeg L⟩
  · intro L
    refine ⟨hMul_assoc' L, fun p => ⟨hOne_mul' L p, hMul_one' L p, hMul_inv' L p,
      hInv_mul' L p⟩, hComm_eq L, hComm_hComm L, ?_⟩
    intro hpd hz p
    obtain ⟨z₀, hz₀⟩ := hz
    exact center_iff L hpd z₀ hz₀ p
  · intro L t p q
    exact ⟨dil_mul L t p q, kor_dil L t p, grad_id L p⟩
  · exact ⟨Hw, Qw, Hw_pos, Hw_gen, Qw_pos, Qw_frame⟩
