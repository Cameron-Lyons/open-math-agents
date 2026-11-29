import OMAReductions.R_oeis_a309027_R1

/-! The quadratic is the norm of (2c−1)+(2c+1)√−2. Its coordinates
are coprime and differ by two. At a split auxiliary prime 2q+1,
the two images of a q-th power can only be 0 or ±1. -/
namespace OMA.R_oeis_a309027_R1_H2_R1

section NormDescent

private abbrev Quad := Zsqrtd (-2)

/-- Round both coordinates of x·conj(y)/N(y) to the nearest integers. -/
private def quotient (x y : Quad) : Quad :=
  let u := x * star y
  let n := y.norm.natAbs
  ⟨u.re.bdiv n, u.im.bdiv n⟩

private lemma remainder_lt (x y : Quad) (hy : y ≠ 0) :
    (x-y*quotient x y).norm.natAbs < y.norm.natAbs := by
  let n := y.norm.natAbs
  have hny : (n : ℤ) = y.norm := Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) y)
  have hpos : 0 < n := by
    have := (Zsqrtd.norm_eq_zero_iff (by decide : (-2:ℤ)<0) y).not.mpr hy
    omega
  let u := x * star y
  let v : Quad := ⟨u.re.bmod n, u.im.bmod n⟩
  have hrem : (x-y*quotient x y) * star y = v := by
    calc
      _ = u - (y*star y)*quotient x y := by dsimp [u]; ring
      _ = v := by
        rw [← Zsqrtd.norm_eq_mul_conj, ← hny]
        ext <;> simp [v, quotient, u, n, Int.bmod_eq_self_sub_mul_bdiv]
  have hb (a : ℤ) : 4*(a.bmod n)^2 ≤ (n : ℤ)^2 := by
    have h1 := Int.le_bmod (x := a) hpos
    have h2 := Int.bmod_lt (x := a) hpos
    have hl : 0 ≤ (n:ℤ) + 2*a.bmod n := by omega
    have hr : 0 ≤ (n:ℤ) - 2*a.bmod n := by omega
    nlinarith [mul_nonneg hl hr]
  have hbound : v.norm < (n:ℤ)^2 := by
    dsimp [v, Zsqrtd.norm]
    have hn : (0:ℤ)<n := by exact_mod_cast hpos
    nlinarith [hb u.re, hb u.im, sq_pos_of_pos hn]
  rw [← hrem, Zsqrtd.norm_mul, Zsqrtd.norm_conj, ← hny, sq] at hbound
  have h := lt_of_mul_lt_mul_right (by exact hbound) (by positivity : 0 ≤ (n:ℤ))
  have hn0 := Zsqrtd.norm_nonneg (by decide : (-2:ℤ)≤0) (x-y*quotient x y)
  omega

private noncomputable local instance : EuclideanDomain Quad :=
  { Zsqrtd.commRing, (inferInstance : Nontrivial Quad) with
    quotient := quotient
    remainder := fun x y => x-y*quotient x y
    quotient_zero := by intro a; ext <;> simp [quotient, Int.bdiv]
    quotient_mul_add_remainder_eq := fun a b => by ring
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure (fun x : Quad => x.norm.natAbs)).wf
    remainder_lt := fun a b h => remainder_lt a b h
    mul_left_not_lt := fun a b hb => by
      change ¬ (a*b).norm.natAbs < a.norm.natAbs
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have hnorm := (Zsqrtd.norm_eq_zero_iff (by decide : (-2:ℤ)<0) b).not.mpr hb
      have hn : 1 ≤ b.norm.natAbs := by omega
      exact not_lt.mpr (Nat.le_mul_of_pos_right _ hn) }

/-- A Bézout relation between the coordinates gives 4 in the ideal generated
by w and its conjugate. Their odd norm then gives 1 in the same ideal. -/
private lemma conjugate_coprime (w : Quad) (p k : ℕ) (hp : p % 8 = 3)
    (hprim : IsCoprime w.re w.im) (hn : w.norm = (p:ℤ)^k) :
    IsCoprime w (star w) := by
  obtain ⟨a,b,hab⟩ := hprim
  let u : Quad := ⟨2*a,-b⟩
  let v : Quad := ⟨2*a,b⟩
  have hfour : u*w + v*star w = 4 := by
    ext <;> simp [u,v,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> first | linear_combination 4*hab | ring
  have h4p : IsCoprime (4:ℤ) (p:ℤ) := ⟨((p:ℤ)+1)/4,-1,by omega⟩
  obtain ⟨s,t,hst⟩ := h4p.pow_right (n := k)
  refine ⟨(s:Quad)*u+(t:Quad)*star w, (s:Quad)*v, ?_⟩
  calc
    _ = (s:Quad)*(u*w+v*star w)+(t:Quad)*(w*star w) := by ring
    _ = 1 := by rw [hfour, ← Zsqrtd.norm_eq_mul_conj, hn]; exact_mod_cast hst

private lemma unit_sign (u : Quadˣ) : (u:Quad) = 1 ∨ (u:Quad) = -1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-2:ℤ)≤0) (u:Quad)).mpr u.isUnit
  rw [Zsqrtd.norm_def] at hn
  have hi : (u:Quad).im = 0 := by
    by_contra hh
    have hs : 0 < (u:Quad).im^2 := sq_pos_of_ne_zero hh
    nlinarith [sq_nonneg (u:Quad).re]
  rw [hi] at hn
  have hr : (u:Quad).re = 1 ∨ (u:Quad).re = -1 := sq_eq_one_iff.mp (by nlinarith)
  rcases hr with h | h
  · left; ext <;> simp [h,hi]
  · right; ext <;> simp [h,hi]

/-- Extract a k-th root of a primitive element of prime-power norm. -/
theorem primitive_power (p k : ℕ) (w : Quad) (hp : p % 8 = 3)
    (hk : Odd k) (hprim : IsCoprime w.re w.im) (hn : w.norm = (p:ℤ)^k) :
    ∃ z : Quad, z.norm = (p:ℤ) ∧ z^k = w := by
  have hmul : w*star w = (p:Quad)^k := by rw [← Zsqrtd.norm_eq_mul_conj, hn]; push_cast; rfl
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' (conjugate_coprime w p k hp hprim hn) hmul
  have hroot : ∃ z : Quad, z^k = w := by
    rcases unit_sign u with hu' | hu'
    · exact ⟨d, by simpa [hu'] using hu⟩
    · exact ⟨-d, by rw [hk.neg_pow]; simpa [hu'] using hu⟩
  obtain ⟨z,hz⟩ := hroot
  refine ⟨z,?_,hz⟩
  apply (pow_left_inj₀ (Zsqrtd.norm_nonneg (by decide) z) (by positivity) (by obtain ⟨i,hi⟩ := hk; omega : k ≠ 0)).mp
  change (Zsqrtd.normMonoidHom z)^k = _
  rw [← map_pow, hz]; exact hn

end NormDescent

private lemma small_values (q n : ℕ) (hq : q.Prime) (h4 : q % 4 = 1)
    (hr : (2*q+1).Prime) (hn : n ∈ [8, 19, 36, 32, 51, 72]) :
    ¬ (2*q+1) ∣ n := by
  intro hd
  have hn' : n = 8 ∨ n = 19 ∨ n = 36 ∨ n = 32 ∨ n = 51 ∨ n = 72 := by simpa using hn
  have hle := Nat.le_of_dvd (by omega : 0 < n) hd
  have cert : ∀ j : Fin 36, j.val.Prime → j.val % 4 = 1 → (2*j.val+1).Prime →
      ∀ v ∈ [8, 19, 36, 32, 51, 72], ¬ (2*j.val+1) ∣ v := by decide
  exact cert ⟨q, by omega⟩ hq h4 hr n hn hd

/-- When q and 2q+1 are prime and q ≡ 1 mod 4, a q-th power cannot
have imaginary coordinate exactly two larger than its real coordinate. -/
theorem split_prime_obstruction (q : ℕ) (hq : q.Prime) (h4 : q % 4 = 1)
    (hr : (2*q+1).Prime) (z : Zsqrtd (-2)) : (z^q).im - (z^q).re ≠ 2 := by
  intro hdiff
  let r := 2*q+1
  let : Fact r.Prime := ⟨hr⟩
  have hs : IsSquare (-2 : ZMod r) :=
    (ZMod.exists_sq_eq_neg_two_iff (by dsimp [r]; omega : r ≠ 2)).2
      (Or.inr (by dsimp [r]; omega))
  obtain ⟨t, ht⟩ := hs
  have hroot : t*t = ((-2 : ℤ) : ZMod r) := by simpa using ht.symm
  let f := Zsqrtd.lift (d := -2) (R := ZMod r) ⟨t, hroot⟩
  let g := Zsqrtd.lift (d := -2) (R := ZMod r) ⟨-t, by simpa using hroot⟩
  let A := f (z^q)
  let B := g (z^q)
  have hsign (a : ZMod r) : a^q = 0 ∨ a^q = 1 ∨ a^q = -1 := by
    by_cases ha : a = 0
    · exact Or.inl (by simp [ha, hq.ne_zero])
    · right
      apply sq_eq_one_iff.mp
      rw [← pow_mul, show q*2 = r-1 by dsimp [r]; omega]
      exact ZMod.pow_card_sub_one_eq_one ha
  have hA : A = 0 ∨ A = 1 ∨ A = -1 := by simpa [A, map_pow] using hsign (f z)
  have hB : B = 0 ∨ B = 1 ∨ B = -1 := by simpa [B, map_pow] using hsign (g z)
  have hslope : A-B = t*(A+B+4) := by
    have h := congrArg (Int.cast : ℤ → ZMod r) hdiff
    push_cast at h
    dsimp [A, B, f, g, Zsqrtd.lift]
    linear_combination 2*t*h
  have hz : (A-B)^2 + 2*(A+B+4)^2 = 0 := by
    rw [hslope]
    calc
      _ = (t*t+2)*(A+B+4)^2 := by ring
      _ = 0 := by rw [hroot]; push_cast; ring
  have hn (n : ℕ) (h : n ∈ [8, 19, 36, 32, 51, 72]) : (n : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact small_values q n hq h4 hr h
  rcases hA with ha | ha | ha <;> rcases hB with hb | hb | hb <;> rw [ha,hb] at hz <;>
    ring_nf at hz
  all_goals first
    | exact hn 8 (by decide) hz
    | exact hn 19 (by decide) hz
    | exact hn 36 (by decide) hz
    | exact hn 32 (by decide) hz
    | exact hn 51 (by decide) hz
    | exact hn 72 (by decide) hz

private lemma power_coordinates (c : ℤ) (p k : ℕ) (hp8 : p % 8 = 3) (hk : Odd k)
    (he : (p : ℤ)^k = 12*c^2+4*c+3) :
    ∃ a : Zsqrtd (-2), a.norm = (p : ℤ) ∧ (a^k).im - (a^k).re = 2 := by
  let w : Zsqrtd (-2) := ⟨2*c-1, 2*c+1⟩
  have hw : IsCoprime w.re w.im := ⟨c,1-c,by dsimp [w]; ring⟩
  have hn : w.norm = (p : ℤ)^k := by rw [he]; dsimp [w, Zsqrtd.norm]; ring
  obtain ⟨a, ha, heq⟩ := primitive_power p k w hp8 hk hw hn
  exact ⟨a, ha, by rw [heq]; dsimp [w]; ring⟩

/-- This exclusion holds for every odd multiple of q; the base may be composite. -/
theorem exclude_auxiliary_divisor (c : ℤ) (p k q : ℕ) (hp8 : p % 8 = 3)
    (hk : Odd k) (hq : q.Prime) (h4 : q % 4 = 1) (hr : (2*q+1).Prime) (hdvd : q ∣ k) :
    (p : ℤ)^k ≠ 12*c^2+4*c+3 := by
  intro he
  obtain ⟨a, _, ha⟩ := power_coordinates c p k hp8 hk he
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, Nat.mul_comm q m, pow_mul] at ha
  exact split_prime_obstruction q hq h4 hr _ ha

/-- The parity consequence of the integral-point classification for the Mordell
curve of parameter −72 (Bennett–Ghadermarzi, 2015, table entry −72). -/
def H1 : Prop := ∀ X Y : ℤ, Y^2 = X^3 - 72 → Even Y

/-- The remaining prime-degree binary Thue equations, restricted to the norms
which can occur in the original problem. -/
def H2 : Prop := ∀ (q p m : ℕ) (z : Zsqrtd (-2)), q.Prime → 5 ≤ q →
    ¬ (q % 4 = 1 ∧ (2*q+1).Prime) → p.Prime → p ≠ 3 → p % 8 = 3 →
    0 < m → Odd m → z.norm = (p : ℤ)^m → (z^q).im - (z^q).re ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a309027_R1.H2 := by
  intro hcurve hthue c p k hp hp3 hp8 hodd hk he
  let q := k.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : k ≠ 1)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd k
  change k = q*m at hm
  have hmpos : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hm; omega
  have hqm : Odd (q*m) := hm ▸ hodd
  have hqodd := (Nat.odd_mul.mp hqm).1
  have hmodd := (Nat.odd_mul.mp hqm).2
  by_cases h3 : q = 3
  · have hcube : ((p : ℤ)^m)^3 = 12*c^2+4*c+3 := by
      rw [← pow_mul, show m*3 = k by rw [hm, h3]; omega, he]
    have hM : (3*(6*c+1))^2 = (3*(p : ℤ)^m)^3-72 := by
      rw [mul_pow (3 : ℤ) ((p : ℤ)^m) 3, hcube]; ring
    obtain ⟨v,hv⟩ := hcurve _ _ hM
    omega
  have hq5 : 5 ≤ q := by have := hq.two_le; obtain ⟨v,hv⟩ := hqodd; omega
  obtain ⟨a, ha, hd⟩ := power_coordinates c p k hp8 hodd he
  rw [hm, Nat.mul_comm q m, pow_mul] at hd
  by_cases hs : q % 4 = 1 ∧ (2*q+1).Prime
  · exact split_prime_obstruction q hq hs.1 hs.2 _ hd
  · have hnorm : (a^m).norm = (p : ℤ)^m := by
      change Zsqrtd.normMonoidHom (a^m) = _
      rw [map_pow]; exact congrArg (fun v : ℤ => v^m) ha
    exact hthue q p m _ hq hq5 hs hp hp3 hp8 hmpos hmodd hnorm hd

end OMA.R_oeis_a309027_R1_H2_R1
