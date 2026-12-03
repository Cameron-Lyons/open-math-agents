import OMAReductions.R_oeis_a016069_R1_H1_R1
import Mathlib
/-! This certificate addresses the finite ending-in-5 branch of OEIS A016069.
For a square with fifteen or more digits, the two decimal digits have to be
2 and 5. Its root is therefore in a completely enumerated periodic set.
Checked brackets in this set isolate the roots under each permissible leading
prefix. For the shorter squares a direct digit tree suffices.
Source: https://oeis.org/A016069 -/

namespace OMA.R_oeis_a016069_R1_H1_R1_H2_R1

theorem alphabet_of_root {k : ℕ} (hu : k % 10 = 5)
    (hP : (Nat.digits 10 (k^2)).toFinset.card = 2) :
    (Nat.digits 10 (k^2)).toFinset = {2,5} := by
  let a := k/10
  have hform : k = 10*a + 5 := by dsimp [a]; omega
  have hsq : k^2 = 100*(a^2+a)+25 := by rw [hform]; ring
  have h1 := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show k^2 ≠ 0 by omega)
  have h2 := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (show k^2/10 ≠ 0 by omega)
  have e : Nat.digits 10 (k^2) = 5 :: 2 :: Nat.digits 10 (k^2 / 10 / 10) := by
    rw [h1, h2, show k^2 % 10 = 5 by omega, show k^2/10%10 = 2 by omega]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [e]
  · rw [hP]; decide

/-- In two or more root slots the next decimal digit of the square is affine
in the new root digit modulo ten. -/
theorem lifted_digit (r j h : ℕ) (hr : 5 ∣ r) :
    ((r + j * 10^(h+2))^2 / 10^(h+3)) % 10 =
      ((r^2 / 10^(h+3)) + (r/5)*j) % 10 := by
  obtain ⟨v,rfl⟩ := hr
  have hx : (5*v + j*10^(h+2))^2 =
      (5*v)^2 + 10^(h+3) * (v*j + 10*(10^h*j^2)) := by ring
  rw [hx, Nat.add_mul_div_left _ _ (by positivity)]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
  omega

private theorem digit_count : ∀ a c : Fin 10, c.val ∈ ([1,3,7,9] : List ℕ) →
    ((Finset.range 10).filter (fun j => (a.val+c.val*j)%10 ∈ ([2,5] : List ℕ))).card = 2 := by
  decide +kernel

theorem exactly_two_lifts (r h : ℕ) (hr : r % 10 = 5) (hr' : r % 25 ≠ 0) :
    ((Finset.range 10).filter (fun j =>
      ((r + j * 10^(h+2))^2 / 10^(h+3)) % 10 ∈ ([2,5] : List ℕ))).card = 2 := by
  have hf : 5 ∣ r := by exact Nat.dvd_of_mod_eq_zero (by omega)
  let a := (r^2 / 10^(h+3)) % 10
  let c := r/5%10
  have cval : c ∈ ([1,3,7,9] : List ℕ) := by simp [c]; omega
  have ident (j : ℕ) :
      ((r+j*10^(h+2))^2 / 10^(h+3)) % 10 = (a+c*j)%10 := by
    rw [lifted_digit _ _ _ hf]
    simp [a,c,Nat.add_mod,Nat.mul_mod]
  simpa only [ident] using
    (digit_count ⟨a, Nat.mod_lt _ (by decide)⟩ ⟨c, Nat.mod_lt _ (by decide)⟩ cval)

end OMA.R_oeis_a016069_R1_H1_R1_H2_R1

namespace OMA.R_oeis_a016069_R1_H1_R1_H2_R1

private def base : Finset ℕ := {15,35,65,85}

private def nextRoots (h r : ℕ) :=
  ((Finset.range 10).filter fun j =>
      ((r+j*10^(h+2))^2 / 10^(h+3)) % 10 ∈ ([2,5] : List ℕ)).image
    (fun j => r+j*10^(h+2))

private def layers : ℕ → Finset ℕ
  | 0 => base
  | h+1 => (layers h).biUnion (nextRoots h)

private theorem last_two {h r : ℕ} (hm : r ∈ layers h) : r % 100 ∈ base := by
  induction h generalizing r with
  | zero =>
    have e : ∀ x ∈ base, x % 100 ∈ base := by decide +kernel
    exact e r hm
  | succ h ih =>
    simp only [layers, Finset.mem_biUnion, nextRoots, Finset.mem_image] at hm
    obtain ⟨u,hu,j,_,rfl⟩ := hm
    rw [show u + j * 10^(h+2) = u+100*(j*10^h) by ring]
    simpa using ih hu

/-- Only four initial two-digit residue classes and two choices per further
digit are possible. At h=14 this gives the 65536-class upper bound. -/
theorem layers_card (h : ℕ) : (layers h).card ≤ 4 * 2^h := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    calc
      (layers (h+1)).card ≤ (layers h).card * 2 := by
        apply Finset.card_biUnion_le_card_mul
        intro u hu
        have hl := last_two hu
        simp only [base, Finset.mem_insert, Finset.mem_singleton] at hl
        have h10 : u%10=5 := by omega
        have h25 : u%25≠0 := by omega
        exact Finset.card_image_le.trans (exactly_two_lifts u h h10 h25).le
      _ ≤ (4 * 2^h)*2 := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private theorem unchanged {r k h : ℕ} (hr : 5 ∣ r) (he : k % 10^(h+1) = r) :
    (k^2/10^(h+1))%10 = (r^2/10^(h+1))%10 := by
  obtain ⟨w,rfl⟩ := hr
  let z := k/10^(h+1)
  have val : k = 5*w + 10^(h+1)*z := by
    rw [← he]
    exact (Nat.mod_add_div k _).symm
  have sq : k^2 = (5*w)^2 + 10^(h+1)*(10*(w*z+10^h*z^2)) := by
    conv_lhs => rw [val]
    ring
  rw [sq,Nat.add_mul_div_left _ _ (by positivity)]
  omega

private theorem in_first : ∀ r : Fin 100, r.val%10 = 5 →
    (r.val^2/100)%10 ∈ ([2,5]:List ℕ) → r.val ∈ base := by decide +kernel

/-- Every root whose first h+3 square digits are valid appears in the finite
lifting sets, after reduction modulo 10^(h+2). -/
theorem residue_mem (k h : ℕ) (hu : k%10=5)
    (hs : ∀ j < h+3, (k^2/10^j)%10 ∈ ([2,5] : List ℕ)) :
    k % 10^(h+2) ∈ layers h := by
  induction h with
  | zero =>
    apply in_first ⟨k%100, by omega⟩ (by simpa using hu)
    have e := unchanged (k:=k) (h:=1) (r:=k%100)
      (show 5 ∣ k%100 from Nat.dvd_of_mod_eq_zero (by omega)) rfl
    exact e ▸ hs 2 (by omega)
  | succ h ih =>
    let s := k%10^(h+3)
    have m5 : 5 ∣ s := by
      have d : 5 ∣ 10^(h+3) := dvd_trans (by decide : 5 ∣ 10)
        (dvd_pow_self _ (by omega))
      have h0 : s%5=0 := by dsimp [s]; rw [Nat.mod_mod_of_dvd _ d]; omega
      exact Nat.dvd_of_mod_eq_zero h0
    have e := unchanged (k:=k) (h:=h+2) (r:=s) m5 rfl
    have hh : (s^2 /10^(h+3))%10 ∈ ([2,5] : List ℕ) := e ▸ hs (h+3) (by omega)
    let r := k%10^(h+2)
    let j := k/10^(h+2)%10
    have split : s = r+j*10^(h+2) := by
      dsimp [s,r,j]; rw [pow_succ _ (h+2),Nat.mod_mul,Nat.mul_comm (10^(h+2))]
    have rmem := ih (fun j hj => hs j (by omega))
    apply Finset.mem_biUnion.mpr
    refine ⟨r,rmem,Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, split.symm⟩⟩
    · exact Nat.mod_lt _ (by decide)
    · rwa [← split]

private def allowed (d : ℕ) : Bool := d == 2 || d == 5
private def alphabet (q : ℕ) : Prop := ∀ j, 10^j ≤ q → allowed (q/10^j%10) = true

private theorem root_alphabet {k : ℕ} (hu : k%10=5) (hp : OMA.S_oeis_a016069.P k) :
    alphabet (k^2) := by
  intro j hj
  have he := alphabet_of_root hu hp
  have len : j < (Nat.digits 10 (k^2)).length := by
    have h := Nat.lt_base_pow_length_digits (b:=10) (m:=k^2) (by decide)
    by_contra! hc
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 10) hc).trans hj)) h
  have hm : (k^2/10^j%10) ∈ (Nat.digits 10 (k^2)).toFinset := by
    rw [← Nat.getD_digits _ _ (by decide : 2 ≤ 10)]
    simpa [List.getD_eq_getElem?_getD, len] using List.getElem_mem (l:=Nat.digits 10 (k^2)) len
  rw [he] at hm
  simpa [allowed] using hm

private def low (q : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => allowed (q%10) && low (q/10) n

private theorem low_sound {q n : ℕ} (h : low q n = true) {j : ℕ} (hj : j < n) :
    (q/10^j%10) ∈ ([2,5] : List ℕ) := by
  induction n generalizing q j with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => simpa [allowed] using a
    | succ j =>
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using ih b (by omega : j < n)

private def highOK (q : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => q == 0 || (allowed (q%10) && highOK (q/10) n)

private theorem checked_high {x : ℕ} (h : alphabet x) (j fuel : ℕ) :
    highOK (x/10^j) fuel = true := by
  induction fuel generalizing j with
  | zero => rfl
  | succ n ih =>
    by_cases hz : x/10^j = 0
    · simp [highOK,hz]
    · have le : 10^j ≤ x := Nat.le_of_not_gt (fun hn => hz (Nat.div_eq_of_lt hn))
      simpa [highOK,hz,h j le,Nat.div_div_eq_div_mul,← pow_succ] using ih (j+1)

private def scan (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (start+n) && scan f start n

private theorem scan_spec {f : ℕ → Bool} {s n : ℕ} (h : scan f s n = true)
    {i : ℕ} (ha : s ≤ i) (hb : i < s+n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hu,hl⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = s+n
    · simpa [e] using hu
    · exact ih hl (by omega)

private theorem scan_combine {f : ℕ → Bool} {s a b : ℕ}
    (h₁ : scan f s a = true) (h₂ : scan f (s+a) b = true) :
    scan f s (a+b) = true := by
  induction b with
  | zero => exact h₁
  | succ b ih =>
    obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp h₂
    exact Bool.and_eq_true_iff.mpr ⟨by simpa [Nat.add_assoc] using h, ih rest⟩

private def row (res : ℕ → ℕ) (i : ℕ) : Bool :=
  let r := res i
  decide (r < 10^14) && (r%10 == 5) && low (r^2) 15 &&
    (i == 16383 || decide (r < res (i+1)))

private def cand (res : ℕ → ℕ) (i : ℕ) := i/16384*10^14 + res (i%16384)

private theorem coveringSet (n : ℕ) :
    ∃ carrier : Finset ℕ, carrier.card ≤ 4*2^n ∧
      ∀ k : ℕ, k%10=5 → (∀ j < n+3, (k^2/10^j)%10 ∈ ([2,5] : List ℕ)) →
        k%10^(n+2) ∈ carrier :=
  ⟨layers n, layers_card n, fun k hu hd => residue_mem k n hu hd⟩

set_option maxRecDepth 1800 in
private theorem index_representation (res : ℕ → ℕ)
    (rows : ∀ i < 16384, row res i = true) :
    StrictMono (cand res) ∧ ∀ k : ℕ, k%10=5 → 10^14 ≤ k^2 →
    alphabet (k^2) → ∃ i, cand res i = k := by
  have rr (i : ℕ) (hi : i < 16384) := rows i hi
  have bounds (i : ℕ) (hi : i < 16384) : res i < 10^14 := by
    have h := rr i hi
    simp [row] at h
    exact h.1.1.1
  have next (i : ℕ) (hi : i+1 < 16384) : res i < res (i+1) := by
    have h := rr i (by omega)
    simp [row] at h
    exact h.2.resolve_left (by omega)
  have mono : StrictMono (cand res) := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases e : i%16384 = 16383
    · have b := bounds (i%16384) (by omega)
      simp only [cand,show (i+1)/16384=i/16384+1 by omega,
        show (i+1)%16384=0 by omega, Nat.add_mul]
      omega
    · have n := next (i%16384) (by omega)
      simp only [cand,show (i+1)/16384=i/16384 by omega,
        show (i+1)%16384=i%16384+1 by omega]
      omega
  refine ⟨mono,?_⟩
  obtain ⟨carrier, cardBound', cover'⟩ := coveringSet 12
  have cardBound : carrier.card ≤ 16384 := cardBound'
  have cover : ∀ k : ℕ, k%10=5 → (∀ j < 15, (k^2/10^j)%10 ∈ ([2,5] : List ℕ)) →
      k%10^14 ∈ carrier := cover'
  let g (i : Fin 16384) := res i.val
  have ginj : Function.Injective g := by
    intro i j he
    have ci (u : Fin 16384) : cand res u.val = g u := by
      simp [cand,g,Nat.div_eq_of_lt u.isLt,Nat.mod_eq_of_lt u.isLt]
    exact Fin.ext (mono.injective ((ci i).trans (he.trans (ci j).symm)))
  let tab := Finset.univ.image g
  have sub : tab ⊆ carrier := by
    intro r hr
    change r ∈ Finset.univ.image g at hr
    obtain ⟨i,_,hi⟩ := (Finset.mem_image (f:=g) (s:=Finset.univ)).mp hr
    subst r
    have h := rr i i.isLt
    simp [row] at h
    have hm := cover (res i) h.1.1.2 (fun j hj => low_sound h.1.2 hj)
    rw [Nat.mod_eq_of_lt (bounds i i.isLt)] at hm
    exact hm
  have eq : tab = carrier := Finset.eq_of_subset_of_card_le sub (by
    simpa [tab,Finset.card_image_of_injective _ ginj] using cardBound)
  intro k hk hsize ha
  have hd : ∀ j < 12+3, (k^2 / 10^j)%10 ∈ ([2,5] : List ℕ) := by
    intro j hj
    have hl : 10^j ≤ k^2 := (Nat.pow_le_pow_right (by decide : 0<10) (by omega : j ≤ 14)).trans hsize
    simpa [allowed] using ha j hl
  have hm := cover k hk hd
  rw [← eq] at hm
  change k%10^14 ∈ Finset.univ.image g at hm
  obtain ⟨i,_,hi⟩ := (Finset.mem_image (f:=g) (s:=Finset.univ)).mp hm
  refine ⟨k/10^14*16384+i.val,?_⟩
  have lt := i.isLt
  have dv : (k/10^14*16384+i.val)/16384 = k/10^14 := by omega
  have md : (k/10^14*16384+i.val)%16384 = i.val := by omega
  have hres : res i.val = k%10^14 := hi
  simp only [cand,dv,md,hres]
  omega
private def advance (res : ℕ → ℕ) (a b i : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 =>
    let v := (cand res i)^2
    decide (b ≤ v) || ((decide (v<a) || !highOK (v/10^15) 40) && advance res a b (i+1) n)
termination_by structural n => n

private theorem advance_sound {res : ℕ → ℕ} (mono : StrictMono (cand res))
    {a b j : ℕ} (bot : a ≤ (cand res j)^2) (hh : (cand res j)^2 < b)
    (word : highOK ((cand res j)^2/10^15) 40 = true)
    {i fuel : ℕ} (le : i ≤ j) (h : advance res a b i fuel = true) : False := by
  induction fuel generalizing i with
  | zero => simp [advance] at h
  | succ fuel ih =>
    have hmono := Nat.pow_le_pow_left (mono.monotone le) 2
    have lt : ¬ b ≤ (cand res i)^2 := by omega
    simp only [advance, decide_eq_false lt, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases e : i=j
    · subst i
      have hr := h.1
      simp only [decide_eq_false (not_lt.mpr bot), Bool.false_or, Bool.not_eq_true'] at hr
      exact Bool.noConfusion (hr.symm.trans word)
    · exact ih (by omega : i+1 ≤ j) h.2

private def window (res first : ℕ → ℕ) (p u : ℕ) : Bool :=
  let a := p*10^u
  let b := (p+1)*10^u
  let i := first a
  (i == 0 || decide ((cand res (i-1))^2 < a)) && advance res a b i 64

private theorem window_sound {res first : ℕ → ℕ} (mono : StrictMono (cand res))
    (p u j : ℕ) (hx : (cand res j)^2 / 10^u = p) (ha : alphabet ((cand res j)^2))
    (h : window res first p u = true) : False := by
  let x := (cand res j)^2
  let a := p*10^u
  let b := (p+1)*10^u
  let i := first a
  have bot : a ≤ x := by
    dsimp [a,x]; rw [← hx]; exact Nat.div_mul_le_self _ _
  have top : x < b := by
    dsimp [b,x]; rw [← hx]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (by positivity)
  obtain ⟨below,rest⟩ := Bool.and_eq_true_iff.mp h
  have le : i ≤ j := by
    by_contra! hj
    have c := Nat.pow_le_pow_left (mono.monotone (show j ≤ i-1 by omega)) 2
    have nz : ¬ i = 0 := by omega
    change (i == 0 || decide ((cand res (i-1))^2 < a)) = true at below
    simp [nz] at below
    exact (not_lt_of_ge (bot.trans c)) below
  exact advance_sound mono bot top (checked_high ha 15 40) le rest

/-- Depth-first traversal of the permitted leading digits. The scale u counts
the unexamined positions below the final prefix. -/
private def walk (res first : ℕ → ℕ) (u : ℕ) : ℕ → ℕ → Bool
  | 0, p => window res first p u
  | t+1, p => walk res first u t (10*p+2) && walk res first u t (10*p+5)

private theorem walk_sound {res first : ℕ → ℕ} (mono : StrictMono (cand res))
    {j u : ℕ} (ha : alphabet ((cand res j)^2)) (t p : ℕ) (hp : 0 < p)
    (hpref : (cand res j)^2 / 10^(u+t) = p)
    (h : walk res first u t p = true) : False := by
  induction t generalizing p with
  | zero => exact window_sound mono p u j hpref ha h
  | succ t ih =>
    let v := (cand res j)^2 / 10^(u+t)
    have vp : v/10 = p := by
      dsimp only [v]; rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hpref
    have base : 10^(u+t) ≤ (cand res j)^2 := by
      by_contra! neg
      have zero : v=0 := Nat.div_eq_of_lt neg
      simp [zero] at vp
      omega
    have hd := ha (u+t) base
    change allowed (v%10) = true at hd
    obtain ⟨h₂,h₅⟩ := Bool.and_eq_true_iff.mp h
    rcases (show v%10=2 ∨ v%10=5 by simpa [allowed] using hd) with hd | hd
    · exact ih (10*p+2) (by omega) (show v=10*p+2 by omega) h₂
    · exact ih (10*p+5) (by omega) (show v=10*p+5 by omega) h₅
private def known (k : ℕ) := k == 5 || k == 15 || k == 235

private def possible (q : ℕ) :=
  (0x91000042002418a0100488110018014064010200108800c00301280c18228042020058004020411100102002400a100400a81021800408408032010085040030608001902a402000008184240401120140000014013044828002000100c0088324108050800807200809002442060010190260010122041002c14213 : ℕ).testBit (q%1001) && (0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213 : ℕ).testBit (q%323)

private theorem square_possible (k : ℕ) : possible (k^2) = true := by
  have a : ∀ r : Fin 1001, (0x91000042002418a0100488110018014064010200108800c00301280c18228042020058004020411100102002400a100400a81021800408408032010085040030608001902a402000008184240401120140000014013044828002000100c0088324108050800807200809002442060010190260010122041002c14213 : ℕ).testBit (r.val^2%1001) = true := by decide +kernel
  have b : ∀ r : Fin 323, (0x20853400e2003c1816880a4221020401898041b02232116400bc8857020aa301500828c58460b0213 : ℕ).testBit (r.val^2%323) = true := by decide +kernel
  have e₁ : (k%1001)^2%1001=k^2%1001 := (show k%1001 ≡ k [MOD 1001] from Nat.mod_mod k 1001).pow 2
  have e₂ : (k%323)^2%323=k^2%323 := (show k%323 ≡ k [MOD 323] from Nat.mod_mod k 323).pow 2
  exact Bool.and_eq_true_iff.mpr ⟨e₁ ▸ a ⟨_,Nat.mod_lt _ (by decide)⟩,
    e₂ ▸ b ⟨_,Nat.mod_lt _ (by decide)⟩⟩

private def squareCheck (x : ℕ) :=
  let s := x.sqrt
  !possible x || (s^2 != x) || known s

private def short (q m : ℕ) : ℕ → Bool
  | 0 => squareCheck q
  | n+1 => squareCheck q && short (q+2*m) (10*m) n && short (q+5*m) (10*m) n
termination_by structural n => n

private theorem short_sound {k : ℕ} (ha : alphabet (k^2)) (j n q : ℕ)
    (hq : k^2%10^j = q) (hlim : k^2 < 10^(j+n))
    (h : short q (10^j) n = true) : known k = true := by
  induction n generalizing j q with
  | zero =>
    have lim : k^2 < 10^j := hlim
    have eq : q=k^2 := hq.symm.trans (Nat.mod_eq_of_lt lim)
    simpa [short,eq,squareCheck,square_possible,Nat.sqrt_eq'] using h
  | succ n ih =>
    obtain ⟨⟨checks,h₂⟩,h₅⟩ := (show (squareCheck q = true ∧
      short (q+2*10^j) (10*10^j) n = true) ∧ short (q+5*10^j) (10*10^j) n = true by
      simpa only [short,Bool.and_eq_true] using h)
    by_cases small : k^2 < 10^j
    · have eq : q=k^2 := by simpa [Nat.mod_eq_of_lt small] using hq.symm
      simpa [eq,squareCheck,square_possible,Nat.sqrt_eq'] using checks
    have digit := ha j (by omega)
    have nxt : k^2%10^(j+1) = q+(k^2/10^j%10)*10^j := by
      rw [pow_succ 10 j,Nat.mod_mul,hq,Nat.mul_comm (10^j)]
    have lim : k^2 < 10^(j+1+n) := by simpa only [show j+1+n=j+(n+1) by omega] using hlim
    rcases (show k^2/10^j%10=2 ∨ k^2/10^j%10=5 by simpa [allowed] using digit) with h2|h5
    · exact ih (j+1) _ (nxt.trans (by rw [h2])) lim (by simpa only [pow_succ'] using h₂)
    · exact ih (j+1) _ (nxt.trans (by rw [h5])) lim (by simpa only [pow_succ'] using h₅)

private theorem small_of_short {k : ℕ} (hu : k%10=5) (ha : alphabet (k^2))
    (small : k^2 < 10^14) (cert : short 25 100 12 = true) : known k = true := by
  obtain ⟨v,hv⟩ : ∃ v : ℕ, k=10*v+5 := ⟨k/10,by omega⟩
  have sq : k^2 = 100*(v^2+v)+25 := by rw [hv]; ring
  exact short_sound ha 2 12 25 (by rw [sq]; omega) small cert
private def depth (L : ℕ) := (L+2)/2-11

private theorem classification (res first : ℕ → ℕ)
    (rows : ∀ i < 16384, row res i = true) (smallPass : short 25 100 12 = true)
    (finish : ∀ L : Fin 54, 14 ≤ L.val → ∀ p ∈ ([2,5] : List ℕ),
      walk res first (L.val-depth L.val) (depth L.val) p = true) :
    OMA.R_oeis_a016069_R1_H1_R1.H2 := by
  intro k bound hu hp
  have ha := root_alphabet hu hp
  by_cases small : k^2 < 10^14
  · simpa [known, or_assoc] using small_of_short hu ha small smallPass
  have larger : 10^14 ≤ k^2 := by omega
  obtain ⟨mono,cover⟩ := index_representation res rows
  obtain ⟨i,he⟩ := cover k hu larger ha
  let L := Nat.log 10 (k^2)
  have kne : k^2 ≠ 0 := by omega
  have L14 : 14 ≤ L := (Nat.le_log_iff_pow_le (by decide) kne).mpr larger
  have kt : k < 10^27 := by omega
  have sqbound : k^2 < 10^54 := by
    have h := Nat.pow_lt_pow_left kt (by decide : 2 ≠ 0)
    exact h
  have L54 : L < 54 := (Nat.log_lt_iff_lt_pow (by decide) kne).mpr sqbound
  have dg := ha L (Nat.pow_log_le_self 10 kne)
  have up := Nat.lt_pow_succ_log_self (by decide : 1<10) (k^2)
  let p := k^2/10^L
  have p10 : p < 10 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    simpa only [pow_succ',L] using up)
  have d : p ∈ ([2,5] : List ℕ) := by
    change allowed (p%10) = true at dg
    simpa [allowed, Nat.mod_eq_of_lt p10] using dg
  have boundDepth : depth L ≤ L := by dsimp [depth]; omega
  have checked := finish ⟨L,L54⟩ L14 p d
  have top : (cand res i)^2/10^(L-depth L+depth L) = p := by rw [he,Nat.sub_add_cancel boundDepth]
  exact (walk_sound mono (by simpa only [he] using ha) _ p
    (by simp at d; omega) top checked).elim
/-- The 8192 smaller residues are stored in ascending order, with their
common units digit 5 removed. Reflection in the decimal modulus gives the
upper half. The checks below validate the entries and their order. -/
private def halfCodePage0 : ℕ → ℕ
  | 0 => 0x2511f5261e049e2c9e294093584d09e81230bbaea9023f0285b6e0478dcd713408ea40a4b7011c945da5d0236aa99274044480bc068087f81bc2c810f65f1929021b0a9f860042fe4cd4180848afd89f8103609140e0204c1a97ec04069ef100807fda8045200ff37ff0e201fe6156d1e03f5fb11f5807d42e67ed80f9fdaefa001f39c75e7403e65abe8bc07b0a4729d00f05d5783201df1062a6c03ae869ad90073f6609da00e46bc898101bfaa76d7c03686e1503806cd6d178f80d8e08260501a91af96740350d9c498406680341f100ca6e5f3620194631a1f6031010767fc061b26cda980c18324aa8017ca3efd5c02f743f957005ee4bc05400b89e35669016d7beceae02d8d5da54405a7c1d24900b411eb2b30162452995802c28192e400581b5214200ae1db74ec01554ad270a029d757f6f805392fd3af809f9052614013884ccd500264ecda8b404b9dfe2618096f1f6e2a0129646628202406e979f8047e4538da008db1fee8e010e4315de20207e2862d80400108634807af0bedd000f5726718a01e8068609003c80c8c800076ccd872400ea9edee3a01d349b7d6c0368214428006b71736c000d5f55d45201a60ed52300347b9c1db8065e2320db00c71f07cbc018a99ec3740305b4569880593221ec500a46a485d601403ac4c7402655a3ed1004bf7c54f0009507ddc2001152871d8802288d000c80435e0f449008552c1ff801095086ec4020c728847803557f3f5d0066b4e139c00cac94a68801887bd3d9002e5502bb30055f93d2c800abe23a6ec0153f5ff3b002a18f8626004d6e0e1e00097395ab140111dd1e3e801da5fd623003ab35c67e006e3171a2800c6a7c3850016d0dee1e002af553c140051789bf8000a123544c800ee0c9dc9001c10f8a720030319efd4005fa8fbed800b8e5d953001164325ea0011caf49ac0022bfd47c8003b0acbb3
  | 1 => 0x476a8ace8808ec3a5401011c3445e6a82374633cb7046e223f22208d9c7bc52811b05499540235c03515a0465e4e8e6208c961b3570118b34622d8231655e7a804607cc414208a5fea32481131c9f7ec8224be12a840444864ed5e088675011c410dd6b47af821a83faf1804348768b420860229769810b59a910f8210c9d4ea8041786d5986081e88388b0103c2fb72282043eea89203f4e99c63607ca76366d40f9227956581efad7556003caaf117ac07935fb87900f1a5fea0301dea0febd503b7ef1ab780769a68236c0ebb51686381d72de98dd03aaece639a074e0dcf3d80e72ccaea481cdf3c2b7c03930d4d96c0712587ec740e0586340e01bf0b5d610037df9de6de06f86e1564c0ddeb411f201bb68a42be036fcafb89206dcc33dff00db0adfc4781b5343d413036452dd98e06c7b4ad3740d6897a49701ad0f2673e0352b7b59e406a37835d980d454da24181a880a4e3a034cf5c411a06979e5002c0d05e10b5e01a07424ec40340751f600067b26056180cd51e8c888199bc30f6f033278d24b8065c5ea07a80ca48665b1018700a18b0030ccf5759e060ca0a2ef80c18ce54a801828fead3903031c3b56806027d039f40be5d933b6817bddbc49f02f5f3a2e0005e9162eee80bb8d64e390176c4a913802e7aed1c7205cd64def980b8c12a03e8170d6c1c4c02e02962b2805b8ce2495c0b42959ea401681ba8b0a02ce1ab70000599ebb09380b2e73303b0165a6a4a3602ca2568d26059305688280b243ab8050162ec53cf102c099538a4057764315400aedb47cf0815b966314202b4a9065a4055c9eae4c40a74b69f6f014df162a09029ba0cee1e0522a94c2e40a34a4b885014459040f90286749101405099c6e89c0a05ff2a99814054f61af0276a8948c604e81f5415009c924d79181371c09490025cc5538aa04b35b1a9d0095f066db8012a581fdf3
  | 2 => 0x6ca892e32a0d94a44f3201afcd84fc0835a774c5ad06afa6d780c0d4b10ff7ec1a86f96be9034cf71650d0697e33718e0d27f7867341a21b3a3b703427b3137c067fb4d166c0cf78cbcec419c4300e768335e563a0e066a706a0380cce1176dbc1982ef85f2032f972ece5065ee1e4d960cb1528a7b01957ad540e032a6a89ec706540f26da60ca6a5dda581943edae3f8326b0dd4c7064ce9339ba0c92f48d734191cd21a9c83232422ff306423dc25c80c6b86c0a8418d3781405831a6498435062e97ab12a0c5c2926cd418acc2effb8314fb936c4062983fc6000c4b6fa1c4418795a0088830e439f76f061c203a5ca0c370f5e9701860495750830a5510c160613a21eebe0c23c1b31a41806bd650182faef1a2cf05f1d4338780be3761a8d417bd09c8a802f60e7d3a105eb067026a0bd5f3b10f817a893e6f382f4857c6ef05e0ca5593e0bbe04ffc00176607d68782ea25c7bf005d1f10cd340ba1ca9f7f4171a34758702e04368e6405c07eb1d760b76e4fd18016c858b41c02d7261967a05a4d8aff0c0b4981eb540167e3a71c202c99d3832c058ee2e99340b122096bd4161b4e506102b6ee8a227056a8ea7a660ad371926bc157eddc63182af935a052055e660e57e0abc3da5d701574f8496402ae8f43854055a60cbd540a8578d49d014d75bbf1d829815a1a50052cc339d340a558f5d864146b942b06028ce6c6d69050fde2745609f8e3049b413ee7108ac827b794a57e04f5d8fe26a09e6117b8fc13c7a326428273d3fd85c04e40c65fac09c6600bd00136ebbe712826a9bfcd3a04cc8aac81e09977d0bf38130556f8960260291536404bef2caa9a0971d0beed012d8374668025a069937504af872df58095d1d1ad6812a52828b9025368d8daa04a271b29c809391e0bba41248a7599d0248bddfa6104839d817d60900b7c28e411f3cf8eed823dab7bdcb
  | 3 => 0x8bd5a6c7e011755b35b9422d51c5594045a68627a308a2c101102113552822bc225d3bc279844a8ea77ed0890c513450112090db8d42238ff6f0e8446d6bea5f088ce890238111327a14d422245ac1bf0443ab2af9f0885d50890010f8929acb021e133c392843b65d2d8108707e6d53410d0dd5e60c21a0dc20b08433c03bcee08669e3bb9e10c6c0b01602185b7aec4042d90fb859085a48c450610b12712ef0215917a5a9042ad91dad1085435a3d3810a1f1e57d0213917cf6f8423c2fe9cd084715ba844108004f55b820d5f773b0041a00e461b082d704a1341059b2acbbc20b1b2558b841468b753c08227daaeec104163397e4207ad40e7e840e7e84c12081b768b19410303905210204dc322b78403f549a170803f3e7c181005b8d55a41fef61e5c883fd06a4f3207f2e9d5c400fe4c1135981fc735a3c003efe5e1de307df44656060fbc6ee2e181f705e6b1f83e61f7174007c724e7e680f852be799c1eaea793a283d22a8aa0807a28f6a47c0f35fdc59b41e4bb46c7083c5c047ce4078b507a6340f1472c84741e214d021c83bfe989908076d76b6d5c0ed958bcfac1db1eff01703b6209d6760766edb5f8c0ebe580e0101d6a7f632a03acd3794cf0757390efce0ea8d29e1d01d3cceca6283a68df6f5a074833002500e8faed55c81ce9f688df839ac8d19fb07340b236960e63f229ae41cbb297d490392c5161180723b0fe0500e44d8487841c894ab99d838f9521238071ed58f0300e3c2da5c601c781b3930838c954ca140714f797e2a0e2897dd2541c390beb0a8386cba8b95070a0dcaab40e127a3546c1c212cc920037e33bed2806fb73fe7b20dec98859601bcda451958378c65909206eb2b6f5020dcd77c92a41b945ad59b03710e5224306e095c08da0db6b5fd56c1b6d2ba0b9036d8457d1806d1e974a2a0da27b96a541b3663096583659a6bc15
  | 4 => 0xa9edf0edbc15313554cc82a5a9790948549dbf8b8c0a8d209bec81516c31cd082a1c8b3ab38539cb020b80a6c9462e4414d38a2257c298db7a74f852c2e7bd520a4ffc92f8c148c0776a0c29161adc550520562117e0a3d60fd8ee1463955fe7028c71955f5051833b536b0a2de48657214597642ce028a9761eef8511e752d3c0a1ea0803f6142fd24a26828420e228605074c849180a0d47cd1a2141a3af57d0281f91b00c05024c209840a02397642813fd868357027f819d38a84fead65c9509f9de9ca8c13eea3af85427da98b9ca84fa8bc364509f45b3873c13e497ef46c27a8fa85b584f2bb2d52809e4bf02f1a13c905b6f64277ff85e2b84edeaa564b09d2f9fca8e139dff02b80273296cd0504e595c0a4309c87db41ac138b10e39e027105e328c04e18be3d9409bf9676b12137dab7724c26ebe1468a84dd265429509b4890097e1368876905426ce602cca84d9c27c31509b2d94f12a136412c711426b3416d0a84d61258f9509a5427d556134071dcc2c2672720f7a04ce2058759099ae09487613344c470cc266602aa8b84ca4efd9be098eea1c8ba13197605cbc26271829ee84c23f026e00980fbe70d012ec7c4ffc025d3faa20b84ba73e602b0971c755d4412e1420567025c1db548a84b7e595e95096af8def7a12d3847005425a45a3aca84b446f5a220964d53b76212b8f3c9da0254ab5515284a6d020079094a82acdc21292c124fcc252497dacb84a18d46b8b0941b8223d8127c558bd5024f78fc363849e8f01ed3093abc094221272ee4fa6424ca248ee68497ab917f30928b870b561241ce46a08246ecbc8fb848bcb0844b09143f98fee1222d255020243e659076847edddf0e508ef941080c11d9ce50c20239a22d2e10472316314008d59c600c211a6ad220d42344c5d6fb84685add3a608cebd3cdb0119943e7cd4232c1b27bf8463eb5ea5b
  | 5 => 0xcacff1d86a1948d1cc37c327ec84112064e49eab150c9be82c12a192d9fa051432577ce10a864aa9d495b0c95338ef2a192749ce9143236432c8286468160f460c8a154caf0191108f2c1c321adf7ac6064245af3340c834c6371a18f1f56cd1c31b63387700636756fb770c5ad632d4418b4cdd765c3168b60448862cd7efd9c0c5985b222a18b1b411a543159d2826f0629688a8150c52256bb2a18a12d8811431396316d90622e90cc6a0c3d655d0a418788e2e1d830d611283106192afe5cc0c3234d3b2e185d4ae1b3430b0a5a9c5860aed307870c11c74db561820a96ca883013073cfb860214aafe10c026958a3217ff09d622c2fe5c00d9a85fa1b71f670beff98c5f217deceb15f42f82a8655c05f01f3ee880bda95a3e9c1796713d3182f111f641805de8eb55620bba4052bee176fc543a382ead1a35bb85d3515a6940ba3910bd041746c9809bc2e777e87d185cd58b82630b934a17bb017267def8b82e48b1773985c781fa18b0b88cd6a756170ed5104042e145854e105c1e1edc0b0b80445ad9816f38cb90c02dd21c4afb05ba340e6d50b707ae369416ddc7cb2002da330cc0805b1c4df2190b608d78b6c16bf7dce3642d79b8922005aeba0d39d0b5b752cc0216b34fef6cc2d61cae49585aa835986e0b4b35cf3261694f9916202d17264d4605a1abd0a830b3a9f5d58216752f823442ce81f3efa059a63c8b4f0b317242ffc1648284fb642c7442970d858e46405b60b1b706420e162eb89e5e82c57a0cd778589e2add5e0b0ad2aebc41607e8de0b02bcfdd764b057787959e50ae7d8f567215cb46360882b8c709b99056ff5349240add439631415b7f1658802b6d6c1467056ab9a507d0accf3dc4061591b54178c2b15809a570561c7413680ac26a5bce4157a84c83f42aee29a809055aa7482160ab033c4e68154e3cbb9fc2a967fd19985519aa3109
  | 6 => 0xf1e93270c41e073078f7c3c071f0c33877cb1c9aa20ee73376e9a1db710eadcc3b6421a57c876c3b1ad7d0ed7ddcd4981dab04b34ac3b5046aa310768605a0880ecdfc06bcc1d929ab5a203affd849a2075e7f592090eb7bf6879e1d652dc10d83ab55ad818075637d7e3d0ea3e15d22c1d41e2fda383a6f230ebb874d4185b460e94556a6ee1d1dceff4683a37d2e4be874639cea6f0e8bd82ff281d0c7e6f22039e68c8cb88737c36ca3d0e6e8ea7d881cd02c970d0399a696ec287316a9cc300e603ae57121ca28e8e5dc391110ac1b07215b6a5b30e421e6c5041c83187141838d112b0c987155fb1dd00e25751da041c42621d5743877cfd091870c666f7980e120838af01c1b512167c37f44b826186fe00bd79d0df72961ef01bea7d5be2437b912bb3c86f69bdd6fc0de34a4f1ac1bc5bbea4bc37860ef48406ed0dcb4990dd9fef4aee1ba8b45b3a83746baadb186e6308d1f00dc8f9462481b88d3c433836f5d6803e06de133ace20db88b0e9701b6c057280c36d21c70cd06da085c5680dac9d5f6d01b52c01e788367f16b80886cc7ddf8e30d922b35a9c1b23a76976c3640e1fd0306c7d50f2b00d8f2485d6c1b03530ecc835f13a81cd86bd7c30ef20d7aa1e531c1af3f5395b035ad65105f06b4c79e1680d659fabf021ac1089464435758eca2486add2be5ef0d5b633424a1aa57ff63983528e030cb069f800cf010d3eaff137a1a5d9631d583465d91db5868c2a887250d130abe8021a19bb054f0343296579386815d560a90d005e2cfb019f78ccb96433d97eb0018677a5a5ba50ce74db8cd219cc385e5b433821a7ef8866f62e4f190cdd794833e19b9d365348332f98643f0665ad76b5e0cc7f688d2e198deb2ef783318b203a086627213e4b0cc37c32e8e19798f2b91c32f02366a3865c072f2e00cb606122e81969178fab032c632446b0658a145612
  | 7 => 0x115e2f33f9422baee6ea74454760fb9988a5ca91df8114afd1047a227858f541044e95890bb8899e50371a1131eb521bc224cbb7c2604488da0b078890f630712111f2fe6cae2239e9e494c446c3edbba088b074c279110b26621a622119aa8950441c0b449188825d2087810fb1715af021ed6edb67c43b9acde3a0875f79893210e4d42534621ba5e89eb443530a21ca88669dd166d10cc3bdc49a2196abfa758432a4a68840864379b26a10c7c38cfd4218a45a08c44306ea64b508608777eea10c02db64d0217f7cde57442c4039c480856d4e148810ad07c023e21521a89ae0429cbdb827085186e3b1910a199eb970213adcf55ec42747e56b4084e73e4e41109babb42d02130c3fcc484241fd55438842b08986a1084b569bd420fd58ebda841f8033275083d7148ddb10762bbbe4020db2b08f2841b003deb20834840872910630979ad820bd1790ae041774dd018082af12a1d61054682117c20a73e15084414a7864b40825fd3875c10412a2b51e207a551918440f46d6730081b62193a0102b49568b4204869ebff04068d9d4138806f7860d8100789e37fc200bb5416e83fe7c2529287fcb572e800ff91d1e0801fea55e52103faf26245487ee9ea8dbd0fdb94881fc1fb54fd970c3f4172573487e56887dff0fc7d4a6e321f89712d3643efbbc950807de9877bb60fba1057cdc1f70f17e25c3edb89c59287da7a7b07e0fb10565d2e1f59161fd1c3e9759cb2387cecd526ac0f98eb1a99a1f1ca0fdbd83e2baa0ea787c46076a240f7e62862b61ef7c7ec4943deb3bcff707bb48659e30f744360e041edf8d776303db853732a87b6fba14970f660d85cca1ec923d17f03d88264da387ab155ff310f4e3387c1e1e97b6c91ac3d2397da4e07a31d3a3150f4095ad5101e6f6d59b403cdd294b9487991bbb78e0f2716080121e4aabe81d83c945a3bf88791b5a0087
  | _ => 0
private def halfCodePage1 : ℕ → ℕ
  | 0 => 0x1366fc96cd426cca1dafa84d982e85a009b041cc847136047f9ad426bf38a0ba84d6efb99b609ab3e8aae713550fd4ac826aa186061c4d25a47b3509a493e7c8213479aa557026890b97c584cd8471a13099a84a6f5c132d71ecfd0264c72d31844c8fb9ce350991a1651ea131d39d66d426391c5a3a84c6f458151898c2d95deb1315fc60cf6261a99a9cb84befd087020977031fb3212edd98098e25d5df743c04ba6b969468972744ce3612e31e7404625c457f61004b78e73e42096bfc1567112d490e6af8259ca5d51344b2a603c1c895c549c7f812b0cf90d4025430f3825c4a5a1b88c90949b8e9a98128f331397a251ae80c26c4a2c0f75a189436e584731283eebddac24f12a7fb4849dd7d6f7b093a7a56ccc1273764430024e05ef187c49b21c9a898935306e8cb12654611bd224c4274b7b04985f6bbce892ea91ef0212582a4631a24ae0c3f25c4953423cd80928dd00a1c125045158d8249e5bd644049368316fe09239dd7a8e12452157f04246ef0f633448d6b52e37091a15efbcd122fc8f496c24570aed868485a80cbe989096860b021210027d808241e10342244812b1ba8809020abd76512033852d0a23fc104292447f60ff0f208fb191c77f11f36f83c8e23e54c60f9447b29c65ef88f0466920b11da7136b4a23b45ffd290475cf402be08ead2fa0c411d4cb0eae623940a9ac44471cc5e80d88e2c6f779111c497526e6238443d1b5047041d5eb288e0765524c11bf1f753fc237d226d4ac46f4821e3108de133ebbf11b9cf91110236e15c779846aec2f1bf88d48277b4411a7f1f4594234c1b1e8244684f55ce508d06722bcf11982508c6a232afd198f4464ca8677f08c5c856e74118755aa3a2230e951489c46135e82bb88be4966677117703962fa22edb05446845d39c33ca08b7a70a4881167880f8a222c9c7a232845885f55f908b02a27a08
  | 1 => 0x154e55bf17e2a7cfa0e70054eb23790e0a9c1e6411015351442b242a3d78511b8545ee0dd4b0a8b91502d21516a0ba3e62a1a35f83205430e44b270a83c2206c1150723d95202a04f03edec53ef7e79810a7ca6b12e314f816f711229ed0d85f5853c70ccd618a7714064e814edbb4ba2029da48afd94539a4b64f20a728b6289f14df4115efe29b5244ea44535fc4cb750a69875263214c99baf4162989c4cd4b853113ae2568a61008c44314c04bddaf8297d69a231052f701e3a60a5c0f10b9a14b73449f4e2967eccc8c052cc50a9888a5912f967c14aa1634aca294545b6d9452891ec46d0a4a5fccb7f1493fec07d8292201a2b285236b047718a4673925a0148a4c34394290aeea6048520d16c5860a3ff5b07501477d05d5f628ebb04c14051c102c6898a32a6c64d7145fe70723428bf2970594516d2b1e870a295ef25a41451c0b17d628a266e219451435a16040a27c6ec080144df2ae1942897aeca49c51258cb1040a239f087ca14467f54d942889f083e7851097599530a1fe55bdca143ae71be66286817da8f45094ed5e820a0e6c71f1a1415658aa3428270d068e4502d157f078a057d9ef1214092b777ee280caa1202050164bd4d48a01b898cca1402fe9176827f97928f284ff1f8f08209fa6f80c3813f1dc314a827da5f825484facf5fc0609f51300f6913e9b2bae6027d016fc8c84f84feea7589efec4c5ee13dd769e25827b8d3b82ac4f5de8523a09ea3ba589e13d2576763427a2681f0304f441bd09209e808fa91e13ccb49e35c278f74ed8244f01e7058909dadfb344e13b39b195b827640d6d7744ea6631d3809d2d66afd413a006e6d90273406a74044e6662ebcb89cb0b4e91f1393398b37a27258d1eeec4e4870875c09c8674bc22138baa85744270bed4d9044e044fdd7409bfda06bc4137e53f114c26e5e82f9404dc7bc9d5489b44069631
  | 2 => 0x17712c89b942ed2506ecb05da1f9d3e38bb401885f517614e739ea2ebdfeb0c145d7b9c0c280bad0af814417518f826222e9d0239e085d2b4d560c8ba4d7a92021748a3952ca2e822558bc05cee48887f8b9cf2b14081739ca4c6c02e693fed2cc5cc1bea10c0b97cd64bc1172f8e31d942e5dc0b79685ca36652e50b8df89a9051716d18a07c2e10c8572745c17aa01f48b7f86795a316fe7467a342dfc1ac62405bf0f887770b7a6e688ee16ef63e60102dd9001d3285baff3dbb50b756e1753e16e5cb717942dcb6d39fd05b77d4f2050b6eb90acaf16d856dfa362daecef03045b5d7f6f688b6a262e00c16d2c197e602da0eca397c5b36adb9910b669973b3816c6857b2582d77657a4d05aed99118d0b58121bfe316ad1d1f7c82d588aa82385aa62279890b54b3881cf16a7d3e38c42d35bfa13245a5678fe418b494f39966169227b91222d177a435485a29fb75848b434c6f63216828e54b662cf1ac8e0b459d43089020b3576e53f91665a6094a42cac733a5bc594109e99b8b237fa5ce71643b0a13982c7f17e4b9c58fd26e7468b1f9cd1aa4163d010a6a62c75fd4fec858e7fb85c90b19ec5eb56162bc07846e2c520fdfdb45891217cd38b1204c1f93161b4b5319a2c2d0193fa05805a822f58b009cd322e15fc8dd3b3c2bf8fb9e39c57eda97ee38af344bf4b415e502fec082ba57a6ea34574986876b8ae5e6395d915c35b930302b7fe9926ac56ffa1ceca8adaafb28ac15b275188862b621f8357456b7a10e0a0ad68ef595115a9c34cec42b506c3aa805667e7c2888acc6b9dcbf1592416178c2b22604af7056416cf7710ac7a213ce5158f14126362b11fd077005620eeeb468ac3d3c371e15844a2ff5c2aff2b7e64855e8c1982b8abc029bdc115763f8cbee2ae794c5e0c55bf486b260ab7755e8ba1561f316c702aaffd5c6605556580e898aa9b7dd0cb
  | 3 => 0x19e25df1ff633bf922503467722114c48ceb09761d819d57eb62c2339d8af3fd06730847f2e8ce4c9ac1c519c62fed3fc3380ecaa3046701bae3688cdd3f4ad0519b641c4670335cd245dc066ab2699db0cd378c609d19a3c359a823338fbce7bc6664cc53f18cc8b4314e219904cc9c26330d1694e4c65fab472418cbe416d87519738dba61232e0315eb3865b0e33b910cb5ed1616e1965c160e4832bfe4bbac4656d8be72d8ca7f2c842919355986c9432630346e5864c038a2738c965fbf1cc1925ab059c8320d9eb0214640c37319e0c7edee721c18f900f82ae31da5bfb780639632b0738c6d63dba5918ce671bc7c319c4448098632ef15e1f8c64f5d196718c795506da318a4a295ac62d2bee4670c5a157903918adb0c3d6a31591bcb57c62b1c98b770c56041d34818a9c38a6543147d7ea2ec6289c7019f0c4f9ed5234189da0be448313707eb10c626539a1570c4be3c2c3d1896f720828312289f4a806226f94d600c448c7159e18886acb98a310b6f4c354620798625f8c40e53654a187d4eba7e230f045dec6c61c83582e00c38a54be8d1870ef941da30c67e8615c6186b10a258c2fccf0044185cd93ff06309b6b93c08612779ff308c22ae542c5183ec55624630782bdf64860dd92705f8c1b441e0291828abd86f4304f17c87006096af45288c125dd1eca1821597b5b6303df0bfa9860788c7ec90c0ef4923611812939615230234aabe98604482d38a0bffd7cb9f317f7390a3b02fedeb37a445fd45d65d90bf7e6799e617edd1682ca2fd4d2bd6bc5fa6b6d6470bf12e1fae317d7d837b162fa4dd193fc5f30d6987d0be019eb15517bd761af562f7aad1f4dc5eeb74c1ce0bda224d36e17acb78dbb02f562267fd45e9ce6f4068bd22e4b6f51798d48d86e2f27821bcf45e46115a850bc5d8dc36517844bc8ec02f043f7bbb05df43675f60bbae9d62af
  | 4 => 0x1c28917edfe384d22bdf6c709488eb9d0e0d48403961c16a35ee923818a3184386ffcc290b88dfd81a9e4b1bfa5d5630237e26077af86fb072a59e0df4c1973571be81e34ba437c41faa55c6f4c4c81548de939796b01bc2f4d843e3784fb2b4a46eeda1d85e0dd93865d4c1baf1e3e232375c67e35ac6eb8a6d3570dd01b8471a1b9f01b1eae373be1645446e4f2bba560dc946336001b85b7e393a370127a30746dc7a2fce80db469ce9fa1b665d977e236b5d4565046d5c414bc60da8de8867e1b4f6e6a64e3695763f12c6d0c9c05ec0d9dc21fac91b276742ba0364df0583146c9a65102f8d8e19a59701b1c24a3e3a36365541d6c6c5d14a5fe8d874a1a5ee1b0c9f113a836054476be46bfe2809e78d7d5a197a61af8a4cccbc35eaf89e1b46b9cc6ea6f8d71f5046c51ae3dc74dfa35c08fce7606b8011e3488d6f131b3b21ad56b7d35835a8fa585586b34cdb7610d666f109781acb7e52eb43593aa4e6b46b25d53e780d61698348f1ac0e714b16358145554486ab1723db78d5425b60dc1aa684f7f563547d81ae706a74e70fec0d4e97e01971a99cab9384352b8cd57606a508043fa8d49d25cfb21a8d6b73dea34fd63b97d869e9a84b728d3be67ad1f1a7498cd02034dab54bd8069b1152b670d32eaf39c01a5f2782c3c34bdc512abc69673a684c8d2c519ab871a54bbfa61c34a30be7fd4694447b6fa8d27a3ac5c91a4c79eaffe3497f43e94c692975427a8d24cf4a3f51a42e9f75ea347c5b1f6a068de3fe7c10d1b7fdc3671a33e2328323465cba071868b42d3f638d146ae7f061a25b279320344941fe3fc688b64a5b00d108f2a8921a19ab8d950342ef0cd52c6855d331630d061c26fcb1a0690713ea3402e82318467ff6f507a8cfec65c70519f8ea9f6e033e9574405067c5cc224e8cf6873eb8219ec6551c2a33d0379f68c679c7100480cf37fb1def
  | 5 => 0x1e77be8a4e23ceda0213b079d8473c320f3a6022c711e6fdf7470a3cd788cd8f079a53d86df0f34704b75f1e67785f4dc3cc79621bcc79889fc0fc8f305dcb4e11e5af79c3a03cb36a8d850796592c18e0f243c47e2a1e4283e98c63c803e5fe3078fb89c0008f1a7567b831e10761fba03c10849e0087820b94b920f02945a5031e04397deb63c036ff384077d6b7b8ea0efaa6c773c1df49cf30a03be113fe8a477be4ff0b50ef6ce0648c1dec831276e3bc36753978777f86606e8ee389a0a641dc4931296c3b756408c7476cfacc6d10ed942164f01dabe0e9ae63b51fbb1a1076854302248ecff3b1ffc1d9f3ce57623b3d5931f7476635abc5a8ecb98cefc11d94e975a543b21f8b883c76355c9a048ec324507d81d854489eba3b06bd03a2076092917610ec0a4c19ce1d7cb396f643af4ff02b4075dcfa9dd98eb846ef9641d6ec692c4c3ad48007cac758660b92e0eaed3d50101d55e09cc463aa967795107546b56b450ea81e9e1841d42dd771323a80dd3bcf474da966a9c8e9a847e2531d32ad717ea3a64fdc1f6c74c6c574a98e95fc6a2f51d1333488983a23c959c187446bc9eca0e7f3dcea4e1cfe580d15c39f9a61c8d873c87c62290e78ec2a01f1cf08abdfe839df3e9c7d473b931a1918e7679721e11ceb812f0a839d1d5623d47387e5f1b80e6ff0a2cc01cd61d5a70439a01c817bc733bdfd29d0e6759b66de1cceb2dd882399a4d27c3c73165c88c48e6251c26441cbf16a945c396a5ff9974729a142bca0e4bbbfff701c907161fcc392000d22747238ccde9f8e43a66f2011c858cc43de38fcace603471f84e1d7e0e3b152cd141c7281c257438df344ee4c71b0f153ad8e35574025d1c68305e27438b72b66e6071649e31670e2828d41291c4ed03de483894a621db07111c75b2d8e21d8dd93f1c39f2366f0385feb8638870b91fbb108e16d3ec726
  | 6 => 0x209241a67c8412044b76e48223d903fe10427e8e413207e6ef89ba40e438294cc81c795d7679036a62bcf2206c50bcecc40d7d01520c819e2998469033a492aa120633f5436440c64408ca48180d046c6102e06726bc205b7cebd8840b61382c0081609e92c3102bd77f99c20534ee0e56409fb88a444810e2ffd66901ee14cd4420394c193084071e11812880a25794581013b1fcacf2020e4f377c4041af4cb08808320dca8100f0c512cf201bd323cfa402f95972c4803c7ee5dd1004651ac721ffeef51f7e3ff88b739447ff10896260ffd5f025941ff812e261c3fd8d87ea9c7face826a40ff4353797d1fe78a7a49c3fcc62dc1d87f97002ad78ff25d056931fdefbfe67a3fb65beb1487f5f76ae9d8febada2b231fd65e74f0c3fa382d05087f43a893820fe79ed42d21fc00a72c663f6f8493b787ed8d5c3878fd97a1e5221fabe9481723f468d543e47e7962ce210fce0a365331f9b3e8e35e3f2158f21487e1fe5ddc78fbf0bbbbda1f7759f58aa3eee84294fc7dbd1386f98fb6ea888cb1f6722645f83eb32e4f6dc7d5b6524a78fa9deaea5d1f3cd5000343e7957be7d47cf16975458f9cb0429291f34b52105e3e66c3dbdb07cb302609f8f96216ed7a1f287859afc3e42ab890387c7d592dfb0f8ac9157d61f0fa03bfb63e0d7b7d4e87bed3d44190f78ebf7b641ef1686d6ca3de23b3ec2c7bc1ca5c440f700a2935a1edd64f32ec3db450ebf307b5e2cf40a8f694905b571ece14cadd23d9bdfcfc7c7b2e757e088f61e56db551ec3af9b6743d8603089847af8660acc8f59b109b5f1eb1e1a64723d61e935ab47abbdef07d8f56be544ef1eac03b543e3d3b35d6aa07a7418bcad0f4e5e97cdd1e9bb544b883d2c6d3d5707a546d6f850f45e8866691e8a0ff81283d1276c81247a20423bab8f42428b4921e7fe42e4c03cf9b3972b079ef55adc80f3d80f5284
  | 7 => 0x22f9fd1e74e45e2cb40e448bbb80c5f81177679bbdf22e121bf61c45b636e79908b581c823011676773daf22c8e0d4cf4457edaa3e188afc072d7f115f3c8851422ba233e7084573f203c108ab73c499611540b308d7229fc99ead64533799a5848a6432172b11492b56480228ea039a4e450a46934cc8a1135acd7913cddab0522278fab057e44f166e9d7089e26dfe11113635513fa226565f7d0044ab87d742c8948dd86fc912913c08f422517f3a3fe44a0d7238ec893a0b3a0911268ef9154224bf44bfee447fd04c53c88d188beb49117b72d7f6222f48a7cd6445d81fbc0488a9cb25159112c9f1c3e221e55814e044230e6d5f88831a9167791012737dd322023c9d0b843fa7cfa0c487d90e6f1290f38fa740f21e65327f9c43b8c31ee5c876fa9809610ed736636421da2c7c61643b30ed9534874289ce6810e7bd34a0d21cea1d46ea4394379feb08725b6aacd10e49197b5a21c3dccbdd04382cca76a886dc8e9f7490d46a3af40219e01c105c4338e1e0d7c866bc20d1c90cbea825872190b1cc008430d5390aa086185430ad10c26210dc4217f76bc04242fe8af757085fa86cbad10beb0dd45b217d5f5ef5042f622cc2848590431d4210af8d786af215dcf228e242b813d5c78856375735410a9c0b05212151fbeb18842a3dee7d7c853c702ad090a552f6da6213cdf9ae264277271f56884c28954639094ec5f22c2129a08fc8a4248409c0b8848c49dc49108ff2a538b21169c7a66c42150ef4318841db0e67f107f8f43acb20f9ef8cac041f12710c608397a025371072223f1e420e2efd13e441c25939018837d823944906e60d7c4f20d7d69f7aa41a507796f08340523f3110672623d2620cd2a5d78a4192d1f831c83160620e6905ba3e6d4920b63f18b004160443c99082b687be5b105367d7c0220988e806de412d975964c825428d07e104a77e3573
  | _ => 0
private def halfCodePage2 : ℕ → ℕ
  | 0 => 0x253a8e173fe4a6f235704894d82cb4651299952dc7e252b52ac1ce4a44fe6a85c945ca38011128a50f5f32250d7e77c404a19ea575989431882bc01285d8251ee250877381f04a0ec8bc9c093efa69a8f127cec83b0324f8cc1370c49edcbd72b893d5e48a779276881781224eb5d4cba649d0d209a2c93517b3c4e1267fa25a1e24ce06e81564994cbbfd6092b8c53308925515d14a6249a67b5210490e213c0b8921b57733b1241f5d6c1824818257f8c48fe0c38f3091e702a402123a1dca4cf246efdf10e848d390a9314919ec23fad12338899da724617d9c25048bed496ae49155118045122a89221bf244c8db6d724894bd8fac891257c054912200f67118243e45a0050487a018c78490f39d419d921d54aec8624396a3103048729db182c90e49219971217c61cf15242ee09092a4851af3985490a0afcdca92134ea5e452425ee77e26484944d9568908f46f28d92116fea2402416fc1fa50482c898fe3490582281ec920a953b2d7240dfdb6656480c48cf060901700454091ffd5abb3623fcb14648647d8fc2d4548faf49b54a91f416b22cb23e5c97982a47ca3ba06548f8e3ca22291ece55af8123c9a5d69c6477c7d2db9c8ee7acc96391dc84309f723b482cea1a47666d2a71c8ec9df646391d78fef18323a52bad7a4473c559758c8e6b1e0acc11cba9d08d023965b0076247223b867a48e39f64aef11c32fb4a0e23819d5d6de4702fa637c88ded420df211b99ef39ec23707ff703846ded36bb1c8db79e434b11b5c806c7f236a6e287f446c81dd17348d8724a29c91ad7a296cf2350580254246891791b108d10627980119cb0d6ff0233516fd04046654defa848cc3c3847411971b6075f232c757b8d24653bfa59248c9f7e664f9193b0029fa231c43fb4064620e5acb3c8c37a4617b1186346ac3c2309d7142a0460d6338e848c0e7e6b779181662f7f9
  | 1 => 0x27292dab2304e4f64397d09c89e4380c138a399f54627120c64be24e1f58519149c3382668d93855c3a3a32707e7409664e0efcabca09c134d0db59380057e52826ff53a4f1a4df5257315c9bd9a7b32593779889bd026eed10ee904dd32846b809b9ce955051372e011a4326e312561ac4dc504907509b87f728d3136ed634d9426da2b18b124d9c3334c549b35b7c44a93664f02c4526c764fd42a4d8d72a7e549b14aab122935feb8faab26be8886e8c4d7912ff7109aeb364185935b9892ef426b4d22871a4d69758b0cc9acdfce18f13595a59ce326ae3c1532e4d59187dea89aa1debcf91353a7d272f26a2fa0f58e4d388ae471c9a60baecc193486964ff0268f934a82e4d18b7efa889a2ecd184893459ad259c268b0b7722a4d14bf9ba549a1e27740f1342c6c07bd268456da02a4d0756616549a087224229340313f0d026770e86ed04cda83eca9499a0d3883c9331dd4c597265cd323a9c4cb899887b09961e24b63932a544612d26540bc9d324c8c1048ac8990ee437e913203602a1a263b7bc55044c6ef3ea56098d91e50fb931ad78d7e12631d99db364c44e115fc098723dac1e130a633d845260b877600a4c1451650189823ee23fd1303bde53082605cd922604c011877f0c97fbdda0a012fe5f31cc625f0ba1825c4be1622c7f097ad2971d312f2403062125e208b742c4bc0ff2be58975fbc39f812e87689fe925cf6566f464b8d08146209717b596fd12deaad188125b699dce1a4b56b36a8a096acafa36312d46a3ee1d25a787eda284b4756a4df89687abdfcf92ce3a8d3e32596ddef6584b24267b6d89645811ec092c8a2560d92583db80de04b05975458495f00a36c412badb4c8592573387cc304add948ba7095b094896092b60ec30d12568da95dbe4ac5f00fff89586a9721112abfffa220254e74d4d004a981f2a0a894f161cef1129da31f5f9
  | 2 => 0x292a270e5325250760d5b0a4a038cddc948fab389f7291ebdf7fc25239fbf5464a4714a4e29948dd2525e6291404a566a52151c5cbe4a427efeabe94843d6f66f29059e48078520b37b623ca3ecfaed5c147ced5082528f52a45e9c51d09b0128ca39735026314724ac26b228e41ca586c51bdb8f60c0a364d51c5694693ba1e8e28d238d9aea519bf07fe14a313f76f6e94609bab69428bdf9624de5170e887e8ca2d51849319458741654328af92e7310515981ff9cca29b76dc3d9451b1063ab28a10d06ef8513d4355288a27961f605944d6c7e6cc28975057b9e511e857effca23bf2fb6a944587c2b4a288aea1cb0a5106c1aa040a1ec886adb143d29c48d928762964cd850dfa848b1ca1b2130fc41432e5389932865116ab1050aa67feb04a154b18c689427ae19b4f284c06e4ffc50944747cb4a1043b4510141f80c63b5283ea8c9db2506f8aaf460a0d81418839418e118fe9282e59fdabc504acea1788a08e0a9fe4140f2aae29b2817a494098501d17ff258a009b65d9c94001bde82227fa7f0b2484fefb0706289fda35531013faf7d38ce27f4b0081624fe30c2a3e09fc082902d93f18e299d327dff4c895c4fb6db497549f6b9750f113eb0f8601227d177e1d164f8d6f043249ef7641b2f13deb6d609c27b973b0dbc4f6e2b8a2ac9ed01b003d13d997a633227ae8d871ec4f558f760e89e9f7622ce93d0a39777327a09113f444f1c554c2e09e33a3e49293c39482722277e028bd3e4ef098db5e49dd9a62f8813b978ccd52277035b637a4ed9f5150609da053e5e613b00dac8aa275b40e42fc4eafeb3f1dc9d4c0cfc6a13a62fa8f9c274c5af77d44e95f818dac9d2a31e49413a4ed6af25274879285724e89e45377c9cf98d1e9e139cd87a45627352df4bd64e64fb8e2689cc42ac5699395cf074a7272b182aa184e54dfc11789ca7b19d0c1394a05ef98
  | 3 => 0x2b805f34b9e56f59f0ee24addc795cbc15b95f5799f2b6c85a070a56c6e22e378ad7b63341b15ad21b6b7e2b5867e194a56ab2741e20ad3b6538c995a3ca2ea792b4699dba10568aa80b740ad0026fe81159c444b1232b34a12883e565939b55e0aca5ddf4c295941e9959f2b22d36f88c56455434300ac6508fbd8158bd3c14c32b0c9184f905611b2a19e4ac1f31737e1582635f4db2afcdbc23ac55f830be420abd2c0e24c9574588232d2ae697cf64655c71bd0490ab700f63f6156c97c085b2ad80a420f855ad762f388ab3e6c2ca0956752ad5682ac3f4b13c455860b32084aae5a40a7e1559c8308e32aafc60648855597faf538aaab3485031554dc93eb62aa9627e7b855474b5f904aa8d498bf1154e9348d572a96e342736552b1a07bc8aa54da1cc7154a479f56c2a8e7d38c865510bc38a54aa17b7985f154092025962a7cbc7743654ebefac494a9ad694d7f952ca2499bd2a54304851a546815d2daca8cba6cb929515bb2cd252a277224a785443bb6891ca8753d3854950b2d83e592a12fb4443054249f35e60a83b0c5ade9500f12d6692a00b0d12da53f636837c4a7e7e7561314fcad35f1929f77e549a453e1f21d898a7c3d8765994f8469972829e875a84cc53d0d06cc94a799eaec3f14f2f7c7b5e29e39f3af4853c5ad793d4a7821daa6714efbc64e4b29de10d4e8e53b8e4dfacca75d70df2394e951802e029d09ab42e8539e40d3ab0a72f5cb30914d8b23914529afe84b2b6535c7312914a6a095b48294d3cbb1f4629a351defdc53463236c1ca68572edea14d0a64058c299f2000668533bc20ae34a676c0bf0614cba5791972996e5258a65327bfcf6d0a60f452e5d14ba611189129744481b3852e21285378a5acad982294ab6ddc8762954ee3fd8a52a8799de5ca54063b03114a6754f5cc294cc975b2e5295a022a98a51b6cd93f949574ac2a2
  | 4 => 0x2de5ea9f3ac5bca4e78420b77eddc91896e8b8691362dcb95891205b971231404b722ca88dc96e1d0f36b82dc1c41009c5b7b44d2c64b6f1244df316dc018e57b2db7b437ad05b6ef8d7904b6dd3db77696db202b1682db2f6a06245b4730f2d20b689df7e7e16cf369f8e92d9c5ffc36e5b340d2f8c4b663538d2216c938adbdc2d869599ac85b0bb69342cb5f6786eb616bc340b0302d7076f63ac5adc1499768b59a3c4bae16af199e4402d5bbecd51e5aaf7e5d184b5456351d0169c149ed0e2d3072eef885a55f852f68b481bd0add168a429b5252d13ff87d005a276380100b442e2f18f9687dfca4842d0aec9148e5a12fbdf9c4b3df47cede967abca06e12cf53c8eb8659e9b891198b3a8c393899672b2d8dff2cdf4d389b259a61ac225cb345dc4d929663ef370472cc71fb1e8e5980d62991cb2fa78ffc8165c17a36ac2cb2093960859543609b48b2a394837b164c8a1c8a12c98f7282b6592d956fbacb259e26092964a75c36b62c91256d3c6591db005c08b229ae61ea16452daed8c2c88a97ecaa58f9075f064b1b829dc381634572d7df2c675bf0d9258cce00d1acb16f43ae32162a22575ce2c4ccc18f1c5896ca6cdd8b1214632dd9620d5550092c3fab30fe2587a9757e5cb0e688c965161bb2e3c502c2fea134fe585e97cdedcb0b9e7b37c96116116efe2c1e2cde7be5814754dd5cb01585c229960163efb6d2c01c818e9a57fc67769bcafd8745db995f8c4dde6f2bf016fba5657dd4c99188afad55584415f448545e62be4fae670857b51568d10af69d8c21215ebc9aa2092bd29f7f92c57a0db7aa18af34ae0a1b15e3f5ac0302bc70451c7a577cebfe458aedc51d2ee15db2eb2d772bb517ad68c5752f843468aea2256cbe95d3841fa6f2ba66cd1f2857321ba9144ae6073f16715c50dbda3d2b892349d88570555db0d0ae04bbf6c295c049d5f0e
  | 5 => 0x302a3c4e9fa604cfe20a9cc066072fe218064bd69da30089ae1664600b08b83c0c0110bf14697ffbe9de362ffdb3160465ffaa46f764bff302742017fc6738c842ff28cccce25fd1cf19134bf9d282f8d97f37a775362fe49c7aae45fc8b39ade4bf80aa4be117e99eed7f82fc98989fb45f78387c25cbedf98d40e97dbd45f2692fb11b843245f61da9611cbea166f3a597d2cc3fb432fa1e3c555e5f32f98fc30be55e9800e97ca93899be2f9329e1da45f15883587cbe1c6f228997be5423dec2f7c1250f3a5edeca626c0bdab66de3617b4e1469102f6962545125ed2636faf8bd8741454717a8de9bfdf2f5041ed8dc5e9f533056cbd3b0205e697a52ecb4b62f48a8655a45e89bf91190bcd292bfa097980661ab42f2d65636045e552e3f010bca672f044978f550e7652f10c6daefe5e1c084b91cbc34eb49f297839dddbdf2efb6f3d7145deaf955ad0bbd41762d2977a62504a42ef03a961885dc933dec44bb8718700d976f95fa3732edb9bf9aca5db24bb14acbb5190cc44176704e1b842ecb87e0ec25d873322d10bb0a1a5965175de8fc9ca2eb839171e25d6d18b7b90bacae6ab1a97535b749862e9f6c42aee5d353c88898ba5c9dbb3b9748b66611a2e8f7baef285d19a119438ba2c469be417448d0b8662e874ca141e5d043963144b9fde1cc65173e563bbf22e78c3d5f945ce7c656a98b9b1b38399973314e2df82e6591b247a5cc764bcaa8b980b4d0bc172de6c619f2e56c11ca085caa7ae3eb8b945de9f8017272f5471a2e4c7ff41bc5c79964983cb8f2040b89171ce2446572e3789944a65c6e31746a4b8d853314d171a66a5abb2e30a33a4f25c5f5171420b8bd3e61561717016f1482e25bb041a65c432ee648cb87ad618a9170e8f887782e1babc6ed25c2b576f5e0b845303ecf9707d7aa3cb2dff68c73465bfe55214d4b7b26a558416f3e82266d
  | 6 => 0x32a39325b806545a0b9a34ca7b7b47d7194c1dd785d3297e8ef3f665298a1015cca397c13c199465caba46328a66bcc9865098c05e14ca0a2e93861940873a428327c87b8c7064f5e778684c9c855039b19381552d13325d5f1e45464ace72b074c94b45a8881928a12a2cb324fa8e4b2464636e84b48c89ebe7864191366da64e322218e2d82643666f5238c8646e815a1909f1022e332111b64fac641f0c7dbc8c7e756dfbf98f942ea6ea31e539ce57863b5dc89140c76525cc6218ec2a8d74c31d2b2c37346398a3c4e64c6f4ddf5b298d749b13ec319e6ee17da6324c9febecc64214758298c8366405031902e0747e6315aaa744cc6067a0d9298bf1b7c6e0317a295a2ca62ebbed3438c5c3fe55af98b82dbf20f316c55537d662d79026194c5adac9e0418b089fb6ca315f977bea462b9e410a98c5697d66e518aabddef33315336bae2862a1af1f734c53b23659818a6bb7d105314cbca4f7c628cd0debbcc4ff3fe6821897fd1651a312e1b25472624bb40383cc4831d265f189013cb9a9311e05d3994623a503c864c45d44d9e5188b896f104311632e4e86621ee7470e0c41f118ca9188316f6f783104baa3ed262088eb9cc0c404dca68e187dea2e4eb30f8be3179661de17da278c3b7f2c6ac98767604b1a30ec09a52ec61d7372c490c39d2500d71871278c60930db0e6362461ab52e4c20c33c796e7c986717ddadc30c42d694e061884870598c2f50b9aa9185d4dc46c830ba518dc7c6169f6eed14c2d25fd6809856e7169bd30ad5b3177661596187ae0c2aef1c9829849c57b51d3092880b7d0611b1173940c2329d59a4184641e4aa9308c6b1c10861062ae98c4c1ec60ec2398388916086306fa476ac860ddd44d42cc1a42471a21831fee066a3063bc7190460be34dbc58c1611561989827cef7f5c3048068efd0608e8433100c0f68fabe998195fb5a2e
  | 7 => 0x350fabfb7646a13ed0012cd416899dc09a82212bc8e34fcf0e15c669da065d3fcd39b29207d1a725c46a4234d25c1f02e699db278db8d33922ad5e1a63377e96234c5a5d5fea6987fa43140d307397c069a5f789c6f534ba372ccb66973aeb6da0d2cda4be1b9a591b8d60e34ae139f5e4693dc0d5d80d272d17f761a4cdfa12963497a23f7d86924aa5f8d0d23683689c9a45e095dca348b533e80269135ec03ccd213f8f0bc9a41de6cb2c348297b2bea68f7c62b3d4d1e64fe9829a3cbdd2850346c242462268d22b7de08d1959fde0c9a30ce902d934584d2d0d268afc9cc8f0d151e812041a279a4c4b3344a449ee106892e9fb968d0f1165f8a1a1bebdb330343685d720a6865129be84d0c598b01f1a17893ef0534240647f746845f19b274d0453b5e069a0503618893406fab9e96680ae1a14f8cffd0707a199fc44ef40a33f860bdbca67f00d6f2bccfded6c8ff19f8fe0d0c133f1f47dda267dc45138a0cfb558e79819f6022d50533eb0af3cbe67c8486db48cf1ec705f219e36cfb08e33c3fbb239e6784d10b188cee860b34619d6998a96633aba36a5be674ca387548ce944dfd8499d25ba1a9c33a000e5a2a673a45ed6ccce45e08b5899c62042055337d26af11666f72dd0fa0cdc338fcb799b622cd93f336b3cfb80e66ca901385ccd8b12495599b0f7f5af3336193ed9ce66bc8a86730cd5e56b1a999aac9a4fb23346551a46e667d3c4be4ccce3d9e987999c44629e83335dff519a66622ad7fa0ccbf0afe5c999523cb7c03326b2c7fa666379c908b8cc67ba37999989156cbce330f8ded54e661a9877a80cc3135f12c9973308a5d932df46848ae65ba6113420cb69f456ca9967fa038ac32cd09ba886659748c7574cb1b895b5119622bf776232c3629b7706586c06e76ccb0b2afd501960e1a59cb32b7046919e65691d25444cacdaf765f9955e263bdc
  | _ => 0
private def halfCodePage3 : ℕ → ℕ
  | 0 => 0x376433367ea6ebafd32bd4dd5239e54f1ba8ca2d367374ad328a566e86d4e3c18dd03cf0d1e1ba0238d990373e078fd706e6c00c8018dcd100be541b96aee30463726cceff966e424a267d4dc7022ce309b8d383b0f53718215ae0a6e26fe82dc0dc3d01100a1b8776781b63707a31f7046e03280b7bcdc00e28a209b7e7949ffb36fa5db481a6dee39ce624dbd9537a161b7853c71d836f013582c26de0132dd2cdb9ad7072e9b7062479fe36ddabc01d46daa266f414db18a6a6081b60c31709d36bd37f93026d5fb870034dabb6c0ac19b565bc190f36aae16bc266d423fd8e4cda7bff73de1b4b8bbe875368dc6205386d155aa2b38da19bb38b71b3fc085b64367a86ffd626cf19bb541cd9d7de6f2d9b379ee113c366cf6513326ccc6b1822cd97f36cf109b260b22b96364bd36f5566c95fd90bccd92a8b2a739b23aa101cc3645fd44ec66c70c855a0cd8865e88f41b10b1fd085361adef374a6c30a4e0870d8126395549b021a522bd35ffa83c9a26bf139bbe94d7dbe2c2c21afb2d8c6a035f55c594b26bdcdbf6534d7a3eef71f1af3287cc3f35e480452ce6bc710c5dd4d782900c8c9aefdcdb56b35d83fb4d666bafa1a0694d743cdea5c1ae75fca03935ca43763906b90aac315cd71c8a1eaf9ade833133e35b650b006a6b6c312f10cd6cf8c29571ad92e13c3d35b1362b1266b57b338a80d6914bd5601ad0861625435a04c481aa6b38f5752fcd6717c3aa51acd5f3a0773597e35c7e26b1dc1f6518d63a8481ac9ac651015c0358b84361da6b0f75fc77cd6151cf92b9abee9f2857357a2e820886aeedbc3e0cd5a361def09ab42535f0235647321cc26ab2b3f048cd55aaa46c91aa02039a51354019f9bdc6a79c638b84d4efb8756d9a9de080ff335387dc66c26a61166ad50d4bb2923be9a96941c0a9352c39f7f4c6a576aadc50d44736b0ec1a88c51ee91
  | 1 => 0x3a19103f49c7431d95e2b8e85fb3463c9d0840e1b3d3a0cb3ba8a474163ebffd0e8238429919d030ae88543a02946ab707400b24cd40e7f23879b81cfb1c320f139f540c3a6473d545c57bce7a5203b6f1cf4a3bfc4139e680d775a73bc2835e54e766ad2d171cead55f4d639d58d6ec9a73aae08f62ce7378871f09ce08cd679439a8c7d9a7e7343c300804e684cd7d279ccdb0dd8f83998eb1501a73315052bf0e6571980879cc85f50cb2398d166457473145d92e4ce6207368e81cc3811095e3986d0f6eb6730a8644974e5d8a955cc1cb57325129396a807b5b272c9cf65db0e57c19e32d9caa436c3783948dc90c42729078f5c98e5120ec2221c9d31d889639316089602725c8a91ce4e4a02bdb0f9c8ddd827a9390eeab82ec72082fa0d5ce3f038896d1c77cfa3d9938eda7c255271da0f29ac0e3a3006e019c72a5b12de38e4b7f9bb871bb12f487ce37448de949c6d122278c38d5fd18178719365c0464e323224eb59c60a748eb338bacbaae347172d8a7e94e2e5581bef1c536f3930938a2c204d7a7131fc489b8e2620e3dfe1c4920adce1388c7d613a0710e82edeece1d978c2d29c38d27a78c386f5f184ca70dcac3695ce1a80c31939c2eddd1bd838520a34c4670a0930af44e131ac9cc79c2297ca95c3839c814004705251ad7b8e09cceccea1c099cb765e381010f10da70049fc4f60e0087e40d69c00e32e4df37fe7116dfa6ff7368ab60dfeb7224ec1bfc936862f37f1e55a9166fe0003e6b0df9dcb0cbc1bf2f0f7f0737e469c935a6fc299d00ecdf6cdd32891becd775c1037c8b762f826f7db9d7024deed507e159bdbe732fd837b7c46232e6f68beb6708decf402b611bd71cadfb237ad62d60ac6f29fd69b94de49865e8f9bc796b78103787ef47ec06f00d512700dded90331a1bba319e099377337d770e6ee3e8c5cf4ddc26193ac9bb34760a53
  | 2 => 0x3c4df68fed8788daeff5e8f10c33eebf1e1762210313c2d928d888782233a787cf02ff43db29e05d920b0b3c0b073911077f932115fcefeaa3d1ad1dfcc4566203bf9092aad077eff32a5d8efd2f45fe61df9c2b954c3bf21fdf02a77da4d5ad5cefa985357d1df454b66e93be68536f1077cc6403044ef797df5aa9dec57125993bd8978929c77ad49a5818ef4035ffb61de6fb5ab5f3bcdc6d6bb87798ec908e4ef2e24f3569de408a54ef3bc6af8dbda778d30ae87cef0438e2c71ddbcd6895a3bb751d19ba776c93cd710eebebff7851dd7c8af7b63ba4a49a1287747a00c124ee6c2197969dcd3c682603b9884a617a7724a6589c4ee4299c4321dc7aa73c713b8d8fafe3c771495f49ecee1f60a0a91dc32c8463c3b820d014dc76fcbf65bccedf2f248fc9dbda81c4e13b798b00f1c76eb187c740edd4079e551db9fca931c3b705053f7676c2f7b1634ed74622e319dad59e8f8c3b5a583a52e76b2ee24004ed5b2171401da7bfb8b833b4e72ea7047691bf005f0ed1d91564d1d9da33309c3b3b1911c4676503b11e88ec8b5bc4011d8fdeab5033b1c4c9bc207628eb2c7c8ec43994d449d8821481d43b0fe230e78761913caa14ec28a278b51d7e1071e0a3aeb5ebf7b075c95444b60eb869f8d321d6f93da4b63ad85574804758ceb175cceb174bb3409d61c93d6843ac2bdc8820758350416e4eaef2e8b8e9d5ca09d7dd3ab36b5116a75638c7ff04eabdf85e951d55c87f20f3aaa6ecac0e754fd791024ea83750bec1d5056785ad3a9df323d107539c1e8378ea737b9f611d4d3a07bbd3a9514235a07515dd98f4cea135297959d3e166825c3a797121b1074f07898040e9e07dbeb79d3875cc5de3a6f485ea8874d5a3bc610e96c0cff9e9d292eb5ac23a506253d04749f3b3c94ce92356b08c9d219e0d9473a3a9ab0a00746ce104b50e8b72dfb289d1080fbb4e
  | 3 => 0x3e9895ba1ca7cf27a401ccf9da7a338f1f3b2796ad63e7371fed507cdc2c05484f9b644f3a11f3648468c43e6c2f2290c7cceaa3a330f95dd0f3899f2b1418d5a3e4e9e786e87c966dee31cf92134c2781f1f5a7802e3e3a79ec7167c626238cd8f89c3790b19f128e0e0c63e2200db9fc7c2c0d5efe0f84ca0a98c1f0592750d93e007cab4dc7bfb08e67c8f7f506b0141efcfa982893df7565189e7bd55263988f7a383a6931ef3df7fbc53dd6b1727a47bab4081480f753490c861ee9fece1543dd0d3bab007b956d80990f71cadf8b99ee35574ba23dc4ca6d9687b82c8a3008f7000d5eef1ede2fb9da93db302f6be47b645c0b6c0f6c5ff92ff1ed7cf6b0fc3daf8468ae67b556dfb6e4f696f62f3e9ecefccf2d63d9bf3ed7f47b355d049d4f64c8484eb9ec6585b5333d8c7a17d9e7b03bb8ea84f5f7c4753a1ebee9fb1b23d7db6a66527af59167630f5e6d866e89ebc51e538e3d7243a13387adbc705cacf584b932b79eaf1050acd3d58e5ca3f47ab0ae77510f54f82ecc21ea9c29704a3d50ccfa48e7a8f05c2424f510ee7e531e9db6242c23d38ad4459e7a6dfe183dcf4c97db6589e91d4c6d003d1f97d9a427a3307e7efcf45b696f289e8953c230e3d07712e7527a0e01c2a9cf40bfc44be9e802a565af3cff274f49a79f32140cf4f3de512b861e793926d3b3cf1efe764679e1e62de18f3adfb1b821e7526d85163ce968036a079bdba9070cf36a7c53199e6cf821a773ccd88dea44798ed89f25cf31c31f8d21e5df7b3d4f3cbb58493ba7971daab108f2bb9e2ff41e55a08d8523ca8f29a3f0795151e3480f291b3fae59e51f1a6ad53ca28e1971e793fec27d28f26880a8111e4c560cbda3c91d6b6a7e791560fd0d8f221a6cc659e40db832fc3c716deb29e78c1e83ffd8f1811b0b809e2ba0409f53c5719a887c78adddfea2cf142e1d6559e27a4e182f
  | 4 => 0x40e6508905081c874f138d03908e8b61a06d49c52f840d8d338dce81a8ffa8b1d034f81664da069ce819f740cdcb3738e8193690060d0324944a70205fe027bd240bde120218817a18f255102e2fdb6b1a05aae1259840b461880868163d08634102b7652a5a2055d9329e940a91234bbc81490cc49f102744a819ea04e08e9df2409ad5e9214811cb1d15390234deedf7a04281653fa40800c815c680ef1bd2ac901d623d367a03a9f697d24053f64ffe080a66dc8499014c0393012027d5cf820404b85831d08088e8e992501112bb13ea0213a1dc9f4041f4a73f48075b67744100ea0537fd20143edd2f640208f49978803ac201fe500524701d3a009c73e2164011c3014ec8017f484e4500258f65efa001396c7e93ff7732abf47fea9d12da8ffa6c8f2f11ff4b1c4daf3fe68b592867fc716e73acff6659b57f1fec86d95143fd48da3e087f94f82ca00ff1fb094e19fe155818d73fbe62b02347f74bc815acfeda5562ff9fda28b79613fb3a127cac7f59d69d200fea4d36e939fd27f2254f3f9f0209c7a7f3b695f934fe603515ea1fca3e563663f9330218447f236f9d480fe35ef6ee59fc37fa23fa3f836b9fce07f044fb30b4fdffea67401fb90a3e7c43f7180641de7ee0b11b42cfdbbde6f291fb66601df93f6cbc231e87ed827b87fcfda45dc2091fb3d94a1543f6688edfee7ec2f814dd0fd69f320a79faa78271023f4a02fcfec7e93ba939acfd25567f809fa1a839f923f40288587c7e71d4469c0fcc52eade89f9800ab5343f26fee79de7e4a8988568fc738c46e99f8be98f8313f0e31cfd467e0dec7b9c0fbdbd8c5cb9f7ad33cda13ef4c11e6167dd41e16834fba5e86b8c9f72012659a3edfb711c227dbce2dbba0fb72513ea61f651fa0f303ec36917e807d7bc21f11cfae2598c171f5b82c935f3eb269a6b0e7d3eb187710fa682d78109f4c9b2a75a
  | 5 => 0x4323902aff48643f671f050c8188d098218d906efc34317530598c862dd6d54b90c5b8f399f218b0da4eb243109ed796a86169d744b90c2d16e0fe2184f6339a54309ea3a76a86133c4d2f10bfdf813c2a17f8a8162142fc9d5942c85f6286fe590bdb772bcd217b190203742f5b6e442a85d7036bfa50b8462b0c421704103dfa42d2e4eab8a85a25cfdc350b3e68d8a1a1664d284eb42cab74f236858f40728d50b17022b6321610e47d1442bc6fe1b0a856e1378f8d0acf3e9ecd2159c579a8042aca7dfb6c8557b29c3650a8ddfc3f3214fd21adff429e7022de0853770c852d0a37347b0c21435ce22c14286b2281a28509105124509f632a7ff213dd4b472d4272949644084db1aad3e109b1e9f338213484bb6804266a43705484c47f44c35096a3d0477a12b768ade2425522b93fe849b7dfb1f90925ab93da2122f3a70e7423eab19494846490bf3cd08c6f608112118cd096a4422644ec3dc844c7259d590898d73458a11185ed0f84221f9004e08435c73d279085e818c06210b3f2451e421320f1b5c8422f51b2b90840371277a10548273724207a4d1024840be3dd74d080bf69b45a0fbaad556e41eef37113883dddc8667907aa23b50f20f44dc50ab41e4fa81eb083bebfcb541077297c22ca0ec74f70b441c8c5eec22838fba5dc49071301125320db812b2b541b3151ce548364aa716ad06a748cabca0cfbf2d551419e804f8308333357cf31062bc87d8b20c48ef763741826dea68e83034bab69d05f048f89420bcff76ab94170fc8c01c82dfb2042290593cda75920adfad2c5e41553dff90c82a7c6f582d054ee4a19720a098f6e4541408319e26826f5aaadd104c7f5abbd20986cb4f8d412fbf185ae8256a9da8d904a2f9979d20905c84c1841184cb3b8e8227071e69904407304b1a0860f4eb4240fe23ca88a81f8d37f34103e4790e16207a6c4777b
  | 6 => 0x450f44aa1628a18356e3e1142ad5182da280668170d44fdb0f53a689ec048d75513d5e9d8f1227a45af02144f2b1a791c89e2df8e74913b0320f45a270ad24c4f44e14c2419289b0db51979136009384e226929783d744d1aa67156899d36c41e913377c5764a26491148f644c55c5d07489854ad61bd1309c8aacea25dede877344bb7875c0889764b6be8912a476bbb92253becd925449ed2d25dc8925c21f5e5124678671a22487f16f104490012dc48891e12ec275123c0a170c22472b6e398448aca5837a890f1e59061120aa66de6223b186daf74472252fbf488db2fc235111b251d1942232908d92844646f77e4a88a88b2d159113f0a5af5a225cfa9ad3444632b094e888a0905179111204250c2221eaaff9844331e8e5aa8864e5ca15510b2841af8a21634f89d5442bbe47eaa8852339c0fd10953459d1a2113f69e2644227be2966884425efca110825aeffea20ec0b7f324409c5b57a08812cb61d2110193cfe1da200adc85c743fdce1b09a87fa2dd47510ff249b0d321fd413b5c143f0106b1aa87dec9839550fb8656cf421f4ade6fd543e8b024aaa87ce3793b010f95e2726821f271d764843e22d2085887bf7e9c9150f6474a3a321eb8f10dc443d6850058487a9af47fb90f49491f76a1e7b36538d43ce13da63c879a92ab38d0f2ada0dd721e4685b99743c720e0f54878618a27c90ef935b5e3a1dec758ac743b6da1438e876586ba60d0ec8cfbe7021d873726f443a647e812287443cfe0790e72c4ac22a1ce218f5da439af7201a086eecf8b5390dbcf4b896a1b1e6348f643609cc656486bc9b5ff490d6eb34d4ca1ad8053a1a435ad7867ea86ae27d8d450d4eb3eb5aa1a952b324e43520e972b086a08779f850d37c25160a1a67c2edb5434c765fa888698dc7f66d0cf414b3f8219b920683c432fcc031fe865eb63a1150c9c4b681a21930e0c005
  | 7 => 0x471bff213768e2ccd8ac591c57a55e80238a473bc26470b8db0c4c8e17157f2cd1c2c875394238185252664702fcd864a8dfc67b9e911bf5ad7a7aa37d8e064ce46f70711d668ddec7486551bbd78721da3752c244bb46e8de13e7c8dc7c79b17d1b46afbb6aa3688022c5546caf751baa8d9533fc2851b292ea1aaa3636ecdd5646c6714bd6c8d7bcd01fb91af4f310d1235df8aebd446b952ed72e8d7089a38311ac77e50cba358bce3c5346ae7489b688d57e2a99fd1a9d7129e3a34f32f6cba469aabdb9b88d33eb83bd11a3a772e6aa346f9112554687e92e7aa8d0e7b0a5551a1729cee7233ff6a1a9e467d592be068cf8f9d8c9119c37ea176a337c170ec5466ed170f2e8cd83049945199592cd5323322abbf6146616fd84fe8ca88fe5bf9191f3be3e123225dd82994642cfa8ad88c8545aaee518db9cd629a31b1ca35e646230f80cde8c4065d40f11880c1f447a30a37a1825461021b70688c084a89259180b888a51a2ff95136b245feb14786c8bf8ccec73d17cf27a456a2f91d2dab545eccd7baea8bd70b7c6d517a5308e4f22f44670f8545e79951f348bcd94821ed1789873e5022efc93eedd45d52a6c23e8ba335c4e21172df33aa1a2e5179b22345ca27893108b8666bb7011705c9643da2e062a92bd45bba1a8ef88b726c9928916c793e6e7a2d7961c0b545a9d7617fe8b50ef35ed5169b35e9eda2d2bf5f585459e0b6570a8b2ad656e691642f81b3622c5e49937e458a68c658e8b137909e3516226319e422c38cb2f884584c7412968b061fdf64115dc24105422bb59cb582456ff43bf368ac9708bcb5156e8dcd1022ad7ea11854559962e76a8aad38673e1155164d22322a92e8419a455259f9a308a98ada7fa51527778dd7a2a12300029453e1749f908a71d3fca6d14c8e4d8262298a44113e452afc546e48a36ae793cd1468db2596a289c7082f8
  | _ => 0
private def halfCodePage4 : ℕ → ℕ
  | 0 => 0x498342fcfbe9303e125b2525d996363224b86dfc48d496ed950b9c92d7224064925a67c5bd9a4b334047034965f9d86ec92c5dc9d591258b98badda4ad484b8814957e04df2e92a86da8b292547e9a62824a8b1be5be494a7eb54fe9293c111edd25243a3b7ca4a350c53a4493d56cfdfc924abd0dadd249492d93ea49267a4757492411ccaa6923fec2514d24757205b6a48c642ea6f49121bc80e492183cbb9bd242c6918c9a47fc7c438448fd0da5ec291ea15a509123c803ae0024769a10c9648eb025f50c91ccb8b2f092395d54ce7a46d897d54248d83cae30c91ad69db0352346a45aee2467ec8f07b48beba5eb3a9175537ee2122ce89da28a45958cf2ce48af7293f589136509bc39226bcf5ae7a448d97c978488d535133e910e3484e15221b0cdbd7243f02dc8de487ba7cfee090e9b01edf921cbf20e52a438d3d1bc848702842f1090c451fe9e52184b9f684242ef25d14b48590318f36909e6b9507d21189a4a0d2422060f985483d681188c907a7d7830120cf5b83d824174cc01c848272626f90903fd0fb525207d6d826da40df584d61481bbfcb6bc902ee0c875920240f39a4a4025071c32480345a665a900258e2c8d1ff273b57c23fb4c3d7ec47f3c4230b68fe322275c51fb58f0d25a3f517d694147e3937b3e68fbe8658dd91f7a6e232ea3eecd1d82147d74f140c48fa7fb493f11f3fcc1074a3e5349344f47ca5aa84888f87ee40f711effdeefcca3dfad61d1e47be3a51c828f7bce09f891ee277ebc8a3dbdd99d5747b2fa391828f5223b590d1e9344eca623d1795f295479f9011bb48f37714d6591e5d44650da3cab2b982b4785eef55fe8ef022c58611ddd96e5cc23b7627528d476c17591c88eb903dcf691d568d459423a3057dd25473c725648e8e68af2c6611cb63f990c2396721e798472957b8b7a8e4dfe0bb851c9988363323913154823
  | 1 => 0x4bfd682a21e97d13ccae112f98720bb0a5f2674841c4be027276f497b123bb1d92f4b36e478a5e91933a7a4bd120fddc89791e6c48e92f052e2cc325da99732264baf35bc786974eca5d4392e9885a2f525d2d3247c84ba3aeb90cc9743c28683d2e6205c3d625c73be6aa64b82352f6f096fc8e00aa92dee02493c25bdbb0c6cf4b7ac1d62f096ecc45c67d2dbf484fd725b60624f004b5d47bf33a96a36167c212d46b570d4a5a854b729a4b4f61ed57696947ab54212d2790e95625a4e4daea74b4932e6b6296912f005212d13118257259ca5141524b37b3b2ef0966c80d1da52cc53250fb259521fb3cb4b24157e09096337e654d52c5ea174e42588c112c114b0b0fd848896115d2fd212c1cbcdd84257fca972254aec057426c95d7aea58f92b9876ea80a572ab76f8f4ae3474437295adbb6af992b47903f76a56890e4c514acab7e6354958aa6994f52b12e8ad1da55f168db484abd0c819f895792d5a4512ae4078474a55b7a4f1b74ab49b39c629566d30a9112ab417f5ee2550ac15cfb4aa06feba16953d82c58ad2a49ca705ba549094bc2f4a889eeebb494fce8a00ad29ed064401253c63ef4404a74142c64c94d261003b12977d4e4d025295eefd0e4a5038f9a5894982b6c851292c1e43e22522c865bda4a42a8a89c0947c3ae476928cbc88922a5176d76f4c4a2e4c1b5d09459e91911d28ad35798fa514d98ea054a25813348e944825239c5287599cccc250c3d59d364a100de2dc2941ee1d5199282dc61811a5056d0f8ef4a050dfe37694098b0dc4d27ec3d3bed24f8e735bde49e96bfa03a93c5d4dd8a52789cc4023a4effe3e08c49d932e1f209399e55517d2732776d8224e257d36d249b3a8db1429362beb3bad26be00a35b24d53442e2d49a926a56e2934a0074f5126898729cba4cb8c28c1949950031cfe93240129ee526467553d8a4c44f8c870
  | 2 => 0x4e6dcb5ce289cd6d86373539ad1031bc273589f235c4e695d7b6609cd01738415399d451bdf273247b7a784e60fd115de9cbc6e3e2c539659045b027282964f174e4c2cadfbe9c91aed07f538fd72fe65271dadf5cbe4e3abf90e109c6f798086538d9a292b8a71863c37434e2bbdbce9a9c564cbca4d38830a3fbc270de5e5d1c4e1352d37969c1122a7565381a791cbb27010fa871c4e010263dea9bfd8b5930937f946e88326f8deba7484df03e146109bd365fb3e5377ae368b326ebebc45524dd4e62fc7c9b9f2032d153720ed270426e3288a3054dbc7c3f7589b5d5ea352136b87e628ea6d68e56be84da73bf86909b4dff7c2113687f3cb5d26c5d3670864d8b952ed4e9b14c847e853625fb2285a6c3d12827c4d839dbe6889ae633ce31535cb67e998a6b841afdc94d6fc22a0b69ad832694a135875aee2026b0a4424b94d58388cfa69aa56127a49353550351726a3820b1a04d44d0f09fa9a822764a9d34f41974d3269e43cb6864d34166df889a4e589e7693468c9dd2c268bf4e574c4d17e6d9bb29a2eb5f0ba134580da623a6887316ce94d06fd8db2c9a03bd5bc6d340626429b267f988e5724cfeee6f6f299f57e69f09339078afed2671ae115744cd6a4edbc899a4f5ae0753348f58134a665c0f68474cc4e42c3789985dcbdd2d33008ff1a7265f156ee714cbdd46121a9978f0ceabd32def04819a65b1d69aa84cb41169e1899601e0407532beeed4df2654d41e9494ca89443bf29925f999afd321fe56a0ea641fb7b2894c83c659d7c99064829f0131dd763009a63628ecfdf4c6a3e3a2b698d1768cd51318cf41d69263131afb634c607ebd36098bee8d51913174b4cedaa62af87f7184c4f3951e82989542caad1312a2050c326208601ef24c3a1f2609e98616e95cfd30bec19dd226119aa557a4c1ec03c7c0982c07bee29304045335a260705971e7
  | 3 => 0x51210f994e6a233acc7d0d444bd57ef2a889252a1fe5108b72bc50a20d31f94154404a72ac5287f5c6c6d250f31030ae0a1d872edc0d43acb8b78e2875964178650df78d94aca1a9599da31433268cf16a865258eb4d50c6380c5bea17e97caa7142ea561e8aa85606626b150a6d5260aaa13b3dc77a1425ef8baa4284bdda888b50962b8a7d0a11dcb193b14222c08a73a8436d1e93f5085d19d80ea0ffb95785d41f564d155a83e4246af3507a2aa6ef2a0f26c989d941d2902f53a8385896a7c50615e608e8a0a71638c3d414c759cf4282850aaf38504c64b874aa094aec32e54122a3c22e28226e1c7c050414769fa6a06b74d2af540d20cbf99a818caf44a7502f47bfe76a0597ef6f3940a88a3d53a813f06eea05027c3566b0a04dc43c96540255a54d2a8038336c1550005e25e569ff3b64d15d3fdf14ae8427f0bb7c6a24fddf73d7709fbbe9b276d3f715fb4e5a7e8cc858cf4fcc6affae89f9870c03753f25dadf1627e033601464fb2d0510ba9f64fb227ed3ec978c87327d3a6fca464fa0caef0669f3eb549e153e74811b8627cdd18b4284f99edb42429f2b10bc6853e32a78b9b27be05d4ebf4f77f3c04549eed2711a953dc420de0ea7b82288e2c4f6c32f1f809ed7adecb2d3daa32861727a8fd819944f51ca236a89ea1e79b3193d2dc8f1b1a7a4c6cd1b04f35c81c91c9e676084ad13ca86b8379279283b3aa14f1b9c0d5ce9e3360e6f493c52e26c9327897820b314effce705789deb05cd1413b9b9a11cca771f3784164ee38d40a709dbf32c8bc93b4b2d34f4a760e15597a4ebcd9038029d720706fb53ac9517841a759130821d4eac83adf089d56337ec153aab0aa51fa75344e1c954ea279385789d38664ac953a632e6b70274c224cbc34e9322e55b29d24e8e70813a2e50ddafa745781020f4e7eb487ef49cfce2b458139e8b077a9273c248eeeb
  | 4 => 0x537996af0fca6efe8d33b14dac9e5116a9b33408aab5365936a5e6a6c123cdd8d4d4be33341a9a6d0a9d7e534d65628faa69a79faf9d4d31636e3e299f5fe0b9c533c2c443d0a674b8e89c94cd5ce55d2a98f96c3aa9531ec94657aa63af1344314c6a931653a98d1e6f4d1531a128c3e8a62cc13d8794c4cc5ffd2a988c6a95845310efbad40a61404c75b54c240a74a6a98369d7146530353a6e84a6019fce3494bf87413baa97d9c5291952f733b2ed6a5e5ae900994bcb515b59a97932b91a552eb881c970a5d5e431e954ba975732ba9726c0c1c852e2ea038aea5aa517e8494b511f275ea969e38131052d0e55206aa597959a24d4b0d030f58a95dd06725452b7958779ca56aa62c1dd4aca1653162958bb7fd0552a9759d28ca5526b84d654a9f8fd6d2a9538d9a83352a24fa03bea53fb7c095d4a6c33a71da9486889f775288fb8514ea50ebb210e54a184c1a7f2941b68cde15281cf4a7a2a4d81ca0f41496aba6ef7292bbbdf2e1525655a3fe6a4991d13f41492c7f5daa2924af7577d52466c39532a48b491e3d14913a536ba2919d2aa9ad52248b22096a4406e12e05487558df9aa90893e73c951ff4d2f484a3d9e18205d47a375355e28f081cf96251e08003c44a3bdd136159477a470e2828eed565fa651d4cbcecb6a3a8d7fada147332ef30728e45420af251c13938398a368a7c8a5946c62a7174a8d7db0948151ace9d1c68a3506af84e546979f8200a8d222010f351a21e29eb2a33f25bc5e546535daeac28c30a1f29e51825459080a2f86384b6545cb873c34a8b93cc423c516780372c0a2cbb0133ed459365038428b195845305162b04ec06a2c2aff5bad455b68e78a28aa2ab5ef65152d529078a2a4d8b0cc1453477bfd0a8a4d38ff05514938b27f2a27d35d3ee944af8de606a894ca55e6351249b65112a24669051c544863d6fa5a890c3e3a64
  | 5 => 0x55d400f5f4aaba7d551f79574db0e72baae0b98a30955bd56a6d7aab7718c09e156ce4b19372ad98c18bfc55aed0b829eab59abfb38556ac4317c72ad546778bf55a1d618f76ab3f94554955647ec452aaac879695a5558f849922eab13e7749955623aaf52baac20de363b55817216926ab003a9015955dbff56342ab64f6b623556ade277a2aacdff9263d5585d26fb4aab058b1ed8555fc4372b8aab3469be89555474b5e82aaa2e5b002554db1a0206aa8ea2e921d54bacdb07a2a92d6fbc67551ce4847b0aa3968646b55458bf9d6c2a89ddb962f550c79fc916aa163356d35541db464042a8321b96ab550139e3e16aa00ed23c1d53f675e57a2a7df0c503b54f758b1d02a9e8871b041538d3013e0aa6ebc5f8dc54dabea00d6a9b2e31b0255357a30615aa6a3edc69654d232b5b5aa99cc959b095337d8c20f2a63fbbc05654c4c12b5b0a9821570dfd52f710c8352a5c47255ae54b557758a4a9672f8ca5152ad2c0f942a4c980a8df5495f8aec68a92b84f7ead5242e3b405aa46448273d548b2d06eb2a915012061551ee1fad3daa37918da9e546567caa56a8b710ca8f15165911a2c2a2c4e18eb8545302a0dcca8a12a0c019513b9b9a7daa24b94b4795447f26808ca85de36548950abb2d110aa14c0c91b65427be291e2a84dd7d2e595092c6a3232a0ff21ee8c541acd44882a8239b4343d5043a602162a054f1c74b5404b1e6336a7fdeeb1c854fe101887529f8cc1e2c653f0474ebe0a7c41ce3aed4f82f92e0829f006550e253dc1f0dae0a7af99366054f3208aa6a29e5386d00d53c96fa4b06a78e984a43d4ee651fbde29dc4cf126753b887e62bca76a6d32a714ea16b094e29cf6f4b2f2539a15ad6c8a72a459c4614e4d89f283a9c5fb0e0c3538a4e342daa713a4c84f14e2163239fa9c3c5799995386adc0bd0a701945c22d4df06bd97e29bd312ae21
  | 6 => 0x5842b22af44b06d80fa40d60d02c6604ac1905d03f1582f0a383e4b05dc3f799960adebd544ac138f43a855816b585c14b02d18c9f95601ac8766c2c03033a2585805f3617b0affe7d88b615fe0c2b9d12bf9750b40257e62126f7cafcb18a7cd15f819e3b40abef5029e7e57dd526a820afba6b1c5bd5f70f30adcabedaf9a5a457d74350cfaafacc089c755f3dfd8d6b2be5b3f6c7057c6879c1b8af8a06d981d5ef8b2338aabdda0c95ad57b775961bcaf6a1162ef55ec0db90362bd3bc0e74657a5836e7a6af3f619e4015e7b96e4022bca02e1d885792b411adeaf1700757795e08fbc86fabbdc1dcac45775c16494caeea16ba0d15db9ea1bdcabb67906ac2576af6f5d04aecf303ad5d5d95bd13a82bb24b6427b57636a4e232aebba17a51d5d6e44c737abaa97a950057511d9ea42aea20a48b515d290fca4c2ba43010651573b969969cae71ede6ea55cca05ce3cab98568a24d572b166567aae5140eb1e15c74a432dc2b8d76e43505710cd061e2ae1faacb4c95c23cc6b462b808abcbad56fadc7ea1eadf15179e555bc0fd826b2b78110864d56f004e9b16addb818666d5bab203cd62b743b5f3e156e710a8132adcc2a1ac355b904fab342b70a2a82cc56cd7f13244ad963a9daed5aef200527ab5c81d1aee56b5f65d1f0ad6b220f3515ac16c0887ab55a9a1cb256a2b17c3a0ad432d865795a7489313fab4d08f83205685151d5b2acf7158b0a959da7ed5d82b3a5a6a473567167a5e7eacd307247f5597c614a222b2a7c29896564d5ba5322ac97ea56c05592367ab9cab214fcc61f563e1ca984eac6c9f4dea558c755026c2b15118ea2b5629c0d5374ac52feb45d958a36e52b6ab13d9a5ff95616a2c45b4ac1467d3665581115692f2b01aa5ec0355ffe0045bcabfe993777157ea1020abaafb5d40e6655f4f9da9ecabe971cde31576f8ccf59aaec27ff75e
  | 7 => 0x5ab88e405acb56d111efe96ad50c913aad56dae19d75aa3d1956a0b5328b821b16a6216fd3a2d4a255ddd15a93386c71cb523a313dd96a22feb0802d425e549265a84697058ab4f785dd5bd69d742c53ead39bd361fa5a6b619c48eb4d29dfe17969885e0c84ad2f6820ca65a5193ae1eeb49cfc43d41690d23193b2d1f1f17d005a3a2c7ba42b4440ba0ea5686fb4110f2d0cddf8a4d5a181b739a6b42db421a196848a3b3862d06df881205a04e252a2cb407f94ad416808642ab4ad00da0517559f971ea386b3e909ca9dd67c724dad1acf4d0991f159e86f1d790b3c401e325d67868480d22cec70f1d2f59d68409a9eb3abd9d67756755a53f4eace9eb761ac59d23a4dd8cb3a42fc38c567400b8cbbace79d3a64d59ce1cdb144b392f85bfa1671809c5b32ce1c39e1f859c33d93a40b37e034172d66f9dfbd6aacdd455af4a59b71fbfb7ab369699808966bb5479802cd531c617b59a5452086cb31a3a388e965ee2307fb2cbd6db27015971ae4a87cb2da1c0820965ad345e55acb3c793fb6595dc3b18e6b2a352d67bd65283be41d2ca4ac720315948272f888b2575ceb87d649cb0fad0ac8b96d557f59141d4ec40b2273b995a1644cc7e915ac870d0a54c590810f2bfab20d4025a516416d719732c827af7afa590119d8f10b1f3f96938d63ccb0aca72c789cba60658eaa221ed8b1d4240690563a16de2ee2c73ce7f1c358e5879cf94b1c381c8559638510bef6ac6ea7caf9b58dba2dab1cb1a6fa6d67d63289803db2c63c82c19658b59d07e5ab16632902f562a091478f2c526fce27b58a33b6f0b4b144d994549627c5c07a12c4a0fd178e588f9689954b115c9ebeed620e1772f1ac3eb57411d587c107ab1ab0e9d9b8a5d61c573f9402c354079c935869078c704b0c6e8445f16187e3de4d2c2c0909fcd5855db08138b0ab5b6788d612701036c2c22ef3219e
  | _ => 0
private def halfCodePage5 : ℕ → ℕ
  | 0 => 0x5d3b6fff76aba7647d72f174c90c3fb6ae97118f2165d2c57a34ecba50c71fe697481ee531cae8e83bd7e95d1a39c99b4ba240f997e974440be5762e87f195b6a5d09734da08ba088dbd78974076dc4052e808ffd9435cfea56a9e2b9fc402b3ad73f5a5ae092e7b66f69205ced8b7dc7eb9caaad9669739442e1402e7140639c35cdb946f5c0b9b1eea44697353f6d7f32e6a57c42095cd129fabfeb99f0cd5199732c993bb8ae61c1990b35cbf92e6a9eb973311f8d972e65aaf1eae5c24a8e4d5cb2a1e77a8b95e229cd9972b131c2902e54083edcb5ca2c36e026b93c00839c17272f1ee16ae49e2b3b0d5c8ca91ef88b9182a0c3bd722630f7292e43f1890a55c868343d0eb8fbebcf94d71f042b1ba2e3a14577375c6f84f0204b8bbca2be49715feb123e2e25f026bd15c4a95f8a68b87fb2cc56970f5d3308e2e1e0b09b725c2baa7cc74b851b6df5b970a319c751ae10c56fe705c1f509438eb832a01def1705f74969b2e081d8dda15c0f1ef5b72b81c576b16570103af38cadfd25d9e115bf728f1a98b7e0270b08d6fbebbbf4a2df44e2cc3a5be4d3e3e60b7b0eb6311d6f53d7d8aeade6d4c0b625bcbe445ea6b76e45af6056ecca97072add1412880e5b97f8eee86b727a3841cd6e438f3d6b2dc4d6b9c315b8825dee84b710290c8cd6e1b0f12432dc0f4df8cc5b69331a6e8b6c5c3a53c16d895f2a142dae9d1386c5b5ab633aa2b683450c58d6cf69189a12d984da8bf85b2b0a0dd20b64b73183656c6fe1228ead8beb270285b17afaca82b5fd6aac9316bef5d9d752d78a30a3d25af034e2a40b5df81f53616bbd9b94862d778aa8a585aeea417402b5dd247c5516b9c9440522d70e0101735ae13f8b744b5bebe1f2d16b6a5fe6ef2d6b7a0ada95ad4268b836b59b2f317c96b330a9ed82d660a435fe5ac6446b2deb588dc236916b0bc00c0cad602916e7d
  | 1 => 0x5f4c2eb4d48be8481603ad7d0426863e2fa066e77565f40ca6f162be6af0812797cd1a414acaf993afc5765f3252c7e1abe646a0a0317cc81fa6922f987f4ab935f2db593b5cbe556b192157c9a0ea48e2f9292783725f245cd6590be3e600a84d7c52703b6e2f88f52656e5f0982e533cbe04bdd7ef17bfd936b64af7cfa43d505ef73a928b2bde78f09eed7bcdfa405a2f7138e87125edaa373ee4bda4af58f597b465be15aaf66d4df72a5ecce9dab56bd94760fbb17b268c469faf644d390075ec466d4af2bd775b740f57ae84bf2a8af5bbf3fc865eb39a5e3a2bd533bb53557a9b4dfd502f52d85094a5ea586c162cbd4765218dd7a7ac6af98af4f129b7dc5e9d028c68ebd2ca7e1c3d7a2e44b8072f44bae0e985e87a50d780bced148f17979c66ff9812f3891b1a335e64a4535aabcc7f1541557977bed8eaaf2ea2067555e5241f76e8bc992419de9792d9a9e142f22f4c7a365e435307e74bc65c2ab71d78b8ecc4702f170c189a65e2c083bb82bc558c41de578aac58cb1af1363e63cd5e26b33f684bc432c603557883aa1b2aaf106008fb85e1ae192faabc346bd3555785bf986682f09d972c2c5e0f6d30ef6bc1c9f266bd78216211142f0426ab2e25e03d80cddabc01ca560a177fae11361aefa94162f85df01bda9f4bbdcfa3711177b9d3ee4daef1dcda4e05dd875c2218bbaf4236551773bd8a821aee6d448d235dccb9f160cbb90dbd92d1770c526cf62edf8d8227c5db7a74267abb6ad51642976c0f2db6daed7e753e895daf9e0b57cbb51db15539769f3175f7aed001f83145d9aa1235c6bb2aa45c3d976488a2d592ec7e9ba7d25d8532bfd6abb098addbed75f9f88adaaebea73c6275d7b1103682badb970c49975b6561b012eaf6fc727d5d5eb5c2fd6baaadfbb441755457bffd2ea78dd40415d4b00bd464ba90e25f4b97521a64d9f2ea1124e4b5
  | 2 => 0x6143ae7007ec2832e77ded850065feb8309e89bae26613b2b5dffac2702c23cc9849e83b2e43091b81b7cf6123638bf8ec241c7c30ed846fc0cae3b08cb141c6d611862bd09ac22e941c3818459816a56308a8b8c5c1610aa50d1aac213f2c79558422b7f4f43081f837fd5610344c6acec206898d555840cc6cf6ab08143054556101b06bd80c2001a7d34183fde14324307e60e142c60fc7d16baac1f7a2dad5583c62cd9dbb078b3b0a2860f119a2584c1ded88bfb983b6ed6ed6b0767374eed60e54b2575cc1c911be4498363883de3b06992d564660ccc8919c0c196f70dbd1832b04db4db062aa967cd60c023909aac17eefce95582e5bbcdeab05c61a515560b8819466cc16daf8176982bd043d2b3054fd2a63060a2656d5dac1092c402b5820bac4cd0303f30858f66079ece8998c0f2a97bf0981d905d54cb03b0ea472c60756c287eac0e4ed3c56581c6a239a8b03720ce6b5606d3a0849cc0d10a6cb05819e33fedab0338580d446065c380acac0c89d716b1817a124f88b02cc49e6f1604a60a51fec0834ef80d180f23f6be0b01c12f75556031800ca5cc062f0e0cf980c2bfaf59301599bccb56024810934ac048fdb8ed58090cb225e3011e0102b5601ec16e698c03a17066d5806b47a24f300d09537856012be35f32c022e4d9e6980431a981bb00825c32156002a0700dec00274117657fea56cf7daffb0f99b3b5fed798cb8abfd45db050d7f9cbbca75aff2a5f891b5fe234db46abfc163fa2d57f67f57fdaafeb8241d855fd141a7226bf9cc8936697f387e55402fe3787839a5fbe0c92fccbf7471af7fd7ee848c3f22fdb268314b5fa0690f8eabf3e39952457e58f82b96afc996c76aa5f8bd24b026bf1043f13e17e1c3c7b382fc1f16699a5f7cd44461abeea47c63bd7d9cce745f2fb2c7fe69a5f63ff86f68bec728e38657d64feed252fa66e80cf3
  | 3 => 0x63a05f15b9cc73503caa798e5fb73781b1cb88c7324638c165c102c716e894bb58e1ab31b28b1c1a7b7ee16382e941b7cc705d164c858dfba867b0b1b76e4a6fe6362fbc5998c6c4c735f098d7a098de3b1ab4223a2f63532081f62c686e0d6d698caad9641a319207264076323238095ac63d73cd2598c64b57de5b18c671d2dc6317e21e784c62df63073d8c39a48c30b186677eab563061a6036ac607c18b2798c0eed4298b18116f9f9a6301a0b3828c602bdc61ed8bf3d9c65031782011d9d62efbf0e23ec5d85f08e218baebd3437b17261ec22362e3a490df6c5be5c20ced8b771ffee0316dacfa2bd62cdea11fdac596d51f5e58b2703685ab161861e7b562c1621c7b6c571400ee158ac466cf92b157ffe6b9a62aae9fe8d6c54cbba8df98a91449bc6b15196b43c8629f5be3296c53b49236418a6441b6493148ced30a862914838b04c51511bbe6d8a014b00e6b13c679ed6e6278a42edf0c4ed98382ed89d7a0c099313ac8f21856271ef91bf0c4e261ab3e189bbb75a233136af30106626cf1aa334c4d9c880e7d8991ca15d7b1309fea6d4625cdaa2052c4b673722318945b90aa4b128398b489624d45906bcc497ba484f98919c1a027b122c87b3726235ebde9e6c46996d6cb588b88ac97c310db0d270d6210c8f16ecc41e40000858835aecd643106a324c8e620c04693a4c41565bf87187efbbae27b0f8bec079961f0e088a3cc3d9cf24f5d87a88effc8b0f439dbec961e38f4a366c3ba741a1bd87736f66c730edae16a3e61d60d17c08c3883a7ac69870ec943b930e1831391d61c12003872c372cee8bb986d9ca6d0030d9a4f26ec61ac32bbc68c3552b9f89186a678604eb0d4cb93e1861a8eb7e730c3218afabdd8632e746fd30c3948b328617fcab6946c2c75e1ebc58536ccc16ab0a683c3855614a7f788bec28fd914c59851bfa4ceab0a32974f55
  | 4 => 0x65f2d15030ccbe2931f03597a9b7003db2eca78059d65d6da71244cbad9d306219754f985c432e5039afac65c99f73514cb43fb57f6996855f63d732d04cc8d4765963c71ee0cb27f1b71ad964ebe7ae432c766c219d658c3c45790caf262ccd6d95e1e570a5b2b9e50cc46657397baf36cac5a4b27d99586cc2f7c32b05d9a41a655ff1e1370cabfb5f22ed956bf9bafc32aaf98eb9f65555943b6ccaa052245e995293ac76a32a497111c86546ea0d274ca88912c231950d7b9dfdb2a183f5411653a7d1fa92ca6cff5758594d9c5f952329b2a36b5e652f7f4509eca4730e0d25947cd61619328b98c7af865147590a64ca184b6b5c5941fe19525b27f486ae4f64fe281d3e6c9f9709932d93e75f39bb327c981565d64f8bf319f0c9e3c76c18993aa1e9874b2727ee444f64e331ec3c0c9b518bbe659367bd968f3269994e79164cd8edb182c990bb0f2f192fd9774a6325d1259dda64b90190614c966c54966592c0293f39b257fd0a82b64a472a7c90c943bceef659265b6d2cc32495c8bc986492a604c30c923f4b6e61921aafec7232411b33553647716907b4c8e06fe6ca191a3664e51b22c2c66e40644eec38330c891f3d817d9118524068b220c9d3ee16440f6af8ccc879ee9608d90da4f0cddb2187db3b1664307df9a00c8554c31ded908d50c1ef3209bd1856a640c7268f8ec813f08c6559027cafa1db2027a854646404ecea976c806e56bcf98ff9e1be2fb1f6d11e0a263ec53a3acec7d88121b558fae539e2ab1f4bf03a2963e847ebe38c7cb17e77558f94ba8050b1f2702535563e1723daacc7c20bdbad98f6a684ddbb1ebe8b31a263d50d73eb2c7a7cf1ee5d8f1a17db3fb1e1c32cfb963c292cd7bac783e1d8f1d8ef31e4749b1daa03ecdc63b48a63de8c767a027a6d8ecd69f89bb1d4e44ed8f63a9326d9aac7510d889558e89f741eab1d0e913955
  | 5 => 0x67efefdcb68cfdaa7be6699faed9ae28b3f42c8a4e167e71d87798cfca99106a99f929c9c85b3f0855e4f467dfe7eea7acfbe9d9a8ed9f7004b6aa33ec493881167d72b4f228cfa89ac98399f0c2d5ed033ddf666cfb67bbe9e8f42cf72ac098ad9eb41cf85bb3d6539cc2f67a14593750cf36bb7a2519e6464b339b3cc847902b67970509928cf2bac660099e4d88e77433c75467326678d8184c90cf078a443b19e09f246cc33bde3fa4986778b978478cef113b66819ddf337380b3b860112f3676e0d5bd0cced68a8754d9dab366e9633b3552c21467622758752ceba7a953819d67d9fcbfb3ac590a1da6756e623440ce9ef1f618d9d361b1122b3a5ebc0c0167496f8fe98ce91c17aba19d1e24ba23b3a223dfa056743e2ad710ce82cf559019ce20d4acb339bfd8a998673315f0084ce661eab4d99cc823242fb3940c073a567260628046ce4add823bd9c7e8a80ddb38eeae09606715a3f0fb4ce25e711b0d9c318c35ef3382004e01d66ffc25a7bccdfafe218a59bea4478463379fd6226266f1a9c169ccde22123f159bb52b1784b373c3a645f66e5cbe086acd89fa4f8b59b0eed1db8b35e7b3639766b7b5b0d2ecd6be5d4a119abe534f3fb3564a9b7b966ac31f6f62cd4bacdda4d9a8981f7b7b34febebcd6668c2f9c944cd16e1352359a1c9622d9334312e1192668433b8f66cd01f955c0d9a023d6136333ec17856466752539102cce3420fcdd99ba34ff2e3335fc0f5be666b423eefaccd42c36059999dc8cf66b3309b163a4665cd6c0894ccadaf8ab6d9952ec3ebd331ff9946b7663fb9584facc7d4cdd54d98d0c5f8d4331658350726625aee8326cc2f448fd859846b3b1bd33068e94c07660c958d800cc0f988281d9808f48fe4b300ee8badc6600ff50266cc01e1f6f09980027d4e7b2febfe7bf465fd36a26bacbf0ec8115197d7a8b6b132fad3ce542
  | 6 => 0x6a571c38d0cd4a94b146f1a91b182320352159b3cbe6a3962f39d0d4698e32961a8c9f9b3a63518f7cd2e86a30980b88ed459b4b7e2da8adeb3e74b513ce5c3306a21922fb2cd3fbe1895d1a7f0099761b4fc0975abf69f5fdb276cd3e5ba359b9a7c4e63ef234f80f2390269ef73ddea2d3d07466f01a77de338de34ed5c4f34e69da14cf952d3b17eff9c5a761a40c86b4e9285a03369d1a350884d3a19eeaaa1a716536ed834e21e6f94969c328e5bf2d36c3fdac65a6b645bb5fb4d1a01e47e69a28dfc83ad343fe8b3f1a676e2dbe034caf5e27836991f22e026d3205005845a60d3fa1aa34be7c00b63697b135f360d2f47886cb9a5e8d29c9f34bbe0eadb5697085a0e30d2d33c6a9b1a598a6a881b4b28e5b186695ba0a5de4d2b55fc9cdda5593a119e34aa8a8eb266954b3c809ed2a88d17925a53f22dfeab4a5a5f673f694a4509748d288ec0ccc5a4ff9a896db49ee4f657a693954de7c0d265fb6e481a4b4381cb1b4944fe81e76917fccc21ed22de8c5171a455b2d60b3489d09d4766909cf9f6fad208a2247a5a3fd8cca0e347d5de4b7a68f9ed550c0d1e690e05e9a3cc99fe3b34783f4bdd768ecc7094f4d1d336cbce5a394f9c0793472695e93b68e38804474d1c12d619e1a3272979e1b4605b055ea68b757ec3bcd1662c25eb1a2c2aaba0f34581d2677a68ab1e34da2d13993a2de1a25854d13c344b055d6cf68945c829eed120a1adfe9a1f2f9eee4343bee3099d686c4555e10d0cfdcd35c5a191795f53b431e3c45b1685f590295cd0ba8703d35a16c909331b42d5341b6e684be1363ecd07d5440121a0c8f3fce43417ebbf906682c16c7822d04b48f4911a09327184bb411a19cf48681f805b548d0382e24359a068a74112b40a2737fe1680d26f09d4d0188a04fa1a01e1801ca340335fa63e67ffeb8ff1ecff5fba0e019fd222a06833f9b04ee0d
  | 7 => 0x6cb4b8fe7e0d96904ac485b2ba8ee2d8364f096a5e96c999baff46d92d4097afdb250899f03364894156a56c90f70931ad91d574f409b22b66cf16364363c9fc06c85214385cd8fbdc35e09b1b23e94ca36362f62b546c6b886f98cd8cc0dbcd8db196aa897b3632291ce1a6c64223c360d8a991af7b5b0fe702550b61c455b8d36c37f100df0d86c615eb9db0d11455e93617b6d54056c2f4d3d24cd85b09c6cc5b0aac09aeeb6116ece5406c1e99d3960d805978e6a5b0000cfe2e35ff3dc94166bfe5ab1f22d7fc43c54e1afe8b8197935fbf61c1fe6bed5fef3d2d7d52a63fbdaf8e1de2b035ee6b40d016bdc574d2f4d7aedb4b005af33a40041b5e65d5921d6bcbf6dcdfcd7934b1b9e1af1c613fc235e09a8398c6bc11e6592ad78179b266daf0089b4e8b5de86ed2bc6bb8aff4b38d76cb314869aecb64ede1b5d6dbc3ad96bad0915840d7597d605adaea9cab23735d2ab151e66b994929ef4d7320bf8581ae60e2c88835c96edfeeb6b8f6f77786d71bde69425ae1a5daa3c35c2ec573786b85a8866b8d6ff28a37f1adfc90453c35bc65e08b16b73f8b36c0d6e696ce069adcc6f8909b5b573b5f176b66c14ffbed6c6d8147f5ad67c5866535aaaa197086b50fd46ae2d68ca4bdd35ad16ec0149b5a21980e636b30483f700d64216d08cdac72cfcb8e358dcb82ef56b195a4e984d631ccb8419ac57f01fd6b589e2b81486b0d8f4b72ad618a42dd21ac2aea270b357f0ffc62d6afc1603d74d5f7a1c4d35ab9032b5c0357167f5e086ad8feb9b68d5ae21c2eb1ab250fcea4356144066e46abc9194d74d5720fc12e9aab068d2d03555d835f796aa629d0d4ed549f18be85aa88dbc93e354eada968b6a8dae8918ad51a0dbc9c9aa2c6006e4b5452b6605b6a86add6a50d508d934251a9f1c45b74353dee934b96a6d4535d24d4c33170681a97bc3f262352bcd7f9a6
  | _ => 0
private def halfCodePage6 : ℕ → ℕ
  | 0 => 0x6f4e39f735ade96eda37a1bd09049524379bf56cf356f2bbc70792de47070ae3dbc86665069b78ee06ac256f06037dd2cddfb5e534b9bbf46dee56b77d8a52e226ef97d3d0acddf07edbe99bbcd58e0f6b7782ce64006eea140fb5cddd1c820b75bb6f3768e637664b2ad606ecc1f3e5d2dd949569205bb24f61ceeb75e5965f596eb71e422d8dd6a84c7b31babdb036ac3750afb87116ea0a8e053cdd39d1f6101ba2b73769db7410a6c9606e806cab9f6dcfb7f554c1b9f513c301b73df64e6eb6e734267e9edcdf4c8f1e1b9bbfa7b5fb7377506ef66e6d69cb078dcc79aa8fe5b98b9f03dab7303bbbd226e5c2abf426dcb04c9e5c1b958ddb723372a737561a6e541823036dc88529b98db8ff2da0a1b71ee4924716e3c1c694c8dc7748769cdb8bfc109be370ddf3658a6e18a55bbdcdc23b18f069b836934ab83703670c7036e05c2cfe38dc0b8249e19b7f35134a436fd06bda566dead379bbadbce5dab8b5b7937efda6b6ee919e80f6dcfbd4f192db9d5bdf0e9b72f0ef4ceb6e23ba43a26dbbd3f92dadb70670b7a1b6d7c10ec8b6d929685486dab96e9dc8db550acb4bdb6a5e8ba7636d1a2624e76d9cad5945adb3546c8ae9b65ab01c53b6ca5fa47796d93caee4ecdb20933a9adb63fdda7d3b6c79c56ea76d8b45cf4f8daf7e6051d1b5dedffbe8b6b8ffc75d36d6b35f7e70dacdf2b4e95b58cf64a2e36abcaa08ba6d55a7fd7f6daa470924d1b5413c2d5eb6a615454a76d49dc61e76da8c87d482db5095fe1ac369eda339bc6d3cbd5c2a0da57287d9c9b4917434133691f59b9a56d2271d09d0da43361f055b46bcb1f95b68a42580616d1261c8724d9d23698f39b39bfe86ba367366810dd6ce40b59c58d9c24390afdb37f2d83a3b66d7db11466cd14910780d999e5a8399b331778ef93663ffeb4bd6cbcbb80dacd976bf220cdb2e38d561cb65bcc65cfe
  | 1 => 0x7173f8e88b0e2e7d7754edc5b65d0b7338b4bdc44fb7168678c782e2c80e711e5c52619529138a2c0ab221714252cb1e2e2830116e59c504d4b0b8389fdfa30a0713fa7a8cd6e27e8c95919c4fadd0df4b89f11c3fb3713d2700036e274f1bfa31c4b1890e87b895a536e9b7124c9b9ed4e249334b131c4871adba4b88fa34419b71198bfae42e21859bcb19c42b6fc2f8387f826c12270fd760ffc6e1f94627aedc3ea853071387b59d7d7070ed6ee767ee1d512d0bb9c39c5b326a3869974226770d31c882bce19f9676a71c32bd1f048b85cb99c2f270b1a30a05ae162ded900dc2beddc08c38571e2037370ac4450d2ae14e76b3ebdc29a2af861b852716b16d70a2ed6ae7ee14284c57a1c26c255cfeb84b57cc2fc70942b510fce12728854bdc24a242e763842de1b22d707fbae414ee0fdc2d4645c1e4191bd3b83c0b3e68d706ca5806ace0d06beb5f9c19fe8123eb833e8cfbe77066ed7d8f8e0bff0a1351c173d773ff382d30acd6d70595463738e0b27221fe5c153c4593938258b195bf704223063d6e07d6db4fedc0ed1c989a381c069e10c70355a96b3ce06a72cf29dc0d29cb8fa381a3c119c67030f540c3ce05f60cdf5dc0a1011b3338124b82d6d7022308803ee042d0a0519c0800b8637b80ef424742701b64891a4e03089fd459c0472153b5b806b5f50267006bcf11eae00b0d75e95c013c7fb2bb7ff8d8eb226fefbd61424dfddb8d7af5bfb96e918837f2f5571516fddd565d62dfaca9cc5edbf4e39477bb7e91514bce6fd1246efa0dfa075dafb9bf3468db1637e605d0d056fc44d0ffd4df84f12f695bf06bf5c19b7e03a24f1e6fbb2031d46df6b43178edbec3bca3c937d5b2daf776fa7b780174df47204e29dbe87c8ca1cb7d053d44fe6f9c63ec7a2df0d45e4f41bd9c8cafe837b0c9fe07f6f6100db532dec072623d1bd7dfb844db7afbef7d74
  | 2 => 0x73e813b5244e7cb63e1aedcf6cd68976b9ec82a337073d72a5a4d8e7acfb88cfdcf4e61157739e812d4cd473cb2f28948e77d45c28e9cededbb93fb9db0a7c74f73b4a692640e736e49490dce69f92601b9cc8a767b673961f67854e72268aeec1ce3d25da39b9c5fe23f3f7389b188c36e71164a70a5ce1060d0feb9bdca5f03a7374067a53ee6dc4c93929cd9fc11cc8b9ac58a5c2773528edaea6e698d3c5361cd12defd15b9a22abb9ba73437036adae6848fdbfe5cce65adefeb99b9dc5ae6731ed9fc4bce62a315455dcc4d1aa4ab3988a791e66730f8e7c9ece6167eca07dcc1bbb9c133979725075e72f096a80aee5e12898e91cbb8036f2bb974b3c0ab372e53f25ddce5ac42049e1cb259568a7b962d2b3f8e72c5219117ee57ec7865edcae97b3292b95d19a5fd072aef0ad23ae5591f66955caa864ec8bb95217876a372a3da370a6e541a9f26d1ca7ac1a31db94ea9c9b2f729c06b8926e53563d4159ca482e9b69b948ca3bc68727c093ded2e4f68c0bb61c9dd90a4cf393a1bf7fa2727346ce200e4df639ef41c9a1190881b930f30b487725d8866d94e492901c3d1c92236f84db921c19edd4724042998cee4558ae3091c8a55a2aa2b912d726b4d7225adf35d6e4440376021c883605355b90ec53a9c4721bce85e16e4306436bd1c85e9bafdf3908f6a9e81720c926271ee3fc8c6737dc7e035846e38faa9a106b71f54292146e3de24b5a59c7b31d5ed6b8f57fdecb071e88ad283ce3cfbc586c5c79226813ab8efaae6ad871ddd5032eae3b73eb4dfdc765a2a60038ec2c6a06a71d734c8376e3a645d96b9c73fb05e2938e7163429471cc8dd0e7ae394a233429c7177e979438d9e96447b71b3c4b71bee360ae3beadc6ad363c05b8d28a9918571a17b7d0eae33ca281b31c67600ffa8b8cd636ff757197eee673ee32c391a9edc610fc474eb8c13e0aa02
  | 3 => 0x76451e4f21cec8381c1685d8ee76dfa9bb1bfeb3971762dc69c456ec454b297f5d884d2d34a3b10757bdd276204a685ccec34443d0e9d852455a71bb046de37967604a6a5482ec08218ef09d808c680e1bb000e1f7ca75fc55862acebf2cd19305d7dfb15fa23afbf21bf9b75f725f6626ebdfa0252ddd7b84762cfbaf4544e58175e7ad5af8cebc697fa30dd78893e8cb3ae6b8989c175befe4ae08eb7ba022169d6e6ae8fa13adcb04a41d75b4d8260d2eb5d549e87dd6868180fd3ad0030f8e0759e1a7ebc6eb2fff14475d630efe2a8bac28acac93757ee42e7c0eaec82344c5d5d8b51d8dbab9535afcd756bc83c1b0ead63925961d591538b6c3ab0398319e7551551f206eaa023d8ff5d53a7eee04baa6bf06d1d754ca0427e2ea92ed3b999d524d5c6a0ba9db77f2f975312106fcaea5ffc41a45d4851afe6c3a904d8b258752029dc402ea3eaae3e29d44f513a123a8962a83a2750d49ef2acea0c0061b09d402d723df3a80107af3474feb125418e9f269eb9f9d3df28c0b7ba7af9eb5a474f1d7f2cfae9d72adf36dd3a850156b3a73aa884df74e5fc8f8e0e9c2387c371d36304bb8aba6a074d4b074cacb860d8e98cb32da79d30832fba33a5ec1fccf974ba4571200e972f4b6011d2944837673a4e69ca0df749a643b73ce92c30b6b11d241581a533a47cfff83474890f28f72e908bfccad1d20c5c033aba415dfeab774822cbf6aee90007cdd41d1fcada93dba3e3131d75747625d3cdee8d76481485d19362524c3a2ed55ea5774538b95752e89ebcc4001d135cb250f3a25a0db24d744335178f0e88011bb1d5d0e55101baba145b42e6b74273264f66e84a6429855d08e1ef3463a11663929d74157120a1ee810aaca66dd01572c4d63a01e0096c67402601b38ae8034a94265d002a6bd86b9ff544666873fbd9f2598e7e719c1c8dcfbdeef64839f47c753ec
  | 4 => 0x78eac88b544f1d07c46d89e399e39fa9bc7290119d178dbefd94d4f1b6d3407fde346dde6c0bc662d6d0c378c976ab250f17a2de6039e2d53b39a5bc5946c874378a8ac3770af148842b0c5e28dba33f5bc51549423378814552c54f0f9d8d90a1e1df3b24363c3bc7f6e5878754ad5aa2f0cfe616f81e1727aa6adbc2c26c8bcd78583904684f0a9ae32361e150adbf2c3c22cf57e9078368ceaa3af06c6b23071e0c9113aa0bc14ab612297826cc2abf6f03293f0931e059b025753c088ea6458780a559c9b0f01353e6961e024e2e500bc00dcd90a47800a32c816efed1ea1b41dfd011a5cebbf7c97c77177eebb2d836efd96fe9689df836434b7bbef8159da477dd84a5032efb01350ec5df5291326dbbe1c0b6ae477be66376a0ef777121df1decf698c363bd63315f7677a79355c4cef46a89c401de7d452c933bcf7f092c5779ae77aac4ef20caa69f5de3853059fbbc22fd648a7783e3a10bceefb561ee29ddf076cbf03bb5b4525e7776912c3ea0eebbbad09d9dd6b168287bba924eee5c774a48ca9dcee8384b9aeddd054625453b9e2254eac773b7726048ee7539d8629dcda06990f3b99acec0387732b0159a6ee62dd65a19dca14ec8903b8e56d6569771c48ac2eaee302ad4771dc3a06473a3b862eec5a3770435d43e2ee06077ef21dc00bfcd833b7e5609f7176f49e8ffe4ede6ed0b4bddbbff7c74ebb7735c71ac76ecceefd8cedd959078c5dbac79531b3b754bc297776e9cf16c9aedd162fa289db825c4db33b6f40deac876d1b461b7aed9f454dc15db25a701803b627c1717b76b43e05948ed6175d3ffdda9ec6f91d3b4f91eaf4f769679a00c6ed27c16b151da1e8a98413b4256c37b4768223c9f6ced02e5e9121d9f644c4383b3c2c29c73766c3e0d3deeccb8f6836dd9928e6c1d3b2fe12ea6d765d3041c74ec9ee043d25d9388a0c7ebb23b9696ce
  | 5 => 0x7b34ca8baaaf651c86a6bdec8bb499143d9170fc2e27b1f446e838f63cd95dbb5ec2ac1f27d3d8488dec447b089ec1c84f5f63894fcdebe8b0a62c3d7b6d78fcd7af01490a92f5d3641302deba0f4ce91bd73a749b067ae0c6d44acf5bf3c5bb41eb76a4f4f63d6a0eeb1f67acad158db6f595487afcdeb298d2744bd651956abe7aba9892628f56c37ca2b5eabf9b407b3d5263b6f7c7aa3fc632b2f540ae52235ea7f1d875abd4fad086fb7a9bed3616cf53225896d5ea6366ee25bd4bf18d6277a95a5a5682f521e8cf619ea2c3c0778bd4428e4dc67a794a64fd6f4e7c064b4de9a6c12820bd32caafa327a6305d1a5cf4c5fc6acf9e972e4fa5abd2cd8db3be7a5604a176af4a93fcd9f5e9335ec7b6bd23f63e3ba7a42f831f34f4832df11c9e903aadc9c3d1dac5d65c7a3b1036c72f472e9b6589e8d339ae6d3d15cbcdaec7a2407efa08f445da1a229e87bf8c43b3d0e380980a7a1c386ff14f434fa97e1de864e83278bd0bff06c127a11628f240f41de25097de838b0ec8e3d0547159427a08201fc7ef41014d6b49e7ffa83acd3cfbc83767479f629115c0f3df24aff99e7bd10a904bcf50d8646679e7e1e6b9ef3cb75e1dc5e78ee8ae32bcefef74e8a79de17d4166f3b826da3e5e764a932c53ceaeae064e79d42d31c6cf39f721e831e70f9c688abcdeac0801379b6c187ec0f3604d71155e6b9682586bcd6d82031779a277b414af3422fcba1de667271bffbcccb016c8479988a89ca6f31f3e746c5e63af5439bbcbfc43e863797cef928a8f2e51ecd1f1e5b9b012183cb6de31fb47966a00e0e0f2b012dc471e55d16dc723cab555ab727951c2bbd1ef28eb985e81e518fc7b1d3ca1b808d6e7939e53638ef267c961ef1e4c9c71e9b3c94d9cbdb97928c0578b2f24b3180821e45e387428bc855413c23790a4391d28f207bae2f59e40cc3ee1d3c77c54c15d
  | 6 => 0x7d90b1eae58fb1a1680565f612991bd8bec0644b08b7d805822acafafdc6b56b1f5e464d788beba0eef6f17d6b73bad42fad19a04795f59eda3a37beb175cc78b7d5cef0f5a6faa9528b2b5f54aea42aabe9fbf2fba17d3e54c256afa72ac20d31f4de8094dabe9ab34549e7d2d52d7f32fa3a6a241bdf47151f0773e8de7555d97d152a55df6fa291b85761f442cf559dbe81d9a21ca7d038c28f0ef9f68d3e2d5f3d24807dabe7a3b32e227cebd649226f9d1ab9a86df3861649cd3e6fd8e7c407cd4a6d2fc8f994bb69849f31c34f9463e60b38b25a7cbafdb18eaf9718fd8831f2b708c3553e53b6fa9327ca666ed026f93ceede669f2527f20f1be44b97a6c87c838ca84a0f903907e2f9f200927b4d3e3f1489e197c7a19cfd06f8e193fc7d1f173554875be2dcf21c7c7c4efda72b2f89a15355d9f1339da786be264e45d247c4b9337726f88a945d215f104612c8e3e202a4a0e47c3ef178590f873894e84df0bcc2c36e3e17882f6257c26e39f666f83e3fd5f39f073ce37de3e0cfcbe6c97c12542fa9af81cc88dd91f039867ac73e072e137bb7c0cc4c40daf810ccf359df01dba5dbabdfa9c0af727becec4e7acf7d6117857defa9969efdbdf37af9b347be4cfa9dd8f7c86f674fdef8cbc5003bdeb212e03d7bd2132190cf7a0aa9176def3ae172e5bde717801d17bcdfe9dc28f79b0ac4ec9ef10c9f26abde0b410aa07bc04543294f7728c9bcc5eee2e763ee3ddb77d99c97bb0e892e1ef75bfd98ce1eeb7483666bdd2b7772e97ba40a63d30f744735ef01ee31f5a7f5bdc618503027b8bb805466f71277938e5ee0dcac2d33dbf9c7aad57b7e8d4c0aaf6f108b0755eddf62bbaabdb6b7516287b67b1c2e2ef6cbf6930a1ed5d4a0474bda9583eb7d7b48cfd31c0f68d39bb705ed156b0bbcbda0ae373cd7b3c2ad21aaf676fe51955eced52cfdc3d9abb1a7d5
  | 7 => 0x7fcbae55e4aff945a15605ff15fa8235bfdde80a1837fb6c1bd0b0ff6949ac2c9fece943e493fd5fa773bc7f9ae76239aff26c7bf5b9fe4ce3437c3fc981e32227f9160be176ff20f9a44c9fe3210cefc3fc3f9811067f8778e273eff038fc180dfdf6ba94f1bfbe1969d3c7f7bd476da8feed837c039fdd7396c463fba61227f67f7281d1d90fed805c9525fdac1ee244bfb4d06b0717f68eb15424fecfb464d79fd9b48b6b7bfb194566837f61050a09efeb3b1b67d1fd60252a84bfa9792b3637f4da4c53e0fe8bf6ab4c9fcc66359c33f97b9d74c87f2f08455fafe56bb26dd9fca64614fcbf94002aac87f254781c38fe3fe8adb69fc57dd6333bf8609117997f0b752aa3cfe0970c3e45fbf88fb0d9bf7bb83dd8e7ef5f0cf47cfdbd63bec69fb766b248ebf6dda52c397ed37484bf6fda20e7a801fb4013419a3f66ef436ec7ebfa29fcecfd6e1af5851fab804f72a3f55a91246d7eaa9a73fcefd525e79e79fa8a545e62bf4d2fac4a37e921fae31afcfc8762bc5f9ca2e9d1c3f342d729677e661eabe8afcca283517df98a04b18b3f2e15eef7b7e5aae21ae0fcad42a9eddf959f5ff143f28604ff177e42358eb90fc7c09b1f3df8f7e0b7e3bf19fb92c6d7e31deb01c0fc61e9f92b1f88c4222a2bf0f94008a27e1dd968acefc3b8cabb55f876ce32643f0e8d564557e1b03cc452fc2e2371755f859983daabf060fec3b77e0bfc03450fc16b1ef5e1f8213ff6d6bf01bb274ed7dff1d81224fbf1950b399f7b8ba29bbbef6fb4ef367dedba4cc8cfbcaabb1a6df790ac9df9beeff4e77cd7ddd8c75356fbb57065355f76832252abeeb5abe5ce7dd403957aafba6afd8555f74c58d99b3ee4ead8a567dc48ef6c60fb7e5858839f6f3e83d76beda373bb217db24349d96fb57b64af95f69ad14f4b3ed30b7307f7d9f2ac215afb3aff6a681f652062a663ec9f4affc2
  | _ => 0
private def halfCodePage7 : ℕ → ℕ
  | 0 => 0x81bf0749c91037ddd34cb606f97c133040deb77624081bc73197b3036804ad66206b536e64c40d5df2e55281a578a0ff90339961154e066de88013c0ccb2902838198e81c15503281b4e5fa063ccadc6c40c1b71aca3817b008568302e5dadf90205ad2a284d40b24dda84281638e8e0bf02c15264346055fe698c240a9125355c815169c22cf029a800351a0522efa2dfc0a29d5d77b814032d0421027f6063ede04f7a349ef4098568758d812e0ed2ad5024e0e15f1e04801c6105408fc4d64648118e9d6cf102246e4124e04396e7bb3c086171754f8109ad1756302106dbc28a041fa9965fc0837422d678104ac0c68b020825528a6040b72378e407e51075b780f52eb576f01df442bd6603b907e61dc0767107d1780dfb1d763b01bc35f7ee603749dbdeec06bae19e9380d45d4c0d101a2bb3935a033992d74dc066f79013780c84931057018d36a46ae031174fec7c060ecac28880c1bcb66cd01833bd251602fe0c6f12405f2d21fbd80bdb5619450171f4afb42029aabf840c053075caa580a4aeeb10f013bc823b860275f78edf404ebeaa321809cc803efb01231855d52023c970c3fc0466c466998089246b00f010616dc19e01f6419e66403c8b82bc78076632f5fb00e89110a0a01c463a517c036da91fb18064ca8f81100bc0a1ad6a015e5087e4c02862b5c6f804bfa75f170094d10bf9600fa8bba03c01edc114ad8033c2e8f9300678402f2e00cd8b716e40193b603c2802c5173b850051fb8a18600905c7dd340110f50ed8801e682eeff003c9fe54c60070d5560a400d9c1125b80185dc2c33001cf7f86ce0033c33572c0056a62d9d8008a87a651000eb4c579600190fbc37c000aaa0cb97ffe3932df6fff38564cedffdfdbbf74bffb11330817fee0aa615effd560ab3cdffa1facff6bff2ff98d797fe1a140c3affae0b607e1ff47e97bcfbfe8f25521b
  | 1 => 0x83be94b6ceb0779ea3fdbe0ee9b1e66b41d6e42859783abc20865d075774d84fa0ea758166f41d448fc62483a7e0ef6d3074d887d28a0e86e8aad941cd91fd26c8397e3ddfa707186b53cde0e2487872e41c34d713268385d6e0efb070b98a19260e12aaf40b41c2317a1fc838206d5d9b06eed6c512a0dc8cd2003c1b8b633adb836f4fb1af506d2778be1e0d8c35a648c1aae55ed19834ec620351068f3091d9e0d149bfe3b41a1b2c9ed4833b55646fb066860ec1820cbc949303c19620c737a832b5d6996b064f639701e0c9dc0c09541913071a07831cd1c5f930638e372b720c6e4fc899c18d9095739831814717e9062f9688d760c4c2b8a2a41883f67d62830d093e7c30619a8b19d20bdebb6326417bc56c9b382f16f1324505e2c6746220b90d05545417132ac98b82e2307383d05a8310e31a0b1f26076ac161ee2434a82c0148d3f10579249bf6a0aecb8cea3c15d849df9f82b3e44d905055d1afb1ae0ab91102e44155ea0f12b82aa12b27130552c44c6760a9e85a44c414cb77a2e68293c6086b7051cbd7711a0a30b121b74142fef6078827d66fb3ed04fa0cd3fe209f11eb77c413d43419b8827a6f9b17704eb26217e209c21efdcfc137f6f2db6826ad6bdc0704d57b685ea09a5b584db41344f67cd98264e353da904c2fd5e4ea097b74e046412ef9c4bfb825d9c8c82304aeaba80b20944188152412509f384f824758c292d048d4f7276e09158eb190c121bfa2ec1824377a99a30482e2c29a208c293ecc541178519532821a73b070304324aef93e08620a2e64410ba6774cb821353d39f1041c8f03bea08262319244103c9ffce68205d329c1d03fb8d1c78207e9ff0b3fc0fbe79b09881f76f66e4103d82138ef607aa5708f6c0f38cab38c81e39f1d6ad03c5e4532f2074e58c98540e83eafca181ce400f15d039bee8d666073656977ec0e54f78e73
  | 2 => 0x8577d823e9b0aeb718d98e15d4ec95b742b61721f9885661546ff10ac4c24a59a15804fbbc042aed6c38ab855271ae1050a95158dde21529b0848342a4957c55a853f5e6812f0a7429faa9214daaed06b429b1fad12f853184506bb0a61bedc10a14beda58edc2977188fe1852d9bc8d750a5af9f726614b58166bbc2944f2fe548527bb929d50a4de101f52149b6691f442910d51394851ddc156530a35b8cbe5e145649c9c04287c3ed4e2850f1d4a1a10a1bea7f836142a11fada4283f44099a8502edb69c30a04af44ba21406c8a5e642807bdc3c484ff3bc921709f73ebd3d213da573eaa4279938981184f297a349109ddc40d83a13aa36965d4273a7a634084e58c9aa9d09c61706ac21383784c4c426ecffcda084dd02916d909acfd15e8613593f6cc3c267994cdf584be8ca34e50977b46aea212d7c97c4a4259d6e767384b199ab929095f130012212bc1b86f7c256fb6dee884a81626c91094cfb929021287e6c15cc24ee7f7e98849d150b547093a2267662125d002f3dc24b2e4b49884934e1a4790924c2fdc06122d531179c2454efe7bd8488a1fdd0d090bb3cb54e120fbc9fb2c23e5dfd3a984748b212ff08e872592fa11c5eb1510423506ce86384666c2380308c00df5c9e1179dd3dc4422dfe26640845b2c0ad0308aca32bd5611575246be4229dfc8fd8845317f4b2d089b552410a113275ac2fc224e08880384437b5555b08855960e9610e1a98cb04218e562dbf8430daad33f0860962f34a10b620ab61c210d2061028420f9a2ea3083d78a4d7a10695bf1ef420747b3262840c3e6369d08174a67f16102e6a5254c204102dc738407df67e13080947df84a100ca456214200304143583f7ca4b1bf07eed4f7d9e0fd2e7bcc041f4b3441f183e7a5b263307cb61d76de0f83c8c082c1eb5b9333783d4c6018fd07a494a5a5e0f421e314241e03588693
  | 3 => 0x87a79b804e50f3e02782521e79e4487443cc5e191d78798985d0910f2e0b71ba21e246c185d43c36f66698877cae0ab8f0ef30b3d3121dbce8b0de43b0ad55640875d480997d0eba34079ca1d4fde567443a6524d33a87476efdf170e8c14ea1861d127cf80c43a1f3c6b928742315a6610e8270e86ae1ce0b0dcf5c397cb89189871f34e19970e378a5a8121c5a5c1f61c38953c6abf8710925476d0e1ae3799ba1c2acba4814385043ff518702ced57810de952e32a61bb0dfca21437014bedb086d942593310da1691ec661b3d156c92c362d41660686c0316ca050d7f8c06cde1af7537a3f435ed06dc7986bc93e79f90d6100cde0e1aaaf29308c3549f2e2cd86a194ecc1f0d388eb72721a5cc19d7b434ab06b60b8694d0e565d0d2992924fa1a304414be434433c229086864e9cbdb0d0b31b7e3a1a10cb5d3643405f26103867cb7e026f0cf4eeda02619e1dfcff8c33aa243737867306de5870ce3161987219c38c999e4337d4dfb26866edb2dc930cdae3a27f219a97567eac32f8554331865c35ebbbb0cb4f688b6e19364964904323d154963864344c38870c7529b7d3618e1dfd3d3c319b4cee7c863189048b90c6002af05a18b8d7723b43128653a7e862464416fb0c3dcb687a61875541ef2430e9fa986086183401c0f0c2903ee18218377448bd4306cc389e2860b1339baf0c0912b8c321810c01f9cc3009785f5085ffd3121e50bfecebe4ee17ecad4b3c42fc8ba5f7e85f742c222d0bdbc8e0d1a179f7d3d0d42f3489bcd785e248e4a350bc17b6b932175b6fbcf342ea00c7da485d1ec8e3bd0ba1a30620217346c4093c2e59fa841e85cb22928b30b959ddddea1716cb5b68c2e1741f23d85bb76c906d0b5de2493de16ab95e3fd42d2689601a85a33f3c0e90b3ce88ce42165e96401b42cba98edc8858a6f227ef0b0506175c615ebc4a6bec2bc6b41502
  | 4 => 0x8a21b44f89b144276287ae288205551a450f7234a248a0843be9971409a8148122810c3d7504501d7f73ce89fbb66a57f13f4c005d1e27af76c9e044f3e58d48a89e6f285be513cda670a62278a51e25ec4f13a76f9289e0d8134e313c1aad626e277396095944eba8116d689d377f787313a45adb3fa2740671c18c4e7a6d03f089c9385ab611390ac253322700a54ced44dc53bb5e989b43051f47135dca3bc6e26badc270344d5c5d598d89a94049a0513310579e0a2600fd117b44bf736de1a897e6fb3c1712ea3fc45f225bd75e6f6c4b5d684daf8965c6bd26f12b533d3872254c7d6469c4a942d16f8894a024c80b128f9779b3625151322eec49eb91f54089392e75961126ce38b7ce24b74a6ed2c4941639d738924dbfd3db123ac0d26a6246a5f862e448c77a9f91891280da3fd121f0fc4efe24198f92f2448294e9fef88fe1c1aac111f5869877623ddac8e80c475d6c487888eb866dc6b11cd16fdbfa2390e8bf3c446de4d498c88db517b33711b56e1e746236aafbd13c469a24b59c88d2e535e2311a1dc5886a231d4d48b5c46283a746e88bfeacc3cd11659aa844222beed4a2f4455020cbc388a883d6a13114258191e2226a41b1a9444d1479dfc88924aa2a59111bc01206a2236c21109c446270c87488878323721110cd95f86a220f17dcaf4437388df74886a936b09d10bd8f4798e212b7385c044249165f808848855e2d31086bd1906a20f3d9a09a441dd005233883acb3a9bd10612153eb620c03616f8c4172d09148882823ed72b104a9e5785a2062d26b16c40c421aa318816aaa5d75102ccb08d362046b4f32a4405874540c880143141931002164f2221ffa853dc043fb379631987f3935bb690fd786c6c4a1f8f82e943c3ee8e576e487d435e5bad0fa739052ea1f4618959bc3e808d875d87cc29295750f8d5dad6821f191437bcc3dbf7fa68b
  | 5 => 0x8c80cdad79f18f8513c1fe31e84e0c4dc639250fbab8c6fb134f3918cc16e77a2317e69df27462e6ae3a488c55d9846f718aadfd6002310625c674461f897cbaa8c3e182771f18785c6c34e30e1e0a84fc61c2abbc258c2b5297dd51841303fa5a307e028af9c60cb1f89b18c1843cba5d182f603b2b630583d953ac60993227068c0f5ac82eb181bd5b47b6302dfe19cd460577374008c0757cb461180951636ba300de2c96ec5fbd4a198b8be72f46a5b17ce55ef5822f92ae1b5ec5f1e9149dd8be10d76dc717c091136822f52f1983c45e980a10758bd1b2e42d917a07701e262f3f5c176645e626527758bbbf412e23176b89ada762ecf83dcd1c5d7277d6c78bada2b971b174e9a6b1162e95c5fe9dc5cd4ce59828b9587fb883171bae13d3e2e28eba63c45c4c9a06bf8b7d7c62f6b16f6b2ff4b22dec30669145bb5fb0a138b72baf12e116e1981f91a2dbdee330d45b7566281b8b66e7e847316c8556043a2d7915293cc5ad30051438b565ff676916a698f7d262d3b8a23b945a59ea76a68b4a84e46f91694e48820e2ce47733a945999cfedee8b2c6d6983516492ae90322c6c6f6f04c58bb4779488b0f9b8425f161ce5bb6a62c161ea1fa4582b40dddd8aff252156d15f0bd800ca2bdedf7c07c57a86c43a78af41d6781915d4a3e23262ba50a461d45734d781bd8ae6585f33b15be17d4e8a2b59a26cb6c5684272d918acff5437c7158c5717b922b14681e97c55ba0fda2d8ab538065751562815229e2aab78fd35c5554605fa78a9c8934905152fce61c5a2a493283e8c5464a185d38a8787ef1d11503961e75e29c8a78c5d45381e4fbfb8a6ccceb26914d78e029662997f7a0e345315e240148a60d88c41714b092126f2295d47f8a84524e561d168a4628e0ce51482cf48cca2904eb9663c51f78d78268a3d06729d1147093fd8da28bc654830c5167b35392
  | 6 => 0x8eff1e424eb1df536440363be1a694bac779fea5c008ef28d9e11d1de392d46ee3bbc26fa7cc773913973d8ee4e5bba151dc1704062e3b5c911f11c76733b547b8ebc101f0eb1d77bfb3f1e3ae3978b66475c0a70f518eb55b81eeb1d69398b9d63acf0a2fedc7597a841538eb2838873f1d5bd0515d63ab5dd54a247527873b118e9ed3b3d3b1d3a216e80a3a73bf50d1c74a3a08af08e8e805ca771d07a21a8623a0bf0b9e0c7398dff81f8e718ea28eb1cd5b40add6398493c260472de4e71708e5a53e81411cb478959ae39652f95f4c72c5c14fb38e57bba20371ca8a46ea76391e9970ecc722ef87e9b8e3f5e5bed51c7e5c8f13238f16d63a4c719c0908838e2bb844a371c352acac92386665e891470c0558fe38e17300989d1c100712cfe3814782977470140dea5d8dffa6b911d1bf66a9118a37e2a98497c6f74b42bf48de5891e1231bbc38cae9e3730deb016c6e602074038dc8d0e26e71b90db0e812371b63cb4ac6e2f177dd68dc1cffbf5f1b720840f8e36d677e4fec6d7147252f8d9b0e4234f1b34c531c9e36693e1853c6ccbb061918d96ec208651b2735d1e9e364aac7b46c6c94d842a48d8746a683f1b0e7444d5a35ea33ca6a46bbd4e21a78d778a7effd1ae9ebf75b635cf36cbfcc6b6fa2f9d58d65aad4b7f1ab96f507ae35652df1fdc6aaede41348d4fef38b3d1a9e198a71a352f2c940a46a522847d78d468d7a8f51a85a9d199a34f314a80fc69d4bc1c6f8d39eae39691a65b34145a34970c1b6bc6916f6bf3c8d2151931eb1a335f7ec8a344f4047004689a4ec5958d0a198ec5d1a08e24d5763401fd40a8c67874c417b8cee22f3def19d77221f4233ad710214c67567c7bee8cdee1b1fd519b611d7c7a335eae53d7466ada69ea38ccb83caf25199341e37de330930885d4653ee7785f8c9d76f62e1192fe7f5c6e3222668fc7c640bea704b
  | 7 => 0x91783f5f4af22e5ae9ca2a45b1f6d2a448b6115898a916ad9cba9722d3e60800245a01dad0f48ad4ebfc759154d5768c322a7d1c4dd645289e9098c8a1a593e6b9141c706f67227f8d6d85644f584514ec898dadc3069128e01b2c3223ca969b1a4473d2f4e2c88d958bb4f910e2182e47221420bf242441f9285904881d22132491038d8c7d921eb9488bb643ce67a1b84878df7e26c90f1126667f21e111197ce43a4e6049ec872e1e54a490e1efc2d5321b6cac6f6e4364de0d1d486854cd74f90cfe4400eb219e1fab7fa42fcee44b7485b037624390b512eb8072167956741a42cea63bdb485302202be90a4462ac3721468deb0a64286ee9171484f93e2c0290962960075211d3638a7e4222ebaf2548420e8f9a790837175e4f20f218d539241e3e25f6748382ac1c1f906d237cea720c5fb72aba4150ad66fec828e816ae6904f3392e3f209b32a381641023d8af0481d30c5f969035d91d7c5206076ce3ee40b76d2cab4812ea0381f9021c880c7d2043071209a402fb6d39e480595a5057900b28ee749200f18ae0e6401a44553f4801fe11ab38fffd3c7ddd1ffed33ed223fe04eee7647fba6ad0bb8ff5d32567d1fd651d50f63f9977ac34c7ecfc3297b8fd5179378b1fa98fdbf423f393ae916c7e4c2a791d8fbec3b0d471f7cddb214e3eeda66cda47dbf41ab2f8fb73c4ad1d1f6737f42b23eb2812369c7d50db16f18fa7c6df2631f422e5dc0a3e7f26405b47c904b81c58f91f8cb33d1f1eeea964a3e376dc08047c4b8fef248f781d08d951ee35101e3e3db71af5dbc7b5461584b8f6322601371ebc2fbf7523d6d63f1d5c7ac6008f9c8f5015dc1611e8ab4270923d0facb2a2c7a0214aaeb8f3e7ec80011e75f758d6e3ce07c5ce247991dc6fbe8f27270471f1e3f2e163ea3c636b566fc7885bfa5378f0fd7341471e0b28bf2c23c106d74e4c78139671b1
  | _ => 0
private def halfCodePage (i : ℕ) := match i/8 with
  | 0 => halfCodePage0 (i%8)
  | 1 => halfCodePage1 (i%8)
  | 2 => halfCodePage2 (i%8)
  | 3 => halfCodePage3 (i%8)
  | 4 => halfCodePage4 (i%8)
  | 5 => halfCodePage5 (i%8)
  | 6 => halfCodePage6 (i%8)
  | 7 => halfCodePage7 (i%8)
  | _ => 0
private def halfCode (i : ℕ) := (halfCodePage (i/128) >>> (43*(i%128))) % 2^43

private def half (i : ℕ) := 10*halfCode i+5
private def res (i : ℕ) := if i < 8192 then half i else 10^14-half (16383-i)
private def binInfoPage0 : ℕ → ℕ
  | 0 => 0x3026202fb3902ef6202ec1802e15802dd2002d92202d33002ce2902cb1902c62802c03002b74802b13002a84b02a041029b28029629029318028b42028439027f29027931027618027318026f21026743025f41025553024e3a024071023651022f38022458022020021652021129020d2202092002033001fc3901fa1001ef5a01e74001dd5001d82801cf4801ca2801c52a01c12201be1901ba2001b52901af3001a83801a329019951019142018a3901814a017c2a017820017421016e31016358015c39015251014d2a014448013e30013a21013529013121012e1801273b012510012029011f0801183a011421010c4101063101022000f85100f23300eb3900e81900e42100e30800e01a00da3100d43100d11800c84900bf4900b83800b51900ae3800a640009e4100935b008f20008838008421007d38007730007320006e2800654b006120005d20005921005428004c41004539004310003c39003918003238002d29002922002618001d49001b10001341000e2800073a00003a
  | 1 => 0x5ea2105e43105e02105df0805db2105d91005d61905d22005cc3205c25105b85105b32a05ae2a05a83005a041059d1a059541059218058c30058821058231057c30057631056e41056832056518055c4a055061054d1805463a053f38053c18053918053049052b29052818052422052118051c2905153a050b5105043a04ff2804fb2004fa0804f24204e94904e42904da5104d52904cd4104c92104bf5004b64a04b41004ab4904a248049851049329048e2804854a047f3104764a047032046938046619046128045a39045810045610044f39044839043d58043828043611042f3904293104233104166a04103104093904033103fd3203f82903f13803ec2803e82003e42003da5403cf5803cb2003c43903bd3903b82803b51803b21803ad2903a92103a048039c20039821039042038b2a038531037f31037d10037b10037340036f20036839036231035d28035a19035529035120034e19034831034139033848033518032e3b032832032232031f19031e08031739031320030e2b
  | 2 => 0x8bb3108b43808b11808aa3808a529089f31089b20089439088e32088738088321087d30087a19087242086a41086718086608086318085f2008583808542108495a08404b08393a083429083022082a30082529081e39081739081321080f2008074308003807fc2107f82007f23107ee2007e92807e42a07dc4007d91807d33107cf2007cc1807c34907bd3207b92007b42807ae3407a54807a218079c3107991807961a078b59078720078419077c43077440076a52076620075f38075c1907534a07485a074518073f30073d10073730073418072e30072929072618072129071a38071431070b4a07043906f76a06f13206ec2906ec0006e63006df3906dd1106d92006d23906c85106c23006bc3006b82006b42206b11a06a659069e40069a20069908069331068b41068720068321067c3a067a10067339067018066d1806663a066220066010065b28065818065230064e2006492906404a063a33063338062f2206293106204806174a060f41060a2906005105fa3105f33905ee28
  | 3 => 0xb95310b91210b91000b8b310b81520b7d200b74490b70210b6b280b6b000b66280b62220b60100b5b290b59100b57100b51310b49410b40480b3d190b36380b2d490b25400b20280b19380b15220b0e3a0b09280b04290b01190afe190af9280af04a0aec220ae8200ae3290add320ad6380ad1280acd210ac82a0ac4210abf290ab8390ab2300aae200aa6410aa1290a984a0a90400a874a0a84190a80210a7c210a70610a6a300a66200a61280a5d200a5c080a59190a523a0a4d290a49200a44290a41190a37530a32280a30100a28410a232a0a1f200a18380a11380a0b300a072209ff4109fb2009f53109ef3109ea2909e43109df2909d83809d42009cc4209c44209c11809bf1009be0809b92809b33109a950099e5a099d08099161098d2209892009842809811a097848097231096e21096642096128095848095231094d29094829094139093c2909382009313a092b31092530091f31091c1809153809112009075408fd5408f44808ed3808e54208d96008d23908c47008c118
  | 4 => 0xe47280e43210e3b400e36280e2e410e23580e20180e1a320e15290e12180e0d280e09220e04280e01180dff110df6490df3180def210deb210de7200de0390ddb280dd43a0dca530dc6200dbe430db7390db2280daf180da8390d9f490d9b210d96290d8d490d88280d87080d7f400d7d110d7b110d77210d6b610d63400d5a4a0d54310d4b490d43430d3b410d37210d33200d2d320d2b100d27210d1f410d14580d11180d0a390d06200d02200d00100cf6520cef380ce9310ce8080ce4200cda520cd7180cd4190cd0210ccc210cca100cc5280cbf320cb9310cb7100cb2290cad280caa180ca7190ca5110ca0280c993a0c942a0c8d380c8b110c86280c80310c7c200c75380c70280c69390c61420c5e180c5b190c55320c51210c4b310c49110c423c0c3f180c3c180c353a0c2c4a0c25390c1c490c15390c10290c0d190c07310c022b0bfc300bf9180bf5200bed410be8280bdf480bda290bd4300bcf290bca2a0bc6200bbb590bba080bb5290bae390bac100ba7290ba03a0b9b28
  | 5 => 0x111f50111b22111628111220110b3a11072111032111001910fe1010f73910f41810ee3110eb1810e43a10df2810d64b10d22010cd2910ca1810c43210ba5010b62010b31910ae2910ab1810a62a109d4a109639109318108e29108b19108532107e39107830107041106b2a106530106121105b31105439105118104d21104921104332103e29103928103330102e28102830102139101849101230100f19100b201009101006180fff390ff7410fef410fec180fe2520fda410fd5290fce3a0fca220fc4310fc1180fbd200fb2590fae200fa6420f9f3a0f96490f93190f8b410f86290f81290f7c290f753a0f6d400f663a0f63180f59520f55200f51210f4c2b0f40620f3c200f32510f26610f1f390f17420f17000f15100f08680f04210efc410ef2530eea430ee5280edc490ed6300ed2200ecb380ec6280ec3190eba4a0eb1490eac280ea8210ea4210e9e310e9a200e96210e91290e8e180e88320e84210e80220e774a0e6f400e67400e63200e60190e5c200e553a0e52180e4c31
  | 6 => 0x13be0813b83013b61013b31a13b11113a75113a038139a32139719139131138d20138731138229137d2913782a13732913701913655b135e38135929135520134e38134642134221133c31133820132f48132b22132628132030131f08131a29131718131229130c3313082013023312fd2912f92012f23a12ea4012e62012df3912de0812da2012d24012ce2212c54812be3812bd0812b63a12b41012ad3812ab1112a341129f20129b2112962a128e42128b18128249127c32127630127128126b30126248125949125331124e28124549123f30123e08123b1912343b123118123008122d1812263a122221121a4112171812132012095312061911fe4111f92811f42811f21011ed2911ea1811e33a11dc3b11d82011d13911ca3b11c71811c51111c02a11bc2211b34a11b11011a94111a61811a221119e20119c11119918119521119218118a42118432117959117429116d38116829116328115e29115a20115719115132114b30114629114129113b31113910113142112e1a112929
  | 7 => 0x169521169120168f10168550167d42167921167711167418166f2a166b2216624a165852165518165121164943164331163e28163a21163432163118162f10162931162521161e38161738160e4b16054815fe3815f64115f41015ef2915ee0815ea2015de6215d92915d33215ce2915c64115c12915b65a15af3815aa2915a81015a232159c30159729159038158b2a158818158708158418157a5215752815667a155c52155821154e52154b19154910153c68153821153420152861152231151d28151541151028150e1015083015051815002a14f93914ee5c14ea2014e52a14df3014d74114cf4114cb2114c81914c32a14bf2214b26914aa4014a52914a028149a3014933a148e2914892a148428147e31147739147038146b2a146249145c31145539144f31144b21144910144429143f29143932143428143020142e10142c10142441142308141f22141d10141920141711140d5214063913fd4913fb1013f34213ee2813ea2013e71813e41813dc4113d72813cb6013c24813bf19
  | _ => 0
private def binInfoPage1 : ℕ → ℕ
  | 0 => 0x195b08195531195028194e10194831193e50193c11193539193311192f22192740192321191a48191051190b2919043819002118fb2818fa0818ee6318e83118e51918dd4218da1818d81018cd5a18c82a18bf4918b93118b04818a74818a131189d21189540188e39188738188608188508187f33187c18187820187708186e4a186d0818663b186220185f18185742184f42184a29184810184231183e21183a20183528182e3918273b182228181d28181732181130180f11180c1818063117fe4017fb1817f34117ef2017ea2b17e52817df3217dd1017d63a17d12917c65a17c03217b74a17af4117ab2017a81917a420179d3a179a1a179621179220178c31178631178319177e29177a2017733a177300176a4a176241175e21175928175521174e3a174549173f31173c19173632172e41172a2317271817222a171e22171a2017143317121017094817042916fb4816f24a16ee2016ea2016e14a16d84916d13816c84a16c04216bc2016b44116b30816ae2816a83116a138169940
  | 1 => 0x1c05391c00291bf9391bf7101bee491be1681bdb301bda081bd2421bce201bcb191bc4381bc2101bbc311bbb081bb8181bb0421bac201ba3491b9c391b97291b8d521b88281b82301b7b381b75301b71201b6c281b68201b63291b5e281b5b191b56291b52211b4d281b4a191b45281b3e3a1b38311b313a1b2c281b22511b1c301b16321b11281b0b321b08181aff481afa281af7191af0381aec211ae6331adf381ad83a1ad5181acd411ac5401abe381ab6421aaf381aa6491aa3181a9d311a99221a93311a8f201a8a291a86211a81281a7d201a79211a75211a70291a6f081a6a291a65291a62181a5f191a57411a52291a4d291a49201a43301a3f201a3b211a38181a30401a2b291a25301a1a581a16201a13191a10181a0a301a07191a013119fc2819f63019f03019e74919e41919df2819db2019d81819d23119cc3019c82219c23119bc3019b44019b02119aa3119a718199e48199a21199528199121198c29198538197f31197838197328197110196941196520196310195c3a
  | 2 => 0x1f05191f03101eff201efb211ef6291ef0311eed181ee1621ede181ed5491ed1201ecc291ec8211ebf491eb9301eb42a1eb1181eac291ea4411e9f281e9b201e97211e92281e8e201e892a1e82391e7c311e78201e72301e68511e63291e5f221e5d101e58291e54201e4e311e49281e44291e3e301e36411e33191e2c391e25391e23101e22081e1b3a1e162a1e0e421e0a211e04301e00211dfd181df82a1df5191df1211de9431de6181ddf391ddd101dd9201dd3321dce291dc4521db95a1db5211db0281da8411da0401d98421d91381d8b321d86281d82211d7c321d772a1d703a1d62741d58501d50401d48421d44201d3a511d31491d2b301d22491d1d2a1d15421d0c481d07281d01301cfd211cf44a1ceb481ce6281ce3181cde291cd4501cce331cca211cc6221cbf391cb9331cb4291ca8621ca13a1c9a3b1c97191c8f421c88391c81391c7a391c75281c70291c6d181c66391c612a1c5c291c51591c4c291c44401c3a531c33381c2e281c28311c24201c1d391c14481c0c40
  | 3 => 0x21a22121a108219b31219438218a52218430218020217d18217733217039216c21216821216329215e28215929215239214e21214a20214430213e3021373a213321212c39212630212032211c2021115a210d2021082a21042020fe3020fc1020fb0820f72020f03820ed1820e73020e22820db3820d72120d03a20c84220c51820be3a20bb1820b53020b12120ae1820a92920a144209d21209828208c60208b08208628207d4920792020752020702a206a31206719206132205a3820543120511820494020442a203f28203a28203810203230202d28202731202320201e29201643201129200f1020083a2002302000111ff9381ff6181ff1291fec281fe7281fe1311fda381fd5281fd0291fcb281fc7211fc2281fbf181fba291fb4301fae321fa9281fa2381f9d291f98291f94201f8f291f89311f86181f80301f78411f74211f6d381f65421f61201f5e181f56421f50311f4e101f48321f44211f42111f394b1f35201f2e3b1f28321f22301f1b391f16281f11281f0c281f0821
  | 4 => 0x24a82924a42024a020249b29249531249120248d21248828248231247c31247631247030246651246220245661245319244e2924473a244510244218243d2924382824351a243120242d2124263b242318241951240f5124083b24032823fe2823f83023f04023e74923e03a23db2923d72023d03923c93923c52223b86b23b13923a84823a231239f19239742239229238f18238931238429237a53237528236e38236832236610235e42235359234b42234721233d51233921233619233222232759232039231b28231818230e51230a2023014b22fc2922f72922ef4022e74222e22922d94822d33122cc3922c25122b94922b52022ad4022a351229b42228d73228829228328227d32227828227421226b48226530225d41225541224d41224a19224338223761223039222c2022253b222218222010221842221610220e42220a2122062022012821ff1021f83821f51821f02921ea3221e24021de2121db1821d81821d13921cd2121c73021bf4221ba2821b52921b02921aa3021a620
  | 5 => 0x276028275c20275440274a50274621273c5227372827303827274a272320272018271b2a27162927112a27065e27022026fe2126f83026f32926ed3026e16126dd2126d54026d12226cd2226c92026c42a26bd3826b63926b12926ae1826aa2226a43226a210269c32269918269428268d3a268a18268528267e39267548267310266e2a266830266518265c48265729265418264f29264931264141263a38263718263039262c20262729262228261e20261b19261530260b5126053026021825fd2925f82925f23025ef1825ec1925e82025de5025d83125d32925cb4025c72125c32025bf2025b93025b52025b21925ab3925a53025a121259c29259918259522259029258f08258a29258620257f38257d10257a19257431257021256a32256719256038255c21255728254d50254828253d58253730253039252a31252718251d51251829251329250c3825072825022824fc3024f72924f32024ed3024e92224e14124d75024d03824cd1824c54224c12124b84a24b61124af3824ad10
  | 6 => 0x2a14412a12112a0f182a0b212a062829fe4129f64129f03129e36929df2029da2a29d52829d02929ce1029ca2029c52929bf3029bb2029b62929ae4229aa2029a430299b4929953329912229894129890029861829822229756a297121296e19296a22296240295a40295621294f38294d11294a18294339293e28293641292d4a292449291d39291449290f28290d1029006928fa3028f33928ee2a28ec1028e44128e21128dd2928d82928d61128d03028c93a28c42a28c02028b65028b12928aa3a28a33828a110289b31289342288d32288c08288441288118287c29287820287233286c31286a11286621286319285951285808285329284f20284649284032283841282e53282831282139281f10281741281510280e38280b1828034227fc3827f82027f13927f10027ec2827e82127e04027dc2027d91927cf5127c83827c42127c02027bb2827b72127b41827ae3127a548279f31279b20279720279321279018278842278610278319278018277a32277908277618277031276558
  | 7 => 0x2ce7312ce5102ce0292cdc202cd6302cd4102ccb482cc6282cc2202cbc302cb7282cae482caa212ca5292c9f312c99302c904b2c8a302c88102c81392c7c282c77292c72292c6c302c68212c65182c5c492c54412c4f2a2c4d112c49202c45202c42192c41082c3b302c2c782c27292c20392c19392c18082c14212c10202c0a302c05292c00282bf8412bed582be9212be6182be3192be1112bdc292bd7282bd3202bd1102bce182bc9282bc6182bbf392bbb212bb7212bb4192bae302ba8312ba1382b9a382b94312b8c402b86312b80302b79382b75202b70282b6b282b64392b5e312b58312b52302b49482b41432b3c282b38212b33292b2e282b254a2b1d412b1b112b14392b11182b05632aff322afa292af5282af0282aed182ae8292ae0402adc212ad4412aca532ac8102abf482ab5532ab4082aae302aa7392aa1302a927a2a88512a84212a7a532a79082a77102a75112a6d422a682a2a61392a5e192a573c2a54182a4e312a46402a3e442a37382a31312a2c292a24402a1c41
  | _ => 0
private def binInfoPage2 : ℕ → ℕ
  | 0 => 0x2f7f282f7a292f74322f71192f6c292f68202f62322f5a432f53392f51102f4c292f47282f41302f3a392f34302f31182f2d212f27302f1d512f1a182f14312f11182f0b332f06282f01292f00082efb282ef8182ef3282eeb412ee6282ee5082edd402ed5422ed2192ecc302ec6322ec3182ebd312eb8282eb2322eae222ea8322ea4202ea1192e99412e96182e8f382e8b202e80592e7c212e74412e6c412e6a102e66212e64102e60212e5c212e57282e54182e4f2a2e48382e44212e3f282e3b222e36282e36002e2d4a2e25402e24082e1a502e15292e12182e0d282e09202e04282dfd382dfa1a2df3382dec3a2de7292de4182ddd3a2dd8282dd13a2dd0082dcd182dcb102dc4392dc1192dbc282db8202daf492da9302da4282d9a512d8f592d8c182d86312d82202d7a402d733a2d6e282d6a212d652a2d60292d5b292d55332d50282d4b2a2d4a082d433a2d3f202d36482d32222d2a402d24312d22112d1e202d17392d12282d0c322d05392d00292cfe112cf6412cf4102ced3b
  | 1 => 0x32674a326419325e31325452325020324b28324628324129323942323331322b42322151321d20321829321421321021320b2832053032012231fd2031fa1831f71931f13131ed2131ea1831e52931df3131d64831cf3a31c83931c13831bc2931b63131b22031ac3131a91831a04931a000319b29319629318e4131854a318029317c21317729317131316c29316918316330315f20315b20315819315040314c20314349313d32313828313138312b30312720312038311841311518310d4231016330fb3230f24930ea4230e90830e52030e02930d46130c86030c04030bb2830b43a30ad3930a92030a521309c4c309728308f41308a2930833b307d31307920307238306c32306538306029305841305041304841304139303c28303a10303529302f30302838302329301b4030124a300d283007312fff422ff83a2ff6102ff3182ff0192feb282fe6282fdd4a2fd6392fce412fc9282fc6192fc12a2fbc292fb5392fb1212fad202faa182fa3392f9f212f99312f95232f8d402f8448
  | 2 => 0x350d3135044835021034ff1934fb2134f43834f11834eb3334e34034dd3134d54034ce3834c64034c31934bb4034b43934ae3134a83234a70834a41834a022349e11349830349519349120348f10348931348141347c2934734a346f21346f00346932346239345f18345741345419345020344a3234462234412834384b343519342e38342a20342431341d3834154134102834084234051834021833fe2233f54833f31133ee2933e92833df5233d83933d23133c94933c23933be2033bd0833b73233b32033ae2933a92933a52233a121339c28339441338d3933892133823a337f1933783a337519336e38336c11336539335d42335b11335819335420335020334d19334829334420334021333748333510333310332f20332b21332720332228331948331808331328330d3133063832ff3932fc1832f72832f41832ee3232e64032de4032d92b32d42932d30832ca4a32c71832c32132bd3332b25932aa4232a339329a4a32914a328944328522328311327e2932792a327618327030
  | 3 => 0x37f82a37ef4937ec1937e53837df3137d93137d23837d01137c93937c52037bf3137b17337aa3937a430379d38379c08379a11379620379318378c3937853a377e38377c10377538377029376a31376433375f29375a29375241374d29374828374329373d31373638372c54372158371942370f5037083837023236f75b36ee4a36e92936e33236df2136d83836d32936ce2936c64236c31836bd3136b54136b12036ad2136a351369d31369731369131368b30368341367f2236783836761036722236685036632a365f2036545b364b4b364531364121364008363e10363928363239362a42362621361f3a361930361428360f2936093136042935fc4135f91935f23a35ec3035e44135de3135db1835d62835cf3935ca2835c81035bf4b35bb2035b53135b21835ad2a35a63b35a31835a208359d29359828359230358a4035833a357e28357c10357538356960356520355e39355738355039354b2835462835412a353b32353721353229352b39352530352218351c31351538351310
  | 4 => 0x3ac53a3ac3103abf203ab9323ab1423aab303aa05a3a99383a97103a8e483a88313a81393a7c293a78213a72313a6d2a3a67303a63213a5c383a553a3a51213a4d223a425a3a3a403a32423a2c313a29183a25203a25003a20293a1f083a19303a15203a11213a0b313a034039fb4039f43939ee3039e64139dc5039d53939d12139ca3939c62239bc5139b63239b12939ab3139a72239a320399f21399c18399728399229398e21398a20398621398319397c3a397729397130396b30396721396510395c49395538394f32394c19394631394030393c20393349392a48392528392311391e2839154a391408391308390f2239045938f95938f14138eb3238e34138df2238d93338d52038cc4838cb0838c62938c22038bd2838b92038b42838a95938a331389c3838982138942038876a388229387c32387729387130386a3a386620386220385c3138572838522a384949384429384210383a4138333b382f21382c19382632381d48381b10381531381028380c2038063238022037fd28
  | 5 => 0x3dce4b3dc5493dba593db0513daa313d9e623d98323d913b3d8c2a3d88203d86103d7f393d7a293d73393d6b413d69103d62393d5c303d57293d4d533d44493d3d393d38293d35193d30293d2a313d27193d21303d1a383d12443d0d283d025a3cf9483cf23a3ceb393ce7213ce2293ce1083cdd213cd6393cd1293cca3a3cc3383cbd303cb6393cb2213cad283caa193ca52a3c9f303c9d103c95423c8f303c89303c842b3c81183c80083c793a3c73303c6d303c67313c63213c5c383c56313c52213c4c313c4a103c47193c3f413c39303c33313c2b403c262a3c1a633c16203c11283c0a383c05283c02183bfb393bf4393bee303be7393bdb643bd62a3bce413bca213bc5293bbe383bb5493baf323ba9323ba7103ba4183b9b483b9a083b93383b8e293b87383b7f423b79313b704a3b6b293b63403b59513b50483b4b293b48183b3b693b37213b31313b29423b23313b1b433b13403b0b413b05313b02183afe203afa203af1483aea3a3ae33a3add313adb103ad6293ad4103acc41
  | 6 => 0x3ffd183ff7313fef403fe8383fe3293fdf203fd9313fd7103fd0383fcb293fc5323fc1203fbc293fb8203fb0403fa9383fa6193fa1293f9e183f9a213f8f593f89303f85203f7f303f7b223f73403f6e293f69283f5e5a3f56403f4d493f4b113f46293f3c523f34403f2d393f2a183f24313f20213f1d193f1b103f17213f12293f0d283f03503efc393ef8203ef1393eeb313ee7213ee1333ede183eda213ed9083ecf533ecd103eca183ec5293ebf313eb6483eb2223eaa413ea14a3e96583e8f393e8a283e86203e83183e7c393e74413e6d393e61603e5a393e55283e4c493e4a103e44323e42113e3f193e3b223e33423e2c383e26313e1e403e154a3e0d403e044a3e01183df8483df4203df3083ded303de8283dde523dd738
  | _ => 0
private def binInfoPage (i : ℕ) := match i/8 with
  | 0 => binInfoPage0 (i%8)
  | 1 => binInfoPage1 (i%8)
  | 2 => binInfoPage2 (i%8)
  | _ => 0
private def binInfo (i : ℕ) := (binInfoPage (i/128) >>> (24*(i%128))) % 2^24

private def improve (a g : ℕ) := (g+a/g)/2
private def approx (a : ℕ) :=
  let g := 1 <<< (a.log2/2+1)
  let g := improve a g
  let g := improve a g
  let g := improve a g
  let g := improve a g
  let g := improve a g
  let g := improve a g
  min g (a/g)

private def first (a : ℕ) :=
  let k := approx a
  let r := k%10^14
  let w := binInfo (r >>> 35)
  let j := ((r%2^35)*(w/8%32)) >>> 35
  k/10^14*16384+w/256+(j-w%8)

private abbrev R (s n : ℕ) := scan (row res) s n = true
private theorem rowJoin (s a b : ℕ) (hl : R s a) (hr : R (s+a) b) : R s (a+b) :=
  scan_combine hl hr
private abbrev W (u t p : ℕ) := walk res first u t p = true
theorem wJoin {u t : ℕ} (p : ℕ) (a : W u t (10*p+2)) (b : W u t (10*p+5)) :
    W u (t+1) p := Bool.and_eq_true_iff.mpr ⟨a,b⟩
private theorem sJoin {q m n : ℕ} (check : squareCheck q = true)
    (a : short (q+2*m) (10*m) n = true) (b : short (q+5*m) (10*m) n = true) :
    short q m (n+1) = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨check,a⟩,b⟩
set_option maxRecDepth 10000 in
private theorem r0 : R 0 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r1 : R 1024 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r2 : R 2048 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r3 : R 3072 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r4 : R 4096 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r5 : R 5120 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r6 : R 6144 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r7 : R 7168 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r8 : R 8192 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r9 : R 9216 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r10 : R 10240 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r11 : R 11264 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r12 : R 12288 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r13 : R 13312 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r14 : R 14336 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem r15 : R 15360 1024 := by decide +kernel
set_option maxRecDepth 10000 in
private theorem allRows : R 0 16384 := (rowJoin 0 8192 8192 (rowJoin 0 4096 4096 (rowJoin 0 2048 2048 (rowJoin 0 1024 1024 r0 r1) (rowJoin 2048 1024 1024 r2 r3)) (rowJoin 4096 2048 2048 (rowJoin 4096 1024 1024 r4 r5) (rowJoin 6144 1024 1024 r6 r7))) (rowJoin 8192 4096 4096 (rowJoin 8192 2048 2048 (rowJoin 8192 1024 1024 r8 r9) (rowJoin 10240 1024 1024 r10 r11)) (rowJoin 12288 2048 2048 (rowJoin 12288 1024 1024 r12 r13) (rowJoin 14336 1024 1024 r14 r15))))
private theorem s222225 : short 222225 1000000 8 = true := by decide +kernel
private theorem s522225 : short 522225 1000000 8 = true := by decide +kernel
private theorem s252225 : short 252225 1000000 8 = true := by decide +kernel
private theorem s552225 : short 552225 1000000 8 = true := by decide +kernel
private theorem s225225 : short 225225 1000000 8 = true := by decide +kernel
private theorem s525225 : short 525225 1000000 8 = true := by decide +kernel
private theorem s255225 : short 255225 1000000 8 = true := by decide +kernel
private theorem s555225 : short 555225 1000000 8 = true := by decide +kernel
private theorem s222525 : short 222525 1000000 8 = true := by decide +kernel
private theorem s522525 : short 522525 1000000 8 = true := by decide +kernel
private theorem s252525 : short 252525 1000000 8 = true := by decide +kernel
private theorem s552525 : short 552525 1000000 8 = true := by decide +kernel
private theorem s225525 : short 225525 1000000 8 = true := by decide +kernel
private theorem s525525 : short 525525 1000000 8 = true := by decide +kernel
private theorem s255525 : short 255525 1000000 8 = true := by decide +kernel
private theorem s555525 : short 555525 1000000 8 = true := by decide +kernel
private theorem smallPass : short 25 100 12 = true := (sJoin (q:=25) (m:=100) (by decide +kernel) (sJoin (q:=225) (m:=1000) (by decide +kernel) (sJoin (q:=2225) (m:=10000) (by decide +kernel) (sJoin (q:=22225) (m:=100000) (by decide +kernel) s222225 s522225) (sJoin (q:=52225) (m:=100000) (by decide +kernel) s252225 s552225)) (sJoin (q:=5225) (m:=10000) (by decide +kernel) (sJoin (q:=25225) (m:=100000) (by decide +kernel) s225225 s525225) (sJoin (q:=55225) (m:=100000) (by decide +kernel) s255225 s555225))) (sJoin (q:=525) (m:=1000) (by decide +kernel) (sJoin (q:=2525) (m:=10000) (by decide +kernel) (sJoin (q:=22525) (m:=100000) (by decide +kernel) s222525 s522525) (sJoin (q:=52525) (m:=100000) (by decide +kernel) s252525 s552525)) (sJoin (q:=5525) (m:=10000) (by decide +kernel) (sJoin (q:=25525) (m:=100000) (by decide +kernel) s225525 s525525) (sJoin (q:=55525) (m:=100000) (by decide +kernel) s255525 s555525))))
private theorem w0 : W 14 0 2 := by decide +kernel
private theorem w1 : W 15 0 2 := by decide +kernel
private theorem w2 : W 16 0 2 := by decide +kernel
private theorem w3 : W 17 0 2 := by decide +kernel
private theorem w4 : W 18 0 2 := by decide +kernel
private theorem w5 : W 19 0 2 := by decide +kernel
private theorem w6 : W 20 0 2 := by decide +kernel
private theorem w7 : W 21 0 2 := by decide +kernel
private theorem w8 : W 21 1 2 := by decide +kernel
private theorem w9 : W 22 1 2 := by decide +kernel
private theorem w10 : W 22 2 2 := by decide +kernel
private theorem w11 : W 23 2 2 := by decide +kernel
private theorem w12 : W 23 3 2 := by decide +kernel
private theorem w13 : W 24 3 2 := by decide +kernel
private theorem w14 : W 24 4 2 := by decide +kernel
private theorem w15 : W 25 4 2 := by decide +kernel
private theorem w16 : W 25 5 2 := by decide +kernel
private theorem w17 : W 26 5 2 := by decide +kernel
private theorem w18 : W 26 6 2 := by decide +kernel
private theorem w19 : W 27 6 2 := by decide +kernel
private theorem w20 : W 27 7 2 := by decide +kernel
private theorem w21 : W 28 7 2 := by decide +kernel
private theorem w22 : W 28 8 2 := by decide +kernel
private theorem w23 : W 29 8 2 := by decide +kernel
private theorem w24 : W 29 9 2 := by decide +kernel
private theorem w25 : W 30 9 2 := by decide +kernel
private theorem w26 : W 30 10 2 := by decide +kernel
private theorem w27 : W 31 10 2 := by decide +kernel
private theorem w28 : W 31 10 22 := by decide +kernel
private theorem w29 : W 31 10 25 := by decide +kernel
private theorem v42d2 : W 31 11 2 := (wJoin 2 w28 w29)
private theorem w30 : W 14 0 5 := by decide +kernel
private theorem w31 : W 15 0 5 := by decide +kernel
private theorem w32 : W 16 0 5 := by decide +kernel
private theorem w33 : W 17 0 5 := by decide +kernel
private theorem w34 : W 18 0 5 := by decide +kernel
private theorem w35 : W 19 0 5 := by decide +kernel
private theorem w36 : W 20 0 5 := by decide +kernel
private theorem w37 : W 21 0 5 := by decide +kernel
private theorem w38 : W 21 1 5 := by decide +kernel
private theorem w39 : W 22 1 5 := by decide +kernel
private theorem w40 : W 22 2 5 := by decide +kernel
private theorem w41 : W 23 2 5 := by decide +kernel
private theorem w42 : W 23 3 5 := by decide +kernel
private theorem w43 : W 24 3 5 := by decide +kernel
private theorem w44 : W 24 4 5 := by decide +kernel
private theorem w45 : W 25 4 5 := by decide +kernel
private theorem w46 : W 25 5 5 := by decide +kernel
private theorem w47 : W 26 5 5 := by decide +kernel
private theorem w48 : W 26 6 5 := by decide +kernel
private theorem w49 : W 27 6 5 := by decide +kernel
private theorem w50 : W 27 7 5 := by decide +kernel
private theorem w51 : W 28 7 5 := by decide +kernel
private theorem w52 : W 28 8 5 := by decide +kernel
private theorem w53 : W 29 8 5 := by decide +kernel
private theorem w54 : W 29 9 5 := by decide +kernel
private theorem w55 : W 30 9 5 := by decide +kernel
private theorem w56 : W 30 10 5 := by decide +kernel
private theorem w57 : W 31 10 5 := by decide +kernel
private theorem w58 : W 31 10 52 := by decide +kernel
private theorem w59 : W 31 10 55 := by decide +kernel
private theorem v42d5 : W 31 11 5 := (wJoin 5 w58 w59)

/-- Computation for the squares with 44 to 54 digits and leading digit 2.
The modulus, the ordered root table, and the lower range are already verified. -/
def H1 : Prop := ∀ L : Fin 54, 43 ≤ L.val →
  walk res first (L.val-depth L.val) (depth L.val) 2 = true

/-- Computation for the squares with 44 to 54 digits and leading digit 5. -/
def H2 : Prop := ∀ L : Fin 54, 43 ≤ L.val →
  walk res first (L.val-depth L.val) (depth L.val) 5 = true

theorem main : H1 → H2 → OMA.R_oeis_a016069_R1_H1_R1.H2 := by
  intro largeTwo largeFive
  apply classification res first (fun i hi => scan_spec allRows (Nat.zero_le i) hi) smallPass
  intro L lo p hp
  have hi := L.isLt
  rcases L with ⟨L,hL⟩
  change 14 ≤ L at lo
  change L < 54 at hi
  change walk res first (L-depth L) (depth L) p = true
  rcases (show p=2 ∨ p=5 by simpa using hp) with rfl | rfl
  · by_cases long : 43 ≤ L
    · exact largeTwo ⟨L,hL⟩ long
    have cap : L ≤ 42 := by omega
    interval_cases L
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w0
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w1
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w2
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w3
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w4
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w5
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w6
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w7
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w8
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w9
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w10
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w11
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w12
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w13
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w14
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w15
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w16
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w17
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w18
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w19
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w20
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w21
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w22
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w23
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w24
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w25
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w26
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w27
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using v42d2
  · by_cases long : 43 ≤ L
    · exact largeFive ⟨L,hL⟩ long
    have cap : L ≤ 42 := by omega
    interval_cases L
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w30
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w31
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w32
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w33
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w34
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w35
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w36
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w37
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w38
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w39
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w40
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w41
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w42
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w43
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w44
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w45
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w46
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w47
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w48
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w49
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w50
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w51
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w52
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w53
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w54
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w55
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w56
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using w57
    · simpa only [W,depth,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceSub] using v42d5
end OMA.R_oeis_a016069_R1_H1_R1_H2_R1
