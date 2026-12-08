import OMAReductions.R_mo_195557_R1
import Mathlib

/-!
# Proof of `mo-195557.R1.H1`

For any radius `r > 0`, we construct a `finiteByZ` group `G` with a symmetric 4-element
generating set `S` whose Cayley ball `ball S r` has girth strictly greater than `2 * r + 1`,
so that `finiteR S 1 s r = 1` for every `s ∈ S`.

1. **Sanov ping-pong**: The integer matrices `A = !![1, 2; 0, 1]` and `B = !![1, 0; 2, 1]`
   in `SL(2, ℤ)` act on four disjoint cones `C 0, C 1, C 2, C 3 ⊆ ℤ × ℤ` (all disjoint from
   `{(1, 0), (0, 1)}`), showing every nonempty reduced word `w` in `{A, A⁻¹, B, B⁻¹}` evaluates
   to a matrix `≠ 1` with entries bounded in absolute value by `3 ^ w.length`.
2. **Modular reduction**: Choosing `M = 2 * 3 ^ (2 * r + 1) + 2`, reducing `A, B` modulo `M`
   in `F = SL(2, ZMod M)` preserves non-identity of all nonempty reduced words of length
   `≤ 2 * r + 1`.
3. **Finite-by-ℤ group**: Taking `G = Subgroup.closure {(A mod M, 1), (B mod M, 0)} ≤ F × Multiplicative ℤ`
   with `S = {gA, gA⁻¹, gB, gB⁻¹}` gives `marking S`, `S.card = 4`, and `finiteByZ G`.
4. **Cut bound**: Every `x ∈ ball S r` has a unique reduced word `w(x)` of length `≤ r`.
   For each `s ∈ S`, the cut `Cut = {x ∈ ball S r | w(x) starts with s}` is crossed inside
   `ball S r` solely by the edge `(1, s)`. Summing `net f` over `Cut` forces `f (1, s) = 1`,
   hence `energy f ≥ 1`, while the single-edge unit flow has energy `1`.
-/

namespace OMA.P_mo_195557_R1_H1

open OMA.S_mo_195557 OMA.R_mo_195557_R1

/-- Inverse letter on the 4-letter alphabet `{0: A, 1: A⁻¹, 2: B, 3: B⁻¹}`. -/
private def invLetter : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

private lemma invLetter_invLetter (a : Fin 4) : invLetter (invLetter a) = a := by
  fin_cases a <;> rfl

/-- Reduced words over `Fin 4`: no adjacent inverse letters. -/
private def IsReduced : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≠ invLetter a ∧ IsReduced (b :: rest)

private lemma isReduced_tail {a : Fin 4} {w : List (Fin 4)} (h : IsReduced (a :: w)) :
    IsReduced w := by
  cases w with
  | nil => trivial
  | cons b rest => exact h.2

/-- Reverse-invert a word over `Fin 4`. -/
private def invWord (w : List (Fin 4)) : List (Fin 4) :=
  (w.map invLetter).reverse

private lemma invWord_length (w : List (Fin 4)) : (invWord w).length = w.length := by
  simp [invWord]

/-- Prepend a letter while canceling an adjacent inverse pair. -/
private def reduceCons (a : Fin 4) : List (Fin 4) → List (Fin 4)
  | [] => [a]
  | b :: rest => if b = invLetter a then rest else a :: b :: rest

private lemma reduceCons_isReduced (a : Fin 4) {w : List (Fin 4)} (hw : IsReduced w) :
    IsReduced (reduceCons a w) := by
  cases w with
  | nil => trivial
  | cons b rest =>
    dsimp [reduceCons]
    split_ifs with h
    · exact isReduced_tail hw
    · exact ⟨h, hw⟩

private lemma reduceCons_length_le (a : Fin 4) (w : List (Fin 4)) :
    (reduceCons a w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [reduceCons]
  | cons b rest =>
    dsimp [reduceCons]
    split_ifs
    · show rest.length ≤ rest.length + 1 + 1; omega
    · exact le_rfl

/-- Free reduction of a word over `Fin 4`. -/
private def reduceWord : List (Fin 4) → List (Fin 4)
  | [] => []
  | a :: rest => reduceCons a (reduceWord rest)

private lemma reduceWord_isReduced (w : List (Fin 4)) : IsReduced (reduceWord w) := by
  induction w with
  | nil => trivial
  | cons a rest ih => exact reduceCons_isReduced a ih

private lemma reduceWord_length_le (w : List (Fin 4)) : (reduceWord w).length ≤ w.length := by
  induction w with
  | nil => simp [reduceWord]
  | cons a rest ih =>
    dsimp [reduceWord]
    exact (reduceCons_length_le a _).trans (by omega)

private lemma reduceWord_of_isReduced {w : List (Fin 4)} (hw : IsReduced w) :
    reduceWord w = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have h1 : reduceWord (b :: tail) = b :: tail := ih hw.2
      change reduceCons a (reduceWord (b :: tail)) = a :: b :: tail
      rw [h1]
      dsimp [reduceCons]
      rw [if_neg hw.1]

/-- Integer Sanov matrices for the 4 letters. -/
private def letterMatZ : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![1, 2; 0, 1]
  | 1 => !![1, -2; 0, 1]
  | 2 => !![1, 0; 2, 1]
  | 3 => !![1, 0; -2, 1]

private def evalZ : List (Fin 4) → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | a :: rest => letterMatZ a * evalZ rest

private lemma letterMatZ_mul_inv (a : Fin 4) : letterMatZ a * letterMatZ (invLetter a) = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

private lemma evalZ_append (u v : List (Fin 4)) : evalZ (u ++ v) = evalZ u * evalZ v := by
  induction u with
  | nil => simp [evalZ]
  | cons a rest ih => simp [evalZ, ih, Matrix.mul_assoc]

/-- Ping-pong cones in `ℤ × ℤ`. -/
private def inCone (a : Fin 4) (p : ℤ × ℤ) : Prop :=
  match a with
  | 0 => |p.2| < |p.1| ∧ 0 < p.1 * p.2
  | 1 => |p.2| < |p.1| ∧ p.1 * p.2 < 0
  | 2 => |p.1| < |p.2| ∧ 0 < p.1 * p.2
  | 3 => |p.1| < |p.2| ∧ p.1 * p.2 < 0

private def actZ (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * p.1 + M 0 1 * p.2, M 1 0 * p.1 + M 1 1 * p.2)

private lemma actZ_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) :
    actZ (M * N) p = actZ M (actZ N p) := by
  simp only [actZ, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  constructor <;> ring

private lemma actZ_letter_cone {a b : Fin 4} (hne : b ≠ invLetter a) {p : ℤ × ℤ} (hp : inCone b p) :
    inCone a (actZ (letterMatZ a) p) := by
  rcases p with ⟨x, y⟩
  have hxy_abs : ∀ u v : ℤ, |u| < |v| → u ^ 2 < v ^ 2 := fun u v h => by
    rw [← sq_abs u, ← sq_abs v]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have hsq_lt : ∀ u v : ℤ, u ^ 2 < v ^ 2 → |u| < |v| := fun u v h => by
    rw [← sq_abs u, ← sq_abs v] at h
    nlinarith [abs_nonneg u, abs_nonneg v]
  fin_cases a <;> fin_cases b
  all_goals try exact absurd rfl hne
  -- (0, 0): A on C 0
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · have h1 := hxy_abs y x hp.1; nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
    · nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
  -- (0, 2): A on C 2
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · have h1 := hxy_abs x y hp.1; nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
    · nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
  -- (0, 3): A on C 3
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    have h1 := hxy_abs x y hp.1
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  -- (1, 1): A⁻¹ on C 1
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · have h1 := hxy_abs y x hp.1; nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
    · nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
  -- (1, 2): A⁻¹ on C 2
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    have h1 := hxy_abs x y hp.1
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
  -- (1, 3): A⁻¹ on C 3
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · have h1 := hxy_abs x y hp.1; nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
    · nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
  -- (2, 0): B on C 0
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · have h1 := hxy_abs y x hp.1; nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
    · nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
  -- (2, 1): B on C 1
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    have h1 := hxy_abs y x hp.1
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  -- (2, 2): B on C 2
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · have h1 := hxy_abs x y hp.1; nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
    · nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
  -- (3, 0): B⁻¹ on C 0
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    have h1 := hxy_abs y x hp.1
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
  -- (3, 1): B⁻¹ on C 1
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · have h1 := hxy_abs y x hp.1; nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
    · nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
  -- (3, 3): B⁻¹ on C 3
  · simp only [inCone, actZ, letterMatZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hp ⊢
    refine ⟨hsq_lt _ _ ?_, ?_⟩
    · have h1 := hxy_abs x y hp.1; nlinarith [hp.2, sq_nonneg x, sq_nonneg y]
    · nlinarith [hp.2, sq_nonneg x, sq_nonneg y]

/-- Every nonempty reduced word evaluates to a non-identity matrix in `SL(2, ℤ)`. -/
private lemma evalZ_ne_one_of_isReduced :
    ∀ {a : Fin 4} {rest : List (Fin 4)}, IsReduced (a :: rest) →
      ∃ p : ℤ × ℤ, p.1 * p.2 = 0 ∧ inCone a (actZ (evalZ (a :: rest)) p) := by
  intro a rest
  induction rest generalizing a with
  | nil =>
    intro _
    fin_cases a
    · exact ⟨(0, 1), by norm_num, by simp [inCone, actZ, evalZ, letterMatZ]⟩
    · exact ⟨(0, 1), by norm_num, by simp [inCone, actZ, evalZ, letterMatZ]⟩
    · exact ⟨(1, 0), by norm_num, by simp [inCone, actZ, evalZ, letterMatZ]⟩
    · exact ⟨(1, 0), by norm_num, by simp [inCone, actZ, evalZ, letterMatZ]⟩
  | cons b tail ih =>
    intro hred
    obtain ⟨p, hp0, hpcone⟩ := ih hred.2
    refine ⟨p, hp0, ?_⟩
    change inCone a (actZ (letterMatZ a * evalZ (b :: tail)) p)
    rw [actZ_mul]
    exact actZ_letter_cone hred.1 hpcone

private lemma evalZ_ne_one {w : List (Fin 4)} (hw : IsReduced w) (hne : w ≠ []) :
    evalZ w ≠ 1 := by
  cases w with
  | nil => exact absurd rfl hne
  | cons a rest =>
    obtain ⟨p, hp0, hpcone⟩ := evalZ_ne_one_of_isReduced hw
    intro h1
    rw [h1] at hpcone
    have hact1 : actZ (1 : Matrix (Fin 2) (Fin 2) ℤ) p = p := by
      rcases p with ⟨x, y⟩; simp [actZ]
    rw [hact1] at hpcone
    fin_cases a <;> simp only [inCone] at hpcone <;> omega

/-- Entry bound: every entry of `evalZ w` has absolute value at most `3 ^ w.length`. -/
private lemma evalZ_entry_bound :
    ∀ (w : List (Fin 4)) (i j : Fin 2), |evalZ w i j| ≤ (3 : ℤ) ^ w.length
  | [], i, j => by fin_cases i <;> fin_cases j <;> decide
  | a :: rest, i, j => by
    have ih := evalZ_entry_bound rest
    have hrow : |letterMatZ a i 0| + |letterMatZ a i 1| ≤ 3 := by
      fin_cases a <;> fin_cases i <;> decide
    have hmul : evalZ (a :: rest) i j =
        letterMatZ a i 0 * evalZ rest 0 j + letterMatZ a i 1 * evalZ rest 1 j := by
      simp [evalZ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, List.length_cons, pow_succ']
    calc |letterMatZ a i 0 * evalZ rest 0 j + letterMatZ a i 1 * evalZ rest 1 j|
        ≤ |letterMatZ a i 0 * evalZ rest 0 j| + |letterMatZ a i 1 * evalZ rest 1 j| := abs_add_le _ _
      _ = |letterMatZ a i 0| * |evalZ rest 0 j| + |letterMatZ a i 1| * |evalZ rest 1 j| := by
          rw [abs_mul, abs_mul]
      _ ≤ |letterMatZ a i 0| * 3 ^ rest.length + |letterMatZ a i 1| * 3 ^ rest.length := by
          gcongr
          · exact ih 0 j
          · exact ih 1 j
      _ = (|letterMatZ a i 0| + |letterMatZ a i 1|) * 3 ^ rest.length := by ring
      _ ≤ 3 * 3 ^ rest.length := by gcongr

/-- Reduction modulo `M` in `SL(2, ZMod M)`. -/
private def letterSL (M : ℕ) (a : Fin 4) : Matrix.SpecialLinearGroup (Fin 2) (ZMod M) :=
  ⟨(letterMatZ a).map (Int.castRingHom (ZMod M)), by
    change ((Int.castRingHom (ZMod M)).mapMatrix (letterMatZ a)).det = 1
    rw [← RingHom.map_det]
    have hdet : (letterMatZ a).det = 1 := by fin_cases a <;> decide
    rw [hdet, map_one]⟩

private lemma letterSL_inv (M : ℕ) (a : Fin 4) : (letterSL M a)⁻¹ = letterSL M (invLetter a) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change ((letterMatZ a).map (Int.castRingHom (ZMod M))) *
      ((letterMatZ (invLetter a)).map (Int.castRingHom (ZMod M))) = 1
  rw [← Matrix.map_mul, letterMatZ_mul_inv,
    Matrix.map_one (Int.castRingHom (ZMod M)) (map_zero _) (map_one _)]

/-- In any group `G` with 4-letter generators `g : Fin 4 → G` (`g (invLetter a) = (g a)⁻¹`),
evaluate a word by product. -/
private def evalG {G : Type} [Group G] (g : Fin 4 → G) : List (Fin 4) → G
  | [] => 1
  | a :: rest => g a * evalG g rest

private lemma evalG_append {G : Type} [Group G] (g : Fin 4 → G) (u v : List (Fin 4)) :
    evalG g (u ++ v) = evalG g u * evalG g v := by
  induction u with
  | nil => simp [evalG]
  | cons a rest ih => simp [evalG, ih, mul_assoc]

private lemma evalG_invWord {G : Type} [Group G] (g : Fin 4 → G)
    (hinv : ∀ a, g (invLetter a) = (g a)⁻¹) (w : List (Fin 4)) :
    evalG g (invWord w) = (evalG g w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalG]
  | cons a rest ih =>
    simp only [invWord, List.map_cons, List.reverse_cons, evalG_append, evalG, mul_one, mul_inv_rev]
    rw [← invWord, ih, hinv a]

private lemma evalG_reduceCons {G : Type} [Group G] (g : Fin 4 → G)
    (hinv : ∀ a, g (invLetter a) = (g a)⁻¹) (a : Fin 4) (w : List (Fin 4)) :
    evalG g (reduceCons a w) = g a * evalG g w := by
  cases w with
  | nil => simp [reduceCons, evalG]
  | cons b rest =>
    dsimp [reduceCons]
    split_ifs with h
    · subst h; simp [evalG, hinv a, ← mul_assoc]
    · rfl

private lemma evalG_reduceWord {G : Type} [Group G] (g : Fin 4 → G)
    (hinv : ∀ a, g (invLetter a) = (g a)⁻¹) (w : List (Fin 4)) :
    evalG g (reduceWord w) = evalG g w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    dsimp [reduceWord, evalG]
    rw [evalG_reduceCons g hinv a, ih]

/-- Every element of `ball S k` is represented by a reduced word of length `≤ k`. -/
private lemma mem_ball_iff_exists_reduced {G : Type} [Group G] (g : Fin 4 → G)
    (hinv : ∀ a, g (invLetter a) = (g a)⁻¹) :
    let S : Finset G := by classical exact Finset.univ.image g
    ∀ (k : ℕ) (x : G), x ∈ ball S k →
      ∃ w : List (Fin 4), IsReduced w ∧ w.length ≤ k ∧ evalG g w = x := by
  classical
  intro S k
  induction k with
  | zero =>
    intro x hx
    have hx1 : x = 1 := by simpa [ball] using hx
    exact ⟨[], trivial, le_rfl, hx1.symm⟩
  | succ k ih =>
    intro x hx
    change x ∈ ball S k ∪ (ball S k).biUnion (fun y => S.image (y * ·)) at hx
    rcases Finset.mem_union.mp hx with hleft | hright
    · obtain ⟨w, hred, hlen, hev⟩ := ih x hleft
      exact ⟨w, hred, by omega, hev⟩
    · obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hright
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hxy
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨w, _, hlen, rfl⟩ := ih y hy
      refine ⟨reduceWord (w ++ [a]), reduceWord_isReduced _, ?_, ?_⟩
      · exact (reduceWord_length_le _).trans (by simp; omega)
      · rw [evalG_reduceWord g hinv, evalG_append, evalG, evalG, mul_one]

/-- Appending a letter to a reduced word and reducing either pops the last letter or appends it. -/
private lemma reduceWord_append_singleton_head {w : List (Fin 4)} (hw : IsReduced w) (a : Fin 4) :
    (w = [] ∧ reduceWord (w ++ [a]) = [a]) ∨
    (w = [invLetter a] ∧ reduceWord (w ++ [a]) = []) ∨
    (∃ h : Fin 4, w.head? = some h ∧ (reduceWord (w ++ [a])).head? = some h) := by
  cases w with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons b rest =>
    cases rest with
    | nil =>
      by_cases hba : b = invLetter a
      · right; left
        subst hba
        refine ⟨rfl, ?_⟩
        simp [reduceWord, reduceCons, invLetter_invLetter]
      · right; right
        refine ⟨b, rfl, ?_⟩
        have hab : a ≠ invLetter b := fun h => hba (by rw [h, invLetter_invLetter])
        simp [reduceWord, reduceCons, hab]
    | cons c tail =>
      right; right
      refine ⟨b, rfl, ?_⟩
      -- Since c :: tail is nonempty, reduceWord ((b :: c :: tail) ++ [a]) starts with b
      -- Wait: what if reduceWord ((c :: tail) ++ [a]) is empty or starts with invLetter b?
      -- It CANNOT be empty or start with invLetter b because c :: tail is reduced with c ≠ invLetter b!
      have hsub : ∀ (u : List (Fin 4)), IsReduced u → u ≠ [] →
          (reduceWord (u ++ [a]) = [] ∧ u = [invLetter a]) ∨
          (∃ h, u.head? = some h ∧ (reduceWord (u ++ [a])).head? = some h) := by
        intro u
        induction u with
        | nil => intro _ hne; exact absurd rfl hne
        | cons x xs ihu =>
          intro hred _
          cases xs with
          | nil =>
            by_cases hxa : x = invLetter a
            · left; subst hxa; exact ⟨by simp [reduceWord, reduceCons, invLetter_invLetter], rfl⟩
            · right
              have hax : a ≠ invLetter x := fun h => hxa (by rw [h, invLetter_invLetter])
              exact ⟨x, rfl, by simp [reduceWord, reduceCons, hax]⟩
          | cons y ys =>
            rcases ihu hred.2 (List.cons_ne_nil y ys) with ⟨hempty, hy⟩ | ⟨h, hy_h, hred_h⟩
            · -- y :: ys = [invLetter a], so reduceWord ((y :: ys) ++ [a]) = []
              right
              refine ⟨x, rfl, ?_⟩
              change (reduceCons x (reduceWord ((y :: ys) ++ [a]))).head? = some x
              rw [hempty]; rfl
            · -- reduceWord ((y :: ys) ++ [a]) starts with h = y ≠ invLetter x!
              have hhy : h = y := Option.some.inj hy_h.symm
              rw [hhy] at hred_h
              cases hred_eq : reduceWord ((y :: ys) ++ [a]) with
              | nil => rw [hred_eq] at hred_h; simp at hred_h
              | cons z zs =>
                rw [hred_eq] at hred_h
                have hzy : z = y := Option.some.inj hred_h
                rw [hzy] at hred_eq
                right
                refine ⟨x, rfl, ?_⟩
                change (reduceCons x (reduceWord ((y :: ys) ++ [a]))).head? = some x
                rw [hred_eq]
                dsimp [reduceCons]
                rw [if_neg hred.1]
                rfl
      rcases hsub (c :: tail) hw.2 (List.cons_ne_nil c tail) with ⟨hempty, _⟩ | ⟨h, hc_h, hred_h⟩
      · change (reduceCons b (reduceWord ((c :: tail) ++ [a]))).head? = some b
        rw [hempty]; rfl
      · have hhc : h = c := Option.some.inj hc_h.symm
        rw [hhc] at hred_h
        cases hred_eq : reduceWord ((c :: tail) ++ [a]) with
        | nil => rw [hred_eq] at hred_h; simp at hred_h
        | cons z zs =>
          rw [hred_eq] at hred_h
          have hzc : z = c := Option.some.inj hred_h
          rw [hzc] at hred_eq
          change (reduceCons b (reduceWord ((c :: tail) ++ [a]))).head? = some b
          rw [hred_eq]
          dsimp [reduceCons]
          rw [if_neg hw.1]
          rfl

private lemma isReduced_append {l1 l2 : List (Fin 4)} (h1 : IsReduced l1) (h2 : IsReduced l2)
    (hjoin : ∀ a b, l1.getLast? = some a → l2.head? = some b → b ≠ invLetter a) :
    IsReduced (l1 ++ l2) := by
  induction l1 with
  | nil => exact h2
  | cons d ds ihd =>
    cases ds with
    | nil =>
      cases l2 with
      | nil => trivial
      | cons e es => exact ⟨hjoin d e rfl rfl, h2⟩
    | cons e es =>
      exact ⟨h1.1, ihd h1.2 (fun a b ha hb => hjoin a b (by simpa using ha) hb)⟩

private lemma isReduced_invWord : ∀ {l : List (Fin 4)}, IsReduced l → IsReduced (invWord l) := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons d ds ihd =>
    intro hl
    simp only [invWord, List.map_cons, List.reverse_cons]
    apply isReduced_append (ihd (isReduced_tail hl)) (by trivial : IsReduced [invLetter d])
    intro a b ha hb
    have hb' : b = invLetter d := Option.some.inj hb.symm
    subst hb'
    cases ds with
    | nil => simp [invWord] at ha
    | cons e es =>
      simp only [invWord, List.map_cons, List.reverse_cons,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
      have ha' : a = invLetter e := Option.some.inj ha.symm
      subst ha'
      rw [invLetter_invLetter]
      intro hde
      exact hl.1 hde.symm

private lemma isReduced_of_append_singleton {l : List (Fin 4)} {c : Fin 4}
    (h : IsReduced (l ++ [c])) : IsReduced l := by
  induction l with
  | nil => trivial
  | cons d ds ihd =>
    cases ds with
    | nil => trivial
    | cons e es => exact ⟨h.1, ihd h.2⟩

private lemma reduceCons_cancel (d : Fin 4) {l : List (Fin 4)} (hl : IsReduced l) :
    reduceCons d (reduceCons (invLetter d) l) = l := by
  cases l with
  | nil => simp [reduceCons]
  | cons e es =>
    by_cases h1 : e = d
    · rw [h1] at hl ⊢
      have hstep : reduceCons (invLetter d) (d :: es) = es := by
        simp [reduceCons, invLetter_invLetter]
      rw [hstep]
      cases es with
      | nil => rfl
      | cons f fs => simp [reduceCons, hl.1]
    · have h1' : e ≠ invLetter (invLetter d) := by rwa [invLetter_invLetter]
      have hstep : reduceCons (invLetter d) (e :: es) = invLetter d :: e :: es := by
        simp [reduceCons, h1']
      rw [hstep]
      simp [reduceCons]

private lemma reduceWord_cancel_mid (l1 l2 : List (Fin 4)) (p : Fin 4) :
    reduceWord (l1 ++ p :: invLetter p :: l2) = reduceWord (l1 ++ l2) := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, reduceWord]
    exact reduceCons_cancel p (reduceWord_isReduced l2)
  | cons d ds ihd =>
    simp only [List.cons_append, reduceWord, ihd]

/-- If two reduced words satisfy `reduceWord (u ++ invWord v) = []`, then `u = v`. -/
private lemma eq_of_reduceWord_append_invWord_eq_nil {u v : List (Fin 4)}
    (hu : IsReduced u) (hv : IsReduced v) (h0 : reduceWord (u ++ invWord v) = []) : u = v := by
  have aux : ∀ n : ℕ, ∀ x y : List (Fin 4), x.length + y.length ≤ n →
      IsReduced x → IsReduced y → reduceWord (x ++ invWord y) = [] → x = y := by
    intro n
    induction n with
    | zero =>
      intro x y hle _ _ _
      have hx : x = [] := List.length_eq_zero_iff.mp (by omega)
      have hy : y = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hx, hy]
    | succ n ihn =>
      intro x y hle hrx hry h0'
      cases hx_rev : x.reverse with
      | nil =>
        have hx0 : x = [] := List.reverse_eq_nil_iff.mp hx_rev
        subst hx0
        simp only [List.nil_append] at h0'
        rw [reduceWord_of_isReduced (isReduced_invWord hry)] at h0'
        have hlen0 : y.length = 0 := by rw [← invWord_length y, h0']; rfl
        exact (List.length_eq_zero_iff.mp hlen0).symm
      | cons p ps =>
        cases hy_rev : y.reverse with
        | nil =>
          have hy0 : y = [] := List.reverse_eq_nil_iff.mp hy_rev
          subst hy0
          simp only [invWord, List.map_nil, List.reverse_nil, List.append_nil] at h0'
          rw [reduceWord_of_isReduced hrx] at h0'
          rw [h0'] at hx_rev; simp at hx_rev
        | cons q qs =>
          have hx_eq : x = ps.reverse ++ [p] := by
            have := congrArg List.reverse hx_rev; simpa using this
          have hy_eq : y = qs.reverse ++ [q] := by
            have := congrArg List.reverse hy_rev; simpa using this
          have hiy : invWord y = invLetter q :: invWord qs.reverse := by
            rw [hy_eq]; simp [invWord]
          by_cases hpq : p = q
          · subst hpq
            have hrx' : IsReduced ps.reverse := isReduced_of_append_singleton (hx_eq ▸ hrx)
            have hry' : IsReduced qs.reverse := isReduced_of_append_singleton (hy_eq ▸ hry)
            have h0'' : reduceWord (ps.reverse ++ invWord qs.reverse) = [] := by
              rw [hx_eq, hiy, List.append_assoc, List.singleton_append] at h0'
              rwa [reduceWord_cancel_mid] at h0'
            have hlen' : ps.reverse.length + qs.reverse.length ≤ n := by
              rw [hx_eq, hy_eq] at hle; simp at hle ⊢; omega
            have heq_rev := ihn ps.reverse qs.reverse hlen' hrx' hry' h0''
            rw [hx_eq, hy_eq, heq_rev]
          · exfalso
            have hred_xy : IsReduced (x ++ invWord y) := by
              apply isReduced_append hrx (isReduced_invWord hry)
              intro a' b' ha' hb'
              rw [hx_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha'
              rw [hiy] at hb'
              have ha'' : a' = p := Option.some.inj ha'.symm
              have hb'' : b' = invLetter q := Option.some.inj hb'.symm
              subst ha''; subst hb''
              intro heq_inv
              exact hpq (by rw [← invLetter_invLetter a', ← invLetter_invLetter q, heq_inv])
            rw [reduceWord_of_isReduced hred_xy, hx_eq] at h0'
            simp at h0'
  exact aux (u.length + v.length) u v le_rfl hu hv h0

private lemma ball_zero_eq {G : Type} [Group G] (S : Finset G) : ball S 0 = {1} := rfl

private lemma mem_ball_succ {G : Type} [Group G] (S : Finset G) (k : ℕ) (x : G) :
    x ∈ ball S (k + 1) ↔ x ∈ ball S k ∨ ∃ z ∈ ball S k, ∃ s ∈ S, z * s = x := by
  classical
  change x ∈ ball S k ∪ (ball S k).biUnion (fun z => S.image (z * ·)) ↔ _
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]

private lemma ball_succ_eq {G : Type} [Group G] [DecidableEq G] (S : Finset G) (k : ℕ) :
    ball S (k + 1) = ball S k ∪ (ball S k).biUnion (fun z => S.image (z * ·)) := by
  ext x
  rw [mem_ball_succ]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]

private lemma ball_mul {G : Type} [Group G] (S : Finset G) :
    ∀ {x y : G} {k l : ℕ}, x ∈ ball S k → y ∈ ball S l → x * y ∈ ball S (k + l) := by
  classical
  intro x y k l hx hy
  induction l generalizing y with
  | zero =>
    have hy1 : y = 1 := by simpa [ball_zero_eq] using hy
    subst hy1; simpa using hx
  | succ l ihl =>
    rw [ball_succ_eq] at hy
    rw [Nat.add_succ, ball_succ_eq]
    rcases Finset.mem_union.mp hy with hy' | hy'
    · exact Finset.mem_union_left _ (ihl hy')
    · obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.mp hy'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hyz
      rw [← mul_assoc]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x * z, ihl hz,
        Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩)

private lemma ball_inv {G : Type} [Group G] {S : Finset G} (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∀ (m : ℕ) (u : G), u ∈ ball S m → u⁻¹ ∈ ball S m := by
  classical
  intro m
  induction m with
  | zero =>
    intro u hu
    have hu1 : u = 1 := by simpa [ball_zero_eq] using hu
    subst hu1; simp [ball_zero_eq]
  | succ m ihm =>
    intro u hu
    rw [ball_succ_eq] at hu
    rcases Finset.mem_union.mp hu with hu' | hu'
    · rw [ball_succ_eq]; exact Finset.mem_union_left _ (ihm u hu')
    · obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp hu'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp huw
      rw [mul_inv_rev]
      have hs1 : s⁻¹ ∈ ball S 1 := by
        rw [ball_succ_eq]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨1, by simp [ball_zero_eq],
          Finset.mem_image.mpr ⟨s⁻¹, hS_sym s hs, one_mul _⟩⟩)
      have h1 := ball_mul S hs1 (ihm w hw)
      rwa [Nat.add_comm] at h1

/-- Tree cut bound: if no nonempty reduced word of length `≤ 2 * r + 1` in `g` evaluates to `1`,
then `finiteR S 1 s r = 1` for every `s ∈ S = univ.image g`. -/
private lemma finiteR_eq_one_of_girth {G : Type} [Group G] {r : ℕ} (hr : 0 < r)
    (g : Fin 4 → G) (hg_inv : ∀ a, g (invLetter a) = (g a)⁻¹)
    (hgirth : ∀ w : List (Fin 4), IsReduced w → w ≠ [] → w.length ≤ 2 * r + 1 → evalG g w ≠ 1) :
    let S : Finset G := by classical exact Finset.univ.image g
    ∀ s ∈ S, finiteR S 1 s r = 1 := by
  classical
  intro S s hs
  have h1_notMem : (1 : G) ∉ S := by
    intro h1
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h1
    exact hgirth [a] trivial (List.cons_ne_nil _ _) (by simp) (by simpa [evalG] using ha)
  have hS_sym : ∀ t ∈ S, t⁻¹ ∈ S := by
    intro t ht
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨invLetter a, Finset.mem_univ _, hg_inv a⟩
  have huniq : ∀ w1 w2 : List (Fin 4), IsReduced w1 → IsReduced w2 →
      w1.length + w2.length ≤ 2 * r + 1 → evalG g w1 = evalG g w2 → w1 = w2 := by
    intro w1 w2 hr1 hr2 hlen_sum heq
    have hred_empty : reduceWord (w1 ++ invWord w2) = [] := by
      by_contra hne
      have hlen : (reduceWord (w1 ++ invWord w2)).length ≤ 2 * r + 1 :=
        (reduceWord_length_le _).trans (by simp [invWord_length]; omega)
      have hev : evalG g (reduceWord (w1 ++ invWord w2)) = 1 := by
        rw [evalG_reduceWord g hg_inv, evalG_append, evalG_invWord g hg_inv, heq, mul_inv_cancel]
      exact hgirth _ (reduceWord_isReduced _) hne hlen hev
    exact eq_of_reduceWord_append_invWord_eq_nil hr1 hr2 hred_empty
  obtain ⟨a_s, -, rfl⟩ := Finset.mem_image.mp hs
  have hs1_ne : g a_s ≠ 1 := fun h => h1_notMem (h ▸ hs)
  let wordOf : G → List (Fin 4) := fun x =>
    if hx : x ∈ ball S r then Classical.choose (mem_ball_iff_exists_reduced g hg_inv r x hx) else []
  have hword_spec : ∀ x ∈ ball S r, IsReduced (wordOf x) ∧ (wordOf x).length ≤ r ∧
      evalG g (wordOf x) = x := by
    intro x hx
    simp only [wordOf, dif_pos hx]
    exact Classical.choose_spec (mem_ball_iff_exists_reduced g hg_inv r x hx)
  have hword_eq : ∀ x ∈ ball S r, ∀ w : List (Fin 4), IsReduced w → w.length ≤ r →
      evalG g w = x → wordOf x = w := by
    intro x hx w hred hlen hev
    have hsp := hword_spec x hx
    exact huniq (wordOf x) w hsp.1 hred (by omega) (hsp.2.2.trans hev.symm)
  have h1_ball : (1 : G) ∈ ball S r := by
    have h0 : (1 : G) ∈ ball S 0 := by simp [ball_zero_eq]
    exact OMA.R_mo_195557_R1.nested S (Nat.zero_le r) h0
  have hs_ball : g a_s ∈ ball S r := by
    have h1 : g a_s ∈ ball S 1 := by
      rw [ball_succ_eq]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨1, by simp [ball_zero_eq],
        Finset.mem_image.mpr ⟨g a_s, hs, one_mul _⟩⟩)
    exact OMA.R_mo_195557_R1.nested S hr h1
  have hword_one : wordOf 1 = [] := hword_eq 1 h1_ball [] trivial (Nat.zero_le r) rfl
  have hword_s : wordOf (g a_s) = [a_s] :=
    hword_eq (g a_s) hs_ball [a_s] trivial hr (by simp [evalG])
  let f0 : Current G := Finsupp.single (1, g a_s) (1 : ℝ) + Finsupp.single (g a_s, 1) (-1 : ℝ)
  have hf0_apply : ∀ u v : G, f0 (u, v) =
      (if (u, v) = (1, g a_s) then (1 : ℝ) else 0) + (if (u, v) = (g a_s, 1) then (-1 : ℝ) else 0) := by
    intro u v
    simp only [f0, Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have hf0_sub : f0.support ⊆ {(1, g a_s), (g a_s, 1)} :=
    (Finsupp.support_add).trans (Finset.union_subset
      (Finsupp.support_single_subset.trans (by simp))
      (Finsupp.support_single_subset.trans (by simp)))
  have hpair_ne : ((1 : G), g a_s) ≠ (g a_s, 1) := fun h => hs1_ne (Prod.mk.inj h).1.symm
  have hf0_unit : unitFlow S 1 (g a_s) f0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      rw [hf0_apply, hf0_apply]
      by_cases h1 : (u, v) = (1, g a_s)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        simp [hs1_ne, hs1_ne.symm]
      · by_cases h2 : (u, v) = (g a_s, 1)
        · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          simp [hs1_ne, hs1_ne.symm]
        · have h1' : (v, u) ≠ (1, g a_s) := fun h => h2 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          have h2' : (v, u) ≠ (g a_s, 1) := fun h => h1 (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          simp [h1, h2, h1', h2']
    · intro e he
      have he' := hf0_sub he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl
      · simpa using hs
      · simpa using hS_sym (g a_s) hs
    · intro v
      unfold net
      rw [Finsupp.sum_of_support_subset f0 hf0_sub _ (fun _ _ => by simp)]
      rw [Finset.sum_pair hpair_ne, hf0_apply, hf0_apply]
      simp [hpair_ne, hpair_ne.symm]
      by_cases hv1 : v = 1
      · subst hv1; simp [hs1_ne, hs1_ne.symm]
      · by_cases hvs : v = g a_s
        · subst hvs; simp [hs1_ne, hs1_ne.symm]
        · simp [hv1, hvs, Ne.symm hv1, Ne.symm hvs]
  have hf0_fits : fits f0 (ball S r) := by
    intro e he
    have he' := hf0_sub he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact ⟨h1_ball, hs_ball⟩
    · exact ⟨hs_ball, h1_ball⟩
  have hf0_energy : energy f0 = 1 := by
    unfold energy
    rw [Finsupp.sum_of_support_subset f0 hf0_sub _ (fun _ _ => by simp)]
    rw [Finset.sum_pair hpair_ne, hf0_apply, hf0_apply]
    simp [hpair_ne, hpair_ne.symm]
  have h1_mem : (1 : ℝ) ∈ energies S 1 (g a_s) (fun f => fits f (ball S r)) :=
    ⟨f0, hf0_unit, hf0_fits, hf0_energy⟩
  let Cut : Finset G := (ball S r).filter (fun x => (wordOf x).head? = some a_s)
  have h1_notCut : (1 : G) ∉ Cut := by simp [Cut, hword_one]
  have hs_Cut : g a_s ∈ Cut := by simp [Cut, hs_ball, hword_s]
  have hcut_edge : ∀ u v : G, u ∈ ball S r → v ∈ ball S r → u⁻¹ * v ∈ S →
      u ∈ Cut → v ∉ Cut → u = g a_s ∧ v = 1 := by
    intro u v hu hv huv huC hvC
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp huv
    have hv_eq : v = u * g t := by rw [ht, mul_inv_cancel_left]
    have hu_sp := hword_spec u hu
    have hv_sp := hword_spec v hv
    have hred_v : reduceWord (wordOf u ++ [t]) = wordOf v := by
      have hev1 : evalG g (reduceWord (wordOf u ++ [t])) = v := by
        rw [evalG_reduceWord g hg_inv, evalG_append, hu_sp.2.2, evalG, evalG, mul_one, hv_eq]
      have hlen1 : (reduceWord (wordOf u ++ [t])).length ≤ r + 1 :=
        (reduceWord_length_le _).trans (by simp; omega)
      exact huniq (reduceWord (wordOf u ++ [t])) (wordOf v) (reduceWord_isReduced _) hv_sp.1
        (by omega) (hev1.trans hv_sp.2.2.symm)
    have hu_head : (wordOf u).head? = some a_s := (Finset.mem_filter.mp huC).2
    have hv_nhead : (wordOf v).head? ≠ some a_s := fun h => hvC (Finset.mem_filter.mpr ⟨hv, h⟩)
    rcases reduceWord_append_singleton_head hu_sp.1 t with ⟨hnil, _⟩ | ⟨hsing, hremp⟩ | ⟨h, hh1, hh2⟩
    · rw [hnil] at hu_head; simp at hu_head
    · rw [hsing] at hu_head
      have hta : invLetter t = a_s := Option.some.inj hu_head
      rw [hred_v] at hremp
      exact ⟨by rw [← hu_sp.2.2, hsing, hta]; simp [evalG], by rw [← hv_sp.2.2, hremp]; rfl⟩
    · have hha : h = a_s := Option.some.inj (hh1.symm.trans hu_head)
      rw [hred_v, hha] at hh2
      exact absurd hh2 hv_nhead
  have hlb : ∀ t ∈ energies S 1 (g a_s) (fun f => fits f (ball S r)), (1 : ℝ) ≤ t := by
    rintro _ ⟨f, huf, hfit, rfl⟩
    rcases huf with ⟨hanti, hsupp, hnet⟩
    have hsum_net : ∑ v ∈ Cut, net f v = (-1 : ℝ) := by
      have h1 : ∑ v ∈ Cut, net f v =
          ∑ v ∈ Cut, ((if v = 1 then (1 : ℝ) else 0) - (if v = g a_s then 1 else 0)) :=
        Finset.sum_congr rfl fun v _ => hnet v
      rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_neg h1_notCut, if_pos hs_Cut]
      norm_num
    have hsum_cut : ∑ v ∈ Cut, net f v = f (g a_s, 1) := by
      have h1 : ∑ v ∈ Cut, net f v = ∑ e ∈ f.support, if e.1 ∈ Cut then f e else 0 := by
        unfold net
        trans ∑ v ∈ Cut, ∑ e ∈ f.support, if e.1 = v then f e else 0
        · refine Finset.sum_congr rfl fun v _ => rfl
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_ite_eq]
      rw [h1]
      let E := f.support
      have hsplit : ∑ e ∈ E, (if e.1 ∈ Cut then f e else 0) =
          (∑ e ∈ E, if e.1 ∈ Cut ∧ e.2 ∈ Cut then f e else 0) +
          (∑ e ∈ E, if e.1 ∈ Cut ∧ e.2 ∉ Cut then f e else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h1 : e.1 ∈ Cut <;> by_cases h2 : e.2 ∈ Cut <;> simp [h1, h2]
      rw [hsplit]
      have hint0 : ∑ e ∈ E, (if e.1 ∈ Cut ∧ e.2 ∈ Cut then f e else 0) = 0 := by
        have hswap_mem : ∀ e ∈ E, (e.2, e.1) ∈ E := by
          intro e he
          rw [Finsupp.mem_support_iff] at he ⊢
          rw [hanti e.2 e.1]
          exact neg_ne_zero.mpr he
        have hneg : ∑ e ∈ E, (if e.1 ∈ Cut ∧ e.2 ∈ Cut then f e else 0) =
            -(∑ e ∈ E, if e.1 ∈ Cut ∧ e.2 ∈ Cut then f e else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun e _ => (e.2, e.1)) hswap_mem
            (fun e1 _ e2 _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
            (fun e he => ⟨(e.2, e.1), hswap_mem e he, rfl⟩) (fun e _ => ?_)
          by_cases h : e.1 ∈ Cut ∧ e.2 ∈ Cut
          · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hanti e.2 e.1, neg_neg]
          · have h' : ¬ (e.2 ∈ Cut ∧ e.1 ∈ Cut) := fun ⟨a, b⟩ => h ⟨b, a⟩
            rw [if_neg h, if_neg h', neg_zero]
        linarith
      rw [hint0, zero_add]
      by_cases hmem_e : (g a_s, (1 : G)) ∈ E
      · rw [Finset.sum_eq_single (g a_s, (1 : G))]
        · rw [if_pos ⟨hs_Cut, h1_notCut⟩]
        · intro e he hne
          rw [if_neg]
          rintro ⟨h1C, h2nC⟩
          have hfit_e := hfit e he
          have hsupp_e := hsupp e he
          have ⟨hu, hv⟩ := hcut_edge e.1 e.2 hfit_e.1 hfit_e.2 hsupp_e h1C h2nC
          exact hne (Prod.ext hu hv)
        · intro hnot; exact absurd hmem_e hnot
      · have hf0_val : f (g a_s, 1) = 0 := Finsupp.notMem_support_iff.mp hmem_e
        rw [hf0_val]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [if_neg]
        rintro ⟨h1C, h2nC⟩
        have hfit_e := hfit e he
        have hsupp_e := hsupp e he
        have ⟨hu, hv⟩ := hcut_edge e.1 e.2 hfit_e.1 hfit_e.2 hsupp_e h1C h2nC
        have heq : e = (g a_s, (1 : G)) := Prod.ext hu hv
        exact hmem_e (heq ▸ he)
    have hfs1 : f (g a_s, 1) = -1 := hsum_cut.symm.trans hsum_net
    have hf1s : f (1, g a_s) = 1 := by rw [hanti 1 (g a_s), hfs1, neg_neg]
    unfold energy
    have hmem1 : ((1 : G), g a_s) ∈ f.support := Finsupp.mem_support_iff.mpr (by rw [hf1s]; norm_num)
    have hmem2 : (g a_s, (1 : G)) ∈ f.support := Finsupp.mem_support_iff.mpr (by rw [hfs1]; norm_num)
    have hsub : ({((1 : G), g a_s), (g a_s, (1 : G))} : Finset (G × G)) ⊆ f.support := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hmem1
      · exact hmem2
    have hge : (2 : ℝ) ≤ f.sum (fun _ i => i ^ 2) := by
      calc (2 : ℝ) = f (1, g a_s) ^ 2 + f (g a_s, 1) ^ 2 := by rw [hf1s, hfs1]; norm_num
        _ = ∑ e ∈ ({((1 : G), g a_s), (g a_s, (1 : G))} : Finset (G × G)), (f e) ^ 2 := by
            rw [Finset.sum_pair hpair_ne]
        _ ≤ ∑ e ∈ f.support, (f e) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        _ = f.sum (fun _ i => i ^ 2) := rfl
    linarith
  exact le_antisymm (csInf_le (OMA.R_mo_195557_R1.bounded S 1 (g a_s) _) h1_mem)
    (le_csInf ⟨1, h1_mem⟩ hlb)

/-- Parameterized construction with opaque modulus `M` to avoid unfolding `2 * 3^L + 2`. -/
private lemma proof_H1_of_M (r M : ℕ) [NeZero M] (hr : 0 < r)
    (hM : 2 * 3 ^ (2 * r + 1) + 2 ≤ M) :
    ∃ (G : Type) (_ : Group G) (S : Finset G),
      marking S ∧ S.card = 4 ∧ finiteByZ G ∧ ∀ s ∈ S, finiteR S 1 s r = 1 := by
  classical
  let L : ℕ := 2 * r + 1
  let F := Matrix.SpecialLinearGroup (Fin 2) (ZMod M)
  let a0 : F := letterSL M 0
  let b0 : F := letterSL M 2
  let genA : F × Multiplicative ℤ := (a0, Multiplicative.ofAdd (1 : ℤ))
  let genB : F × Multiplicative ℤ := (b0, Multiplicative.ofAdd (0 : ℤ))
  let H : Subgroup (F × Multiplicative ℤ) := Subgroup.closure ({genA, genB} : Set (F × Multiplicative ℤ))
  let G : Type := H
  have hmemA : genA ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hmemB : genB ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let gA : G := ⟨genA, hmemA⟩
  let gB : G := ⟨genB, hmemB⟩
  let g : Fin 4 → G
    | 0 => gA
    | 1 => gA⁻¹
    | 2 => gB
    | 3 => gB⁻¹
  have hg_inv : ∀ a : Fin 4, g (invLetter a) = (g a)⁻¹ := by
    intro a
    fin_cases a
    · rfl
    · exact (inv_inv gA).symm
    · rfl
    · exact (inv_inv gB).symm
  -- Projection of g a to SL(2, ZMod M) is letterSL M a
  have hg_fst : ∀ a : Fin 4, (g a).1.1 = letterSL M a := by
    intro a
    fin_cases a
    · rfl
    · change a0⁻¹ = letterSL M 1; exact letterSL_inv M 0
    · rfl
    · change b0⁻¹ = letterSL M 3; exact letterSL_inv M 2
  have heval_fst : ∀ w : List (Fin 4), ((evalG g w).1.1 : Matrix (Fin 2) (Fin 2) (ZMod M)) =
      (evalZ w).map (Int.castRingHom (ZMod M)) := by
    intro w
    induction w with
    | nil =>
      change (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = (1 : Matrix (Fin 2) (Fin 2) ℤ).map _
      rw [Matrix.map_one (Int.castRingHom (ZMod M)) (map_zero _) (map_one _)]
    | cons a rest ih =>
      change ((g a).1.1 : Matrix (Fin 2) (Fin 2) (ZMod M)) * ((evalG g rest).1.1 : Matrix (Fin 2) (Fin 2) (ZMod M)) = _
      rw [hg_fst a, ih]
      change ((letterMatZ a).map (Int.castRingHom (ZMod M))) *
        ((evalZ rest).map (Int.castRingHom (ZMod M))) =
        (letterMatZ a * evalZ rest).map (Int.castRingHom (ZMod M))
      rw [Matrix.map_mul]
  -- Key girth property: no nonempty reduced word of length ≤ L evaluates to 1 in G
  have hgirth : ∀ w : List (Fin 4), IsReduced w → w ≠ [] → w.length ≤ L → evalG g w ≠ 1 := by
    intro w hred hne hlen heq1
    have hmap1 : (evalZ w).map (Int.castRingHom (ZMod M)) = 1 := by
      have h1 := congrArg (fun x : G => (x.1.1 : Matrix (Fin 2) (Fin 2) (ZMod M))) heq1
      rwa [heval_fst w] at h1
    apply evalZ_ne_one hred hne
    ext i j
    have hij := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod M) => N i j) hmap1
    simp only [Matrix.map_apply, Int.coe_castRingHom] at hij
    have hdiff0 : ((evalZ w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod M) = 0 := by
      rw [Int.cast_sub, hij]
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hdvd : (M : ℤ) ∣ evalZ w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hdiff0
    have hbd1 : |evalZ w i j| ≤ (3 : ℤ) ^ L :=
      (evalZ_entry_bound w i j).trans (pow_le_pow_right₀ (by norm_num) hlen)
    have hbd2 : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hbd : |evalZ w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| < (M : ℤ) := by
      have h1 : |evalZ w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤
          |evalZ w i j| + |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := abs_sub _ _
      have hM_int : 2 * (3 : ℤ) ^ L + 2 ≤ (M : ℤ) := by
        exact_mod_cast hM
      have h3pos : (1 : ℤ) ≤ (3 : ℤ) ^ L := one_le_pow₀ (by norm_num)
      linarith
    have hzero : evalZ w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j = 0 := by
      rcases hdvd with ⟨q, hq⟩
      have habs : |q| * (M : ℤ) < (M : ℤ) := by
        rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg M), mul_comm] at hbd
        exact hbd
      have hq0 : q = 0 := by
        by_contra hqne
        have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        have hMpos : (0 : ℤ) < (M : ℤ) := by
          have : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
          exact_mod_cast this
        nlinarith
      rw [hq, hq0, mul_zero]
    linarith
  let S : Finset G := Finset.univ.image g
  -- g is injective (since g a ≠ g b for a ≠ b via girth ≥ 2)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hred : IsReduced [a, invLetter b] := by
      refine ⟨?_, trivial⟩
      intro h
      exact hne (by rw [← invLetter_invLetter a, ← h, invLetter_invLetter])
    have hev : evalG g [a, invLetter b] = 1 := by
      simp only [evalG, hg_inv, hab, mul_one]
      exact mul_inv_cancel (g b)
    exact hgirth [a, invLetter b] hred (List.cons_ne_nil _ _) (by dsimp [L]; omega) hev
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have h1_notMem : (1 : G) ∉ S := by
    intro h1
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h1
    exact hgirth [a] trivial (List.cons_ne_nil _ _) (by dsimp [L]; omega) (by simpa [evalG] using ha)
  have hS_sym : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_image.mpr ⟨invLetter a, Finset.mem_univ _, hg_inv a⟩
  have hS_gen : ∀ x : G, ∃ k : ℕ, x ∈ ball S k := by
    intro x
    rcases x with ⟨y, hy⟩
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · refine ⟨1, ?_⟩
        rw [ball_succ_eq]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨1, by simp [ball_zero_eq],
          Finset.mem_image.mpr ⟨g 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩, one_mul _⟩⟩)
      · refine ⟨1, ?_⟩
        rw [ball_succ_eq]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨1, by simp [ball_zero_eq],
          Finset.mem_image.mpr ⟨g 2, Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩, one_mul _⟩⟩)
    | one =>
      refine ⟨0, ?_⟩
      rw [ball_zero_eq]
      exact Finset.mem_singleton.mpr rfl
    | mul z1 z2 hz1 hz2 ih1 ih2 =>
      obtain ⟨k1, hk1⟩ := ih1
      obtain ⟨k2, hk2⟩ := ih2
      exact ⟨k1 + k2, ball_mul S hk1 hk2⟩
    | inv z hz ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k, ball_inv hS_sym k ⟨z, hz⟩ hk⟩
  have hmark : marking S := ⟨h1_notMem, hS_sym, hS_gen⟩
  have hfinZ : finiteByZ G := by
    let φ : G →* Multiplicative ℤ := (MonoidHom.snd F (Multiplicative ℤ)).comp H.subtype
    refine ⟨φ, ?_, ?_⟩
    · intro z
      refine ⟨gA ^ (Multiplicative.toAdd z), ?_⟩
      rw [map_zpow]
      change (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd z) = z
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    · have hinj : Function.Injective (fun x : φ.ker => x.1.1.1) := by
        intro x y hxy
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact hxy
        · have hx : x.1.1.2 = 1 := x.2
          have hy : y.1.1.2 = 1 := y.2
          exact hx.trans hy.symm
      have : Finite φ.ker := Finite.of_injective _ hinj
      exact Set.toFinite _
  refine ⟨G, inferInstance, S, hmark, hScard, hfinZ, ?_⟩
  have hres := finiteR_eq_one_of_girth hr g hg_inv hgirth
  have hSeq : S = @Finset.image (Fin 4) G (Classical.decEq G) g Finset.univ := by
    ext x; simp [S]
  rw [hSeq]
  exact hres

/-- Main theorem: for every `r > 0`, construct a `finiteByZ` group with `S.card = 4`
and `finiteR S 1 s r = 1` for every `s ∈ S`. -/
theorem proof_H1 : OMA.R_mo_195557_R1.H1 := by
  intro r hr
  let M : ℕ := 2 * 3 ^ (2 * r + 1) + 2
  have : NeZero M := ⟨by dsimp [M]; omega⟩
  exact proof_H1_of_M r M hr le_rfl

end OMA.P_mo_195557_R1_H1

theorem OMA.solution : OMA.R_mo_195557_R1.H1 :=
  OMA.P_mo_195557_R1_H1.proof_H1
