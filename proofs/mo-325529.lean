import OMAStatements.S_mo_325529
import Mathlib

open OMA.S_mo_325529

theorem c325_stp (k a b x y c d : ℤ) (h : a * y - b * x = 1) (h1 : c = a + k * x)
    (h2 : d = b + k * y) : TorusDehnStep k (a, b) (c, d) := by
  subst h1 h2
  refine ⟨(x, y), Or.inl h, ?_⟩
  show (_, _) = (a + k * (a * y - b * x) * x, b + k * (a * y - b * x) * y)
  rw [h, mul_one]

theorem c325_inv {X Y : Type} (r : X → X → Prop) (f : X → Y) (hr : ∀ a b, r a b → f b = f a)
    {a b : X} (h : Relation.ReflTransGen r a b) : f b = f a := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [hr _ _ hs, ih]

theorem c325_bez (a b : ℤ) (hg : Int.gcd a b = 1) :
    a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
  have h := Int.gcd_eq_gcd_ab a b
  rw [hg] at h
  exact_mod_cast h.symm

theorem c325_key1 : ∀ n : ℕ, ∀ a b c d : ℤ, a * d - b * c = 1 → -(n : ℤ) ≤ d → d ≤ n →
    Relation.ReflTransGen (TorusDehnStep 1) (c, d) (1, 0) := by
  intro n
  induction n with
  | zero =>
    intro a b c d h h1 h2
    have hd : d = 0 := by omega
    subst hd
    have hc : c * (-b) = 1 := by linear_combination h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hc with hc1 | hc1
    · subst hc1
      exact Relation.ReflTransGen.refl
    · subst hc1
      exact Relation.ReflTransGen.head
        (c325_stp 1 (-1) 0 1 (-1) 0 (-1) (by norm_num) (by norm_num) (by norm_num))
        (Relation.ReflTransGen.single
          (c325_stp 1 0 (-1) 1 1 1 0 (by norm_num) (by norm_num) (by norm_num)))
  | succ n ih =>
    intro a b c d h h1 h2
    by_cases hd : -(n : ℤ) ≤ d ∧ d ≤ n
    · exact ih a b c d h hd.1 hd.2
    · have hd0 : d ≠ 0 := by omega
      have hr0 : 0 ≤ b % d := Int.emod_nonneg b hd0
      have hr1 : b % d < |d| := Int.emod_lt_abs b hd0
      have hdiv : d * (b / d) + b % d = b := Int.mul_ediv_add_emod b d
      have habs : |d| ≤ (n : ℤ) + 1 := by
        have h3 := abs_le.mpr ⟨h1, h2⟩
        push_cast at h3
        exact h3
      have hr2 : b % d ≤ n := Int.lt_add_one_iff.mp (lt_of_lt_of_le hr1 habs)
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
      have st : TorusDehnStep 1 (c, d) (c * (b / d) - a, d * (b / d) - b) :=
        c325_stp 1 c d (c * (b / d) - a - c) (d * (b / d) - b - d) _ _
          (by linear_combination h) (by ring) (by ring)
      exact Relation.ReflTransGen.head st
        (ih c d (c * (b / d) - a) (d * (b / d) - b) (by linear_combination h)
          (by linarith) (by linarith))

theorem c325_p1 (α : ℤ × ℤ) (hg : Int.gcd α.1 α.2 = 1) :
    Relation.ReflTransGen (TorusDehnStep 1) α (1, 0) := by
  obtain ⟨a, b⟩ := α
  have hb := c325_bez a b hg
  have st : TorusDehnStep 1 (a, b) (-Int.gcdB a b, Int.gcdA a b) :=
    c325_stp 1 a b (-Int.gcdB a b - a) (Int.gcdA a b - b) _ _
      (by linear_combination hb) (by ring) (by ring)
  exact Relation.ReflTransGen.head st
    (c325_key1 (Int.gcdA a b).natAbs a b (-Int.gcdB a b) (Int.gcdA a b)
      (by linear_combination hb) (by omega) (by omega))

theorem c325_fwd (a b x y c d : ℤ) (h : a * y - b * x = 1) (h1 : c = a + 2 * x)
    (h2 : d = b + 2 * y) : Relation.ReflTransGen (TorusDehnStep 2) (a, b) (c, d) :=
  Relation.ReflTransGen.single (c325_stp 2 a b x y c d h h1 h2)

theorem c325_neg (a b x y c d : ℤ) (h : a * y - b * x = 1) (h1 : c = -a) (h2 : d = -b) :
    Relation.ReflTransGen (TorusDehnStep 2) (a, b) (c, d) :=
  Relation.ReflTransGen.head (c325_stp 2 a b x y (a + 2 * x) (b + 2 * y) h rfl rfl)
    (Relation.ReflTransGen.single
      (c325_stp 2 (a + 2 * x) (b + 2 * y) (-a - x) (-b - y) c d (by linear_combination h)
        (by rw [h1]; ring) (by rw [h2]; ring)))

theorem c325_bwd (a b x y c d : ℤ) (h : a * y - b * x = 1) (h1 : c = a - 2 * x)
    (h2 : d = b - 2 * y) : Relation.ReflTransGen (TorusDehnStep 2) (a, b) (c, d) :=
  (c325_neg a b x y (-a) (-b) h rfl rfl).tail
    (c325_stp 2 (-a) (-b) (a - x) (b - y) c d (by linear_combination h)
      (by rw [h1]; ring) (by rw [h2]; ring))

theorem c325_q2 : ∀ n : ℕ, ∀ a : ℤ, -(n : ℤ) ≤ a → a ≤ n →
    ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)),
      Relation.ReflTransGen (TorusDehnStep 2) (a, 1) γ := by
  intro n
  induction n with
  | zero =>
    intro a h1 h2
    have ha : a = 0 := by omega
    subst ha
    exact ⟨(0, 1), by first | decide | simp, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    intro a h1 h2
    by_cases h0 : a = 0
    · subst h0
      exact ⟨(0, 1), by first | decide | simp, Relation.ReflTransGen.refl⟩
    by_cases h1' : a = 1
    · subst h1'
      exact ⟨(1, 1), by first | decide | simp, Relation.ReflTransGen.refl⟩
    by_cases hm : a = -1
    · subst hm
      exact ⟨(1, 1), by simp,
        c325_bwd (-1) 1 (-1) 0 1 1 (by norm_num) (by norm_num) (by norm_num)⟩
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · obtain ⟨γ, hγ, hr⟩ := ih (a + 2) (by push_cast at h1; omega) (by omega)
      exact ⟨γ, hγ, (c325_bwd a 1 (-1) 0 (a + 2) 1 (by ring) (by ring) (by ring)).trans hr⟩
    · obtain ⟨γ, hγ, hr⟩ := ih (a - 2) (by omega) (by push_cast at h2; omega)
      exact ⟨γ, hγ, (c325_fwd a 1 (-1) 0 (a - 2) 1 (by ring) (by ring) (by ring)).trans hr⟩

theorem c325_key2 : ∀ n : ℕ, ∀ a b c d : ℤ, a * d - b * c = 1 → -(n : ℤ) ≤ b → b ≤ n →
    ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)),
      Relation.ReflTransGen (TorusDehnStep 2) (a, b) γ := by
  intro n
  induction n with
  | zero =>
    intro a b c d h h1 h2
    have hb : b = 0 := by omega
    subst hb
    have had : a * d = 1 := by linear_combination h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one had with ha | ha
    · subst ha
      exact ⟨(1, 0), by first | decide | simp, Relation.ReflTransGen.refl⟩
    · subst ha
      exact ⟨(1, 0), by simp, c325_neg (-1) 0 c d 1 0 h (by norm_num) (by norm_num)⟩
  | succ n ih =>
    intro a b c d h h1 h2
    by_cases hb : -(n : ℤ) ≤ b ∧ b ≤ n
    · exact ih a b c d h hb.1 hb.2
    by_cases hb1 : b = 1
    · subst hb1
      exact c325_q2 a.natAbs a (by omega) (by omega)
    by_cases hbm : b = -1
    · subst hbm
      obtain ⟨γ, hγ, hr⟩ := c325_q2 a.natAbs (-a) (by omega) (by omega)
      exact ⟨γ, hγ, (c325_neg a (-1) c d (-a) 1 h rfl (by norm_num)).trans hr⟩
    have hb0 : b ≠ 0 := by omega
    have hr0 : 0 ≤ d % b := Int.emod_nonneg d hb0
    have hr1 : d % b < |b| := Int.emod_lt_abs d hb0
    have hdiv : b * (d / b) + d % b = d := Int.mul_ediv_add_emod d b
    have hrne : d % b ≠ 0 := by
      intro h0
      have hE : b * (d / b) = d := by linarith
      have hu : b * (a * (d / b) - c) = 1 := by linear_combination h + a * hE
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h' | h'
      · exact hb1 h'
      · exact hbm h'
    rcases lt_or_gt_of_ne hb0 with hneg | hpos
    · rw [abs_of_neg hneg] at hr1
      obtain ⟨γ, hγ, hr⟩ := ih (a + 2 * (c - a * (d / b))) (b + 2 * (d - b * (d / b)))
        (c - a * (d / b)) (d - b * (d / b)) (by linear_combination h)
        (by push_cast at h1; omega) (by push_cast at h2; omega)
      exact ⟨γ, hγ, (c325_fwd a b (c - a * (d / b)) (d - b * (d / b)) _ _
        (by linear_combination h) rfl rfl).trans hr⟩
    · rw [abs_of_pos hpos] at hr1
      obtain ⟨γ, hγ, hr⟩ := ih (a - 2 * (c - a * (d / b))) (b - 2 * (d - b * (d / b)))
        (c - a * (d / b)) (d - b * (d / b)) (by linear_combination h)
        (by push_cast at h1; omega) (by push_cast at h2; omega)
      exact ⟨γ, hγ, (c325_bwd a b (c - a * (d / b)) (d - b * (d / b)) _ _
        (by linear_combination h) rfl rfl).trans hr⟩

theorem c325_p2 (α : ℤ × ℤ) (hg : Int.gcd α.1 α.2 = 1) :
    ∃ γ ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)),
      Relation.ReflTransGen (TorusDehnStep 2) α γ := by
  obtain ⟨a, b⟩ := α
  have hb := c325_bez a b hg
  exact c325_key2 b.natAbs a b (-Int.gcdB a b) (Int.gcdA a b) (by linear_combination hb)
    (by omega) (by omega)

def c325_par (α : ℤ × ℤ) : ℤ × ℤ := (α.1 % 2, α.2 % 2)

theorem c325_parstep (a b : ℤ × ℤ) (h : TorusDehnStep 2 a b) : c325_par b = c325_par a := by
  obtain ⟨β, _, rfl⟩ := h
  show ((a.1 + 2 * torusOmega a β * β.1) % 2, (a.2 + 2 * torusOmega a β * β.2) % 2)
    = (a.1 % 2, a.2 % 2)
  rw [mul_assoc, mul_assoc, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left]

theorem c325_p3 (S : Finset (ℤ × ℤ))
    (hS : ∀ α : ℤ × ℤ, Int.gcd α.1 α.2 = 1 →
      ∃ γ ∈ S, Relation.ReflTransGen (TorusDehnStep 2) α γ) : 3 ≤ S.card := by
  obtain ⟨γ1, h1, r1⟩ := hS (1, 0) (by first | decide | norm_num | simp)
  obtain ⟨γ2, h2, r2⟩ := hS (0, 1) (by first | decide | norm_num | simp)
  obtain ⟨γ3, h3, r3⟩ := hS (1, 1) (by first | decide | norm_num | simp)
  have e1 : c325_par γ1 = (1, 0) := (c325_inv _ c325_par c325_parstep r1).trans (by decide)
  have e2 : c325_par γ2 = (0, 1) := (c325_inv _ c325_par c325_parstep r2).trans (by decide)
  have e3 : c325_par γ3 = (1, 1) := (c325_inv _ c325_par c325_parstep r3).trans (by decide)
  have hsub : ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) ⊆ S.image c325_par := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨γ1, h1, e1⟩
    · exact Finset.mem_image.mpr ⟨γ2, h2, e2⟩
    · exact Finset.mem_image.mpr ⟨γ3, h3, e3⟩
  calc 3 = ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)).card := by decide
    _ ≤ (S.image c325_par).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le

def c325_par4 (g : ℕ) (α : Fin g → ℤ × ℤ) : Fin g → ZMod 2 × ZMod 2 :=
  fun i => (((α i).1 : ZMod 2), ((α i).2 : ZMod 2))

theorem c325_par4step (g : ℕ) (a b : Fin g → ℤ × ℤ) (h : GenusDehnSqStep g a b) :
    c325_par4 g b = c325_par4 g a := by
  obtain ⟨β, _, hb⟩ := h
  funext i
  have h2 : (2 : ZMod 2) = 0 := by decide
  show (((b i).1 : ZMod 2), ((b i).2 : ZMod 2)) = (((a i).1 : ZMod 2), ((a i).2 : ZMod 2))
  rw [hb i]
  simp [h2]

theorem c325_val : ∀ x : ZMod 2, x ≠ 0 → (x.val : ℤ) = 1 := by
  first
    | decide
    | (intro x hx; fin_cases x <;> simp_all)

theorem c325_prim1 (g : ℕ) (α : Fin g → ℤ × ℤ) (i : Fin g) (h : (α i).1 = 1) :
    IsPrimitiveH1 g α := by
  refine ⟨Pi.single i (0, 1), ?_⟩
  unfold genusOmega
  rw [Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h'
    exact absurd (Finset.mem_univ i) h'

theorem c325_prim2 (g : ℕ) (α : Fin g → ℤ × ℤ) (i : Fin g) (h : (α i).2 = 1) :
    IsPrimitiveH1 g α := by
  refine ⟨Pi.single i (-1, 0), ?_⟩
  unfold genusOmega
  rw [Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h'
    exact absurd (Finset.mem_univ i) h'

theorem c325_lift (g : ℕ) (v : Fin g → ZMod 2 × ZMod 2) (hv : v ≠ 0) :
    ∃ α : Fin g → ℤ × ℤ, c325_par4 g α = v ∧ IsPrimitiveH1 g α := by
  refine ⟨fun i => (((v i).1.val : ℤ), ((v i).2.val : ℤ)), ?_, ?_⟩
  · funext i
    show (((((v i).1.val : ℤ)) : ZMod 2), ((((v i).2.val : ℤ)) : ZMod 2)) = v i
    exact Prod.ext (by simp) (by simp)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hi' : (v i).1 ≠ 0 ∨ (v i).2 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hi (Prod.ext hcon.1 hcon.2)
    rcases hi' with h1 | h2
    · exact c325_prim1 g _ i (c325_val _ h1)
    · exact c325_prim2 g _ i (c325_val _ h2)

theorem c325_p4 (g : ℕ) (S : Finset (Fin g → ℤ × ℤ))
    (hS : ∀ α : Fin g → ℤ × ℤ, IsPrimitiveH1 g α →
      ∃ γ ∈ S, Relation.ReflTransGen (GenusDehnSqStep g) α γ) :
    2 ^ (2 * g) - 1 ≤ S.card := by
  have hsub : (Finset.univ.erase (0 : Fin g → ZMod 2 × ZMod 2)) ⊆ S.image (c325_par4 g) := by
    intro v hv
    obtain ⟨α, hα, hprim⟩ := c325_lift g v (Finset.mem_erase.mp hv).1
    obtain ⟨γ, hγ, hr⟩ := hS α hprim
    exact Finset.mem_image.mpr
      ⟨γ, hγ, (c325_inv _ (c325_par4 g) (c325_par4step g) hr).trans hα⟩
  have hcard : (Finset.univ.erase (0 : Fin g → ZMod 2 × ZMod 2)).card = 2 ^ (2 * g) - 1 := by
    have h4 : Fintype.card (Fin g → ZMod 2 × ZMod 2) = 2 ^ (2 * g) := by
      rw [pow_mul]
      simp
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h4]
  calc 2 ^ (2 * g) - 1 = (Finset.univ.erase (0 : Fin g → ZMod 2 × ZMod 2)).card := hcard.symm
    _ ≤ (S.image (c325_par4 g)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le

theorem OMA.solution : type_of% @OMA.S_mo_325529.main :=
  ⟨c325_p1, c325_p2, c325_p3, c325_p4⟩
