import OMAStatements.S_oeis_a399821

-- Credit: @Cameron-Lyons

open OMA.S_oeis_a399821 Finset

private lemma shiftGaps {s : Finset ℕ} {g b : ℕ} (h : ShortGaps g s) :
    ShortGaps g (s.image (b + ·)) := by
  intro t ht
  simp only [forall_mem_image] at ht ⊢
  by_cases hb : t < b
  · exact Or.inr fun x hx => (ht hx).resolve_left (by omega)
  · rcases h (t - b) (fun x hx => by specialize ht hx; omega) with hl | hr
    · exact Or.inl fun x hx => by specialize hl x hx; omega
    · exact Or.inr fun x hx => by specialize hr x hx; omega

private lemma insertGaps {g p x : ℕ} {s : Finset ℕ} (h : ShortGaps g s)
    (hx : x ∈ s) (h₁ : p ≤ x + g) (h₂ : x ≤ p + g) : ShortGaps g (insert p s) := by
  intro t ht
  simp only [forall_mem_insert] at ht ⊢
  rcases h t ht.2 with hl | hr
  · exact Or.inl ⟨by have := hl x hx; rcases ht.1 with h|h <;> omega, hl⟩
  · exact Or.inr ⟨by have := hr x hx; rcases ht.1 with h|h <;> omega, hr⟩

private lemma primesAdmissible {s : Finset ℕ} (hs : ∀ x ∈ s, Nat.Prime x ∧ s.card < x) :
    Admissible s := by
  intro p hp
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h : p ≤ s.card
  · refine ⟨0, fun x hx he => ?_⟩
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p x).mp he
    exact (((hs x hx).1.dvd_iff_eq hp.ne_one).mp hd).not_gt (h.trans_lt (hs x hx).2)
  · obtain ⟨r, hr⟩ : ∃ r : ZMod p, r ∉ s.image (Nat.cast : ℕ → ZMod p) := by
      by_contra! hall
      have hle := card_le_card (s := (univ : Finset (ZMod p))) (t := s.image Nat.cast)
        (fun x _ => hall x)
      have hsz := card_image_le (f := (Nat.cast : ℕ → ZMod p)) (s := s)
      exact h (by simpa using hle.trans hsz)
    exact ⟨r, fun x hx he => hr (he ▸ mem_image_of_mem _ hx)⟩

private lemma bound {g : ℕ} {s : Finset ℕ} (hs : ShortGaps g s)
    (hp : ∀ x ∈ s, Nat.Prime x ∧ (g+2).factorial < x) : s.card ≤ (g+2).factorial + 2 := by
  obtain he | he := s.eq_empty_or_nonempty
  · simp [he]
  let a := s.min' he
  let F := (g+2).factorial
  let m := (a / F + 1) * F
  have hF : 0 < F := Nat.factorial_pos _
  have lower : a ≤ m := by
    have := Nat.mod_add_div a F
    have := Nat.mod_lt a hF
    dsimp [m]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / F) F]
    omega
  have upper : m ≤ a + F := by
    have := Nat.div_mul_le_self a F
    dsimp [m]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have cut (x) (hx : x ∈ s) : x ≤ m+1 ∨ m+1+g < x := by
    by_contra! h
    let d := x-m
    have hd : d ∣ F := Nat.dvd_factorial (by dsimp [d]; omega) (by dsimp [d]; omega)
    have hx' : x = m+d := by dsimp [d]; omega
    have dv : d ∣ x := hx' ▸ dvd_add (hd.trans (dvd_mul_left _ _)) dvd_rfl
    have := (Nat.dvd_prime (hp x hx).1).mp dv
    have := Nat.le_of_dvd hF hd
    have : F < x := (hp x hx).2
    dsimp [d] at *
    omega
  have allLe := (hs (m+1) cut).resolve_right (fun h => by have := h a (min'_mem s he); omega)
  have h : s.card ≤ (Icc a (m+1)).card := card_le_card
    (fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx, allLe x hx⟩)
  rw [Nat.card_Icc] at h
  change s.card ≤ F + 2
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a399821.main := by
  classical
  intro hl n
  let g := 2 * n
  let sizes : Set ℕ := {k | ∃ s : Finset ℕ, s.card = k ∧ ShortGaps g s ∧ Admissible s}
  have one : 1 ∈ sizes := by
    refine ⟨{0}, by simp, fun t _ => Or.inl (by simp), ?_⟩
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨1, by simp⟩
  have upper : BddAbove sizes := by
    refine ⟨(g+2).factorial + 2, ?_⟩
    rintro _ ⟨s, rfl, hg, ha⟩
    obtain ⟨b, hb, h⟩ := hl s ha (g+2).factorial
    have hh := bound (shiftGaps (b := b) hg) (by
      simp only [forall_mem_image]
      exact fun x hx => ⟨h x hx, by omega⟩)
    rwa [card_image_of_injective _ (add_right_injective b)] at hh
  let M := sSup sizes
  have hmax : IsGreatest sizes M := ⟨Nat.sSup_mem ⟨1, one⟩ upper, fun _ hk => le_csSup upper hk⟩
  obtain ⟨s, hcard, hg, ha⟩ := hmax.1
  refine ⟨M, hmax, ?_⟩
  intro B
  obtain ⟨b, hb, h⟩ := hl s ha (B + M + g + 1)
  let u := s.image (b + ·)
  have hu : u.card = M := (card_image_of_injective _ (add_right_injective b)).trans hcard
  have prime : ∀ x ∈ u, Nat.Prime x ∧ b ≤ x := by
    simp only [u, forall_mem_image]
    exact fun x hx => ⟨h x hx, by omega⟩
  have gu : ShortGaps g u := shiftGaps hg
  refine ⟨u, hu, ⟨card_pos.mp (by have := hmax.2 one; omega), gu, fun x hx => (prime x hx).1, ?_⟩,
    fun x hx => by have := (prime x hx).2; omega⟩
  rintro p hp ⟨x, hx, hpx, hxp⟩
  by_contra hpu
  have hi := card_insert_of_notMem hpu
  have had : Admissible (insert p u) := by
    apply primesAdmissible
    have := (prime x hx).2
    simp only [forall_mem_insert]
    exact ⟨⟨hp, by omega⟩, fun y hy => ⟨(prime y hy).1, by have := (prime y hy).2; omega⟩⟩
  have hle := hmax.2 (show (insert p u).card ∈ sizes from
    ⟨_, rfl, insertGaps gu hx hpx hxp, had⟩)
  omega
