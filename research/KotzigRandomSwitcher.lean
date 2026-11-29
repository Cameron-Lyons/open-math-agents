import research.KotzigLeafMatching
import research.KotzigSwitcher
import research.KotzigReservoir

/-!
# A random colour switcher

Explicit finite form of Montgomery–Pokrovskiy–Sudakov Lemma 4.1, using the
common-colour estimate of Lemma 3.16. Both reservoirs are drawn once. The
conclusion then holds simultaneously for all admissible replete pairs, palettes
of requested colours and prescribed avoidance sets.
-/
namespace KotzigRandomSwitcher
open Finset KotzigReservoir

variable {V K : Type*} [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]

def neighbours (colour : V → V → K) (v : V) (d : K) : Finset V :=
  univ.filter (fun z => z ≠ v ∧ colour v z = d)

def edges (colour : V → V → K) (X Z : Finset V) (d : K) : Finset (V × V) :=
  (X ×ˢ Z).filter (fun e => e.1 ≠ e.2 ∧ colour e.1 e.2 = d)

omit [Fintype K] in
/-- Count each allowed orientation. This also handles overlap between X and Z. -/
theorem edge_load (colour : V → V → K) (sym : ∀ u v, colour u v = colour v u)
    (two : ∀ u d, (neighbours colour u d).card = 2) (X Z : Finset V) (d : K) (w : V) :
    ((edges colour X Z d).filter (fun e => e.1 = w ∨ e.2 = w)).card ≤ 4 := by
  let N := neighbours colour w d
  let L := N.image (fun v => (w,v))
  let R := N.image (fun v => (v,w))
  have sub : (edges colour X Z d).filter (fun e => e.1 = w ∨ e.2 = w) ⊆ L ∪ R := by
    rintro ⟨u,v⟩ he
    obtain ⟨hed,side⟩ := mem_filter.mp he
    obtain ⟨_,ne,co⟩ := mem_filter.mp hed
    rcases side with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ne.symm,co⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ne,(sym _ _).trans co⟩))
  have hL : L.card ≤ N.card := card_image_le
  have hR : R.card ≤ N.card := card_image_le
  have hN : N.card = 2 := two _ _
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

/-- A reservoir is good for all requests in the given palette and deletion budgets.
Fin (t+1) indexes nonempty palettes; the empty palette has no matching requests. -/
def Supports (colour : V → V → K) (sample : Finset (K ⊕ V)) (h vMax cMax : ℕ) : Prop :=
  let D := (univ : Finset K).filter (fun d => Sum.inl d ∈ sample)
  let pool := (univ : Finset V).filter (fun v => Sum.inr v ∈ sample)
  ∀ t ≤ h, ∀ (c : Fin (t+1) ↪ K) (X Z avoid : Finset V) (banC : Finset K),
    avoid.card ≤ vMax → banC.card ≤ cMax →
    (∀ i, (avoid.card + 2*t)*4 < (edges colour X Z (c i)).card) →
    ∃ (x : Fin (t+1) ↪ V) (T : Finset V) (aux : Finset K),
      (∀ i, x i ∈ X \ avoid ∧ x i ∉ T) ∧ T ⊆ (pool ∪ Z) \ avoid ∧
      T.card ≤ (t+1) + 2*t ∧ aux.card = t ∧ aux ⊆ D \ banC ∧
      (∀ i, c i ∉ aux) ∧ ∀ j, ∃ f : Fin (t+1) ↪ V,
        (∀ i, f i ∈ T) ∧ Function.Injective (fun i => colour (x i) (f i)) ∧
        univ.image (fun i => colour (x i) (f i)) = insert (c j) aux

theorem supports_of_common (colour : V → V → K) (sym : ∀ u v, colour u v = colour v u)
    (two : ∀ u d, (neighbours colour u d).card = 2) (sample : Finset (K ⊕ V)) (h vMax cMax : ℕ)
    (good : ∀ x y, x ≠ y → cMax + 2*vMax + 10*h + 5 <
      (commonColours univ colour sample x y).card) : Supports colour sample h vMax cMax := by
  intro t ht c X Z avoid banC hv hc replete
  apply KotzigSwitcher.finite_switcher colour c X Z _ avoid _ banC (fun i => edges colour X Z (c i))
    (common := commonColours univ colour sample)
  · intro i e he
    obtain ⟨xz,ne,co⟩ := mem_filter.mp he
    exact ⟨(mem_product.mp xz).1,(mem_product.mp xz).2,ne,co⟩
  · exact fun i w => edge_load colour sym two X Z (c i) w
  · intro i
    have hi := i.isLt
    exact lt_of_le_of_lt (by omega) (replete i)
  · intro x _ y _ _ d hd
    rw [mem_commonColours] at hd
    obtain ⟨_,dc,⟨v,vp,_,vc⟩,⟨w,wp,_,wc⟩⟩ := hd
    exact ⟨mem_filter.mpr ⟨mem_univ _,dc⟩,⟨v,mem_filter.mpr ⟨mem_univ _,vp⟩,vc⟩,
      ⟨w,mem_filter.mpr ⟨mem_univ _,wp⟩,wc⟩⟩
  · intro x _ y _ ne
    have bound := good x y ne
    omega

noncomputable def failure (colour : V → V → K) (p : ℝ) (h vMax cMax : ℕ) : ℝ := by
  classical
  exact ∑ w : (K ⊕ V) → Bool, if ¬ Supports colour (bitSet w) h vMax cMax then bitMass p w else 0

/-- The failure probability after independent Bernoulli sampling of vertices and colours. -/
theorem failure_bound (colour : V → V → K) (sym : ∀ u v, colour u v = colour v u)
    (two : ∀ u d, (neighbours colour u d).card = 2) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h vMax cMax : ℕ) :
    failure colour p h vMax cMax ≤ (Fintype.card V : ℝ)^2 *
      (2^(cMax + 2*vMax + 10*h + 5) * (1-p^3/2)^(Fintype.card K/3)) := by
  classical
  let k := cMax + 2*vMax + 10*h + 5
  let pairs := (univ : Finset (V × V))
  let bad (w : (K ⊕ V) → Bool) := ∃ e ∈ pairs, (commonColours univ colour (bitSet w) e.1 e.2).card ≤ k
  have incl (w) (hn : ¬ Supports colour (bitSet w) h vMax cMax) : bad w := by
    by_contra hn'
    apply hn
    apply supports_of_common colour sym two
    intro x y _
    exact Nat.lt_of_not_ge (fun le => hn' ⟨(x,y),mem_univ _,le⟩)
  have domination : failure colour p h vMax cMax ≤
      ∑ w : (K ⊕ V) → Bool, if bad w then bitMass p w else 0 := by
    apply sum_le_sum
    intro w _
    by_cases hn : ¬ Supports colour (bitSet w) h vMax cMax
    · rw [if_pos hn,if_pos (incl _ hn)]
    · rw [if_neg hn]; split <;> simp [bitMass_nonneg hp hp']
  have incident (e : V × V) (_ : e ∈ pairs) (z : V) (_ : z ∈ ({e.1,e.2} : Finset V))
      (d : K) (_ : d ∈ (univ : Finset K)) : ∃ v, v ≠ z ∧ colour z v = d := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (neighbours colour z d).card by rw [two]; decide)
    exact ⟨v,(mem_filter.mp hv).2⟩
  apply domination.trans
  simpa [pairs,k,bad,pow_two] using all_pairs_tail univ (bitMass p) bitSet p
    (fun w _ => bitMass_nonneg hp hp' w) hp hp' (bit_cylinders p) univ colour pairs incident k



open Filter Topology in
/-- For up to 100 requested colours and small linear avoidance budgets, the
failure probability can be made smaller than any positive tolerance, uniformly
over all two-factorizations of the complete host. -/
theorem switcher_whp {p ε : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (colour : Fin (2*n+1) → Fin (2*n+1) → Fin n),
      (∀ u v, colour u v = colour v u) → (∀ u d, (neighbours colour u d).card = 2) →
      ∀ vMax cMax : ℕ, (vMax:ℝ) ≤ p^3*n/100 → (cMax:ℝ) ≤ p^3*n/100 →
        failure colour p 99 vMax cMax < ε := by
  have huge : ∀ᶠ n : ℕ in atTop, (24000:ℝ) ≤ p^3*n := by
    obtain ⟨N,hN⟩ := exists_nat_ge (24000/p^3)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := hN.trans (Nat.cast_le.mpr hn)
    have pos : 0 < p^3 := by positivity
    exact (by simpa [mul_comm] using (div_le_iff₀ pos).mp h)
  filter_upwards [huge,(all_pairs_rate_tendsto hp).eventually_lt_const hε] with n hn hlimit
  intro colour sym two vMax cMax hv hc
  have hk : ((cMax + 2*vMax + 10*99 + 5 : ℕ):ℝ) ≤ p^3*n/12 := by
    push_cast
    linarith
  have hb := failure_bound colour sym two hp.le hp' 99 vMax cMax
  simp only [Fintype.card_fin] at hb
  apply lt_of_le_of_lt (hb.trans (mul_le_mul_of_nonneg_left (exp_rate hp.le hp' _ _ hk) (by positivity)))
  simpa using hlimit

open KotzigLeaf

private theorem no_loop {n : ℕ} (u : Fin (2*n+1)) (d : Fin n) : u ∉ endpoints u d := by
  have hn : step d ≠ 0 := by intro h; have := congrArg Fin.val h; simp [step] at this
  simp [endpoints,sub_eq_add_neg,hn]

private theorem palette_covers {n : ℕ} (u : Fin (2*n+1)) :
    univ.biUnion (endpoints u) = univ.erase u := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact mem_erase.mpr ⟨fun e => no_loop u i (e ▸ hi),mem_univ _⟩
  · have dis : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (endpoints u) := fun _ _ _ _ ne => disjoint_endpoints u ne
    rw [card_biUnion dis]
    simp [endpoints_card,card_erase_of_mem,Nat.mul_comm]

private theorem label_exists {n : ℕ} {u v : Fin (2*n+1)} (h : u ≠ v) :
    ∃ d : Fin n, v ∈ endpoints u d := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp ((palette_covers u).symm ▸ mem_erase.mpr ⟨h.symm,mem_univ _⟩)
  exact ⟨d,hd⟩

/-- The near-distance colour. Its positive step is d+1; the diagonal is unused. -/
noncomputable def nd (n : ℕ) (hn : 0 < n) (u v : Fin (2*n+1)) : Fin n :=
  if h : u ≠ v then (label_exists h).choose else ⟨0,hn⟩

theorem nd_eq_iff {n : ℕ} (hn : 0 < n) {u v : Fin (2*n+1)} (huv : u ≠ v) (d : Fin n) :
    nd n hn u v = d ↔ v ∈ endpoints u d := by
  have hw : v ∈ endpoints u (nd n hn u v) := by
    simpa [nd,huv] using (label_exists huv).choose_spec
  exact ⟨fun h => h ▸ hw,fun hd => by
    by_contra h
    exact disjoint_left.mp (disjoint_endpoints u h) hw hd⟩

theorem nd_symm {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1)) : nd n hn u v = nd n hn v u := by
  by_cases e : u = v
  · rw [e]
  · let d := nd n hn v u
    have hu : u ∈ endpoints v d := (nd_eq_iff hn (Ne.symm e) d).mp rfl
    apply (nd_eq_iff hn e d).mpr
    simp only [endpoints,mem_insert,mem_singleton] at hu ⊢
    rcases hu with add|sub
    · right; rw [add]; abel
    · left; rw [sub]; abel

theorem nd_two {n : ℕ} (hn : 0 < n) (u : Fin (2*n+1)) (d : Fin n) :
    (neighbours (nd n hn) u d).card = 2 := by
  apply Eq.trans _ (endpoints_card u d)
  apply congrArg Finset.card
  ext v
  rw [neighbours,mem_filter]
  constructor
  · rintro ⟨_,ne,hd⟩; exact (nd_eq_iff hn ne.symm d).mp hd
  · intro h
    have ne : v ≠ u := fun e => no_loop u d (e ▸ h)
    exact ⟨mem_univ _,ne,(nd_eq_iff hn ne.symm d).mpr h⟩

open Filter in
/-- In particular, the switcher property holds with high probability for the
cyclic near-distance colouring in the Kotzig problem. -/
theorem nd_switcher_whp {p ε : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ vMax cMax : ℕ,
      (vMax:ℝ) ≤ p^3*n/100 → (cMax:ℝ) ≤ p^3*n/100 →
      failure (nd n hn) p 99 vMax cMax < ε := by
  filter_upwards [switcher_whp hp hp' hε] with n h
  intro hn
  exact h (nd n hn) (nd_symm hn) (nd_two hn)

end KotzigRandomSwitcher
