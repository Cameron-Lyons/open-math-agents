import research.KotzigProductCoordinates
import research.KotzigDenseStars

/-! # Coupled unused vertices and colours of a randomized star forest
Coordinates of an enlarged rainbow forest pair each leaf with its edge
colour. Conditioning on which leaves survive preserves exact product
marginals separately for each of the two unused pools. -/
namespace KotzigStarThinning
set_option maxHeartbeats 700000
open Finset KotzigFinishingLaw KotzigCoupling KotzigReservoir KotzigCyclicPrescribed KotzigRandomSwitcher

variable {A K V : Type*}

private noncomputable def coord (col : A ↪ K) (leaf : A ↪ V) (k : K) : K ⊕ V := by
  classical exact if h : ∃ a, col a=k then .inr (leaf h.choose) else .inl k

private theorem at_col (col : A ↪ K) (leaf : A ↪ V) (a : A) : coord col leaf (col a)=.inr (leaf a) := by
  classical
  have h : ∃ b, col b=col a := ⟨a,rfl⟩
  simp only [coord,dif_pos h,col.injective h.choose_spec]

private noncomputable def coordinates (col : A ↪ K) (leaf : A ↪ V) : K ↪ K ⊕ V := by
  classical
  refine ⟨coord col leaf,fun i j eq => ?_⟩
  by_cases a : ∃ x, col x=i <;> by_cases b : ∃ x, col x=j
  · rw [← a.choose_spec,← b.choose_spec,at_col,at_col] at eq
    exact (a.choose_spec.symm.trans (congrArg col (leaf.injective (Sum.inr.inj eq)))).trans b.choose_spec
  · simp [coord,a,b] at eq
  · simp [coord,a,b] at eq
  · simpa [coord,a,b] using eq

variable {n : ℕ} {J : Type*} [Fintype J]

def Fits (hn : 0 < n) (center : J → Host n) (deg : J → ℕ) (V : Finset (Host n)) (C : Finset (Fin n)) : Prop :=
  ∃ leaf : (Σ j, Fin (deg j)) ↪ Host n, (∀ a, leaf a ∈ V) ∧
    (∀ a, nd n hn (center a.1) (leaf a) ∈ C) ∧ Function.Injective (fun a => nd n hn (center a.1) (leaf a))

/-- Given the enlarged forest, delete vertices and the corresponding colours.
On all outcomes the reserve fields have the specified separate IID laws.
The failure estimate is exponential in the smallest enlarged degree. -/
theorem thin (hn : 0 < n) (center : J → Host n) (k deg : J → ℕ) (V : Finset (Host n)) (C : Finset (Fin n))
    (big : Fits hn center k V C) (r t : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (D : ℕ) (low : ∀ j, D ≤ k j) (room : ∀ j, (deg j:ℝ) ≤ (1-r-2*t)*k j) :
    ∃ (U : (Fin n ⊕ Host n → Bool) → Host n → Bool) (B : (Fin n ⊕ Host n → Bool) → Fin n → Bool),
      HasLaw (bitMass r) U (fun _ => r) ∧ HasLaw (bitMass r) B (fun _ => r) ∧
      prob (bitMass r) (fun w => ¬Fits hn center deg (V \ bitSet (U w)) (C \ bitSet (B w))) ≤
        Fintype.card J * Real.exp (-t^2*D) := by
  classical
  obtain ⟨leaf,place,pal,inj⟩ := big
  let col : (Σ j, Fin (k j)) ↪ Fin n := ⟨_,inj⟩
  let z := coordinates col leaf
  let U (w : Fin n ⊕ Host n → Bool) (v : Host n) := w (.inr v)
  let B (w : Fin n ⊕ Host n → Bool) (c : Fin n) := w (z c)
  have same (w a) : B w (col a) = U w (leaf a) := congrArg w (at_col col leaf a)
  let h (j : J) : Fin (k j) ↪ Fin n ⊕ Host n :=
    ⟨fun i => .inr (leaf ⟨j,i⟩),fun _ _ eq => by simpa using leaf.injective (Sum.inr.inj eq)⟩
  let drop (j : J) (w : Fin n ⊕ Host n → Bool) := bitSet (fun i => w (h j i))
  let bad j w := (r+2*t)*k j < ((drop j w).card:ℝ)
  have one (j : J) : prob (bitMass r) (bad j) ≤ Real.exp (-t^2*D) := by
    have yl := KotzigProductCoordinates.pull r (h j) true
    have transfer := yl (fun w => (r+2*t)*k j < ((bitSet w).card:ℝ))
    change prob (bitMass r) (bad j) ≤ _
    have eq : prob (bitMass r) (bad j) = prob (bitMass r) (fun w : Fin (k j) → Bool => (r+2*t)*k j < ((bitSet w).card:ℝ)) := by
      simpa [bad,drop,mass,prob,weight,bitMass] using transfer
    rw [eq]
    apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (low j)) (neg_nonpos.mpr (sq_nonneg t))))
    simpa using palette_tail (A:=Fin (k j)) (bitMass r) (bitMass_nonneg r0 r1) bitSet r t r0 r1 t0 t1 (bit_cylinders r)
  have union := union_bound univ (bitMass r) (fun w _ => bitMass_nonneg r0 r1 w) univ bad _
    (fun j _ => one j)
  refine ⟨U,B,by simpa [U] using KotzigProductCoordinates.pull r (Function.Embedding.inr : Host n ↪ Fin n ⊕ Host n) true,
    by simpa [B] using KotzigProductCoordinates.pull r z true,?_⟩
  apply le_trans _ (show prob (bitMass r) (fun w => ∃ j, bad j w) ≤ _ by
    apply le_trans _ (by simpa only [card_univ] using union)
    unfold prob; apply sum_le_sum; intro w _; by_cases yes : ∃ j, bad j w <;> simp [yes])
  apply prob_mono _ (bitMass_nonneg r0 r1)
  intro w fail
  by_contra! all
  apply fail
  let live j := (univ : Finset (Fin (k j))) \ drop j w
  have size (j) : deg j ≤ (live j).card := by
    have cap := not_lt.mp (all j)
    have total : (live j).card + (drop j w).card = k j := by
      simpa [live] using card_sdiff_add_card_eq_card (subset_univ (drop j w))
    have realTotal : ((live j).card:ℝ)+(drop j w).card=k j := by exact_mod_cast total
    exact_mod_cast (show (deg j:ℝ) ≤ (live j).card by linarith [room j])
  let f (j) : Fin (deg j) ↪ live j := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,Fintype.card_coe]; exact size j))
  let sel : (Σ j, Fin (deg j)) ↪ (Σ j, Fin (k j)) :=
    ⟨fun a => ⟨a.1,(f a.1 a.2).val⟩,by
      rintro ⟨i,a⟩ ⟨j,b⟩ eq; obtain rfl : i=j := congrArg Sigma.fst eq
      exact congrArg (Sigma.mk i) ((f i).injective (Subtype.ext (by simpa using eq)))⟩
  have free (a) : U w (leaf (sel a))=false := by
    have no := (mem_sdiff.mp (f a.1 a.2).property).2
    change w (.inr (leaf ⟨a.1,(f a.1 a.2).val⟩))=false
    have eq (j) (i : Fin (k j)) : h j i = .inr (leaf ⟨j,i⟩) := rfl
    simpa only [drop,bitSet,mem_filter,mem_univ,true_and,Bool.not_eq_true,eq] using no
  refine ⟨sel.trans leaf,fun a => mem_sdiff.mpr ⟨place _,by simpa [bitSet] using free a⟩,?_,fun _ _ e => sel.injective (inj e)⟩
  intro a
  change col (sel a) ∈ C \ bitSet (B w)
  exact mem_sdiff.mpr ⟨pal _,by simp [bitSet,same,free]⟩

end KotzigStarThinning

