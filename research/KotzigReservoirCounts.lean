import research.KotzigCyclicRegularity
import research.KotzigRegularizedMatching

/-! # Degree and colour counts as cyclic shifts -/
namespace KotzigReservoirCounts
open Finset KotzigLeaf KotzigRandomSwitcher KotzigCyclicPrescribed KotzigReservoir KotzigShiftEnergy KotzigCyclicRegularity

noncomputable def raw {n : ℕ} (hn : 0 < n) (U Z : Finset (Host n)) (D : Finset (Fin n)) :=
  (U ×ˢ Z).filter (fun e => nd n hn e.1 e.2 ∈ D)

private theorem translation {n : ℕ} (hn : 0 < n) (u v : Host n) (ne : u ≠ v) :
    nd n hn u v = offset hn (v-u) := by
  let i := nd n hn u v
  have pos : (0 : Host n) ≠ v-u := (sub_ne_zero.mpr ne.symm).symm
  apply Eq.symm
  apply (nd_eq_iff hn pos i).mpr
  have h := (nd_eq_iff hn ne i).mp rfl
  simp only [endpoints,mem_insert,mem_singleton] at h ⊢
  rcases h with h|h
  · exact Or.inl (by rw [h]; abel)
  · exact Or.inr (by rw [h]; abel)

private theorem centred_sum {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (l : G → Fin m) (w : Fin m → Bool) (p : ℝ) (j : G) :
    (∑ a ∈ A, centred p (w (l (a+j)))) = ((A.filter (fun a => w (l (a+j)))).card:ℝ)-p*A.card := by
  have term (a : G) : centred p (w (l (a+j))) = (if w (l (a+j)) then 1 else 0)-p := by
    cases w (l (a+j)) <;> simp [centred]
  simp_rw [term,sum_sub_distrib]
  simp [mul_comm]

theorem left_count {n : ℕ} (hn : 0 < n) (U Z : Finset (Host n)) (w : Fin n → Bool)
    (sep : Disjoint U Z) (p : ℝ) (x : Host n) (hx : x ∈ U) :
    (((raw hn U Z (bitSet w)).filter (fun e => x = e.1)).card:ℝ)-p*Z.card =
      ∑ y ∈ Z, centred p (w (offset hn (y + -x))) := by
  rw [centred_sum]
  let Y := Z.filter (fun y => w (offset hn (y + -x)))
  have eq : (raw hn U Z (bitSet w)).filter (fun e => x = e.1) = Y.image (fun y => (x,y)) := by
    ext ⟨u,y⟩
    by_cases ex : x = u
    · subst u
      by_cases yz : y ∈ Z
      · have ne : x ≠ y := fun eq => disjoint_left.mp sep hx (eq ▸ yz)
        simp [raw,Y,bitSet,translation hn x y ne,sub_eq_add_neg,yz,hx]
      · simp [raw,Y,yz]
    · simp [raw,Y,ex]
  rw [eq,card_image_of_injective _ (fun a b e => congrArg Prod.snd e)]

theorem right_count {n : ℕ} (hn : 0 < n) (U Z : Finset (Host n)) (w : Fin n → Bool)
    (sep : Disjoint U Z) (p : ℝ) (y : Host n) (hy : y ∈ Z) :
    (((raw hn U Z (bitSet w)).filter (fun e => y = e.2)).card:ℝ)-p*U.card =
      ∑ x ∈ U, centred p (w (offset hn (x + -y))) := by
  rw [centred_sum]
  let X := U.filter (fun x => w (offset hn (x + -y)))
  have eq : (raw hn U Z (bitSet w)).filter (fun e => y = e.2) = X.image (fun x => (x,y)) := by
    ext ⟨x,v⟩
    by_cases ey : y = v
    · subst v
      by_cases xu : x ∈ U
      · have ne : y ≠ x := fun eq => disjoint_left.mp sep xu (eq ▸ hy)
        simp only [raw,X,bitSet,mem_filter,mem_product,mem_univ,true_and,mem_image,Prod.mk.injEq]
        rw [nd_symm hn x y,translation hn y x ne]
        simp [xu,hy,sub_eq_add_neg]
      · simp [raw,X,xu]
    · simp [raw,X,ey]
  rw [eq,card_image_of_injective _ (fun a b e => congrArg Prod.fst e)]

/-- A colour has two signed offsets, with at most one edge from each
source for each sign. -/
theorem colour_upper {n : ℕ} (hn : 0 < n) (U : Finset (Host n)) (w : Host n → Bool)
    (D : Finset (Fin n)) (sep : Disjoint U (bitSet w)) (p : ℝ) (d : Fin n) :
    (((raw hn U (bitSet w) D).filter (fun e => d = nd n hn e.1 e.2)).card:ℝ) ≤
      2*p*U.card + (∑ u ∈ U, centred p (w (u + step d))) + ∑ u ∈ U, centred p (w (u + -step d)) := by
  let A := U.filter (fun u => w (u+step d))
  let B := U.filter (fun u => w (u + -step d))
  let plus := A.image (fun u => (u,u+step d))
  let minus := B.image (fun u => (u,u + -step d))
  have sub : (raw hn U (bitSet w) D).filter (fun e => d = nd n hn e.1 e.2) ⊆ plus ∪ minus := by
    rintro ⟨u,v⟩ he
    obtain ⟨raw',eq⟩ := mem_filter.mp he
    obtain ⟨uv,_⟩ := mem_filter.mp raw'
    obtain ⟨hu,hv⟩ := mem_product.mp uv
    have ne : u ≠ v := fun e => disjoint_left.mp sep hu (e ▸ hv)
    have h := (nd_eq_iff hn ne d).mp eq.symm
    rcases mem_insert.mp h with hp|hm
    · obtain rfl := hp
      exact mem_union_left _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,(mem_filter.mp hv).2⟩,rfl⟩)
    · have hv' : v = u + -step d := by simpa [sub_eq_add_neg] using mem_singleton.mp hm
      subst v
      exact mem_union_right _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,(mem_filter.mp hv).2⟩,rfl⟩)
  have bound := (card_le_card sub).trans ((card_union_le plus minus).trans (Nat.add_le_add card_image_le card_image_le))
  have num : (((raw hn U (bitSet w) D).filter (fun e => d = nd n hn e.1 e.2)).card:ℝ) ≤ A.card+B.card := by exact_mod_cast bound
  have a := centred_sum U id w p (step d)
  have b := centred_sum U id w p (-step d)
  simp only [id_eq] at a b
  dsimp [A,B] at num; linarith

end KotzigReservoirCounts
