import research.KotzigRepletePartition
import research.KotzigRepleteSamplingFinite

/-! # Finite replete partitions with explicit sampling gates -/
namespace KotzigRepletePartitionFinite
open Finset KotzigRandomSwitcher KotzigCyclicPrescribed KotzigRepletePartition

/-- Divide Z into two disjoint pieces, each retaining at least one third of
the given linear lower bound for every colour simultaneously. -/
theorem split_target (n : ℕ) (hn : 0 < n) (ξ : ℝ) (ξ0 : 0 < ξ)
    (gate : 4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) ((ξ/6)/96))*(ξ/6)*n/2) < 1) :
    ∀ c : Host n → Host n → Fin n, (∀ u v, c u v = c v u) → (∀ u d, (neighbours c u d).card = 2) →
    ∀ X Z : Finset (Host n), (∀ d, ξ*n ≤ ((edges c X Z d).card:ℝ)) →
    ∃ Z₁ Z₂, Disjoint Z₁ Z₂ ∧ Z₁ ∪ Z₂ = Z ∧ ∀ d,
      ξ*n/3 ≤ ((edges c X Z₁ d).card:ℝ) ∧ ξ*n/3 ≤ ((edges c X Z₂ d).card:ℝ) := by
  have sample := KotzigRepleteSamplingFinite.sample n hn (1/2:ℝ) (ξ/6) (by norm_num) (by norm_num) (by positivity) gate
  intro c sym two X Z rich
  obtain ⟨U,_,ok⟩ := counts _ _ sample (edges c X Z) Prod.snd Z
    (fun d u => load c sym two X Z d u _ (fun _ => .inr rfl))
  refine ⟨Z ∩ U,Z \ U,disjoint_left.mpr (fun _ h k => (Finset.mem_sdiff.mp k).2 (mem_inter.mp h).2),by ext; simp; tauto,fun d => ?_⟩
  have comp : (edges c X Z d).filter (fun e => e.2 ∉ U) = edges c X (Z \ U) d := by
    ext e; simp only [edges,mem_filter,mem_product,Finset.mem_sdiff]; tauto
  have eq := card_filter_add_card_filter_not (s:=edges c X Z d) (fun e => e.2 ∈ U)
  rw [right_inter,comp] at eq
  have re : ((edges c X (Z ∩ U) d).card:ℝ)+(edges c X (Z \ U) d).card = (edges c X Z d).card := by exact_mod_cast eq
  have h := abs_lt.mp (ok d)
  rw [right_inter] at h
  constructor <;> linarith [rich d]

/-- Thin X, and extend the result to exactly m sources. The two real
inequalities expose the rounding room needed for the prescribed size and
the retained edge budget. -/
theorem thin_source (n : ℕ) (hn : 0 < n) (p δ : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (δ0 : 0 < δ)
    (gate : 4*(n:ℝ)*Real.exp (-(min (1/4:ℝ) (δ/96))*δ*n/2) < 1) : ∀ c : Host n → Host n → Fin n, (∀ u v, c u v = c v u) →
      (∀ u d, (neighbours c u d).card = 2) → ∀ X Z : Finset (Host n), ∀ m : ℕ,
      m ≤ X.card → p*X.card+δ*n ≤ m →
      ∃ Y ⊆ X, Y.card = m ∧ ∀ d, p*(edges c X Z d).card-δ*n ≤ ((edges c Y Z d).card:ℝ) := by
  have sample := KotzigRepleteSamplingFinite.sample n hn p δ p0 p1 δ0 gate
  intro c sym two X Z m mx budget
  obtain ⟨U,sz,ok⟩ := counts p δ sample (edges c X Z) Prod.fst X
    (fun d u => load c sym two X Z d u _ (fun _ => .inl rfl))
  have bound : (X ∩ U).card ≤ m := by exact_mod_cast (show ((X ∩ U).card:ℝ) ≤ m by linarith [(abs_lt.mp sz).2])
  obtain ⟨Y,uy,yx,size⟩ := exists_subsuperset_card_eq inter_subset_left bound mx
  refine ⟨Y,yx,size,fun d => ?_⟩
  have lo := (abs_lt.mp (ok d)).1
  rw [left_inter] at lo
  have mono : edges c (X ∩ U) Z d ⊆ edges c Y Z d := by
    intro e he
    obtain ⟨h,rest⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨uy (mem_product.mp h).1,(mem_product.mp h).2⟩,rest⟩
  linarith [show ((edges c (X ∩ U) Z d).card:ℝ) ≤ (edges c Y Z d).card by exact_mod_cast card_le_card mono]


end KotzigRepletePartitionFinite
