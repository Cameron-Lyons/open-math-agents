import research.KotzigRepleteSampling

/-! # Partitioning replete colour classes
In the cyclic near-distance host, any collection of colour classes of linear
size survives a balanced split of the target set. A small prescribed-size
source subset can also retain a linear supply of every colour. -/
namespace KotzigRepletePartition
open Finset Filter KotzigRandomSwitcher KotzigCyclicPrescribed

private theorem counts {n : ℕ} (p δ : ℝ)
    (sample : ∀ a : Option (Fin n) → Host n → ℕ, (∀ j i, a j i ≤ 4) →
      ∃ U : Finset (Host n), ∀ j,
        |((∑ i ∈ U, a j i : ℕ) : ℝ)-p*(∑ i, a j i : ℕ)| < δ*n)
    {A : Type*} [DecidableEq A] (E : Fin n → Finset A) (f : A → Host n) (X : Finset (Host n))
    (cap : ∀ d u, ((E d).filter (fun e => f e = u)).card ≤ 4) :
    ∃ U : Finset (Host n),
      |((X ∩ U).card:ℝ)-p*X.card| < δ*n ∧
      ∀ d, |(((E d).filter (fun e => f e ∈ U)).card:ℝ)-p*(E d).card| < δ*n := by
  let a : Option (Fin n) → Host n → ℕ
    | none, u => if u ∈ X then 1 else 0
    | some d, u => ((E d).filter (fun e => f e = u)).card
  obtain ⟨U,ok⟩ := sample a (fun j u => by
    cases j with
    | none => dsimp [a]; split <;> decide
    | some d => exact cap d u)
  refine ⟨U,?_,?_⟩
  · simpa [a,sum_boole,filter_mem_eq_inter,inter_comm] using ok none
  · intro d
    simpa [a,sum_card_fiberwise_eq_card_filter] using ok (some d)

private theorem load {n : ℕ} (c : Host n → Host n → Fin n) (sym : ∀ u v, c u v = c v u)
    (two : ∀ u d, (neighbours c u d).card = 2) (X Z : Finset (Host n)) (d : Fin n) (u : Host n)
    (f : Host n × Host n → Host n) (side : ∀ e, f e = e.1 ∨ f e = e.2) :
    ((edges c X Z d).filter (fun e => f e = u)).card ≤ 4 := by
  apply le_trans (card_le_card ?_) (edge_load c sym two X Z d u)
  intro e he
  obtain ⟨em,h⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨em, (side e).imp (fun v => v.symm.trans h) (fun v => v.symm.trans h)⟩

private theorem left_inter {V K : Type*} [DecidableEq V] [DecidableEq K]
    (c : V → V → K) (X Z U : Finset V) (d : K) :
    (edges c X Z d).filter (fun e => e.1 ∈ U) = edges c (X ∩ U) Z d := by
  ext e
  simp only [edges,mem_filter,mem_product,mem_inter]
  tauto

private theorem right_inter {V K : Type*} [DecidableEq V] [DecidableEq K]
    (c : V → V → K) (X Z U : Finset V) (d : K) :
    (edges c X Z d).filter (fun e => e.2 ∈ U) = edges c X (Z ∩ U) d := by
  ext e
  simp only [edges,mem_filter,mem_product,mem_inter]
  tauto

/-- Deleting A from the source loses at most four edges per deleted vertex
in each colour class, even when X and Z overlap. -/
theorem deletion {n : ℕ} (c : Host n → Host n → Fin n) (sym : ∀ u v, c u v = c v u)
    (two : ∀ u d, (neighbours c u d).card = 2) (X Z A : Finset (Host n)) (d : Fin n) :
    (edges c X Z d).card ≤ (edges c (X \ A) Z d).card + 4*A.card := by
  let E := edges c X Z d
  have counts := sum_card_fiberwise_eq_card_filter E A Prod.fst
  have bound : (E.filter (fun e => e.1 ∈ A)).card ≤ 4*A.card := by
    rw [← counts]
    simpa [Nat.mul_comm] using (sum_le_sum (s:=A) (g:=fun _ => 4)
      (fun i _ => load c sym two X Z d i _ (fun _ => .inl rfl)))
  have eq : E.filter (fun e => e.1 ∉ A) = edges c (X \ A) Z d := by
    ext e; simp only [E,edges,mem_filter,mem_product,Finset.mem_sdiff]; tauto
  have sum := card_filter_add_card_filter_not (s:=E) (fun e => e.1 ∈ A)
  rw [eq] at sum
  change E.card ≤ _
  omega

/-- Divide Z into two disjoint pieces, each retaining at least one third of
the given linear lower bound for every colour simultaneously. -/
theorem split_target (ξ : ℝ) (ξ0 : 0 < ξ) : ∀ᶠ n : ℕ in atTop,
    ∀ c : Host n → Host n → Fin n, (∀ u v, c u v = c v u) → (∀ u d, (neighbours c u d).card = 2) →
    ∀ X Z : Finset (Host n), (∀ d, ξ*n ≤ ((edges c X Z d).card:ℝ)) →
    ∃ Z₁ Z₂, Disjoint Z₁ Z₂ ∧ Z₁ ∪ Z₂ = Z ∧ ∀ d,
      ξ*n/3 ≤ ((edges c X Z₁ d).card:ℝ) ∧ ξ*n/3 ≤ ((edges c X Z₂ d).card:ℝ) := by
  filter_upwards [KotzigRepleteSampling.sample (1/2:ℝ) (ξ/6) (by norm_num) (by norm_num) (by positivity)] with n sample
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
theorem thin_source (p δ : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (δ0 : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ c : Host n → Host n → Fin n, (∀ u v, c u v = c v u) →
      (∀ u d, (neighbours c u d).card = 2) → ∀ X Z : Finset (Host n), ∀ m : ℕ,
      m ≤ X.card → p*X.card+δ*n ≤ m →
      ∃ Y ⊆ X, Y.card = m ∧ ∀ d, p*(edges c X Z d).card-δ*n ≤ ((edges c Y Z d).card:ℝ) := by
  filter_upwards [KotzigRepleteSampling.sample p δ p0 p1 δ0] with n sample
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

end KotzigRepletePartition
