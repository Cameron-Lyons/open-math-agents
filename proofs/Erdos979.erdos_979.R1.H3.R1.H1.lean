import OMAReductions.R_Erdos979_erdos_979_R1_H3_R1

-- Credit: @Cameron-Lyons
/-! Cofinal finite witnesses in @Oceanswave's reduction bound the limsup from below. -/

open Erdos979 Filter

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H3_R1.H1 := by
  intro witnesses k hk
  apply ENat.eq_top_iff_forall_ge.mpr
  intro M
  apply le_limsup_of_frequently_le'
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, T, hcard, hT⟩ := witnesses k hk M N
  refine ⟨n, hn, ?_⟩
  have hsub : (T : Set (Multiset ℕ)) ⊆ solutionSet n k := hT
  calc
    (M : ℕ∞) ≤ (T.card : ℕ∞) := by exact_mod_cast hcard
    _ = (T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
    _ ≤ (solutionSet n k).encard := Set.encard_le_encard hsub
