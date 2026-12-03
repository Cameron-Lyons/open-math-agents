import OMAReductions.R_mo_440308_R1

-- Credit: @Cameron-Lyons
open Filter Topology

theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  intro X _ _ f hfinite y hy
  have bound : ∀ᶠ z in 𝓝 y, f z ≤ f y := hy
  have other : ∀ᶠ z in 𝓝[≠] y, ¬ IsLocalMax f z :=
    nhdsNE_le_cofinite y hfinite.compl_mem_cofinite
  filter_upwards [bound.filter_mono nhdsWithin_le_nhds,
    bound.eventually_nhds.filter_mono nhdsWithin_le_nhds, other] with z hz hnear hother
  apply lt_of_le_of_ne hz
  intro he
  apply hother
  show ∀ᶠ w in 𝓝 z, f w ≤ f z
  rwa [he]
