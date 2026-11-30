import research.KotzigPathSwitcher
import research.KotzigSwitcher

/-! # Packing two-colour path switchers with disjoint supports -/
namespace KotzigPathSwitchPacking
open Finset KotzigRandomSwitcher

structure Pair (n : ℕ) where
  first : Fin 8 → Fin (2*n+1)
  second : Fin 8 → Fin (2*n+1)
  palette : Finset (Fin n)

def Pair.vertices {n : ℕ} (g : Pair n) : Finset (Fin (2*n+1)) :=
  univ.image (fun i : Fin 6 => g.first i.castSucc.succ) ∪
    univ.image (fun i : Fin 6 => g.second i.castSucc.succ)

structure Pair.Works {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1)) (a b : Fin n)
    (g : Pair n) : Prop where
  first_injective : Function.Injective g.first
  second_injective : Function.Injective g.second
  first_start : g.first 0=u
  first_finish : g.first 7=v
  second_start : g.second 0=u
  second_finish : g.second 7=v
  card : g.palette.card=6
  first_fresh : a ∉ g.palette
  second_fresh : b ∉ g.palette
  first_rainbow : Function.Injective (fun i : Fin 7 => nd n hn (g.first i.castSucc) (g.first i.succ))
  second_rainbow : Function.Injective (fun i : Fin 7 => nd n hn (g.second i.castSucc) (g.second i.succ))
  first_colours : univ.image (fun i : Fin 7 => nd n hn (g.first i.castSucc) (g.first i.succ))=insert a g.palette
  second_colours : univ.image (fun i : Fin 7 => nd n hn (g.second i.castSucc) (g.second i.succ))=insert b g.palette

theorem vertices_card {n : ℕ} (g : Pair n) : g.vertices.card ≤ 12 := by
  have h := card_union_le (univ.image (fun i : Fin 6 => g.first i.castSucc.succ))
    (univ.image (fun i : Fin 6 => g.second i.castSucc.succ))
  have h₁ := card_image_le (s:=univ) (f:=fun i : Fin 6 => g.first i.castSucc.succ)
  have h₂ := card_image_le (s:=univ) (f:=fun i : Fin 6 => g.second i.castSucc.succ)
  simp only [card_univ,Fintype.card_fin] at h₁ h₂
  dsimp only [Pair.vertices]
  omega

theorem one {n : ℕ} (hn : 0 < n) (u v : Fin (2*n+1)) (uv : u ≠ v)
    (a b : Fin n) (ab : a ≠ b) (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (room : 12*X.card+8*D.card+100 < 2*n+1) :
    ∃ g : Pair n, g.Works hn u v a b ∧ Disjoint g.vertices X ∧ Disjoint g.palette D := by
  obtain ⟨P,Q,C,pi,qi,p₀,p₁,q₀,q₁,avoid,cc,cd,ac,bc,pr,qr,pc,qc⟩ :=
    KotzigPathSwitcher.switcher hn a b ab u v uv X D room
  refine ⟨⟨P,Q,C⟩,⟨pi,qi,p₀,p₁,q₀,q₁,cc,ac,bc,pr,qr,pc,qc⟩,?_,cd⟩
  apply disjoint_left.mpr
  intro w hw hx
  rcases mem_union.mp hw with hw|hw
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact (avoid i).1 hx
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact (avoid i).2 hx

theorem pack {n t : ℕ} (hn : 0 < n) (u v : Fin t → Fin (2*n+1))
    (a b : Fin t → Fin n) (uv : ∀ i, u i ≠ v i) (ab : ∀ i, a i ≠ b i)
    (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (room : 12*(X.card+12*t)+8*(D.card+6*t)+100 < 2*n+1) :
    ∃ G : Fin t → Pair n,
      (∀ i, (G i).Works hn (u i) (v i) (a i) (b i) ∧
        Disjoint (G i).vertices X ∧ Disjoint (G i).palette D) ∧
      Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
        Disjoint (G i).palette (G j).palette) := by
  classical
  obtain ⟨G,ok,apart⟩ := KotzigSwitcher.pack Pair.vertices Pair.palette 12 6 t
    (fun i g => g.Works hn (u i) (v i) (a i) (b i) ∧
      Disjoint g.vertices X ∧ Disjoint g.palette D) (by
      intro i Vdone Cdone hv hc
      have vcap := card_union_le X Vdone
      have ccap := card_union_le D Cdone
      have vi := i.isLt
      obtain ⟨g,works,vs,cs⟩ := one hn (u i) (v i) (uv i) (a i) (b i) (ab i)
        (X ∪ Vdone) (D ∪ Cdone) (by omega)
      exact ⟨g,⟨works,vs.mono_right subset_union_left,cs.mono_right subset_union_left⟩,
        vertices_card g,works.card.le,vs.mono_right subset_union_right,cs.mono_right subset_union_right⟩)
  exact ⟨G,fun i => (ok i).1,apart⟩

end KotzigPathSwitchPacking
