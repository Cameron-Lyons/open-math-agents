import research.KotzigPathAbsorberEntrance
import research.KotzigPathJunctions
import research.KotzigPathSwitchSelection

/-! # The pieces of the one-in-one-hundred path absorber -/
namespace KotzigPathAbsorberData
open Finset KotzigRandomSwitcher KotzigPathSwitchPacking

theorem prepare {n : ℕ} (hn : 0 < n) (c : Fin 100 ↪ Fin n)
    (u v : Fin (2*n+1)) (X : Finset (Fin (2*n+1))) (D : Finset (Fin n))
    (room : 101*X.card+200*D.card+40000 < 2*n+1) :
    ∃ (a : Fin (2*n+1)) (y : Fin 100 ↪ Fin (2*n+1)) (d : Fin 100 ↪ Fin n)
      (b : Fin 100 ↪ Fin (2*n+1)) (G : Fin 99 → Pair n),
      a ≠ u ∧ a ≠ v ∧ a ∉ X ∧
      (∀ i, y i ≠ u ∧ y i ≠ a ∧ y i ≠ v ∧ y i ∉ X) ∧
      (∀ i, d i ∉ univ.image c ∪ D) ∧
      (∀ i, nd n hn u (y i)=d i ∧ nd n hn (y i) a=c i) ∧
      b 0=a ∧ b 99=v ∧
      (∀ i, b i=a ∨ b i=v ∨ b i ∉ X ∪ univ.image y ∪ {u}) ∧
      (∀ i, (G i).Works hn (b i.castSucc) (b i.succ) (d i.castSucc) (d i.succ) ∧
        Disjoint (G i).vertices (X ∪ univ.image y ∪ {u} ∪ univ.image b) ∧
        Disjoint (G i).palette (univ.image c ∪ D ∪ univ.image d)) ∧
      Pairwise (fun i j => Disjoint (G i).vertices (G j).vertices ∧
        Disjoint (G i).palette (G j).palette) := by
  classical
  obtain ⟨a,y,d,au,av,ax,ys,ds,edges⟩ :=
    KotzigPathAbsorberEntrance.entrance hn c u v X D (by omega)
  let Z := X ∪ univ.image y ∪ {u}
  have zc : Z.card ≤ X.card+101 := by
    have h₁ := card_union_le X (univ.image y)
    have h₂ := card_union_le (X ∪ univ.image y) {u}
    have h₃ := card_image_le (s:=univ) (f:=y)
    simp only [card_univ,Fintype.card_fin,card_singleton] at h₂ h₃
    dsimp only [Z]
    omega
  obtain ⟨b,b₀,b₁,_,bs⟩ := KotzigPathJunctions.choose 98 a v av Z (by
    simp only [Fintype.card_fin]
    omega)
  have vc : (Z ∪ univ.image b).card ≤ X.card+201 := by
    have h₁ := card_union_le Z (univ.image b)
    have h₂ := card_image_le (s:=univ) (f:=b)
    simp only [card_univ,Fintype.card_fin] at h₂
    omega
  have cc : (univ.image c ∪ D ∪ univ.image d).card ≤ D.card+200 := by
    have h₁ := card_union_le (univ.image c) D
    have h₂ := card_union_le (univ.image c ∪ D) (univ.image d)
    have h₃ := card_image_le (s:=univ) (f:=c)
    have h₄ := card_image_le (s:=univ) (f:=d)
    simp only [card_univ,Fintype.card_fin] at h₃ h₄
    omega
  have adjacent {A : Type} (f : Fin 100 ↪ A) (i : Fin 99) : f i.castSucc ≠ f i.succ := by
    intro eq
    have h := congrArg Fin.val (f.injective eq)
    simp at h
  obtain ⟨G,works,apart⟩ := KotzigPathSwitchPacking.pack hn
    (fun i : Fin 99 => b i.castSucc) (fun i => b i.succ)
    (fun i => d i.castSucc) (fun i => d i.succ) (adjacent b) (adjacent d)
    (Z ∪ univ.image b) (univ.image c ∪ D ∪ univ.image d) (by nlinarith only [vc,cc,room])
  exact ⟨a,y,d,b,G,au,av,ax,ys,ds,edges,b₀,b₁,bs,works,apart⟩

end KotzigPathAbsorberData
