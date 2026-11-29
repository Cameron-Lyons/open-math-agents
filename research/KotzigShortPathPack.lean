import research.KotzigCoreLeaves

/-! # Many colour- and internally vertex-disjoint length-three paths
A direct packing argument for the cyclic near-distance colouring. For fixed
distinct x,v the unique possible midpoint is the only extra obstruction to
making the last two edges of u,x,y,v use different colours. -/
namespace KotzigShortPathPack
open Finset KotzigCyclicPrescribed KotzigRandomSwitcher KotzigLeaf KotzigReservoir

structure Path₃ (n : ℕ) where
  u : Host n
  x : Host n
  y : Host n
  v : Host n

def inner {n} (P : Path₃ n) : Finset (Host n) := {P.x,P.y}
noncomputable def palette {n} (hn : 0 < n) (P : Path₃ n) : Finset (Fin n) :=
  {nd n hn P.u P.x,nd n hn P.x P.y,nd n hn P.y P.v}
noncomputable def block {n} (hn : 0 < n) (P : Path₃ n) : Finset (Fin n ⊕ Host n) := (palette hn P).disjSum (inner P)

structure Valid {n} (hn : 0 < n) (P : Path₃ n) : Prop where
  distinct : [P.u,P.x,P.y,P.v].Nodup
  rainbow : [nd n hn P.u P.x,nd n hn P.x P.y,nd n hn P.y P.v].Nodup

theorem block_size {n} (hn : 0 < n) (P : Path₃ n) : (block hn P).card ≤ 5 := by
  unfold block inner palette
  rw [card_disjSum]
  have h₁ := card_insert_le (nd n hn P.u P.x) {nd n hn P.x P.y,nd n hn P.y P.v}
  have h₂ := card_insert_le (nd n hn P.x P.y) {nd n hn P.y P.v}
  have h₃ := card_insert_le P.x {P.y}
  simp only [card_singleton] at *
  omega

private theorem mid {n : ℕ} (hn : 0 < n) {x y v : Host n} (xy : x ≠ y) (yv : y ≠ v) (xv : x ≠ v)
    (co : nd n hn x y = nd n hn y v) : y+y=x+v := by
  let d := nd n hn y v
  have a := (nd_eq_iff hn xy.symm d).mp ((nd_symm hn y x).trans co)
  have b := (nd_eq_iff hn yv d).mp rfl
  simp only [endpoints,mem_insert,mem_singleton] at a b
  rcases a with e|e <;> rcases b with h|h
  · exact (xv (e.trans h.symm)).elim
  · rw [e,h]; abel
  · rw [e,h]; abel
  · exact (xv (e.trans h.symm)).elim

private theorem unused {A : Type*} [Fintype A] [DecidableEq A] (S : Finset A) (room : S.card < Fintype.card A) :
    ∃ x, x ∉ S := by
  obtain ⟨x,_,h⟩ := exists_mem_notMem_of_card_lt_card (s:=S) (t:=univ) (by simpa using room)
  exact ⟨x,h⟩

theorem path_avoiding {n : ℕ} (hn : 0 < n) (u v : Host n) (uv : u ≠ v) (X : Finset (Host n)) (D : Finset (Fin n))
    (room : X.card+4*D.card+8 < 2*n+1) :
    ∃ P : Path₃ n, P.u=u ∧ P.v=v ∧ Valid hn P ∧ Disjoint (inner P) X ∧ Disjoint (palette hn P) D := by
  classical
  let c := nd n hn
  let N (s : Finset (Fin n)) (w : Host n) := s.biUnion (neighbours c w)
  have bound s w : (N s w).card ≤ 2*s.card := by
    simpa [N,Nat.mul_comm] using card_biUnion_le_card_mul s (neighbours c w) 2 (fun d _ => (nd_two hn w d).le)
  have good {s : Finset (Fin n)} {w z : Host n} (ne : z ≠ w) (free : z ∉ N s w) : c w z ∉ s :=
    fun hd => free (mem_biUnion.mpr ⟨_,hd,mem_filter.mpr ⟨mem_univ _,ne,rfl⟩⟩)
  let B := insert u (insert v (X ∪ N D u))
  have bcard : B.card ≤ X.card+2*D.card+2 := by
    have h := card_insert_le u (insert v (X ∪ N D u))
    have h' := card_insert_le v (X ∪ N D u)
    have h'' := card_union_le X (N D u)
    dsimp only [B]; have := bound D u; omega
  obtain ⟨x,xo⟩ := unused B (by simp [Host]; omega)
  have xout : x ≠ u ∧ x ≠ v ∧ x ∉ X ∧ x ∉ N D u := by simpa [B] using xo
  let a := c u x
  have af : a ∉ D := good xout.1 xout.2.2.2
  let D' := insert a D
  let midpoints := univ.filter (fun z : Host n => z+z=x+v)
  have midcap : midpoints.card ≤ 1 := card_le_one.mpr (fun _ hi _ hj =>
    midpoint_injective ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  let C := insert u (insert v (insert x (X ∪ midpoints ∪ N D' x ∪ N D' v)))
  have ccard : C.card ≤ X.card+4*D.card+8 := by
    have h := card_insert_le u (insert v (insert x (X ∪ midpoints ∪ N D' x ∪ N D' v)))
    have h' := card_insert_le v (insert x (X ∪ midpoints ∪ N D' x ∪ N D' v))
    have h'' := card_insert_le x (X ∪ midpoints ∪ N D' x ∪ N D' v)
    have z := card_union_le (X ∪ midpoints ∪ N D' x) (N D' v)
    have z' := card_union_le (X ∪ midpoints) (N D' x)
    have z'' := card_union_le X midpoints
    have dx := bound D' x
    have dv := bound D' v
    have sc : D'.card ≤ D.card+1 := card_insert_le ..
    dsimp only [C]; omega
  obtain ⟨y,yo⟩ := unused C (by simp [Host]; omega)
  have yout : y ≠ u ∧ y ≠ v ∧ y ≠ x ∧ y ∉ X ∧ y+y ≠ x+v ∧ y ∉ N D' x ∧ y ∉ N D' v := by
    simpa [C,midpoints,and_assoc] using yo
  obtain ⟨yu,yv,yx,yX,no,yNx,yNv⟩ := yout
  have middle := good yx yNx
  have last : c y v ∉ D' := by change nd n hn y v ∉ D'; rw [nd_symm hn y v]; exact good yv yNv
  have mc : c x y ≠ c y v := fun eq => no (mid hn yx.symm yv xout.2.1 eq)
  refine ⟨⟨u,x,y,v⟩,rfl,rfl,⟨?_,?_⟩,?_,?_⟩
  · simpa [List.nodup_cons,and_assoc] using (show u ≠ x ∧ u ≠ y ∧ u ≠ v ∧ x ≠ y ∧ x ≠ v ∧ y ≠ v by grind)
  · change [a,c x y,c y v].Nodup
    simp [D'] at middle last
    simp [List.nodup_cons]; grind
  · simp [inner,Finset.disjoint_left]; grind
  · change Disjoint {a,c x y,c y v} D
    simp [D'] at middle last
    simp [Finset.disjoint_left]; grind

/-- For each prescribed pair, linearly many deterministic paths with disjoint
five-coordinate footprints. This packing is constructed before sampling. -/
theorem pack {n : ℕ} (hn : 0 < n) (u v : Host n) (uv : u ≠ v) (m : ℕ) (room : 14*m+8 < 2*n+1) :
    ∃ f : Fin m → Path₃ n, (∀ i, (f i).u=u ∧ (f i).v=v ∧ Valid hn (f i)) ∧
      Pairwise (fun i j => Disjoint (block hn (f i)) (block hn (f j))) := by
  obtain ⟨f,all,sep⟩ := KotzigSwitcher.pack inner (palette hn) 2 3 m
    (fun _ P => P.u=u ∧ P.v=v ∧ Valid hn P) (by
      intro i X D xs ds
      obtain ⟨P,a,b,h,dv,dc⟩ := path_avoiding hn u v uv X D (by have := i.isLt; omega)
      refine ⟨P,⟨a,b,h⟩,?_,?_,dv,dc⟩
      · simpa [inner] using (card_insert_le P.x {P.y})
      · have a := card_insert_le (nd n hn P.u P.x) {nd n hn P.x P.y,nd n hn P.y P.v}
        have b := card_insert_le (nd n hn P.x P.y) {nd n hn P.y P.v}
        simp only [card_singleton] at b
        dsimp [palette]; omega)
  refine ⟨f,fun i => (all i).1,fun i j ne => ?_⟩
  apply disjoint_left.mpr
  intro a hi hj
  cases a with
  | inl k => exact disjoint_left.mp (sep ne).2 (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj)
  | inr w => exact disjoint_left.mp (sep ne).1 (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj)

end KotzigShortPathPack
