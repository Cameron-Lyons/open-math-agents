import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

/-!
# Bipartite graphs from two partitions of a connected n-chromatic graph

Source: https://mathoverflow.net/questions/152578
Credit: @Cameron-Lyons

A relation H on two labelled copies of Fin k specifies the bipartite graph.
Permuting either copy only relabels the same graph. Each edge of the original
graph contributes both orientations when its endpoints are read in the two
partitions. Surjective class maps ensure that each part is nonempty.

The first question uses proper optimal colourings. For the second, the author
clarifies that there are no restrictions on the partitions (comment 552851).
A separate coordinate then records an optimal proper colouring of the graph.

The classification is a finite recognition criterion in terms of H. Build a
graph of possible vertex labels, allowing adjacency only if both crossed
entries of H are present. Test its connected components for chromatic number,
nonempty parts, and realization of every prescribed entry. The graph has n²
vertices in the first case and n*k² in the second. The density question is
stated in terms of the edge count out of k² possible edges. The maximum is
attained for optimal partitions for every n≥3.
-/

namespace BipartitePartitions
open SimpleGraph

def Projects {V : Type*} {k : ℕ} (G : SimpleGraph V) (r c : V → Fin k) (H : Fin k → Fin k → Prop) :=
  Function.Surjective r ∧ Function.Surjective c ∧
  ∀ i j, H i j ↔ ∃ x y, G.Adj x y ∧ r x = i ∧ c y = j

def compatibility {A : Type*} {k : ℕ} (B : SimpleGraph A) (r c : A → Fin k)
    (H : Fin k → Fin k → Prop) : SimpleGraph A where
  Adj x y := B.Adj x y ∧ H (r x) (c y) ∧ H (r y) (c x)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun x h => B.loopless.irrefl x h.1⟩

def componentTest {A : Type} {k : ℕ} (n : ℕ) (B : SimpleGraph A)
    (r c : A → Fin k) (H : Fin k → Fin k → Prop) : Prop :=
  ∃ C : (compatibility B r c H).ConnectedComponent,
    C.toSimpleGraph.chromaticNumber = n ∧
    Projects C.toSimpleGraph (fun x => r x.val) (fun x => c x.val) H


/-- The finite pattern graph B carries a proper n-colouring. The homomorphism
to B encodes the labels of each vertex in the proposed realization. -/
theorem recognition {A : Type} {k n : ℕ} {B : SimpleGraph A} (hb : B.Colorable n)
    (r c : A → Fin k) (H : Fin k → Fin k → Prop) :
    (∃ (V : Type) (G : SimpleGraph V) (f : G →g B),
      G.Connected ∧ G.chromaticNumber = n ∧ Projects G (r ∘ f) (c ∘ f) H) ↔
    componentTest n B r c H := by
  let K := compatibility B r c H
  constructor
  · rintro ⟨V,G,f,hG,hχ,hr,hc,hp⟩
    let F : G →g K :=
      ⟨f,fun {x y} h => ⟨f.map_rel' h,
        (hp _ _).mpr ⟨x,y,h,rfl,rfl⟩,(hp _ _).mpr ⟨y,x,h.symm,rfl,rfl⟩⟩⟩
    obtain ⟨v⟩ := hG.nonempty
    let C := K.connectedComponentMk (F v)
    have hmem (x : V) : F x ∈ C.supp :=
      SimpleGraph.ConnectedComponent.sound ((hG.preconnected x v).map F)
    let e : G →g C.toSimpleGraph := ⟨fun x => ⟨F x,hmem x⟩,fun h => F.map_rel' h⟩
    let π : C.toSimpleGraph →g B := ⟨fun x => x.val,fun h => h.1⟩
    refine ⟨C,le_antisymm (hb.of_hom π).chromaticNumber_le
      (hχ ▸ SimpleGraph.chromaticNumber_mono_of_hom e),?_,?_,?_⟩
    · intro i
      obtain ⟨x,hx⟩ := hr i
      exact ⟨e x,hx⟩
    · intro j
      obtain ⟨y,hy⟩ := hc j
      exact ⟨e y,hy⟩
    · intro i j
      constructor
      · intro hij
        obtain ⟨x,y,h,hx,hy⟩ := (hp i j).mp hij
        exact ⟨e x,e y,e.map_rel' h,hx,hy⟩
      · rintro ⟨x,y,h,rfl,rfl⟩
        exact h.2.1
  · rintro ⟨C,hχ,hp⟩
    let f : C.toSimpleGraph →g B := ⟨fun x => x.val,fun h => h.1⟩
    exact ⟨_,C.toSimpleGraph,f,C.connected_toSimpleGraph,hχ,hp⟩

def pairGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def tripleGraph (n k : ℕ) : SimpleGraph (Fin n × Fin k × Fin k) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

def optimal (n : ℕ) (H : Fin n → Fin n → Prop) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), G.Connected ∧ G.chromaticNumber = n ∧
    ∃ r c : G.Coloring (Fin n), Projects G r c H

def arbitrary (n k : ℕ) (H : Fin k → Fin k → Prop) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), G.Connected ∧ G.chromaticNumber = n ∧
    ∃ r c : V → Fin k, Projects G r c H

noncomputable def edgeCount {k : ℕ} (H : Fin k → Fin k → Prop) : ℕ :=
  Nat.card {p : Fin k × Fin k // H p.1 p.2}

private theorem pair_colorable (n : ℕ) : (pairGraph n).Colorable n :=
  ⟨⟨Prod.fst,fun h => h.1⟩⟩

theorem optimal_test (n : ℕ) (H : Fin n → Fin n → Prop) :
    optimal n H ↔ componentTest n (pairGraph n) Prod.fst Prod.snd H := by
  rw [← recognition (pair_colorable n)]
  constructor
  · rintro ⟨V,G,hG,hχ,r,c,hp⟩
    let f : G →g pairGraph n :=
      ⟨fun v => (r v,c v),fun {x y} h => ⟨r.valid h,c.valid h⟩⟩
    exact ⟨V,G,f,hG,hχ,hp⟩
  · rintro ⟨V,G,f,hG,hχ,hp⟩
    let r : G.Coloring (Fin n) := ⟨fun v => (f v).1,fun h => (f.map_rel' h).1⟩
    let c : G.Coloring (Fin n) := ⟨fun v => (f v).2,fun h => (f.map_rel' h).2⟩
    exact ⟨V,G,hG,hχ,r,c,hp⟩

theorem arbitrary_test (n k : ℕ) (H : Fin k → Fin k → Prop) :
    arbitrary n k H ↔ componentTest n (tripleGraph n k) (fun x => x.2.1) (fun x => x.2.2) H := by
  have hc : (tripleGraph n k).Colorable n := ⟨⟨Prod.fst,fun h => h⟩⟩
  rw [← recognition hc]
  constructor
  · rintro ⟨V,G,hG,hχ,r,c,hp⟩
    obtain ⟨d⟩ := (chromaticNumber_le_iff_colorable.mp hχ.le)
    let f : G →g tripleGraph n k := ⟨fun v => (d v,r v,c v),fun h => d.valid h⟩
    exact ⟨V,G,f,hG,hχ,hp⟩
  · rintro ⟨V,G,f,hG,hχ,hp⟩
    exact ⟨V,G,hG,hχ,_,_,hp⟩

private theorem third {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ a : Fin n, a ≠ i ∧ a ≠ j := by
  classical
  let s : Finset (Fin n) := {i,j}
  have hcard : s.card < Fintype.card (Fin n) := by
    have h : s.card ≤ 2 := (Finset.card_insert_le i {j}).trans (by simp)
    rw [Fintype.card_fin]
    omega
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := s) (t := Finset.univ) (by simpa only [Finset.card_univ] using hcard)
  exact ⟨a,by simpa [s,not_or] using ha⟩

theorem complete_attained (n : ℕ) (hn : 3 ≤ n) : optimal n (fun _ _ => True) := by
  let G := pairGraph n
  let d : (⊤ : SimpleGraph (Fin n)) →g G := ⟨fun x => (x,x),fun h => ⟨h,h⟩⟩
  have hc : G.chromaticNumber = n := le_antisymm (pair_colorable n).chromaticNumber_le
    (by simpa using chromaticNumber_mono_of_hom d)
  let r : G.Coloring (Fin n) := ⟨Prod.fst,fun h => h.1⟩
  let c : G.Coloring (Fin n) := ⟨Prod.snd,fun h => h.2⟩
  have hG : G.Connected := by
    rw [SimpleGraph.connected_iff]
    constructor
    · intro x y
      obtain ⟨a,ha,ha'⟩ := third hn x.1 y.1
      obtain ⟨b,hb,hb'⟩ := third hn x.2 y.2
      have hx : G.Adj x (a,b) := ⟨ha.symm,hb.symm⟩
      have hy : G.Adj (a,b) y := ⟨ha',hb'⟩
      exact hx.reachable.trans hy.reachable
    · have z : Fin n := ⟨0, by omega⟩
      exact ⟨(z,z)⟩
  refine ⟨_,G,hG,hc,r,c,fun i => ⟨(i,i),rfl⟩,fun i => ⟨(i,i),rfl⟩,?_⟩
  intro i j
  obtain ⟨a,hi,hj⟩ := third hn i j
  exact ⟨fun _ => ⟨(i,a),(a,j),⟨hi.symm,hj⟩,rfl,rfl⟩,fun _ => trivial⟩

theorem edge_bounds {n k : ℕ} {H : Fin k → Fin k → Prop} (hn : 2 ≤ n)
    (hw : arbitrary n k H) : k ≤ edgeCount H ∧ edgeCount H ≤ k*k := by
  classical
  obtain ⟨V,G,hG,hχ,r,c,hr,_,hp⟩ := hw
  have : Nontrivial V := by
    by_contra h
    have : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
    have hc : G.Colorable 1 := ⟨⟨fun _ => 0,fun {x y} hxy => (hxy.ne (Subsingleton.elim x y)).elim⟩⟩
    have he := hc.chromaticNumber_le
    rw [hχ] at he
    have : n ≤ 1 := by exact_mod_cast he
    omega
  let E := {p : Fin k × Fin k // H p.1 p.2}
  have hsur : Function.Surjective (fun e : E => e.val.1) := by
    intro i
    obtain ⟨x,hx⟩ := hr i
    obtain ⟨y,hy⟩ := hG.preconnected.exists_adj_of_nontrivial x
    exact ⟨⟨(i,c y),(hp _ _).mpr ⟨x,y,hy,hx,rfl⟩⟩,rfl⟩
  exact ⟨by simpa [edgeCount,E] using Nat.card_le_card_of_surjective _ hsur,
    by simpa [edgeCount,E] using (Nat.card_le_card_of_injective (Subtype.val : E → Fin k × Fin k) Subtype.val_injective)⟩
theorem main :
    (∀ n (H : Fin n → Fin n → Prop),
      optimal n H ↔ componentTest n (pairGraph n) Prod.fst Prod.snd H) ∧
    (∀ n k, k ≤ n → ∀ H : Fin k → Fin k → Prop,
      arbitrary n k H ↔ componentTest n (tripleGraph n k)
        (fun x => x.2.1) (fun x => x.2.2) H) ∧
    (∀ n k, 2 ≤ n → k ≤ n → ∀ H : Fin k → Fin k → Prop,
      arbitrary n k H → k ≤ edgeCount H ∧ edgeCount H ≤ k*k) ∧
    (∀ n, 3 ≤ n → optimal n (fun _ _ => True)) := by
  exact ⟨optimal_test,fun n k _ => arbitrary_test n k,fun _ _ hn _ _ => edge_bounds hn,complete_attained⟩

#print axioms main

end BipartitePartitions
