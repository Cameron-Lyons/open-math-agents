import OMAReductions.R_mo_261273_R1

/-!
# Proof of `mo-261273.R1.H1`

Given a finite connected graph `G` on `Fin n` with distinct vertices `u ≠ v` of degree `3`, all
other vertices of degree `4`, and a unique Hamiltonian `u`-`v` path `p₀`, we construct the doubled
graph `F` on `Fin (2 * n)` consisting of two disjoint copies of `G` (`inl x = x`, `inr x = n + x`)
joined only by the two cut edges `{inl u, inr u}` and `{inl v, inr v}`.
1. `F` is connected and `4`-regular.
2. The walk `P = cons (inl u ~ inr u) ((p₀.map emb1).append (cons (inr v ~ inl v) (p₀.reverse.map emb0)))`
   is a Hamiltonian cycle of `F` based at `inl u`.
3. Every Hamiltonian cycle `q` of `F` based at `inl u` must use the cut edge `{inl u, inr u}` at
   one of its two ends (otherwise its interior path `q.tail` would have to cross from Copy 0 to
   Copy 1 and back using only `{inl v, inr v}`, repeating `inl v`). Orienting `q` (taking `q` or
   `q.reverse`) so that its first step is `inl u → inr u`, its remaining path crosses from Copy 1
   to Copy 0 exactly once via `inr v → inl v` and yields Hamiltonian `u`-`v` paths in both copies,
   which must equal `p₀` by uniqueness. Hence `q = P` or `q = P.reverse`.
-/

namespace OMA.Proof_mo_261273_R1_H1

open SimpleGraph

private def inl {n : ℕ} (x : Fin n) : Fin (2 * n) := ⟨x.val, by omega⟩
private def inr {n : ℕ} (x : Fin n) : Fin (2 * n) := ⟨n + x.val, by omega⟩

private lemma inl_inj {n : ℕ} : Function.Injective (@inl n) := fun a b h => by
  have := congrArg Fin.val h; dsimp [inl] at this; exact Fin.ext this

private lemma inr_inj {n : ℕ} : Function.Injective (@inr n) := fun a b h => by
  have := congrArg Fin.val h; dsimp [inr] at this; exact Fin.ext (by omega)

private lemma inl_ne_inr {n : ℕ} (x y : Fin n) : inl x ≠ inr y := fun h => by
  have := congrArg Fin.val h; dsimp [inl, inr] at this; omega

private lemma inr_ne_inl {n : ℕ} (x y : Fin n) : inr x ≠ inl y := (inl_ne_inr y x).symm

/-- The doubled graph on `Fin (2 * n)`: two copies of `G` joined by `{inl u, inr u}` and `{inl v, inr v}`. -/
private def doubleGraph {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    SimpleGraph (Fin (2 * n)) where
  Adj a b :=
    (∃ x y : Fin n, a = inl x ∧ b = inl y ∧ G.Adj x y) ∨
    (∃ x y : Fin n, a = inr x ∧ b = inr y ∧ G.Adj x y) ∨
    (a = inl u ∧ b = inr u) ∨ (a = inr u ∧ b = inl u) ∨
    (a = inl v ∧ b = inr v) ∨ (a = inr v ∧ b = inl v)
  symm := ⟨by
    intro a b h
    rcases h with ⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩
    · exact Or.inr (Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨x, y, hx, hy, hxy⟩ | ⟨x, y, hx, hy, hxy⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hxy.ne (inl_inj (hx.symm.trans hy))
    · exact hxy.ne (inr_inj (hx.symm.trans hy))
    · exact inl_ne_inr u u (h1.symm.trans h2)
    · exact inr_ne_inl u u (h1.symm.trans h2)
    · exact inl_ne_inr v v (h1.symm.trans h2)
    · exact inr_ne_inl v v (h1.symm.trans h2)⟩

private def emb0 {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : G →g doubleGraph G u v where
  toFun := inl
  map_rel' := fun h => Or.inl ⟨_, _, rfl, rfl, h⟩

private def emb1 {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : G →g doubleGraph G u v where
  toFun := inr
  map_rel' := fun h => Or.inr (Or.inl ⟨_, _, rfl, rfl, h⟩)

private lemma adj_inl_inl {n : ℕ} {G : SimpleGraph (Fin n)} {u v x y : Fin n} :
    (doubleGraph G u v).Adj (inl x) (inl y) ↔ G.Adj x y := by
  constructor
  · rintro (⟨a, b, ha, hb, hab⟩ | ⟨a, b, ha, _, _⟩ | ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨ha, _⟩)
    · rw [inl_inj ha, inl_inj hb]; exact hab
    · exact False.elim (inl_ne_inr x a ha)
    · exact False.elim (inl_ne_inr y u hb)
    · exact False.elim (inl_ne_inr x u ha)
    · exact False.elim (inl_ne_inr y v hb)
    · exact False.elim (inl_ne_inr x v ha)
  · exact fun h => Or.inl ⟨x, y, rfl, rfl, h⟩

private lemma adj_inr_inr {n : ℕ} {G : SimpleGraph (Fin n)} {u v x y : Fin n} :
    (doubleGraph G u v).Adj (inr x) (inr y) ↔ G.Adj x y := by
  constructor
  · rintro (⟨a, _, ha, _, _⟩ | ⟨a, b, ha, hb, hab⟩ | ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨_, hb⟩)
    · exact False.elim (inr_ne_inl x a ha)
    · rw [inr_inj ha, inr_inj hb]; exact hab
    · exact False.elim (inr_ne_inl x u ha)
    · exact False.elim (inr_ne_inl y u hb)
    · exact False.elim (inr_ne_inl x v ha)
    · exact False.elim (inr_ne_inl y v hb)
  · exact fun h => Or.inr (Or.inl ⟨x, y, rfl, rfl, h⟩)

private lemma adj_inl_inr {n : ℕ} {G : SimpleGraph (Fin n)} {u v x y : Fin n} :
    (doubleGraph G u v).Adj (inl x) (inr y) ↔ (x = u ∧ y = u) ∨ (x = v ∧ y = v) := by
  constructor
  · rintro (⟨_, b, _, hb, _⟩ | ⟨a, _, ha, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩)
    · exact False.elim (inr_ne_inl y b hb)
    · exact False.elim (inl_ne_inr x a ha)
    · exact Or.inl ⟨inl_inj h1, inr_inj h2⟩
    · exact False.elim (inl_ne_inr x u h1)
    · exact Or.inr ⟨inl_inj h1, inr_inj h2⟩
    · exact False.elim (inl_ne_inr x v h1)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

private lemma adj_inr_inl {n : ℕ} {G : SimpleGraph (Fin n)} {u v x y : Fin n} :
    (doubleGraph G u v).Adj (inr x) (inl y) ↔ (x = u ∧ y = u) ∨ (x = v ∧ y = v) := by
  rw [SimpleGraph.adj_comm, adj_inl_inr]
  tauto

private lemma fin_two_mul_cases {n : ℕ} (a : Fin (2 * n)) :
    (∃ x : Fin n, a = inl x) ∨ (∃ x : Fin n, a = inr x) := by
  by_cases h : a.val < n
  · left; exact ⟨⟨a.val, h⟩, Fin.ext rfl⟩
  · right; exact ⟨⟨a.val - n, by omega⟩, Fin.ext (by dsimp [inr]; omega)⟩

/-- Lift a walk in `doubleGraph G u v` whose vertices all lie in Copy 0 back to a walk in `G`. -/
private lemma lift_walk_copy0_aux {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {a b : Fin (2 * n)} (w : (doubleGraph G u v).Walk a b)
    (hall : ∀ z ∈ w.support, z.val < n)
    {x y : Fin n} (hx : a = inl x) (hy : b = inl y) :
    ∃ g : G.Walk x y, g.map (emb0 G u v) = w.copy hx hy := by
  induction w generalizing x y with
  | nil =>
    subst hx
    have hxy : x = y := inl_inj hy
    subst hxy
    exact ⟨Walk.nil, rfl⟩
  | @cons a c b hac w' ih =>
    subst hx
    have hc_lt : c.val < n := hall c (by simp)
    rcases fin_two_mul_cases c with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hxz : G.Adj x z := adj_inl_inl.mp hac
      have hall' : ∀ q ∈ w'.support, q.val < n := fun q hq => hall q (by simp [hq])
      obtain ⟨g', hg'⟩ := ih hall' rfl hy
      subst hy
      rw [Walk.copy_rfl_rfl] at hg'
      exact ⟨Walk.cons hxz g', by simp [hg']; rfl⟩
    · dsimp [inr] at hc_lt; omega

private lemma lift_walk_copy0 {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {x y : Fin n} (w : (doubleGraph G u v).Walk (inl x) (inl y))
    (hall : ∀ z ∈ w.support, z.val < n) :
    ∃ g : G.Walk x y, g.map (emb0 G u v) = w :=
  lift_walk_copy0_aux w hall rfl rfl

/-- Lift a walk in `doubleGraph G u v` whose vertices all lie in Copy 1 back to a walk in `G`. -/
private lemma lift_walk_copy1_aux {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {a b : Fin (2 * n)} (w : (doubleGraph G u v).Walk a b)
    (hall : ∀ z ∈ w.support, n ≤ z.val)
    {x y : Fin n} (hx : a = inr x) (hy : b = inr y) :
    ∃ g : G.Walk x y, g.map (emb1 G u v) = w.copy hx hy := by
  induction w generalizing x y with
  | nil =>
    subst hx
    have hxy : x = y := inr_inj hy
    subst hxy
    exact ⟨Walk.nil, rfl⟩
  | @cons a c b hac w' ih =>
    subst hx
    have hc_ge : n ≤ c.val := hall c (by simp)
    rcases fin_two_mul_cases c with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · dsimp [inl] at hc_ge; omega
    · have hxz : G.Adj x z := adj_inr_inr.mp hac
      have hall' : ∀ q ∈ w'.support, n ≤ q.val := fun q hq => hall q (by simp [hq])
      obtain ⟨g', hg'⟩ := ih hall' rfl hy
      subst hy
      rw [Walk.copy_rfl_rfl] at hg'
      exact ⟨Walk.cons hxz g', by simp [hg']; rfl⟩

private lemma lift_walk_copy1 {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {x y : Fin n} (w : (doubleGraph G u v).Walk (inr x) (inr y))
    (hall : ∀ z ∈ w.support, n ≤ z.val) :
    ∃ g : G.Walk x y, g.map (emb1 G u v) = w :=
  lift_walk_copy1_aux w hall rfl rfl

/-- A walk starting in Copy 0, avoiding `s(inl u, inr u)` and never visiting `inr v`,
stays entirely inside Copy 0. -/
private lemma stay_in_copy0 {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {a b : Fin (2 * n)} (w : (doubleGraph G u v).Walk a b)
    (ha : a.val < n)
    (hno_uu : s(inl u, inr u) ∉ w.edges)
    (hno_inrv : inr v ∉ w.support) :
    ∀ z ∈ w.support, z.val < n := by
  induction w with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    rwa [hz]
  | @cons a c b hac w' ih =>
    have ha_inl : a = inl ⟨a.val, ha⟩ := Fin.ext rfl
    have hc_lt : c.val < n := by
      by_contra hge
      push Not at hge
      have hc_inr : c = inr ⟨c.val - n, by omega⟩ := Fin.ext (by dsimp [inr]; omega)
      rw [ha_inl, hc_inr] at hac
      rcases adj_inl_inr.mp hac with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · apply hno_uu
        simp only [Walk.edges_cons, List.mem_cons]
        left
        rw [ha_inl, hc_inr, h1, h2]
      · apply hno_inrv
        simp only [Walk.support_cons, List.mem_cons]
        right
        have hc_eq : c = inr v := by rw [hc_inr, h2]
        rw [← hc_eq]
        exact Walk.start_mem_support w'
    have hno_uu' : s(inl u, inr u) ∉ w'.edges := fun h => hno_uu (by simp [h])
    have hno_inrv' : inr v ∉ w'.support := fun h => hno_inrv (by simp [h])
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ha
    · exact ih hc_lt hno_uu' hno_inrv' z hz'

/-- Any path from `a` in Copy 1 to `b` in Copy 0 avoiding `s(inl u, inr u)` splits uniquely across
the single cut edge `inr v → inl v` into a prefix in Copy 1 and a suffix in Copy 0. -/
private lemma split_path_copy1_to_copy0 {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {a b : Fin (2 * n)} (w : (doubleGraph G u v).Walk a b)
    (ha : n ≤ a.val) (hb : b.val < n)
    (hpath : w.IsPath)
    (hno_uu : s(inl u, inr u) ∉ w.edges) :
    ∃ (w₁ : (doubleGraph G u v).Walk a (inr v)) (w₂ : (doubleGraph G u v).Walk (inl v) b),
      (∀ z ∈ w₁.support, n ≤ z.val) ∧
      (∀ z ∈ w₂.support, z.val < n) ∧
      w = w₁.append (Walk.cons (adj_inr_inl.mpr (Or.inr ⟨rfl, rfl⟩)) w₂) := by
  induction w with
  | nil => omega
  | @cons a c b hac w' ih =>
    have hpath' : w'.IsPath := hpath.of_cons
    have hno_uu' : s(inl u, inr u) ∉ w'.edges := fun h => hno_uu (by simp [h])
    by_cases hc : n ≤ c.val
    · obtain ⟨w₁', w₂, hw₁', hw₂, heq⟩ := ih hc hb hpath' hno_uu'
      refine ⟨Walk.cons hac w₁', w₂, ?_, hw₂, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ha
        · exact hw₁' z hz'
      · rw [heq]; rfl
    · push Not at hc
      have ha_inr : a = inr ⟨a.val - n, by omega⟩ := Fin.ext (by dsimp [inr]; omega)
      have hc_inl : c = inl ⟨c.val, hc⟩ := Fin.ext rfl
      have hcross := adj_inr_inl.mp (ha_inr ▸ hc_inl ▸ hac)
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        apply hno_uu
        simp only [Walk.edges_cons, List.mem_cons]
        left
        rw [ha_inr, hc_inl, h1, h2, Sym2.eq_swap]
      · have ha_eq : a = inr v := by rw [ha_inr, h1]
        have hc_eq : c = inl v := by rw [hc_inl, h2]
        subst ha_eq
        subst hc_eq
        have hno_inrv : inr v ∉ w'.support := by
          have hnd := hpath.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hall0 := stay_in_copy0 w' (by dsimp [inl]; exact v.isLt) hno_uu' hno_inrv
        exact ⟨Walk.nil, w', by intro z hz; simp only [Walk.support_nil, List.mem_singleton] at hz; rw [hz]; dsimp [inr]; omega, hall0, rfl⟩

/-- A path starting in Copy 0 and ending in Copy 0 that avoids `s(inl u, inr u)` cannot visit any
vertex in Copy 1 (otherwise it would have to cross `inl v ↔ inr v` twice, repeating `inl v`). -/
private lemma no_copy1_of_copy0_path {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {a b : Fin (2 * n)} (w : (doubleGraph G u v).Walk a b)
    (ha : a.val < n) (hb : b.val < n)
    (hpath : w.IsPath)
    (hno_uu : s(inl u, inr u) ∉ w.edges) :
    ∀ z ∈ w.support, z.val < n := by
  induction w with
  | nil =>
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    rwa [hz]
  | @cons a c b hac w' ih =>
    have hpath' : w'.IsPath := hpath.of_cons
    have hno_uu' : s(inl u, inr u) ∉ w'.edges := fun h => hno_uu (by simp [h])
    by_cases hc : c.val < n
    · intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ha
      · exact ih hc hb hpath' hno_uu' z hz'
    · push Not at hc
      have ha_inl : a = inl ⟨a.val, ha⟩ := Fin.ext rfl
      have hc_inr : c = inr ⟨c.val - n, by omega⟩ := Fin.ext (by dsimp [inr]; omega)
      have hac' : (doubleGraph G u v).Adj (inl ⟨a.val, ha⟩) (inr ⟨c.val - n, by omega⟩) := by
        rwa [← ha_inl, ← hc_inr]
      rcases adj_inl_inr.mp hac' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        apply hno_uu
        simp only [Walk.edges_cons, List.mem_cons]
        left
        rw [ha_inl, hc_inr, h1, h2]
      · exfalso
        have ha_eq : a = inl v := by rw [ha_inl, h1]
        have hc_eq : c = inr v := by rw [hc_inr, h2]
        subst ha_eq
        subst hc_eq
        -- Now w' goes from inr v (Copy 1) to b (Copy 0) avoiding s(inl u, inr u),
        -- so by split_path_copy1_to_copy0 it visits inl v, contradicting hpath!
        obtain ⟨w₁, w₂, _, _, heq⟩ :=
          split_path_copy1_to_copy0 w' (by dsimp [inr]; omega) hb hpath' hno_uu'
        have hmem : inl v ∈ w'.support := by
          rw [heq]
          simp [Walk.support_append]
        have hnd := hpath.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hmem

end OMA.Proof_mo_261273_R1_H1

open SimpleGraph OMA.Proof_mo_261273_R1_H1

theorem OMA.solution : OMA.R_mo_261273_R1.H1 := by
  classical
  intro n G u v hconn huv hu_deg hv_deg hrest_deg huniq
  obtain ⟨p₀, hp₀, hp₀_uniq⟩ := huniq
  let F : SimpleGraph (Fin (2 * n)) := doubleGraph G u v
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ u))
  -- Step 1: F is connected
  have hF_conn : F.Connected := by
    have : Nonempty (Fin (2 * n)) := ⟨inl u⟩
    refine ⟨fun a b => ?_⟩
    have hreach_inl : ∀ x : Fin n, F.Reachable (inl u) (inl x) := fun x =>
      (hconn.preconnected u x).map (emb0 G u v)
    have hreach_inr : ∀ x : Fin n, F.Reachable (inl u) (inr x) := fun x =>
      (Adj.reachable (adj_inl_inr.mpr (Or.inl ⟨rfl, rfl⟩))).trans
        ((hconn.preconnected u x).map (emb1 G u v))
    have hto : ∀ z : Fin (2 * n), F.Reachable (inl u) z := fun z => by
      rcases fin_two_mul_cases z with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact hreach_inl x
      · exact hreach_inr x
    exact (hto a).symm.trans (hto b)
  -- Step 2: F is 4-regular
  have hF_deg : ∀ w : Fin (2 * n), Nat.card (F.neighborSet w) = 4 := by
    have hcard_inl : ∀ x : Fin n,
        Nat.card (F.neighborSet (inl x)) =
          Nat.card (G.neighborSet x) + (if x = u ∨ x = v then 1 else 0) := by
      intro x
      have hset : F.neighborSet (inl x) =
          (inl '' G.neighborSet x) ∪ (if x = u ∨ x = v then {inr x} else ∅) := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Set.mem_image]
        rcases fin_two_mul_cases z with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · constructor
          · intro h; left; exact ⟨y, adj_inl_inl.mp h, rfl⟩
          · rintro (⟨y', hy', hEq⟩ | h2)
            · rw [← inl_inj hEq]; exact adj_inl_inl.mpr hy'
            · split_ifs at h2 with hxv
              · exact False.elim (inl_ne_inr y x h2)
              · exact False.elim h2
        · constructor
          · intro h
            right
            rcases adj_inl_inr.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp
            · simp
          · rintro (⟨y', _, hEq⟩ | h2)
            · exact False.elim (inl_ne_inr y' y hEq)
            · split_ifs at h2 with hxv
              · rw [Set.mem_singleton_iff] at h2
                rw [inr_inj h2]
                rcases hxv with rfl | rfl
                · exact adj_inl_inr.mpr (Or.inl ⟨rfl, rfl⟩)
                · exact adj_inl_inr.mpr (Or.inr ⟨rfl, rfl⟩)
              · exact False.elim h2
      rw [hset]
      have hdisj : Disjoint (inl '' G.neighborSet x) (if x = u ∨ x = v then {inr x} else ∅) := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, _, rfl⟩ h2
        split_ifs at h2 with hxv
        · exact inl_ne_inr y x h2
        · exact h2
      have h1 : Nat.card (inl '' G.neighborSet x : Set (Fin (2 * n))) = Nat.card (G.neighborSet x) := by
        rw [Nat.card_coe_set_eq, Set.ncard_image_of_injective _ inl_inj, ← Nat.card_coe_set_eq]
      rw [Nat.card_coe_set_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        ← Nat.card_coe_set_eq, h1]
      split_ifs <;> simp
    have hcard_inr : ∀ x : Fin n,
        Nat.card (F.neighborSet (inr x)) =
          Nat.card (G.neighborSet x) + (if x = u ∨ x = v then 1 else 0) := by
      intro x
      have hset : F.neighborSet (inr x) =
          (inr '' G.neighborSet x) ∪ (if x = u ∨ x = v then {inl x} else ∅) := by
        ext z
        simp only [SimpleGraph.mem_neighborSet, Set.mem_union, Set.mem_image]
        rcases fin_two_mul_cases z with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · constructor
          · intro h
            right
            rcases adj_inr_inl.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp
            · simp
          · rintro (⟨y', _, hEq⟩ | h2)
            · exact False.elim (inr_ne_inl y' y hEq)
            · split_ifs at h2 with hxv
              · rw [Set.mem_singleton_iff] at h2
                rw [inl_inj h2]
                rcases hxv with rfl | rfl
                · exact adj_inr_inl.mpr (Or.inl ⟨rfl, rfl⟩)
                · exact adj_inr_inl.mpr (Or.inr ⟨rfl, rfl⟩)
              · exact False.elim h2
        · constructor
          · intro h; left; exact ⟨y, adj_inr_inr.mp h, rfl⟩
          · rintro (⟨y', hy', hEq⟩ | h2)
            · rw [← inr_inj hEq]; exact adj_inr_inr.mpr hy'
            · split_ifs at h2 with hxv
              · exact False.elim (inr_ne_inl y x h2)
              · exact False.elim h2
      rw [hset]
      have hdisj : Disjoint (inr '' G.neighborSet x) (if x = u ∨ x = v then {inl x} else ∅) := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, _, rfl⟩ h2
        split_ifs at h2 with hxv
        · exact inr_ne_inl y x h2
        · exact h2
      have h1 : Nat.card (inr '' G.neighborSet x : Set (Fin (2 * n))) = Nat.card (G.neighborSet x) := by
        rw [Nat.card_coe_set_eq, Set.ncard_image_of_injective _ inr_inj, ← Nat.card_coe_set_eq]
      rw [Nat.card_coe_set_eq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        ← Nat.card_coe_set_eq, h1]
      split_ifs <;> simp
    intro w
    rcases fin_two_mul_cases w with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hcard_inl x]
      by_cases hxu : x = u
      · subst hxu; rw [hu_deg]; simp
      · by_cases hxv : x = v
        · subst hxv; rw [hv_deg]; simp
        · rw [hrest_deg x hxu hxv]; simp [hxu, hxv]
    · rw [hcard_inr x]
      by_cases hxu : x = u
      · subst hxu; rw [hu_deg]; simp
      · by_cases hxv : x = v
        · subst hxv; rw [hv_deg]; simp
        · rw [hrest_deg x hxu hxv]; simp [hxu, hxv]
  -- Step 3: Construct the canonical Hamiltonian cycle P at inl u
  have h_uu : F.Adj (inl u) (inr u) := adj_inl_inr.mpr (Or.inl ⟨rfl, rfl⟩)
  have h_vv : F.Adj (inr v) (inl v) := adj_inr_inl.mpr (Or.inr ⟨rfl, rfl⟩)
  let Ptail : F.Walk (inr u) (inl u) :=
    (p₀.map (emb1 G u v)).append (Walk.cons h_vv (p₀.reverse.map (emb0 G u v)))
  let P : F.Walk (inl u) (inl u) := Walk.cons h_uu Ptail
  have hPtail_supp : Ptail.support = (p₀.support.map inr) ++ (p₀.reverse.support.map inl) := by
    have h1 : Ptail.support =
        (p₀.map (emb1 G u v)).support ++
          (Walk.cons h_vv (p₀.reverse.map (emb0 G u v))).support.tail :=
      Walk.support_append (p₀.map (emb1 G u v)) (Walk.cons h_vv (p₀.reverse.map (emb0 G u v)))
    have h2 : (p₀.map (emb1 G u v)).support = p₀.support.map inr :=
      Walk.support_map (emb1 G u v) p₀
    have h3 : (Walk.cons h_vv (p₀.reverse.map (emb0 G u v))).support.tail =
        p₀.reverse.support.map inl :=
      Walk.support_map (emb0 G u v) p₀.reverse
    exact h1.trans (congrArg₂ (· ++ ·) h2 h3)
  have hPtail_ham : Ptail.IsHamiltonian := by
    intro z
    rw [hPtail_supp, List.count_append]
    rcases fin_two_mul_cases z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have hc1 : (p₀.support.map inr).count (inl x) = 0 :=
        List.count_eq_zero.mpr fun h => by
          obtain ⟨y, _, hy⟩ := List.mem_map.mp h
          exact inr_ne_inl y x hy
      have hc2 : (p₀.reverse.support.map inl).count (inl x) = 1 := by
        rw [List.count_map_of_injective _ _ inl_inj, Walk.support_reverse, List.count_reverse, hp₀ x]
      omega
    · have hc1 : (p₀.support.map inr).count (inr x) = 1 := by
        rw [List.count_map_of_injective _ _ inr_inj, hp₀ x]
      have hc2 : (p₀.reverse.support.map inl).count (inr x) = 0 :=
        List.count_eq_zero.mpr fun h => by
          obtain ⟨y, _, hy⟩ := List.mem_map.mp h
          exact inl_ne_inr y x hy
      omega
  have hPtail_no_uu : s(inl u, inr u) ∉ Ptail.edges := by
    have hedges : Ptail.edges =
        (p₀.map (emb1 G u v)).edges ++ s(inr v, inl v) :: (p₀.reverse.map (emb0 G u v)).edges :=
      Walk.edges_append (p₀.map (emb1 G u v)) (Walk.cons h_vv (p₀.reverse.map (emb0 G u v)))
    rw [hedges, List.mem_append, List.mem_cons]
    rintro (h1 | h2 | h3)
    · rw [Walk.edges_map] at h1
      obtain ⟨e, _, he⟩ := List.mem_map.mp h1
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at he
        rcases he with ⟨h, _⟩ | ⟨_, h⟩
        · exact inr_ne_inl x u h
        · exact inr_ne_inl y u h
    · simp only [Sym2.eq_iff] at h2
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact inl_ne_inr u v h
      · exact huv (inl_inj h)
    · rw [Walk.edges_map] at h3
      obtain ⟨e, _, he⟩ := List.mem_map.mp h3
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at he
        rcases he with ⟨_, h⟩ | ⟨h, _⟩
        · exact inl_ne_inr y u h
        · exact inl_ne_inr x u h
  have hP_cyc : P.IsCycle := (Walk.cons_isCycle_iff Ptail h_uu).mpr ⟨hPtail_ham.isPath, hPtail_no_uu⟩
  have hP_ham : P.IsHamiltonianCycle := ⟨hP_cyc, fun x => by simpa [P] using hPtail_ham x⟩
  -- Step 4: Any Hamiltonian cycle q at inl u whose first step is inl u → inr u equals P
  have huniq_dir : ∀ q : F.Walk (inl u) (inl u), q.IsHamiltonianCycle →
      q.getVert 1 = inr u → q = P := by
    intro q hq hfirst
    cases q with
    | nil => exact absurd rfl hq.isCycle.ne_nil
    | @cons _ w _ hadj r =>
      have hw : w = inr u := by simpa using hfirst
      subst hw
      have hr_ham : r.IsHamiltonian := fun x => by simpa using hq.isHamiltonian_tail x
      have hno_uu : s(inl u, inr u) ∉ r.edges :=
        ((Walk.cons_isCycle_iff r hadj).mp hq.isCycle).2
      obtain ⟨w₁, w₂, hw₁_copy1, hw₂_copy0, hr_eq⟩ :=
        split_path_copy1_to_copy0 r (by dsimp [inr]; omega) (by dsimp [inl]; exact u.isLt)
          hr_ham.isPath hno_uu
      obtain ⟨g₁, hg₁⟩ := lift_walk_copy1 w₁ hw₁_copy1
      obtain ⟨g₂, hg₂⟩ := lift_walk_copy0 w₂ hw₂_copy0
      have hr_supp : r.support = (g₁.support.map inr) ++ (g₂.support.map inl) := by
        have h1 : w₁.support = g₁.support.map inr :=
          (congrArg Walk.support hg₁).symm.trans (Walk.support_map (emb1 G u v) g₁)
        have h2 : w₂.support = g₂.support.map inl :=
          (congrArg Walk.support hg₂).symm.trans (Walk.support_map (emb0 G u v) g₂)
        rw [hr_eq, Walk.support_append, Walk.support_cons, List.tail_cons, h1, h2]
      have hg₁_ham : g₁.IsHamiltonian := by
        intro x
        have hcnt := hr_ham (inr x)
        rw [hr_supp, List.count_append] at hcnt
        have h0 : (g₂.support.map inl).count (inr x) = 0 :=
          List.count_eq_zero.mpr fun h => by
            obtain ⟨y, _, hy⟩ := List.mem_map.mp h
            exact inl_ne_inr y x hy
        rw [h0, add_zero, List.count_map_of_injective _ _ inr_inj] at hcnt
        exact hcnt
      have hg₂_rev_ham : g₂.reverse.IsHamiltonian := by
        intro x
        have hcnt := hr_ham (inl x)
        rw [hr_supp, List.count_append] at hcnt
        have h0 : (g₁.support.map inr).count (inl x) = 0 :=
          List.count_eq_zero.mpr fun h => by
            obtain ⟨y, _, hy⟩ := List.mem_map.mp h
            exact inr_ne_inl y x hy
        rw [h0, zero_add, List.count_map_of_injective _ _ inl_inj] at hcnt
        rw [Walk.support_reverse, List.count_reverse]
        exact hcnt
      have hg₁_eq : g₁ = p₀ := hp₀_uniq g₁ hg₁_ham
      have hg₂_eq : g₂ = p₀.reverse := by
        have hrev : g₂.reverse = p₀ := hp₀_uniq g₂.reverse hg₂_rev_ham
        simpa using congrArg Walk.reverse hrev
      have hr_Ptail : r = Ptail := by
        rw [hr_eq, ← hg₁, ← hg₂, hg₁_eq, hg₂_eq]
        rfl
      dsimp only [P]
      rw [hr_Ptail]
  -- Step 5: Every Hamiltonian cycle q at inl u satisfies q.getVert 1 = inr u ∨ q.reverse.getVert 1 = inr u
  refine ⟨2 * n, F, inl u, hF_conn, hF_deg, P, hP_ham, fun q hq => ?_⟩
  by_cases h1 : q.getVert 1 = inr u
  · exact Or.inl (huniq_dir q hq h1)
  · have hqrev_ham : q.reverse.IsHamiltonianCycle := by
      rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq] at hq ⊢
      exact ⟨hq.1.reverse, by rw [Walk.length_reverse]; exact hq.2⟩
    by_cases h2 : q.reverse.getVert 1 = inr u
    · have hrev_eq : q.reverse = P := huniq_dir q.reverse hqrev_ham h2
      exact Or.inr (by simpa using congrArg Walk.reverse hrev_eq)
    · -- Neither the first nor last edge of q is {inl u, inr u}, so q.tail avoids {inl u, inr u}
      -- and starts & ends in Copy 0, impossible since q.tail visits inr u!
      exfalso
      cases q with
      | nil => exact absurd rfl hq.isCycle.ne_nil
      | @cons _ w _ hadj r =>
        have hw_ne : w ≠ inr u := by simpa using h1
        have hw_lt : w.val < n := by
          by_contra hge
          push Not at hge
          have hw_inr : w = inr ⟨w.val - n, by omega⟩ := Fin.ext (by dsimp [inr]; omega)
          rcases adj_inl_inr.mp (hw_inr ▸ hadj) with ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact hw_ne (by rw [hw_inr, h2'])
          · exact huv h1'
        have hr_ham : r.IsHamiltonian := fun x => by simpa using hq.isHamiltonian_tail x
        have hno_uu : s(inl u, inr u) ∉ r.edges := by
          intro hmem
          -- Since r.edges contains s(inl u, inr u), inl u is an endpoint of an edge in r.
          -- Since r ends at inl u and r is a path, the only edge in r incident to inl u is the last edge!
          have hrev_cons : (Walk.cons hadj r).reverse = r.reverse.append (Walk.cons hadj.symm Walk.nil) := by
            simp [Walk.reverse_cons]
          have hmem_rev : s(inl u, inr u) ∈ r.reverse.edges := by
            rw [Walk.edges_reverse, List.mem_reverse]
            exact hmem
          cases hr_rev : r.reverse with
          | nil =>
            rw [hr_rev] at hmem_rev
            simp at hmem_rev
          | @cons _ w' _ hadj' r' =>
            have hw'_ne : w' ≠ inr u := by
              have hget : (Walk.cons hadj r).reverse.getVert 1 = w' := by
                rw [hrev_cons, hr_rev, Walk.cons_append]
                simp
              exact hget ▸ h2
            rw [hr_rev] at hmem_rev
            simp only [Walk.edges_cons, List.mem_cons] at hmem_rev
            rcases hmem_rev with hhead | htail
            · simp only [Sym2.eq_iff] at hhead
              rcases hhead with ⟨_, h⟩ | ⟨_, h⟩
              · exact hw'_ne h.symm
              · exact inr_ne_inl u u h
            · have hmem_supp : inl u ∈ r'.support :=
                Walk.fst_mem_support_of_mem_edges r' htail
              have hnd : (r.reverse).support.Nodup := by
                rw [Walk.support_reverse, List.nodup_reverse]
                exact hr_ham.isPath.support_nodup
              rw [hr_rev, Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 hmem_supp
        have hall0 := no_copy1_of_copy0_path r hw_lt (by dsimp [inl]; exact u.isLt) hr_ham.isPath hno_uu
        have hlt := hall0 (inr u) (hr_ham.mem_support (inr u))
        dsimp [inr] at hlt
        omega
