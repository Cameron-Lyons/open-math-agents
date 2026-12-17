import AllTests
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
The recursion below is the one in statements/arxiv-2609.38489.lean.
The namespace is local so that this file is independent of that question.
We prove equivalence for arbitrary sets of surviving unordered pairs and
then specialize to the full population and to one unknown on each side.
-/

namespace CountTests.Finite

def searchable (n : ℕ) : ℕ → Finset (Finset (Fin n)) → Prop
  | 0, candidates => candidates.card ≤ 1
  | k + 1, candidates =>
    ∃ test : Finset (Fin n), ∀ a : Fin 3,
      searchable n k (candidates.filter (fun pair => (pair ∩ test).card = a.val))

variable {n k : ℕ} {C : Finset (Finset (Fin n))}

def Pairs (C : Finset (Finset (Fin n))) : Prop := ∀ s ∈ C, s.card = 2

def Distinguishes (k : ℕ) (C : Finset (Finset (Fin n))) (f : ℕ → Signal) : Prop :=
  ∀ i j u v : Fin n, i < j → u < v → {i,j} ∈ C → {u,v} ∈ C →
    replies k (f i.val) (f j.val) = replies k (f u.val) (f v.val) → i = u ∧ j = v

def chooseSet (n : ℕ) (f : ℕ → Signal) : Finset (Fin n) :=
  Finset.univ.filter (fun i => f i.val [] = true)

def nextSignals (z : ℕ) (f : ℕ → Signal) : ℕ → Signal :=
  fun i h => f i (z :: h)

def keep (C : Finset (Finset (Fin n))) (T : Finset (Fin n)) (z : ℕ) :=
  C.filter (fun pair => (pair ∩ T).card = z)

theorem Pairs.keep (h : Pairs C) (T : Finset (Fin n)) (z : ℕ) :
    Pairs (Finite.keep C T z) :=
  fun s m => h s (Finset.mem_filter.mp m).1

theorem count {i j : Fin n} (h : i < j) (T : Finset (Fin n)) :
    (({i,j} : Finset (Fin n)) ∩ T).card =
      (decide (i ∈ T)).toNat + (decide (j ∈ T)).toNat := by
  by_cases p : i ∈ T <;> by_cases q : j ∈ T
  · rw [Finset.insert_inter_of_mem p, Finset.singleton_inter_of_mem q,
      Finset.card_pair (ne_of_lt h)]
    simp [p,q]
  · rw [Finset.insert_inter_of_mem p, Finset.singleton_inter_of_notMem q]
    simp [p,q]
  · rw [Finset.insert_inter_of_notMem p, Finset.singleton_inter_of_mem q]
    simp [p,q]
  · rw [Finset.insert_inter_of_notMem p, Finset.singleton_inter_of_notMem q]
    simp [p,q]

theorem countChosen {i j : Fin n} (h : i < j) (f : ℕ → Signal) :
    (({i,j} : Finset (Fin n)) ∩ chooseSet n f).card =
      (f i.val []).toNat + (f j.val []).toNat := by
  rw [count h]
  simp [chooseSet]

theorem pairLabels {s : Finset (Fin n)} (h : s.card = 2) :
    ∃ i j : Fin n, i < j ∧ s = {i,j} := by
  obtain ⟨i,j,d,rfl⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne d with p | p
  · exact ⟨i,j,p,rfl⟩
  · exact ⟨j,i,p,Finset.pair_comm _ _⟩

theorem sortedEq {i j u v : Fin n} (h : i < j) (g : u < v)
    (e : ({i,j} : Finset (Fin n)) = {u,v}) : i = u ∧ j = v := by
  have li : i ∈ ({u,v} : Finset (Fin n)) := e ▸ Finset.mem_insert_self i {j}
  have lj : j ∈ ({u,v} : Finset (Fin n)) := by rw [← e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at li lj
  omega

theorem firstStep {f : ℕ → Signal} (h : Distinguishes (k+1) C f)
    (z : ℕ) : Distinguishes k (keep C (chooseSet n f) z) (nextSignals z f) := by
  intro i j u v ij uv p q w
  obtain ⟨p0,p1⟩ := Finset.mem_filter.mp p
  obtain ⟨q0,q1⟩ := Finset.mem_filter.mp q
  rw [countChosen ij f] at p1
  rw [countChosen uv f] at q1
  apply h i j u v ij uv p0 q0
  simp only [replies,p1,q1]
  exact congrArg (List.cons z) w

theorem finiteOfSignals (c : Pairs C) {f : ℕ → Signal} (h : Distinguishes k C f) :
    searchable n k C := by
  induction k generalizing C f with
  | zero =>
    rw [searchable, Finset.card_le_one]
    intro s hs t ht
    obtain ⟨i,j,ij,rfl⟩ := pairLabels (c s hs)
    obtain ⟨u,v,uv,rfl⟩ := pairLabels (c t ht)
    obtain ⟨rfl,rfl⟩ := h i j u v ij uv hs ht rfl
    rfl
  | succ k ih =>
    rw [searchable]
    exact ⟨chooseSet n f,fun z => ih (c.keep _ z.val) (firstStep h z.val)⟩

def join (T : Finset (Fin n)) (G : Fin 3 → ℕ → Signal) (i : ℕ) : Signal
  | [] => if h : i < n then decide ((⟨i,h⟩ : Fin n) ∈ T) else false
  | z :: w => if h : z < 3 then G ⟨z,h⟩ i w else false

theorem joinChosen (T : Finset (Fin n)) (G : Fin 3 → ℕ → Signal) :
    chooseSet n (join T G) = T := by
  ext i
  simp [chooseSet,join]

theorem joinReply (T : Finset (Fin n)) (G : Fin 3 → ℕ → Signal)
    {i j : Fin n} (ij : i < j) (z : Fin 3)
    (e : (({i,j} : Finset (Fin n)) ∩ T).card = z.val) :
    replies (k+1) (join T G i.val) (join T G j.val) =
      z.val :: replies k (G z i.val) (G z j.val) := by
  have r := countChosen ij (join T G)
  rw [joinChosen, e] at r
  simp only [replies, ← r]
  have next (p : ℕ) : (fun w => join T G p (z.val :: w)) = G z p := by
    funext w
    simp [join,z.isLt]
  rw [next,next]

theorem joinDistinguishes (T : Finset (Fin n)) (G : Fin 3 → ℕ → Signal)
    (cert : ∀ z : Fin 3, Distinguishes k (keep C T z.val) (G z)) :
    Distinguishes (k+1) C (join T G) := by
  intro i j u v ij uv p q e
  have bound {a b : Fin n} (ab : a < b) :
      (({a,b} : Finset (Fin n)) ∩ T).card < 3 := by
    have r := Finset.card_le_card
      (Finset.inter_subset_left (s₁ := ({a,b} : Finset (Fin n))) (s₂ := T))
    rw [Finset.card_pair (ne_of_lt ab)] at r
    omega
  let x : Fin 3 := ⟨_,bound ij⟩
  let y : Fin 3 := ⟨_,bound uv⟩
  rw [joinReply T G ij x rfl, joinReply T G uv y rfl] at e
  have eq : x = y := Fin.ext (List.cons.inj e).1
  have e' : (({u,v} : Finset (Fin n)) ∩ T).card = x.val :=
    congrArg Fin.val eq.symm
  rw [← eq] at e
  exact cert x i j u v ij uv (Finset.mem_filter.mpr ⟨p,rfl⟩)
    (Finset.mem_filter.mpr ⟨q,e'⟩) (List.cons.inj e).2

theorem signalsOfFinite (h : searchable n k C) : ∃ f, Distinguishes k C f := by
  induction k generalizing C with
  | zero =>
    rw [searchable, Finset.card_le_one] at h
    exact ⟨fun _ _ => false,fun i j u v ij uv p q _ => sortedEq ij uv (h _ p _ q)⟩
  | succ k ih =>
    rw [searchable] at h
    obtain ⟨T,w⟩ := h
    choose G cert using fun z => ih (w z)
    exact ⟨join T G,joinDistinguishes T G cert⟩

theorem finite_iff (c : Pairs C) :
    searchable n k C ↔ ∃ f, Distinguishes k C f :=
  ⟨signalsOfFinite,fun ⟨_,h⟩ => finiteOfSignals c h⟩

def allPairs (n : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard 2

theorem pairsAll (n : ℕ) : Pairs (allPairs n) :=
  fun _ h => (Finset.mem_powersetCard.mp h).2

theorem valid {i j : Fin n} (ij : i < j) : {i,j} ∈ allPairs n :=
  Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair (ne_of_lt ij)⟩

theorem resolves_iff {f : ℕ → Signal} :
    Resolves k n f ↔ Distinguishes k (allPairs n) f := by
  constructor
  · intro h i j u v ij uv _ _ e
    have p := h i j u v ij j.isLt uv v.isLt e
    exact ⟨Fin.ext p.1,Fin.ext p.2⟩
  · intro h i j u v ij jn uv vn e
    let a : Fin n := ⟨i,lt_trans ij jn⟩
    let b : Fin n := ⟨j,jn⟩
    let c : Fin n := ⟨u,lt_trans uv vn⟩
    let d : Fin n := ⟨v,vn⟩
    have p := h a b c d ij uv (valid (i:=a) (j:=b) ij) (valid (i:=c) (j:=d) uv) e
    exact ⟨congrArg Fin.val p.1,congrArg Fin.val p.2⟩

theorem population_iff (n k : ℕ) :
    Population k n ↔ searchable n k ((Finset.univ : Finset (Fin n)).powersetCard 2) := by
  change (∃ f, Resolves k n f) ↔ searchable n k (allPairs n)
  rw [finite_iff (pairsAll n)]
  exact exists_congr fun _ => resolves_iff

def right (a b : ℕ) : Finset (Fin (a+b)) :=
  Finset.univ.filter (fun i => a ≤ i.val)

def cross (a b : ℕ) := keep (allPairs (a+b)) (right a b) 1

theorem openingBranches {a b : ℕ} (p : Opening (k+1) a b) (z : Fin 3) :
    searchable (a+b) k (keep (allPairs (a+b)) (right a b) z.val) := by
  obtain ⟨f,h,root⟩ := p
  have same : chooseSet (a+b) f = right a b := by
    ext i
    simp [chooseSet,right,root i i.isLt]
  rw [← same]
  exact finiteOfSignals ((pairsAll _).keep _ _) (firstStep (resolves_iff.mp h) z.val)

theorem mem_cross {a b : ℕ} {i j : Fin (a+b)} (ij : i < j) :
    {i,j} ∈ cross a b ↔ i.val < a ∧ a ≤ j.val := by
  unfold cross keep
  rw [Finset.mem_filter, count ij, and_iff_right (valid ij)]
  by_cases p : a ≤ i.val <;> by_cases q : a ≤ j.val <;>
    simp [right,p,q] <;> omega

theorem crossOfSignals {a b : ℕ} (h : Searchable k a b) :
    searchable (a+b) k (cross a b) := by
  obtain ⟨f,g,u⟩ := h
  let t : ℕ → Signal := fun i => if i < a then f i else g (i-a)
  apply finiteOfSignals ((pairsAll _).keep _ _) (f:=t)
  intro i j x y ij xy p q e
  obtain ⟨i0,j1⟩ := (mem_cross ij).mp p
  obtain ⟨x0,y1⟩ := (mem_cross xy).mp q
  simp only [t,if_pos i0,if_pos x0,if_neg (not_lt.mpr j1),if_neg (not_lt.mpr y1)] at e
  have r := u i.val (j.val-a) x.val (y.val-a) i0 (by omega) x0 (by omega) e
  omega

theorem bipartite_iff (a b k : ℕ) : Searchable k a b ↔ searchable (a+b) k (cross a b) := by
  refine ⟨crossOfSignals,?_⟩
  intro h
  obtain ⟨f,w⟩ := signalsOfFinite h
  refine ⟨f,fun j => f (a+j),?_⟩
  intro i j u v ia jb ua vb e
  let x : Fin (a+b) := ⟨i, by omega⟩
  let y : Fin (a+b) := ⟨a+j, by omega⟩
  let x' : Fin (a+b) := ⟨u, by omega⟩
  let y' : Fin (a+b) := ⟨a+v, by omega⟩
  have xy : x < y := by simp only [Fin.lt_def,x,y]; omega
  have x'y' : x' < y' := by simp only [Fin.lt_def,x',y']; omega
  have eq := w x y x' y' xy x'y' ((mem_cross xy).mpr ⟨ia,Nat.le_add_right _ _⟩)
    ((mem_cross x'y').mpr ⟨ua,Nat.le_add_right _ _⟩) e
  have m := congrArg Fin.val eq.1
  have s := congrArg Fin.val eq.2
  change a+j = a+v at s
  exact ⟨m,Nat.add_left_cancel s⟩

/-- The fixed first subset has exactly the promised branches. -/
theorem opening_iff (a b k : ℕ) :
    Opening (k+1) a b ↔ ∀ z : Fin 3,
      searchable (a+b) k (keep (allPairs (a+b)) (right a b) z.val) := by
  refine ⟨openingBranches,?_⟩
  intro w
  choose G cert using fun z => signalsOfFinite (w z)
  refine ⟨join (right a b) G,resolves_iff.mpr (joinDistinguishes _ _ cert),?_⟩
  intro i hi
  simp [join,right,hi]

/-- Every listed nine-test rectangle, including restrictions and transposes. -/
theorem nineFinite {a b : ℕ} (h : Below a b row9) : searchable (a+b) 9 (cross a b) :=
  (bipartite_iff _ _ _).mp (nineSuffices h)

/-- Every opening covered by the strategy tables in the finite-set formulation. -/
theorem startsFinite {a b : ℕ} (h : k ≤ 9)
    (u : a ≤ (menu k).1) (v : b ≤ (menu k).1) (w : Below a b (menu k).2)
    (z : Fin 3) : searchable (a+b) k (keep (allPairs (a+b)) (right a b) z.val) :=
  openingBranches (possibleOpening h u v w) z

theorem groups170_155 : searchable 325 10 (cross 170 155) :=
  (bipartite_iff _ _ _).mp tests10_170_155

theorem groups171_154 : searchable 325 10 (cross 171 154) :=
  (bipartite_iff _ _ _).mp tests10_171_154

theorem groups172_153 : searchable 325 10 (cross 172 153) :=
  (bipartite_iff _ _ _).mp tests10_172_153

theorem groups162_162 : searchable 324 10 (cross 162 162) :=
  (bipartite_iff _ _ _).mp tests10_162_162

theorem groups192_137 : searchable 329 10 (cross 192 137) :=
  (bipartite_iff _ _ _).mp tests10_192_137

/-- Recover the known counterexample to maximality of 328 using damred's mixed branch. -/
theorem finite329 :
    searchable 329 11 ((Finset.univ : Finset (Fin 329)).powersetCard 2) :=
  (population_iff _ _).mp size329

theorem notGreatest328 :
    ¬ IsGreatest {n : ℕ | searchable n 11 ((Finset.univ : Finset (Fin n)).powersetCard 2)} 328 := by
  intro h
  have bad : 329 ≤ 328 := h.2 finite329
  omega


/-- Encode a transcript of fixed length as an integer, with the first answer
as the least significant ternary digit. -/
def number : History → ℕ
  | [] => 0
  | z :: w => z + 3 * number w

theorem number_lt (k : ℕ) (f g : Signal) : number (replies k f g) < 3^k := by
  induction k generalizing f g with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [replies,number,Nat.pow_succ]
    let z := (f []).toNat + (g []).toNat
    have h := ih (fun w => f (z :: w)) (fun w => g (z :: w))
    have p := Bool.toNat_le (f [])
    have q := Bool.toNat_le (g [])
    unfold z at h
    omega

theorem number_unique (k : ℕ) (f g f' g' : Signal)
    (e : number (replies k f g) = number (replies k f' g')) :
    replies k f g = replies k f' g' := by
  induction k generalizing f g f' g' with
  | zero => rfl
  | succ k ih =>
    have p := Bool.toNat_le (f [])
    have q := Bool.toNat_le (g [])
    have r := Bool.toNat_le (f' [])
    have s := Bool.toNat_le (g' [])
    simp only [replies,number] at e ⊢
    rw [List.cons.injEq]
    exact ⟨by omega,ih _ _ _ _ (by omega)⟩

/-- Information bound for every adaptive two-population strategy. -/
theorem capacity {a b : ℕ} (p : Searchable k a b) : a*b ≤ 3^k := by
  obtain ⟨f,g,w⟩ := p
  let enc : Fin a × Fin b → Fin (3^k) :=
    fun t => ⟨_,number_lt k (f t.1.val) (g t.2.val)⟩
  have inj : Function.Injective enc := by
    intro x y eq
    have r := w x.1 x.2 y.1 y.2 x.1.isLt x.2.isLt y.1.isLt y.2.isLt
      (number_unique k _ _ _ _ (congrArg Fin.val eq))
    exact Prod.ext (Fin.ext r.1) (Fin.ext r.2)
  simpa using Fintype.card_le_of_injective enc inj

theorem exactBudget {a b : ℕ} (p : Searchable (k+1) a b) (gap : 3^k < a*b) :
    IsLeast {t : ℕ | searchable (a+b) t (cross a b)} (k+1) := by
  refine ⟨(bipartite_iff _ _ _).mp p,?_⟩
  intro t ht
  have bound : a*b ≤ 3^t := capacity ((bipartite_iff a b t).mpr ht)
  by_contra h
  have tk : t ≤ k := by omega
  have mono : (3:ℕ)^t ≤ 3^k := Nat.pow_le_pow_right (by decide) tk
  omega

theorem minimum98_92 :
    IsLeast {t : ℕ | searchable 190 t (cross 98 92)} 9 :=
  exactBudget tests9_98_92 (by decide)

theorem minimum170_155 :
    IsLeast {t : ℕ | searchable 325 t (cross 170 155)} 10 :=
  exactBudget tests10_170_155 (by decide)

theorem minimum171_154 :
    IsLeast {t : ℕ | searchable 325 t (cross 171 154)} 10 :=
  exactBudget tests10_171_154 (by decide)

theorem minimum172_153 :
    IsLeast {t : ℕ | searchable 325 t (cross 172 153)} 10 :=
  exactBudget tests10_172_153 (by decide)

theorem minimum162_162 :
    IsLeast {t : ℕ | searchable 324 t (cross 162 162)} 10 :=
  exactBudget tests10_162_162 (by decide)

theorem minimum192_137 :
    IsLeast {t : ℕ | searchable 329 t (cross 192 137)} 10 :=
  exactBudget tests10_192_137 (by decide)

#print axioms capacity
#print axioms exactBudget
#print axioms minimum98_92
#print axioms minimum170_155
#print axioms minimum171_154
#print axioms minimum172_153
#print axioms minimum162_162
#print axioms minimum192_137

/-- The preceding entry permits a step along the same antidiagonal. -/
def slopes (p : Rect) : List Rect → Bool
  | [] => true
  | r :: rs =>
    decide (r.2 ≤ r.1 ∧ (r.2 ≤ 1 ∨ (r.1+1 ≤ p.1 ∧ r.2-1 ≤ p.2))) && slopes r rs

theorem predecessor {p r : Rect} {L : List Rect} (s : slopes p L = true) (m : r ∈ L) :
    r.2 ≤ r.1 ∧ (r.2 ≤ 1 ∨ ∃ t ∈ p :: L, r.1+1 ≤ t.1 ∧ r.2-1 ≤ t.2) := by
  induction L generalizing p with
  | nil => cases m
  | cons u us ih =>
    simp only [slopes, Bool.and_eq_true, decide_eq_true_eq] at s
    cases m with
    | head =>
      exact ⟨s.1.1,s.1.2.imp_right (fun z => ⟨p,.head _,z⟩)⟩
    | tail _ h =>
      obtain ⟨a,b | ⟨t,ht,d⟩⟩ := ih s.2 h
      · exact ⟨a,Or.inl b⟩
      · exact ⟨a,Or.inr ⟨t,.tail _ ht,d⟩⟩

theorem stepBelow {a b : ℕ} {L : List Rect} (s : slopes (0,0) L = true)
    (h : Below a b L) (u : b ≤ a) (v : 1 < b) : Below (a+1) (b-1) L := by
  obtain ⟨r,m,h⟩ := h
  obtain ⟨d,e | ⟨t,p,q⟩⟩ := predecessor s m
  · omega
  cases p with
  | head =>
    change r.1+1 ≤ 0 ∧ _ at q
    omega
  | tail _ ht => exact ⟨t,ht,Or.inl (by omega)⟩

theorem finiteSlopes (k : ℕ) (h : k ≤ 9) : slopes (0,0) (menu k).2 = true := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | _ + 10 => omega

theorem transferBelow {a b : ℕ} (h : k ≤ 9) (w : Below a b (menu k).2)
    (u : b ≤ a) (q : ℕ) (v : q < b) : Below (a+q) (b-q) (menu k).2 := by
  induction q with
  | zero => exact w
  | succ q ih =>
    have z := stepBelow (finiteSlopes k h) (ih (by omega)) (by omega) (by omega)
    rw [show b - (q + 1) = b - q - 1 by omega]
    exact z

/-- Transfer any number of items while remaining within positive side sizes.
The hypothesis is table membership. Necessity of the table uses the separate
exhaustive proof. -/
theorem transferFinite {a b : ℕ} (h : k ≤ 9) (w : Below a b (menu k).2)
    (u : b ≤ a) (q : ℕ) (v : q < b) :
    searchable (a+q+(b-q)) k (cross (a+q) (b-q)) :=
  (bipartite_iff _ _ _).mp ((menu_ok k h).2.below (transferBelow h w u q v))

#print axioms finiteSlopes
#print axioms transferBelow
#print axioms transferFinite

#print axioms finite_iff
#print axioms population_iff
#print axioms bipartite_iff
#print axioms opening_iff
#print axioms nineFinite
#print axioms startsFinite
#print axioms groups170_155
#print axioms groups171_154
#print axioms groups172_153
#print axioms groups162_162
#print axioms groups192_137
#print axioms finite329
#print axioms notGreatest328

end CountTests.Finite
