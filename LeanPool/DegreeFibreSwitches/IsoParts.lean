/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoCore
public import LeanPool.DegreeFibreSwitches.BoxDistance
public import LeanPool.DegreeFibreSwitches.BoxDegrees
public import LeanPool.DegreeFibreSwitches.BoxExtract

/-!
# Optimal partitions of a balanced difference

A position in a list represents a copy. The two permutations in each partition
step split the copies without forbidding repeated pairs of the same colour.
A balanced block may require multiple trails, so refinement compares maxima.
-/

@[expose] public section
namespace DegreeBox.Parts

variable {n : Nat}
variable {X Y R B S T A D U : Graph n} {p q k : Nat}
variable {Q : Graph n → Graph n → Prop}

/-- A pair of residual lists with canonical entries, disjoint supports and equal degrees. -/
structure Valid (R B : Graph n) : Prop where
  /-- Red copies have increasing endpoints. -/
  red : Clean R
  /-- Blue copies have increasing endpoints. -/
  blue : Clean B
  /-- No unordered pair occurs in both colours. -/
  apart : Apart R B
  /-- At each vertex the two colours have equal degree. -/
  same : Same R B

/-- A nonempty balanced part. Equal degrees force the blue list to be nonempty as well. -/
def Block (R B : Graph n) : Prop := Valid R B ∧ R ≠ []

/-- Full cancellation is equivalent to disjoint support and equality of signed differences. -/
theorem residue_iff : Residue X Y R B ↔
    Apart R B ∧ (X ++ B).Perm (Y ++ R) := by
  constructor
  · intro h
    constructor
    · intro e hr hb
      obtain ⟨a,b⟩ := h e
      have pr := List.count_pos_iff.mpr hr
      have pb := List.count_pos_iff.mpr hb
      omega
    · apply List.perm_iff_count.mpr
      intro e
      obtain ⟨a,b⟩ := h e
      rw [List.count_append, List.count_append]
      omega
  · rintro ⟨ap, eq⟩ e
    have h := eq.count_eq e
    rw [List.count_append, List.count_append] at h
    by_cases m : e ∈ R
    · have z := List.count_eq_zero_of_not_mem (ap e m)
      constructor <;> omega
    · have z := List.count_eq_zero_of_not_mem m
      constructor <;> omega

/-- Removing a common background gives the residual lists once the colours are apart. -/
theorem residue_of_perm (x : X.Perm (U ++ R)) (y : Y.Perm (U ++ B))
    (ap : Apart R B) : Residue X Y R B := by
  refine residue_iff.mpr ⟨ap, List.perm_iff_count.mpr ?_⟩
  intro e
  simp only [List.count_append, x.count_eq, y.count_eq]
  omega

/-- Any two presentations of a residue agree up to separate permutations of the colours. -/
theorem Residue.unique (h : Residue X Y R B) (g : Residue X Y S T) :
    R.Perm S ∧ B.Perm T := by
  exact ⟨List.perm_iff_count.mpr (fun e => (h e).1.trans (g e).1.symm),
    List.perm_iff_count.mpr (fun e => (h e).2.trans (g e).2.symm)⟩

-- BoxFacts.within_append exposes the common copies even at the trivial budget.
/-- Every pair admits a fully cancelled difference, including the zero difference. -/
theorem residue_exists (X Y : Graph n) : ∃ R B, Residue X Y R B := by
  obtain ⟨U,R,B,x,y,ap,_⟩ := within_append [] X Y
  exact ⟨R,B,residue_of_perm x y ap⟩

/-- Recover a common background for any supplied representatives of the residue. -/
theorem Residue.background (h : Residue X Y R B) :
    ∃ U, X.Perm (U ++ R) ∧ Y.Perm (U ++ B) ∧ Apart R B := by
  obtain ⟨U,S,T,x,y,ap,_⟩ := within_append [] X Y
  obtain ⟨r,b⟩ := (residue_of_perm x y ap).unique h
  exact ⟨U,x.trans (r.append_left U),y.trans (b.append_left U),
    (residue_iff.mp h).1⟩

/-- Cancelling common copies preserves equality of labelled degrees. -/
theorem Residue.valid (h : Residue X Y R B) (cx : Clean X) (cy : Clean Y)
    (same : Same X Y) : Valid R B := by
  obtain ⟨U,x,y,ap⟩ := h.background
  refine ⟨(clean_append.mp ((clean_perm x).mp cx)).2,
    (clean_append.mp ((clean_perm y).mp cy)).2, ap, ?_⟩
  intro v
  have eq := same v
  rw [deg_perm x, deg_perm y, deg_append, deg_append] at eq
  exact Nat.add_left_cancel eq

/-- Shifting both endpoints by a common multiset leaves every residual count unchanged. -/
theorem residue_shift (x : X.Perm (U ++ S)) (y : Y.Perm (U ++ T)) :
    Residue X Y R B ↔ Residue S T R B := by
  unfold Residue
  constructor <;> intro h e
  · have he := h e
    rw [x.count_eq, y.count_eq, List.count_append, List.count_append] at he
    obtain ⟨a,b⟩ := he
    constructor <;> omega
  · obtain ⟨a,b⟩ := h e
    rw [x.count_eq, y.count_eq, List.count_append, List.count_append]
    constructor <;> omega

private theorem parity_length {α : Type} (l : List α) :
    (evens l).length = (odds l).length + l.length % 2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [evens_cons, odds_cons, List.length_cons, List.length_cons]
    omega

/-- A trail gives a balanced block with at least two copies of each colour. -/
theorem Trail.info (h : Trail R B) :
    Block R B ∧ R.length = B.length ∧ 2 ≤ R.length := by
  obtain ⟨a,w,odd,cl,ap,rfl,rfl⟩ := h
  have long : 3 ≤ w.length := by
    cases w with
    | nil => simp at odd
    | cons b t =>
      cases t with
      | nil =>
        exfalso
        apply ap (edge a b) (by simp [walk])
        rw [edge_comm a b]
        simp [walk]
      | cons d s =>
        simp only [List.length_cons] at odd ⊢
        omega
  have cr := clean_append.mp ((clean_perm (alt_perm (walk a w a))).mpr cl)
  have le := parity_length (walk a w a)
  have sum := alt_length (walk a w a)
  rw [walk_length] at le sum
  have two : 2 ≤ (evens (walk a w a)).length := by omega
  refine ⟨⟨⟨cr.1,cr.2,ap,closed_same cl odd⟩,?_⟩, by omega, two⟩
  intro emp
  rw [emp, List.length_nil] at two
  omega

/-- Removing a balanced part leaves a valid pair of residual lists. -/
theorem Valid.rest (h : Valid R B) (x : R.Perm (A ++ S))
    (y : B.Perm (D ++ T)) (eq : Same A D) : Valid S T := by
  refine ⟨(clean_append.mp ((clean_perm x).mp h.red)).2,
    (clean_append.mp ((clean_perm y).mp h.blue)).2,?_,?_⟩
  · intro e es et
    exact h.apart e (x.mem_iff.mpr (List.mem_append.mpr (.inr es)))
      (y.mem_iff.mpr (List.mem_append.mpr (.inr et)))
  · intro v
    have h' := h.same v
    rw [deg_perm x, deg_perm y, deg_append, deg_append, eq v] at h'
    exact Nat.add_left_cancel h'

-- As in BoxWitness.critical_of_broken, recover cleanliness by alt_perm after
-- BoxExtract.extract_walk. Here we recurse on the unused copies without minimality.
private theorem exists_fuel (m : Nat) (h : Valid R B)
    (size : R.length + B.length ≤ m) : ∃ k, Pieces Trail k R B := by
  induction m generalizing R B with
  | zero =>
    exact ⟨0, List.eq_nil_of_length_eq_zero (by omega),
      List.eq_nil_of_length_eq_zero (by omega)⟩
  | succ m ih =>
    by_cases emp : R = []
    · subst R
      cases B with
      | nil => exact ⟨0,rfl,rfl⟩
      | cons e b =>
        have pos : 0 < deg (e :: b) e.1 := by simp [deg]
        rw [← h.same e.1, deg_nil] at pos
        omega
    obtain ⟨a,w,S,T,odd,x,y⟩ := extract_walk h.red h.blue h.same emp
    have a₁ := (clean_append.mp ((clean_perm x).mp h.red)).1
    have a₂ := (clean_append.mp ((clean_perm y).mp h.blue)).1
    have cl := (clean_perm (alt_perm (walk a w a))).mp
      (clean_append.mpr ⟨a₁,a₂⟩)
    have t : Trail (evens (walk a w a)) (odds (walk a w a)) := by
      refine ⟨a,w,odd,cl,?_,rfl,rfl⟩
      intro e hr hb
      exact h.apart e (x.mem_iff.mpr (List.mem_append.mpr (.inl hr)))
        (y.mem_iff.mpr (List.mem_append.mpr (.inl hb)))
    have lr := x.length_eq
    have lb := y.length_eq
    rw [List.length_append] at lr lb
    have lt := alt_length (walk a w a)
    rw [walk_length] at lt
    obtain ⟨k,rest⟩ := ih (h.rest x y (closed_same cl odd)) (by omega)
    exact ⟨k+1,_,_,S,T,x,y,t,rest⟩

/-- Each valid difference can be exhausted by alternating closed trails. -/
theorem Valid.decompose (h : Valid R B) : ∃ k, Pieces Trail k R B :=
  exists_fuel _ h (Nat.le_refl _)

/-- The total red length equals the blue length and is at least twice the trail count. -/
theorem pieces_size (h : Pieces Trail k R B) :
    R.length = B.length ∧ 2*k ≤ R.length := by
  induction k generalizing R B with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    simp
  | succ k ih =>
    obtain ⟨A,D,S,T,x,y,t,rest⟩ := h
    obtain ⟨_,eq,two⟩ := t.info
    obtain ⟨eq',le⟩ := ih rest
    have lr := x.length_eq
    have lb := y.length_eq
    rw [List.length_append] at lr lb
    constructor <;> omega

/-- Reordering either list does not affect its paired partitions. -/
theorem pieces_perm (h : Pieces Q k R B) (x : S.Perm R) (y : T.Perm B) :
    Pieces Q k S T := by
  cases k with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨List.eq_nil_of_length_eq_zero x.length_eq,
      List.eq_nil_of_length_eq_zero y.length_eq⟩
  | succ k =>
    obtain ⟨A,D,U,V,r,b,t,rest⟩ := h
    exact ⟨A,D,U,V,x.trans r,y.trans b,t,rest⟩

/-- Concatenate partitions, adding their numbers of parts. -/
theorem pieces_append (left : Pieces Q p R B) (right : Pieces Q q S T) :
    Pieces Q (p+q) (R ++ S) (B ++ T) := by
  induction p generalizing R B with
  | zero =>
    obtain ⟨rfl,rfl⟩ := left
    simpa only [Nat.zero_add, List.nil_append] using right
  | succ p ih =>
    obtain ⟨A,D,U,V,r,b,t,rest⟩ := left
    rw [Nat.succ_add]
    refine ⟨A,D,U ++ S,V ++ T,?_,?_,t,ih rest⟩
    · simpa only [List.append_assoc] using r.append_right S
    · simpa only [List.append_assoc] using b.append_right T

/-- Reassemble complementary partitions in the original copy orders. -/
theorem pieces_join (x : R.Perm (A ++ S)) (y : B.Perm (D ++ T))
    (left : Pieces Q p A D) (right : Pieces Q q S T) :
    Pieces Q (p+q) R B :=
  pieces_perm (pieces_append left right) x y

/-- Each trail becomes one nonempty balanced part when its traversal order is forgotten. -/
theorem forget_order (h : Pieces Trail k R B) : Pieces Block k R B := by
  induction k generalizing R B with
  | zero => exact h
  | succ k ih =>
    obtain ⟨A,D,S,T,x,y,t,rest⟩ := h
    exact ⟨A,D,S,T,x,y,t.info.1,ih rest⟩

/-- Splitting balanced blocks into trails can only increase the number of parts. -/
theorem refine_blocks (h : Pieces Block k R B) :
    ∃ j, Pieces Trail j R B ∧ k ≤ j := by
  induction k generalizing R B with
  | zero => exact ⟨0,h,Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨A,D,S,T,x,y,t,rest⟩ := h
    obtain ⟨p,a⟩ := t.1.decompose
    have pos : 0 < p := by
      cases p with
      | zero => exact False.elim (t.2 a.1)
      | succ p => omega
    obtain ⟨q,b,ge⟩ := ih rest
    exact ⟨p+q,pieces_join x y a b,by omega⟩

/-- The maximum number of paired parts for a fixed choice of residual lists. -/
def Best (Q : Graph n → Graph n → Prop) (R B : Graph n) (p : Nat) : Prop :=
  Top (fun j => Pieces Q j R B) p

/-- The two notions of partition have equal maxima, even if feasible counts differ. -/
theorem best_iff : Best Trail R B p ↔ Best Block R B p := by
  constructor
  · rintro ⟨decomp,bound⟩
    refine ⟨forget_order decomp,?_⟩
    intro k h
    obtain ⟨j,d,le⟩ := refine_blocks h
    exact Nat.le_trans le (bound j d)
  · rintro ⟨decomp,bound⟩
    obtain ⟨j,d,le⟩ := refine_blocks decomp
    have eq : j = p := Nat.le_antisymm (bound j (forget_order d)) le
    subst j
    exact ⟨d,fun k h => bound k (forget_order h)⟩

/-- A fixed residual representative suffices for testing any proposed count. -/
theorem attains_iff (res : Residue X Y R B) :
    Attains Q X Y k ↔ Pieces Q k R B := by
  constructor
  · rintro ⟨S,T,r,h⟩
    obtain ⟨x,y⟩ := res.unique r
    exact pieces_perm h x y
  · exact fun h => ⟨R,B,res,h⟩

/-- Maximization over all representatives agrees with maximization on a fixed residue. -/
theorem top_iff (res : Residue X Y R B) :
    Top (Attains Q X Y) p ↔ Best Q R B p := by
  constructor
  · rintro ⟨h,b⟩
    exact ⟨(attains_iff res).mp h,fun k t => b k ((attains_iff res).mpr t)⟩
  · rintro ⟨h,b⟩
    exact ⟨(attains_iff res).mpr h,fun k t => b k ((attains_iff res).mp t)⟩

/-- Characterize the trail maximum by an attained optimum among balanced blocks. -/
theorem optimal_blocks : IsP X Y p ↔
    ∃ R B, Residue X Y R B ∧ Pieces Block p R B ∧
      ∀ q, Pieces Block q R B → q ≤ p := by
  constructor
  · intro hp
    obtain ⟨R,B,res⟩ := residue_exists X Y
    exact ⟨R,B,res,best_iff.mp ((top_iff (Q := Trail) res).mp hp)⟩
  · rintro ⟨R,B,res,h,b⟩
    exact (top_iff (Q := Trail) res).mpr (best_iff.mpr ⟨h,b⟩)

private theorem bounded_top (P : Nat → Prop) (ex : ∃ j, P j) :
    ∀ m, (∀ j, P j → j ≤ m) → ∃ p, Top P p := by
  intro m
  induction m with
  | zero =>
    intro b
    obtain ⟨j,h⟩ := ex
    exact ⟨j,h,fun q hq => Nat.le_trans (b q hq) (Nat.zero_le _)⟩
  | succ m ih =>
    intro b
    by_cases ok : P (m+1)
    · exact ⟨m+1,ok,b⟩
    apply ih
    intro q hq
    have le := b q hq
    have ne : q ≠ m+1 := fun eq => ok (eq ▸ hq)
    omega

/-- For clean endpoints of equal labelled degrees a greatest trail count always exists. -/
theorem exists_isP (cx : Clean X) (cy : Clean Y) (same : Same X Y) :
    ∃ p, IsP X Y p := by
  obtain ⟨R,B,res⟩ := residue_exists X Y
  obtain ⟨p,h⟩ := bounded_top (fun k => Pieces Trail k R B)
    (res.valid cx cy same).decompose R.length (by
      intro k d
      have le := (pieces_size d).2
      omega)
  exact ⟨p,(top_iff res).mpr h⟩

/-- The optimum count is unique even when the partition is not. -/
theorem IsP.unique (h : IsP X Y p) (g : IsP X Y q) : p = q :=
  Nat.le_antisymm (g.2 p h.1) (h.2 q g.1)

/-- Relate the optimum and the full coordinate discrepancy to the red residual length. -/
theorem IsP.size (h : IsP X Y p) (res : Residue X Y R B) :
    R.length = B.length ∧ full X Y = 2*R.length ∧ 2*p ≤ R.length := by
  obtain ⟨x,y⟩ := pieces_size ((top_iff (Q := Trail) res).mp h).1
  obtain ⟨U,a,b,ap⟩ := res.background
  refine ⟨x,?_,y⟩
  rw [full_of_apart a b ap]
  omega

end DegreeBox.Parts
end
