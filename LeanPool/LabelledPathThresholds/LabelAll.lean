/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.LabelledPathThresholds.LabelThreshold

/-!
# All identity budgets and the least destructive cost

The table of vertices is finite. The budget equivalences impose no
finiteness on the traversal, identity or value types. The finite graph
version takes a list covering all traversals.
-/

@[expose] public section

namespace LabelAll

open LabelTransversal LabelThreshold

universe u v w z

variable {V : Type u} {E : Type v} {A : Type w} {J : Type z}
variable {D : Network V E A} {key : E → J} {vs : List V}
variable {s t : V} {a : A} {f k m : Nat}

/-- On fewer than two vertices every query set is empty. No endpoint
compatibility or finiteness of identities is needed here. -/
theorem small_table_safe (table : VertexTable vs) (small : vs.length < 2) :
    MixedIdentityTest D key f := by
  intro _ _ _ s t _ _ ne _
  have nd : ([s, t] : List V).Nodup := by simp [ne]
  have sub : [s, t] ⊆ vs := by
    intro x _
    exact table.2 x
  have lower := nd.length_le_of_subset sub
  simp only [List.length_cons, List.length_nil] at lower
  omega

/-- An identity can cover several traversals, possibly in opposite
directions. The quota is required separately for each ordered query. -/
theorem mixed_iff_identity_quota (table : VertexTable vs) (two : 2 ≤ vs.length)
    (common : CommonEnds D key) :
    MixedIdentityTest D key f ↔
      if f + 2 ≤ vs.length then VertexTest D f
      else IdentityQuota D key (f + 3 - vs.length) := by
  by_cases low : f + 2 ≤ vs.length
  · rw [ite_eq_left low]
    exact (vertex_iff_mixed_identities table low key common).symm
  · rw [ite_eq_right low]
    exact high_iff_quota table two (by omega) common

theorem identity_boundary (table : VertexTable vs) (two : 2 ≤ vs.length)
    (common : CommonEnds D key) :
    VertexTest D (vs.length - 2) ↔ IdentityQuota D key 1 := by
  have low : vs.length - 2 + 2 ≤ vs.length := by omega
  have eq := (vertex_iff_mixed_identities table low key common).trans
    (high_iff_quota table two (Nat.le_refl (vs.length - 2)) common)
  rw [show vs.length - 2 + 3 - vs.length = 1 by omega] at eq
  exact eq

/-- A pure vertex cut of exact cost k. -/
def VertexLoss (D : Network V E A) (k : Nat) : Prop :=
  ∃ X : List V, X.Nodup ∧ X.length = k ∧
    ¬ Full D (Survives X) (fun _ => True)

/-- A mixed cut of exact cost k, with distinct vertices and distinct keys. -/
def MixedLoss (D : Network V E A) (key : E → J) (k : Nat) : Prop :=
  ∃ X : List V, ∃ B : List J, X.Nodup ∧ B.Nodup ∧ X.length + B.length = k ∧
    ¬ Full D (Survives X) (fun e => key e ∉ B)

/-- Some ordered query has exactly m distinct direct identity names.
The two directions of the membership equivalence rule out padding and
omissions. A query with infinitely many such names has no finite count. -/
def DirectCount (D : Network V E A) (key : E → J) (m : Nat) : Prop :=
  ∃ s t : V, s ≠ t ∧ ∃ a : A, ∃ B : List J, B.Nodup ∧ B.length = m ∧
    ∀ j : J, j ∈ B ↔ ∃ e : E, key e = j ∧ Direct D s t a e

/-- List the relevant elements of a finite cover once each. -/
private theorem clean_cover (P : J → Prop) (B : List J) :
    ∃ L : List J, L.Nodup ∧ L.length ≤ B.length ∧
      ∀ j : J, j ∈ L ↔ j ∈ B ∧ P j := by
  classical
  induction B with
  | nil => exact ⟨[], List.nodup_nil, by simp, by simp⟩
  | cons j B ih =>
    obtain ⟨L, nd, size, mem⟩ := ih
    by_cases add : P j ∧ j ∉ L
    · refine ⟨j :: L, List.nodup_cons.mpr ⟨add.2, nd⟩, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro x
        by_cases eq : x = j
        · subst x
          simp [add.1]
        · simp only [List.mem_cons, eq, false_or, mem x]
    · refine ⟨L, nd, ?_, ?_⟩
      · rw [List.length_cons]
        omega
      · intro x
        rw [mem x, List.mem_cons]
        constructor
        · intro h
          exact ⟨Or.inr h.1, h.2⟩
        · rintro ⟨hx, hp⟩
          rcases hx with eq | inside
          · subst x
            have hj : j ∈ L := Classical.byContradiction (fun h => add ⟨hp, h⟩)
            exact (mem j).mp hj
          · exact ⟨inside, hp⟩

theorem count_of_cover {B : List J} (ne : s ≠ t)
    (cover : ∀ e : E, Direct D s t a e → key e ∈ B) :
    ∃ m : Nat, m ≤ B.length ∧ DirectCount D key m := by
  obtain ⟨L, nd, size, mem⟩ :=
    clean_cover (fun j => ∃ e : E, key e = j ∧ Direct D s t a e) B
  refine ⟨L.length, size, s, t, ne, a, L, nd, rfl, ?_⟩
  intro j
  constructor
  · intro h
    exact ((mem j).mp h).2
  · rintro ⟨e, eq, direct⟩
    exact (mem j).mpr ⟨eq ▸ cover e direct, e, eq, direct⟩

/-- If a value has no direct realization left after the given list,
its original multiplicity is bounded by the length of that list. -/
theorem surviving_of_counts
    (more : ∀ m : Nat, DirectCount D key m → k < m) :
    SurvivingDirect D key k := by
  intro B size s t ne a
  apply Classical.byContradiction
  intro missing
  have cover : ∀ e : E, Direct D s t a e → key e ∈ B := by
    intro e h
    exact Classical.byContradiction (fun fresh => missing ⟨e, fresh, h⟩)
  obtain ⟨m, small, count⟩ := count_of_cover ne cover
  have large := more m count
  omega

theorem vertex_to_mixed (key : E → J) (loss : VertexLoss D k) :
    MixedLoss D key k := by
  obtain ⟨X, nd, size, fail⟩ := loss
  refine ⟨X, [], nd, List.nodup_nil, by simpa using size, ?_⟩
  intro good
  apply fail
  intro s t hs ht ne a
  exact Path.transport (good s t hs ht ne a) (Survives X)
    (fun _ h => h) (fun _ _ _ _ _ => True.intro)

/-- Retain the witnessing pair and delete all its direct realizations
of the given value. This constructs a cut of the stated exact cost. -/
theorem direct_to_mixed (table : VertexTable vs) (count : DirectCount D key m) :
    MixedLoss D key (vs.length - 2 + m) := by
  classical
  obtain ⟨s, t, ne, a, B, nb, lb, mem⟩ := count
  obtain ⟨X, nx, upper, hs, ht, ends⟩ := keep_pair table ne
  have sub : vs ⊆ s :: t :: X := by
    intro x _
    by_cases hx : x ∈ X
    · exact List.mem_cons_of_mem s (List.mem_cons_of_mem t hx)
    · rcases ends x hx with eq | eq
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons_of_mem s (List.mem_cons.mpr (Or.inl eq))
  have lower := table.1.length_le_of_subset sub
  simp only [List.length_cons] at lower
  refine ⟨X, B, nx, nb, by omega, ?_⟩
  intro good
  obtain ⟨e, live, direct⟩ := direct_of_two (good s t hs ht ne a) ne ends
  exact live ((mem (key e)).mpr ⟨e, rfl, direct⟩)

theorem reject_mixed (loss : MixedLoss D key k) (le : k ≤ f) :
    ¬ MixedIdentityTest D key f := by
  obtain ⟨X, B, _, _, cost, fail⟩ := loss
  intro test
  exact fail (test X B (by omega))

/-- A single characterization at every budget. Either collection of
obstructions may be empty. No minimum over an empty type is taken. -/
theorem all_budgets (table : VertexTable vs) (two : 2 ≤ vs.length)
    (common : CommonEnds D key) :
    MixedIdentityTest D key f ↔
      (∀ k : Nat, VertexLoss D k → f < k) ∧
      (∀ m : Nat, DirectCount D key m → f < vs.length - 2 + m) := by
  constructor
  · intro test
    constructor
    · intro k loss
      have bad : ¬ k ≤ f := fun le => reject_mixed (vertex_to_mixed key loss) le test
      omega
    · intro m count
      have bad : ¬ vs.length - 2 + m ≤ f :=
        fun le => reject_mixed (direct_to_mixed table count) le test
      omega
  · rintro ⟨vertices, direct⟩
    by_cases low : f + 2 ≤ vs.length
    · apply (vertex_iff_mixed_identities table low key common).mp
      intro X nx size
      apply Classical.byContradiction
      intro fail
      exact Nat.lt_irrefl f (vertices f ⟨X, nx, size, fail⟩)
    · have high : vs.length - 2 ≤ f := by omega
      apply (high_iff_direct table two high common).mpr
      apply surviving_of_counts
      intro m count
      have bound := direct m count
      omega

theorem vertex_loss_properties (table : VertexTable vs) (key : E → J)
    (loss : VertexLoss D k) : k + 2 ≤ vs.length ∧ DirectCount D key 0 := by
  obtain ⟨X, nd, len, fail⟩ := loss
  constructor
  · apply Classical.byContradiction
    intro bad
    apply fail
    intro s t hs ht ne a
    have unique : (s :: t :: X).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨ht, nd⟩⟩
      intro h
      exact hs ((List.mem_cons.mp h).resolve_left ne)
    have sub : s :: t :: X ⊆ vs := by
      intro x _
      exact table.2 x
    have lower := unique.length_le_of_subset sub
    simp only [List.length_cons] at lower
    omega
  · apply Classical.byContradiction
    intro no
    have direct : SurvivingDirect D key 0 := by
      apply surviving_of_counts
      intro m count
      by_cases eq : m = 0
      · subst m
        exact False.elim (no count)
      · omega
    apply fail
    intro s t hs ht ne a
    obtain ⟨e, _, h⟩ := direct [] (by simp) s t ne a
    exact h.path (U := Survives X) (P := fun _ => True) hs ht ne True.intro

/-- In the infinite-identity case all finite budgets may be safe. -/
theorem all_safe_iff (table : VertexTable vs) (two : 2 ≤ vs.length)
    (common : CommonEnds D key) :
    (∀ f : Nat, MixedIdentityTest D key f) ↔
      (∀ m : Nat, ¬ DirectCount D key m) := by
  constructor
  · intro safe m count
    exact reject_mixed (direct_to_mixed table count) (Nat.le_refl _) (safe _)
  · intro noCounts f
    apply (all_budgets table two common).mpr
    constructor
    · intro k loss
      exact False.elim (noCounts 0 (vertex_loss_properties table key loss).2)
    · intro m count
      exact False.elim (noCounts m count)

/-! ## Natural minima with actual cut witnesses -/

/-- The given natural number is the least one satisfying the predicate. -/
def LeastAt (P : Nat → Prop) (k : Nat) : Prop :=
  P k ∧ ∀ i : Nat, P i → k ≤ i

/-- The absent vertex minimum represents infinity. -/
def VertexMinimum (D : Network V E A) : Option Nat → Prop
  | none => ∀ k : Nat, ¬ VertexLoss D k
  | some k => LeastAt (VertexLoss D) k

/-- Add mu to the excess of n over two, then cap the sum by the vertex minimum if finite. -/
def destructionCost (n : Nat) (vMin : Option Nat) (mu : Nat) : Nat :=
  match vMin with
  | none => n - 2 + mu
  | some k => min k (n - 2 + mu)

private theorem least_exists (P : Nat → Prop) (found : ∃ k : Nat, P k) :
    ∃ k : Nat, LeastAt P k := by
  classical
  have aux : ∀ n : Nat, (∃ k : Nat, k ≤ n ∧ P k) → ∃ k : Nat, LeastAt P k := by
    intro n
    induction n with
    | zero =>
      rintro ⟨k, hk, pk⟩
      refine ⟨k, pk, ?_⟩
      intro i _
      omega
    | succ n ih =>
      intro bounded
      by_cases smaller : ∃ k : Nat, k ≤ n ∧ P k
      · exact ih smaller
      · obtain ⟨k, hk, pk⟩ := bounded
        refine ⟨k, pk, ?_⟩
        intro i pi
        have big : ¬ i ≤ n := fun le => smaller ⟨i, le, pi⟩
        omega
  obtain ⟨k, pk⟩ := found
  exact aux k ⟨k, Nat.le_refl _, pk⟩

theorem vertex_minimum_exists (D : Network V E A) :
    ∃ vMin : Option Nat, VertexMinimum D vMin := by
  classical
  by_cases hit : ∃ k : Nat, VertexLoss D k
  · obtain ⟨k, least⟩ := least_exists (VertexLoss D) hit
    exact ⟨some k, least⟩
  · exact ⟨none, fun k loss => hit ⟨k, loss⟩⟩

/-- The first conjunct gives duplicate-free lists of vertices and keys
at the minimum. The second covers every natural budget, including zero. -/
theorem minimum_formula (table : VertexTable vs) (two : 2 ≤ vs.length)
    (common : CommonEnds D key) {vMin : Option Nat} {mu : Nat}
    (hv : VertexMinimum D vMin) (hm : LeastAt (DirectCount D key) mu) :
    LeastAt (MixedLoss D key) (destructionCost vs.length vMin mu) ∧
      ∀ f : Nat, MixedIdentityTest D key f ↔ f < destructionCost vs.length vMin mu := by
  have direct := direct_to_mixed table hm.1
  have occurs : MixedLoss D key (destructionCost vs.length vMin mu) := by
    cases vMin with
    | none => exact direct
    | some k =>
      change LeastAt (VertexLoss D) k at hv
      change MixedLoss D key (min k (vs.length - 2 + mu))
      by_cases le : k ≤ vs.length - 2 + mu
      · rw [Nat.min_eq_left le]
        exact vertex_to_mixed key hv.1
      · have rev : vs.length - 2 + mu ≤ k := by omega
        rw [Nat.min_eq_right rev]
        exact direct
  have cut : ∀ f : Nat, MixedIdentityTest D key f ↔
      f < destructionCost vs.length vMin mu := by
    intro f
    constructor
    · intro safe
      have bad : ¬ destructionCost vs.length vMin mu ≤ f :=
        fun le => reject_mixed occurs le safe
      omega
    · intro small
      apply (all_budgets table two common).mpr
      cases vMin with
      | none =>
        change (∀ k : Nat, ¬ VertexLoss D k) at hv
        change f < vs.length - 2 + mu at small
        constructor
        · intro k loss
          exact False.elim (hv k loss)
        · intro m count
          have lower := hm.2 m count
          omega
      | some k =>
        change LeastAt (VertexLoss D) k at hv
        change f < min k (vs.length - 2 + mu) at small
        have left := Nat.min_le_left k (vs.length - 2 + mu)
        have right := Nat.min_le_right k (vs.length - 2 + mu)
        constructor
        · intro i loss
          have lower := hv.2 i loss
          omega
        · intro m count
          have lower := hm.2 m count
          omega
  refine ⟨⟨occurs, ?_⟩, cut⟩
  intro d loss
  have bad : ¬ d < destructionCost vs.length vMin mu :=
    fun lt => reject_mixed loss (Nat.le_refl _) ((cut d).mpr lt)
  omega

/-- A single finite query is enough. Other direct multiplicities may
be infinite and cannot lower this natural minimum. -/
theorem threshold_of_finite_query (table : VertexTable vs) (two : 2 ≤ vs.length)
    (common : CommonEnds D key) (finiteQuery : ∃ m : Nat, DirectCount D key m) :
    ∃ vMin : Option Nat, ∃ mu : Nat,
      VertexMinimum D vMin ∧ LeastAt (DirectCount D key) mu ∧
      LeastAt (MixedLoss D key) (destructionCost vs.length vMin mu) ∧
      ∀ f : Nat, MixedIdentityTest D key f ↔ f < destructionCost vs.length vMin mu := by
  obtain ⟨vMin, hv⟩ := vertex_minimum_exists D
  obtain ⟨mu, hm⟩ := least_exists (DirectCount D key) finiteQuery
  have result := minimum_formula table two common hv hm
  exact ⟨vMin, mu, hv, hm, result.1, result.2⟩

/-- Finite graph version of the destructive-cost formula. The list es
only needs to cover all traversals. It may be empty or contain repeats.
No enumeration of the value set or of unused identity names is needed. -/
theorem finite_threshold (table : VertexTable vs) (two : 2 ≤ vs.length)
    (common : CommonEnds D key) (es : List E) (cover : ∀ e : E, e ∈ es) :
    ∃ vMin : Option Nat, ∃ mu : Nat,
      VertexMinimum D vMin ∧ LeastAt (DirectCount D key) mu ∧
      LeastAt (MixedLoss D key) (destructionCost vs.length vMin mu) ∧
      ∀ f : Nat, MixedIdentityTest D key f ↔ f < destructionCost vs.length vMin mu := by
  apply threshold_of_finite_query table two common
  have point : ∃ x : V, True := by
    cases vs with
    | nil => simp at two
    | cons x _ => exact ⟨x, True.intro⟩
  obtain ⟨s, _⟩ := point
  obtain ⟨t, _, ne⟩ := another_label table.1 two s
  have hits : ∀ e : E, Direct D t s D.terminal e → key e ∈ es.map key := by
    intro e _
    exact List.mem_map.mpr ⟨e, cover e, rfl⟩
  obtain ⟨m, _, count⟩ := count_of_cover ne hits
  exact ⟨m, count⟩

end LabelAll
end
