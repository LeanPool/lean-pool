/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Info

/-! # Nested node trees and their siblings -/

@[expose] public section

namespace Halving.Forks

open Finset Real

/-- The node tree data used by `Forks`, carrying `node`, `D`, `mem_node`, `node_zero`, `node_eq`. -/
structure NodeTree (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The node component of `NodeTree`, of type `ℕ → ι → Finset ι`. -/
  node : ℕ → ι → Finset ι
  /-- The `D` component of `NodeTree`, of type `ℕ`. -/
  D : ℕ
  mem_node : ∀ n i, i ∈ node n i
  node_zero : ∀ i, node 0 i = Finset.univ
  node_eq : ∀ n i j, j ∈ node n i → node n j = node n i
  node_succ_sub : ∀ n i, node (n + 1) i ⊆ node n i
  sib_eq : ∀ n i j, j ∈ node n i → j ∉ node (n + 1) i →
    node (n + 1) j = node n i \ node (n + 1) i
  node_D : ∀ i, node D i = {i}

namespace NodeTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : NodeTree ι)

/-- The sibling given by `T.node n i \ T.node (n + 1) i`. -/
def sib (n : ℕ) (i : ι) : Finset ι := T.node n i \ T.node (n + 1) i

/-- The existence condition `∃ n i, W = T.node n i`. -/
def IsNode (W : Finset ι) : Prop := ∃ n i, W = T.node n i

theorem node_mono {n n' : ℕ} (h : n ≤ n') (i : ι) : T.node n' i ⊆ T.node n i := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact (T.node_succ_sub _ i).trans ih
theorem node_eq_of_mem_le {n n' : ℕ} {i j : ι} (h : n ≤ n') (hj : j ∈ T.node n' i) :
    T.node n j = T.node n i :=
  T.node_eq n i j (T.node_mono h i hj)

theorem node_card_pos (n : ℕ) (i : ι) : 0 < (T.node n i).card :=
  Finset.card_pos.mpr ⟨i, T.mem_node n i⟩

theorem sib_subset (n : ℕ) (i : ι) : T.sib n i ⊆ T.node n i := Finset.sdiff_subset

theorem sib_eq_node {n : ℕ} {i j : ι} (hj : j ∈ T.sib n i) : T.node (n + 1) j = T.sib n i := by
  rw [sib, Finset.mem_sdiff] at hj
  exact T.sib_eq n i j hj.1 hj.2

theorem child_eq_or_sib {n : ℕ} {i j : ι} (hj : j ∈ T.node n i) :
    T.node (n + 1) j = T.node (n + 1) i ∨ T.node (n + 1) j = T.sib n i := by
  by_cases h : j ∈ T.node (n + 1) i
  · exact Or.inl (T.node_eq _ _ _ h)
  · exact Or.inr (T.sib_eq_node (by rw [sib, Finset.mem_sdiff]; exact ⟨hj, h⟩))

variable (s : Finset ι → ℝ) (κ : ℝ)

open Classical in
/-- The st data in the node tree construction. -/
noncomputable def st (i : ι) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n + 1 = T.D ∨ s (T.node (n + 1) i) ≤ Real.exp (-κ) * s (T.node (st i n) i)
      then n + 1 else st i n

theorem st_succ (i : ι) (n : ℕ) : T.st s κ i (n + 1) =
    if n + 1 = T.D ∨ s (T.node (n + 1) i) ≤ Real.exp (-κ) * s (T.node (T.st s κ i n) i)
      then n + 1 else T.st s κ i n := by
  classical
  simp only [st]

theorem st_le (i : ι) (n : ℕ) : T.st s κ i n ≤ n := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    rw [st_succ]
    split_ifs <;> omega

theorem st_succ_cases (i : ι) (n : ℕ) :
    T.st s κ i (n + 1) = n + 1 ∨ T.st s κ i (n + 1) = T.st s κ i n := by
  rw [st_succ]
  split_ifs <;> simp

theorem st_mono (i : ι) {n n' : ℕ} (h : n ≤ n') : T.st s κ i n ≤ T.st s κ i n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rcases T.st_succ_cases s κ i m with h' | h'
    · rw [h']; have := T.st_le s κ i n; omega
    · rw [h']; exact ih

theorem st_jump (i : ι) (n : ℕ) (h : T.st s κ i (n + 1) = n + 1) :
    n + 1 = T.D ∨ s (T.node (n + 1) i) ≤ Real.exp (-κ) * s (T.node (T.st s κ i n) i) := by
  rw [st_succ] at h
  split_ifs at h with hc
  · exact hc
  · have := T.st_le s κ i n; omega

theorem st_nojump (i : ι) (n : ℕ) (h : T.st s κ i (n + 1) ≠ n + 1) :
    n + 1 ≠ T.D ∧ Real.exp (-κ) * s (T.node (T.st s κ i n) i) < s (T.node (n + 1) i) := by
  rw [st_succ] at h
  split_ifs at h with hc
  · exact absurd rfl h
  · push Not at hc
    exact hc

theorem st_congr {n : ℕ} {i j : ι} (hj : j ∈ T.node n i) :
    ∀ n', n' ≤ n → T.st s κ j n' = T.st s κ i n' := by
  intro n' hn'
  induction n' with
  | zero => simp [st]
  | succ n' ih =>
    have ih' := ih (by omega)
    rw [st_succ, st_succ, ih']
    have e1 : T.node (n' + 1) j = T.node (n' + 1) i := T.node_eq_of_mem_le hn' hj
    have e2 : T.node (T.st s κ i n') j = T.node (T.st s κ i n') i := by
      apply T.node_eq_of_mem_le _ hj
      have := T.st_le s κ i n'
      omega
    rw [e1, e2]

theorem st_st (i : ι) (n : ℕ) : T.st s κ i (T.st s κ i n) = T.st s κ i n := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    rcases T.st_succ_cases s κ i n with h | h
    · rw [h]; exact h
    · rw [h]; exact ih

theorem st_le_or_gt (i : ι) {n' n : ℕ} (h : n' ≤ n) :
    T.st s κ i n = T.st s κ i n' ∨ n' < T.st s κ i n := by
  induction n, h using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ m hm ih =>
    rcases T.st_succ_cases s κ i m with h' | h'
    · right; rw [h']; omega
    · rw [h']; exact ih

theorem st_eq_of_le {i : ι} {a n' n : ℕ} (hn : T.st s κ i n = a) (h1 : a ≤ n') (h2 : n' ≤ n) :
    T.st s κ i n' = a := by
  rcases T.st_le_or_gt s κ i h2 with h | h
  · rw [← h, hn]
  · omega

theorem st_D (i : ι) : T.st s κ i T.D = T.D := by
  rcases Nat.eq_zero_or_pos T.D with h | h
  · rw [h]; rfl
  · obtain ⟨k, hk⟩ : ∃ k, T.D = k + 1 := ⟨T.D - 1, by omega⟩
    rw [hk, st_succ, ite_eq_left (Or.inl hk.symm)]

/-- The numerical ex used in the node tree estimate. -/
noncomputable def ex (i : ι) (n : ℕ) : ℕ :=
  if h : n < T.D then Nat.find (⟨T.D, h, T.st_D s κ i⟩ : ∃ e, n < e ∧ T.st s κ i e = e)
  else n + 1

theorem ex_spec {i : ι} {n : ℕ} (h : n < T.D) :
    n < T.ex s κ i n ∧ T.st s κ i (T.ex s κ i n) = T.ex s κ i n := by
  rw [ex, dite_eq_left h]
  exact Nat.find_spec (⟨T.D, h, T.st_D s κ i⟩ : ∃ e, n < e ∧ T.st s κ i e = e)

theorem ex_min {i : ι} {n : ℕ} (h : n < T.D) {e : ℕ} (he1 : n < e) (he2 : T.st s κ i e = e) :
    T.ex s κ i n ≤ e := by
  rw [ex, dite_eq_left h]
  exact Nat.find_min' (⟨T.D, h, T.st_D s κ i⟩ : ∃ e, n < e ∧ T.st s κ i e = e) ⟨he1, he2⟩

theorem ex_le_D {i : ι} {n : ℕ} (h : n < T.D) : T.ex s κ i n ≤ T.D :=
  T.ex_min s κ h h (T.st_D s κ i)

theorem lt_ex {i : ι} {n : ℕ} (h : n < T.D) : n < T.ex s κ i n := (T.ex_spec s κ h).1

theorem st_in_seg {i : ι} {a : ℕ} (ha : T.st s κ i a = a) (haD : a < T.D) :
    ∀ n, a ≤ n → n < T.ex s κ i a → T.st s κ i n = a := by
  intro n h1 h2
  induction n, h1 using Nat.le_induction with
  | base => exact ha
  | succ n hn ih =>
    have ih' := ih (by omega)
    rcases T.st_succ_cases s κ i n with h | h
    · exfalso
      have := T.ex_min s κ haD (e := n + 1) (by omega) h
      omega
    · rw [h, ih']

theorem seg_of_lt {i : ι} {n : ℕ} (hn : n < T.D) :
    T.st s κ i (T.st s κ i n) = T.st s κ i n ∧ T.st s κ i n ≤ n ∧ n < T.ex s κ i (T.st s κ i n) ∧
      T.st s κ i n < T.D := by
  have h1 := T.st_st s κ i n
  have h2 := T.st_le s κ i n
  have h3 : T.st s κ i n < T.D := lt_of_le_of_lt h2 hn
  refine ⟨h1, h2, ?_, h3⟩
  by_contra hc
  push Not at hc
  have hs := T.ex_spec s κ (i := i) h3
  have hm := T.st_mono s κ i hc
  rw [hs.2] at hm
  omega

theorem seg_iff {i : ι} {a n : ℕ} (ha : T.st s κ i a = a) (haD : a < T.D) :
    (a ≤ n ∧ n < T.ex s κ i a) ↔ (n < T.D ∧ T.st s κ i n = a) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_lt_of_le h2 (T.ex_le_D s κ haD), T.st_in_seg s κ ha haD n h1 h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨_, h4, h5, _⟩ := T.seg_of_lt s κ (i := i) h1
    rw [h2] at h4 h5
    exact ⟨h4, h5⟩

theorem ex_congr {i j : ι} {a : ℕ} (haD : a < T.D) (hj : j ∈ T.node (T.ex s κ i a) i) :
    T.ex s κ j a = T.ex s κ i a := by
  have hsi := T.ex_spec s κ (i := i) haD
  have hc := T.st_congr s κ hj
  apply le_antisymm
  · apply T.ex_min s κ haD hsi.1
    rw [hc _ le_rfl, hsi.2]
  · have hsj := T.ex_spec s κ (i := j) haD
    have hle : T.ex s κ j a ≤ T.ex s κ i a := by
      apply T.ex_min s κ haD hsi.1
      rw [hc _ le_rfl, hsi.2]
    apply T.ex_min s κ haD hsj.1
    rw [← hc _ hle, hsj.2]

theorem exit_drop {i : ι} {a : ℕ} (ha : T.st s κ i a = a) (haD : a < T.D)
    (hlt : T.ex s κ i a < T.D) :
    s (T.node (T.ex s κ i a) i) ≤ Real.exp (-κ) * s (T.node a i) := by
  have hs := T.ex_spec s κ (i := i) haD
  obtain ⟨e, he⟩ : ∃ e, T.ex s κ i a = e + 1 := ⟨T.ex s κ i a - 1, by omega⟩
  have hj := T.st_jump s κ i e (by rw [← he]; exact hs.2)
  have hse : T.st s κ i e = a := T.st_in_seg s κ ha haD e (by omega) (by omega)
  rw [hse, ← he] at hj
  rcases hj with hj | hj
  · omega
  · exact hj

theorem seg_value {i : ι} {a n : ℕ} (ha : T.st s κ i a = a) (haD : a < T.D)
    (h1 : a < n) (h2 : n < T.ex s κ i a) :
    Real.exp (-κ) * s (T.node a i) < s (T.node n i) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
  have hne : T.st s κ i (e + 1) ≠ e + 1 := by
    rw [T.st_in_seg s κ ha haD (e + 1) (by omega) h2]; omega
  have := (T.st_nojump s κ i e hne).2
  rwa [T.st_in_seg s κ ha haD e (by omega) (by omega)] at this

end NodeTree

namespace NodeTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : NodeTree ι) (s : Finset ι → ℝ) (κ : ℝ)

/-- The uniform condition on hyp a used in the node tree argument. -/
def HypA (q C : ℝ) : Prop :=
  ∀ (n : ℕ) (i : ι) (F : Finset (Finset ι)) (t : ℝ), 0 < t →
    (∀ W ∈ F, T.IsNode W ∧ W ⊆ T.node n i ∧ t * s (T.node n i) ≤ s W) →
    (F : Set (Finset ι)).PairwiseDisjoint id → (F.card : ℝ) ≤ C * t ^ (-q)

/-- The uniform condition on hyp b used in the node tree argument. -/
def HypB (ξ C : ℝ) : Prop :=
  ∀ (a : ℕ) (i : ι) (b : ℕ) (t : ℝ), 0 < t →
    (((Finset.Ico a b).filter (fun n => (T.sib n i).Nonempty ∧
        t * s (T.node a i) ≤ s (T.sib n i))).card : ℝ) ≤ C * t ^ (-(1 + ξ))

/-- The exit node given by `T.node (T.ex s κ i a) i`. -/
noncomputable def exitNode (a : ℕ) (i : ι) : Finset ι := T.node (T.ex s κ i a) i

/-- The exits given by `(T.node a i0).image (T.exitNode s κ a)`. -/
noncomputable def exits (a : ℕ) (i0 : ι) : Finset (Finset ι) :=
  (T.node a i0).image (T.exitNode s κ a)

section start

variable {T s κ} {a : ℕ} {i0 : ι}

theorem st_start (ha : T.st s κ i0 a = a) (_haD : a < T.D)
    {i : ι} (hi : i ∈ T.node a i0) : T.st s κ i a = a := by
  rw [T.st_congr s κ hi a le_rfl, ha]

theorem node_start (_ha : T.st s κ i0 a = a) (_haD : a < T.D)
    {i : ι} (hi : i ∈ T.node a i0) : T.node a i = T.node a i0 := T.node_eq _ _ _ hi

theorem exitNode_sub (ha : T.st s κ i0 a = a) (haD : a < T.D)
    {i : ι} (hi : i ∈ T.node a i0) : T.exitNode s κ a i ⊆ T.node a i0 := by
  rw [← node_start ha haD hi]
  exact T.node_mono (T.lt_ex s κ haD).le i

theorem mem_exitNode (_ha : T.st s κ i0 a = a) (_haD : a < T.D)
    (i : ι) : i ∈ T.exitNode s κ a i := T.mem_node _ _

theorem exitNode_eq (_ha : T.st s κ i0 a = a) (haD : a < T.D)
    {i j : ι} (hj : j ∈ T.exitNode s κ a i) :
    T.exitNode s κ a j = T.exitNode s κ a i := by
  unfold exitNode at hj ⊢
  rw [T.ex_congr s κ haD hj]
  exact T.node_eq _ _ _ hj

theorem exits_disjoint (ha : T.st s κ i0 a = a) (haD : a < T.D) :
    ((T.exits s κ a i0 : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint id := by
  intro E1 hE1 E2 hE2 hne
  simp only [exits, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hE1 hE2
  obtain ⟨i, hi, rfl⟩ := hE1
  obtain ⟨j, hj, rfl⟩ := hE2
  rw [Function.onFun, Finset.disjoint_left]
  intro k hk1 hk2
  apply hne
  rw [← exitNode_eq ha haD hk1, exitNode_eq ha haD hk2]

theorem exits_isNode (_ha : T.st s κ i0 a = a) (_haD : a < T.D)
    {E : Finset ι} (hE : E ∈ T.exits s κ a i0) : T.IsNode E := by
  simp only [exits, Finset.mem_image] at hE
  obtain ⟨i, _, rfl⟩ := hE
  exact ⟨_, _, rfl⟩

theorem exits_sub (ha : T.st s κ i0 a = a) (haD : a < T.D)
    {E : Finset ι} (hE : E ∈ T.exits s κ a i0) : E ⊆ T.node a i0 := by
  simp only [exits, Finset.mem_image] at hE
  obtain ⟨i, hi, rfl⟩ := hE
  exact exitNode_sub ha haD hi

end start

end NodeTree

namespace NodeTree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : NodeTree ι) (s : Finset ι → ℝ) (κ : ℝ)

/--
The filtered set `(Finset.range T.D ×ˢ T.node a i0).filter (fun p => a ≤ p.1 ∧ T.st s κ p.2
p.1 = a)` used by `NodeTree`.
-/
noncomputable def segPairs (a : ℕ) (i0 : ι) : Finset (ℕ × ι) :=
  (Finset.range T.D ×ˢ T.node a i0).filter (fun p => a ≤ p.1 ∧ T.st s κ p.2 p.1 = a)

/--
The filtered set `(T.segPairs s κ a i0).filter (fun p => ∀ j ∈ T.node p.1 p.2, T.st s κ j
(p.1 + 1) ≠ a)` used by `NodeTree`.
-/
noncomputable def deepPairs (a : ℕ) (i0 : ι) : Finset (ℕ × ι) :=
  (T.segPairs s κ a i0).filter (fun p => ∀ j ∈ T.node p.1 p.2, T.st s κ j (p.1 + 1) ≠ a)
/-- The deep sets given by `(T.deepPairs s κ a i0).image (fun p => T.node p.1 p.2)`. -/
noncomputable def deepSets (a : ℕ) (i0 : ι) : Finset (Finset ι) :=
  (T.deepPairs s κ a i0).image (fun p => T.node p.1 p.2)

/-- The numerical hang used in the node tree estimate. -/
noncomputable def hang (a : ℕ) (t : ℝ) (p : ℕ × ι) : Finset (Finset ι) :=
  ((Finset.Ico a p.1).filter (fun n => (T.sib n p.2).Nonempty ∧
      t * s (T.node a p.2) ≤ s (T.sib n p.2))).image (fun n => T.sib n p.2) ∪
    (T.node p.1 p.2).image (T.node (p.1 + 1))

theorem hang_card {a : ℕ} {ξ CB : ℝ} (hB : T.HypB s ξ CB) {t : ℝ} (ht : 0 < t) (p : ℕ × ι) :
    ((T.hang s a t p).card : ℝ) ≤ CB * t ^ (-(1 + ξ)) + 2 := by
  unfold hang
  set A := (Finset.Ico a p.1).filter (fun n => (T.sib n p.2).Nonempty ∧
      t * s (T.node a p.2) ≤ s (T.sib n p.2)) with hA
  have h1 : (A.card : ℝ) ≤ CB * t ^ (-(1 + ξ)) := hB a p.2 p.1 t ht
  have h2 : ((T.node p.1 p.2).image (T.node (p.1 + 1))).card ≤ 2 := by
    have hsub : (T.node p.1 p.2).image (T.node (p.1 + 1)) ⊆ {T.node (p.1 + 1) p.2,
        T.sib p.1 p.2} := by
      intro W hW
      rw [Finset.mem_image] at hW
      obtain ⟨j, hj, rfl⟩ := hW
      rcases T.child_eq_or_sib hj with h | h <;> simp [h]
    calc _ ≤ ({T.node (p.1 + 1) p.2, T.sib p.1 p.2} : Finset (Finset ι)).card :=
        Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have h3 : (A.image (fun n => T.sib n p.2) ∪ (T.node p.1 p.2).image (T.node (p.1 + 1))).card
      ≤ A.card + 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le h2)
  have h4 : ((A.image (fun n => T.sib n p.2) ∪ (T.node p.1 p.2).image (T.node (p.1 + 1))).card : ℝ)
      ≤ A.card + 2 := by exact_mod_cast h3
  linarith

section start

variable {T s κ} {a : ℕ} {i0 : ι} (ha : T.st s κ i0 a = a) (haD : a < T.D)

theorem mem_segPairs (_ha : T.st s κ i0 a = a) (_haD : a < T.D) {p : ℕ × ι} :
    p ∈ T.segPairs s κ a i0 ↔ p.1 < T.D ∧ p.2 ∈ T.node a i0 ∧ a ≤ p.1 ∧ T.st s κ p.2 p.1 = a := by
  simp [segPairs, and_assoc]

include ha haD

theorem deep_depth_eq {p p' : ℕ × ι} (hp : p ∈ T.deepPairs s κ a i0)
    (hp' : p' ∈ T.deepPairs s κ a i0) (hk : ∃ k, k ∈ T.node p.1 p.2 ∧ k ∈ T.node p'.1 p'.2) :
    p.1 = p'.1 := by
  obtain ⟨k, hk1, hk2⟩ := hk
  simp only [deepPairs, Finset.mem_filter] at hp hp'
  rw [mem_segPairs ha haD] at hp hp'
  have key : ∀ {p p' : ℕ × ι}, (p.1 < T.D ∧ p.2 ∈ T.node a i0 ∧ a ≤ p.1 ∧ T.st s κ p.2 p.1 = a) ∧
      (∀ j ∈ T.node p.1 p.2, T.st s κ j (p.1 + 1) ≠ a) →
      (p'.1 < T.D ∧ p'.2 ∈ T.node a i0 ∧ a ≤ p'.1 ∧ T.st s κ p'.2 p'.1 = a) →
      k ∈ T.node p.1 p.2 → k ∈ T.node p'.1 p'.2 → ¬ p.1 < p'.1 := by
    intro p p' hp hp' hk1 hk2 hlt
    have e1 : T.node p.1 k = T.node p.1 p'.2 := T.node_eq_of_mem_le hlt.le hk2
    have e2 : T.node p.1 k = T.node p.1 p.2 := T.node_eq _ _ _ hk1
    have hmem : p'.2 ∈ T.node p.1 p.2 := by rw [← e2, e1]; exact T.mem_node _ _
    have := hp.2 p'.2 hmem
    apply this
    exact T.st_eq_of_le s κ hp'.2.2.2 (by omega) (by omega)
  rcases lt_trichotomy p.1 p'.1 with h | h | h
  · exact absurd h (key hp hp'.1 hk1 hk2)
  · exact h
  · exact absurd h (key hp' hp.1 hk2 hk1)

theorem deepSets_disjoint :
    ((T.deepSets s κ a i0 : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint id := by
  intro W hW W' hW' hne
  simp only [deepSets, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hW hW'
  obtain ⟨p, hp, rfl⟩ := hW
  obtain ⟨p', hp', rfl⟩ := hW'
  rw [Function.onFun, Finset.disjoint_left]
  intro k hk1 hk2
  apply hne
  have hd := deep_depth_eq ha haD hp hp' ⟨k, hk1, hk2⟩
  rw [hd] at hk1 ⊢
  rw [← T.node_eq _ _ _ hk1, T.node_eq _ _ _ hk2]

theorem seg_value_pair (hκ : 0 < κ) (hs : 0 < s (T.node a i0)) {p : ℕ × ι}
    (hp : p ∈ T.segPairs s κ a i0) :
    Real.exp (-κ) * s (T.node a i0) < s (T.node p.1 p.2) := by
  rw [mem_segPairs ha haD] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hst := st_start ha haD h2
  rcases h3.lt_or_eq with h | h
  · rw [← node_start ha haD h2]
    exact T.seg_value s κ hst haD h (((T.seg_iff s κ hst haD).mpr ⟨h1, h4⟩).2)
  · rw [← h, node_start ha haD h2]
    have : Real.exp (-κ) < 1 := by
      rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
      exact Real.exp_lt_exp.mpr (by linarith)
    nlinarith

theorem exit_hangs {E : Finset ι} (hE : E ∈ T.exits s κ a i0) {t : ℝ}
    (hEt : t * s (T.node a i0) ≤ s E) :
    ∃ p ∈ T.deepPairs s κ a i0, E ∈ T.hang s a t p := by
  classical
  simp only [exits, Finset.mem_image] at hE
  obtain ⟨j, hj, rfl⟩ := hE
  have hstj := st_start ha haD hj
  have hex := T.ex_spec s κ (i := j) haD
  set e := T.ex s κ j a with he_def
  have heD : e ≤ T.D := T.ex_le_D s κ haD
  set P := (T.segPairs s κ a i0).filter (fun p => p.2 ∈ T.node (e - 1) j ∧ e - 1 ≤ p.1) with hP
  have hP0 : (e - 1, j) ∈ P := by
    rw [hP, Finset.mem_filter, mem_segPairs ha haD]
    refine ⟨⟨by omega, hj, by omega, ?_⟩, T.mem_node _ _, le_rfl⟩
    exact T.st_in_seg s κ hstj haD _ (by omega) (by omega)
  obtain ⟨p, hpP, hpmax⟩ := Finset.exists_max_image P (fun p => p.1) ⟨_, hP0⟩
  rw [hP, Finset.mem_filter, mem_segPairs ha haD] at hpP
  obtain ⟨⟨hpD, hpV, hpa, hpst⟩, hpX, hpe⟩ := hpP
  have hXi : T.node (e - 1) p.2 = T.node (e - 1) j := T.node_eq _ _ _ hpX
  have hdeep : p ∈ T.deepPairs s κ a i0 := by
    rw [deepPairs, Finset.mem_filter]
    refine ⟨(mem_segPairs ha haD).mpr ⟨hpD, hpV, hpa, hpst⟩, ?_⟩
    intro j' hj' hcont
    have hj'V : j' ∈ T.node a i0 := by
      rw [← node_start ha haD hpV]; exact T.node_mono hpa _ hj'
    have hlt : p.1 + 1 < T.D := by
      rcases Nat.lt_or_ge (p.1 + 1) T.D with h | h
      · exact h
      · have : p.1 + 1 = T.D := by omega
        rw [this, T.st_D] at hcont; omega
    have hmem : (p.1 + 1, j') ∈ P := by
      rw [hP, Finset.mem_filter, mem_segPairs ha haD]
      refine ⟨⟨hlt, hj'V, by omega, hcont⟩, ?_, by omega⟩
      rw [← hXi]; exact T.node_mono hpe _ hj'
    have := hpmax _ hmem
    simp at this
  refine ⟨p, hdeep, ?_⟩
  unfold hang
  rw [Finset.mem_union]
  rcases hpe.lt_or_eq with hlt | heq
  · left
    have hste : T.st s κ p.2 e = a := T.st_eq_of_le s κ hpst (by omega) (by omega)
    have hjn : j ∉ T.node e p.2 := by
      intro hjn
      have := T.st_congr s κ hjn e le_rfl
      rw [hste, hex.2] at this
      omega
    have hjs : j ∈ T.sib (e - 1) p.2 := by
      rw [sib, Finset.mem_sdiff]
      refine ⟨by rw [hXi]; exact T.mem_node _ _, ?_⟩
      have : e - 1 + 1 = e := by omega
      rw [this]; exact hjn
    have hEs : T.exitNode s κ a j = T.sib (e - 1) p.2 := by
      rw [← T.sib_eq_node hjs]
      unfold exitNode
      rw [← he_def]
      congr 1; omega
    rw [Finset.mem_image]
    refine ⟨e - 1, ?_, hEs.symm⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ⟨j, hjs⟩, ?_⟩
    rw [node_start ha haD hpV, ← hEs]; exact hEt
  · right
    rw [Finset.mem_image]
    refine ⟨j, ?_, ?_⟩
    · rw [← heq, hXi]; exact T.mem_node _ _
    · unfold exitNode
      rw [← he_def]
      congr 1; omega

end start

end NodeTree

end Halving.Forks
