/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremOne
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3LineFair
public import LeanPool.FiniteStateNormality.Agafonov.NivenCounts
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.SelectionRanks
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Frequencies of aligned finite paths

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, JCSS 103 (2019), Theorem 1, Lemmas 7 and 13.
The block monitor records physical phase and the truth of a prescribed
path-prefix test. Universal local balance applies to this finite
augmentation. Sampling at exact multiples of the block length gives
the normalization by the number of blocks, including the last read
of each block. No productivity assumption on the original driver
is needed.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators
open Algthermo

noncomputable section

/-! ### Local balance on arbitrary finite control types -/

private def pathCursorMap {Q R : Type} (e : Q → R) (c : Cursors Q) : Cursors R :=
  ⟨e c.state,c.left,c.right⟩

private theorem path_relabel_run {a : ℕ} {Q R : Type}
    (M : CompleteDriver a a Q) (e : Q ≃ R) (x y : ℕ → Fin a) (t : ℕ) :
    (M.relabel e).run x y t = pathCursorMap e (M.run x y t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (M.relabel e).next x y ((M.relabel e).run x y t) =
      pathCursorMap e (M.next x y (M.run x y t))
    rw [ih]
    cases h : M.table (M.run x y t).state <;>
      simp [CompleteDriver.relabel, CompleteDriver.next, pathCursorMap, h]

private theorem path_relabel_label {a : ℕ} {Q R : Type}
    (M : CompleteDriver a a Q) (e : Q ≃ R) (x y : ℕ → Fin a) (t : ℕ) :
    (M.relabel e).readLabel x y ((M.relabel e).run x y t) =
      M.readLabel x y (M.run x y t) := by
  rw [path_relabel_run M e x y t]
  cases h : M.table (M.run x y t).state <;>
    simp [CompleteDriver.relabel, CompleteDriver.readLabel, pathCursorMap, h]

private theorem path_relabel_state_frequency {a : ℕ} {Q R : Type}
    (M : CompleteDriver a a Q) (e : Q ≃ R) (x y : ℕ → Fin a) (p : Q) (t : ℕ) :
    (M.relabel e).stateFrequency x y (e p) t = M.stateFrequency x y p t := by
  classical
  unfold CompleteDriver.stateFrequency
  apply congrArg (fun n : ℕ => (n : ℝ) / (t : ℝ))
  apply congrArg Finset.card
  ext i
  simp [path_relabel_run M e x y i, pathCursorMap]

private theorem path_relabel_edge_frequency {a : ℕ} {Q R : Type}
    (M : CompleteDriver a a Q) (e : Q ≃ R) (x y : ℕ → Fin a)
    (p : Q) (c : Fin a ⊕ Fin a) (t : ℕ) :
    (M.relabel e).edgeFrequency x y (e p) c t = M.edgeFrequency x y p c t := by
  classical
  unfold CompleteDriver.edgeFrequency
  apply congrArg (fun n : ℕ => (n : ℝ) / (t : ℝ))
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]
  rw [path_relabel_label M e x y i, path_relabel_run M e x y i]
  simp only [pathCursorMap, Equiv.apply_eq_iff_eq]

private theorem path_relabel_allowed {a : ℕ} {Q R : Type}
    (M : CompleteDriver a a Q) (e : Q ≃ R) (p : Q) (c : Fin a ⊕ Fin a) :
    (M.relabel e).allowed (e p) c ↔ M.allowed p c := by
  cases h : M.table p <;> cases c <;>
    simp [CompleteDriver.relabel, CompleteDriver.allowed, h]

private theorem path_degree {a : ℕ} {Q : Type} (M : CompleteDriver a a Q) (p : Q) :
    M.degree p = a := by
  cases h : M.table p <;> simp [CompleteDriver.degree,h]

/-- Finite controls can be coded by Fin without altering the local
balance discrepancy, even when several letters have the same target. -/
theorem finite_localBalance {a : ℕ} {Q : Type} [Finite Q]
    (M : CompleteDriver a a Q) (x y : ℕ → Fin a)
    (h : UniversalLocalBalance x y) : M.LocalBalanced x y := by
  let := Fintype.ofFinite Q
  let e := Fintype.equivFin Q
  have hM := h (Fintype.card Q) (M.relabel e)
  intro p c hc
  have ht := hM (e p) c ((path_relabel_allowed M e p c).mpr hc)
  refine ht.congr (fun t => ?_)
  rw [path_relabel_edge_frequency, path_relabel_state_frequency,
    path_degree (M.relabel e), path_degree M]

/-- Every state has an all-cutoff frequency limit on a locally
balanced total run, including states outside the reached class. -/
theorem path_state_limits {a : ℕ} {Q : Type} [Finite Q]
    (M : CompleteDriver a a Q) (ha : 0 < a) (x y : ℕ → Fin a)
    (h : M.LocalBalanced x y) :
    ∃ ρ : Q → ℝ, ∀ p, Tendsto (M.stateFrequency x y p) atTop (𝓝 (ρ p)) := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨C,hC,T,hT⟩ := M.localBalanced_enters_class ha ha x y h
  obtain ⟨π,hπ⟩ := M.exists_componentWeight ha ha
  let ρ : Q → ℝ := fun p => if p ∈ C then π p else 0
  have hρ : M.ComponentLaw C ρ := hπ.1 C hC
  have ht := M.localBalanced_class_tendsto ha ha x y h C hC T hT ρ hρ
  exact ⟨ρ,fun p => ht.apply_nhds p⟩

/-! ### Summing local discrepancies over selected control states -/

private theorem path_frequency_congr (P Q : ℕ → Prop)
    (h : ∀ i, P i ↔ Q i) (N : ℕ) :
    frequency P N = frequency Q N := by
  have he : P = Q := funext (fun i => propext (h i))
  rw [he]

private theorem frequency_partition {Q : Type} (z : ℕ → Q) (S : Finset Q)
    (E : ℕ → Prop) (N : ℕ) :
    frequency (fun i => z i ∈ S ∧ E i) N =
      ∑ p ∈ S, frequency (fun i => z i = p ∧ E i) N := by
  classical
  simp_rw [event_frequency_eq_sum, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  apply congrArg (fun v : ℝ => v * (N : ℝ)⁻¹)
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : z i ∈ S ∧ E i
  · rw [ite_eq_left h]
    symm
    rw [Finset.sum_eq_single (z i)]
    · exact ite_eq_left ⟨rfl,h.2⟩
    · intro p _ hp
      exact ite_eq_right (fun he => hp he.1.symm)
    · intro hn
      exact (hn h.1).elim
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    apply ite_eq_right
    rintro ⟨he,hE⟩
    exact h ⟨he.symm ▸ hp,hE⟩

private theorem state_set_frequency {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (x y : ℕ → Fin a) (S : Finset Q) (N : ℕ) :
    frequency (fun i => (M.run x y i).state ∈ S) N =
      ∑ p ∈ S, M.stateFrequency x y p N := by
  classical
  have h := frequency_partition (fun i => (M.run x y i).state) S (fun _ => True) N
  calc
    _ = ∑ p ∈ S, frequency (fun i => (M.run x y i).state = p) N := by
      simpa only [and_true] using h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      unfold frequency CompleteDriver.stateFrequency
      apply congrArg (fun n : ℕ => (n : ℝ) / (N : ℝ))
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter]

private def pathLetter {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (p : Q) (c : Fin a) : Fin a ⊕ Fin a :=
  match M.table p with
  | .inl _ => .inl c
  | .inr _ => .inr c

private theorem path_letter_allowed {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (p : Q) (c : Fin a) :
    M.allowed p (pathLetter M p c) := by
  cases h : M.table p <;> simp [pathLetter,CompleteDriver.allowed,h]

private theorem state_letter_frequency {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (x y : ℕ → Fin a) (p : Q) (c : Fin a) (N : ℕ) :
    frequency (fun i => (M.run x y i).state = p ∧ M.emission x y i = c) N =
      M.edgeFrequency x y p (pathLetter M p c) N := by
  classical
  unfold frequency CompleteDriver.edgeFrequency
  apply congrArg (fun n : ℕ => (n : ℝ) / (N : ℝ))
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hs
  unfold CompleteDriver.emission CompleteDriver.readLabel pathLetter
  rw [hs]
  cases M.table p <;> simp

private theorem letter_set_frequency {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (x y : ℕ → Fin a)
    (S : Finset Q) (c : Fin a) (N : ℕ) :
    frequency (fun i => (M.run x y i).state ∈ S ∧ M.emission x y i = c) N =
      ∑ p ∈ S, M.edgeFrequency x y p (pathLetter M p c) N := by
  rw [frequency_partition (fun i => (M.run x y i).state) S
    (fun i => M.emission x y i = c) N]
  exact Finset.sum_congr rfl (fun p _ => state_letter_frequency M x y p c N)

/-- The frequency of any finite union of control states converges
under local balance. -/
theorem path_state_set_limit {a : ℕ} {Q : Type} [Finite Q]
    (M : CompleteDriver a a Q) (ha : 0 < a) (x y : ℕ → Fin a)
    (h : M.LocalBalanced x y) (S : Finset Q) :
    ∃ L : ℝ, Tendsto (fun t => frequency (fun i => (M.run x y i).state ∈ S) t)
      atTop (𝓝 L) := by
  let := Fintype.ofFinite Q
  obtain ⟨ρ,hρ⟩ := path_state_limits M ha x y h
  have ht := tendsto_finsetSum S (fun p _ => hρ p)
  refine ⟨∑ p ∈ S, ρ p, ht.congr (fun t => ?_)⟩
  exact (state_set_frequency M x y S t).symm

/-- At a state-selected set of physical reads, the discrepancy of
any one emitted letter from one-a-th of the trials tends to zero.
This is a finite sum of the actual legal edge discrepancies. -/
theorem path_letter_discrepancy {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (x y : ℕ → Fin a)
    (h : M.LocalBalanced x y) (S : Finset Q) (c : Fin a) :
    Tendsto (fun t =>
      frequency (fun i => (M.run x y i).state ∈ S ∧ M.emission x y i = c) t -
        frequency (fun i => (M.run x y i).state ∈ S) t / (a : ℝ))
      atTop (𝓝 0) := by
  have hp (p : Q) : Tendsto (fun t => M.edgeFrequency x y p (pathLetter M p c) t -
      M.stateFrequency x y p t / (a : ℝ)) atTop (𝓝 0) := by
    have hh := h p (pathLetter M p c) (path_letter_allowed M p c)
    rw [path_degree M p] at hh
    exact hh
  have ht := tendsto_finsetSum S (fun p _ => hp p)
  rw [Finset.sum_const_zero] at ht
  refine ht.congr (fun t => ?_)
  change (∑ p ∈ S, (M.edgeFrequency x y p (pathLetter M p c) t -
    M.stateFrequency x y p t / (a : ℝ))) = _
  rw [Finset.sum_sub_distrib, letter_set_frequency M x y S c t,
    state_set_frequency M x y S t]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-! ### Exact aligned normalization -/

/-- The natural-valued indicator of a physical event, using the
same classical decision convention as the retained count. -/
private def pathCountIndicator (P : ℕ → Prop) (i : ℕ) : ℕ := by
  classical
  exact if P i then 1 else 0

private theorem retained_sum (P : ℕ → Prop) (N : ℕ) :
    retained P N = ∑ i ∈ Finset.range N, pathCountIndicator P i := by
  classical
  unfold retained pathCountIndicator
  exact Finset.card_filter P (Finset.range N)

/-- Selecting exactly one phase from each complete block replaces the
physical denominator Nr by N. The identity also holds at N = 0. -/
theorem aligned_event_frequency (r j : ℕ) (hj : j < r)
    (P E : ℕ → Prop)
    (h : ∀ i s, s < r → (E (i * r + s) ↔ s = j ∧ P i)) (N : ℕ) :
    (r : ℝ) * frequency E (N*r) = frequency P N := by
  classical
  have he : retained E (N*r) = retained P N := by
    rw [retained_sum E (N*r), retained_sum P N,
      sum_range_mul_eq_blocks (pathCountIndicator E) N r]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pathCountIndicator]
    by_cases hi : P i
    · rw [ite_eq_left hi,Finset.sum_eq_single j]
      · exact ite_eq_left ((h i j hj).mpr ⟨rfl,hi⟩)
      · intro s hs hne
        exact ite_eq_right (fun hs' => hne ((h i s (Finset.mem_range.mp hs)).mp hs').1)
      · intro hn
        exact (hn (Finset.mem_range.mpr hj)).elim
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro s hs
      exact ite_eq_right (fun hs' => hi ((h i s (Finset.mem_range.mp hs)).mp hs').2)
  rw [frequency_eq_retained, frequency_eq_retained, he, Nat.cast_mul,
    ← mul_div_assoc, mul_comm (N : ℝ) (r : ℝ)]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hj))
  exact mul_div_mul_left _ _ hr

private theorem path_horizon_tendsto (r : ℕ) (hr : 0 < r) :
    Tendsto (fun N : ℕ => N*r) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with N hN
  exact hN.trans (calc
    N = N*1 := (Nat.mul_one _).symm
    _ ≤ N*r := Nat.mul_le_mul_left _ hr)

/-! ### A one-bit monitor for an arbitrary prescribed block -/

private abbrev PathControl (q r : ℕ) := Fin q × (Fin r × Bool)

/-- A phase-zero trial is selected by its original starting state.
At other phases the stored bit records successful preceding reads. -/
private def pathMatch {q r : ℕ} (p : Fin q) (s : PathControl q r) : Prop :=
  if s.2.1.val = 0 then s.1 = p else s.2.2 = true

private def pathMemory {a q r : ℕ} (hr : 0 < r) (p : Fin q)
    (v : Fin r → Fin a) (s : PathControl q r) (c : Fin a) : Fin r × Bool := by
  classical
  exact (⟨(s.2.1.val+1)%r,Nat.mod_lt _ hr⟩,
    decide (pathMatch p s ∧ c = v s.2.1))

private def pathMonitor {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) :
    CompleteDriver a a (PathControl q r) where
  start := (M.start,⟨0,hr⟩,false)
  table s := match M.table s.1 with
    | .inl f => .inl (fun c => (f c,pathMemory hr p v s c))
    | .inr f => .inr (fun c => (f c,pathMemory hr p v s c))

/-- The monitor's local transition projects to the original
transition for every cursor configuration, independently of the
history used to reach that configuration. -/
private theorem path_monitor_next {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a)
    (c : Cursors (PathControl q r)) :
    pathCursorMap Prod.fst ((pathMonitor M hr p v).next x y c) =
      M.next x y (pathCursorMap Prod.fst c) := by
  cases h : M.table c.state.1 <;>
    simp [pathMonitor, CompleteDriver.next, pathCursorMap, h]

private theorem path_monitor_project {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a) (t : ℕ) :
    pathCursorMap Prod.fst ((pathMonitor M hr p v).run x y t) = M.run x y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change pathCursorMap Prod.fst
      ((pathMonitor M hr p v).next x y ((pathMonitor M hr p v).run x y t)) =
        M.next x y (M.run x y t)
    exact (path_monitor_next M hr p v x y _).trans (congrArg (M.next x y) ih)

private theorem path_monitor_control {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a) (t : ℕ) :
    ((pathMonitor M hr p v).run x y t).state.1 = (M.run x y t).state :=
  congrArg Cursors.state (path_monitor_project M hr p v x y t)

private theorem path_monitor_emission {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a) (t : ℕ) :
    (pathMonitor M hr p v).emission x y t = M.emission x y t := by
  let D := pathMonitor M hr p v
  let c := D.run x y t
  have hp : pathCursorMap Prod.fst c = M.run x y t :=
    path_monitor_project M hr p v x y t
  change Sum.elim id id (D.readLabel x y c) =
    Sum.elim id id (M.readLabel x y (M.run x y t))
  rw [← hp]
  cases h : M.table c.state.1 <;>
    simp [D,pathMonitor,CompleteDriver.readLabel,pathCursorMap,h]

private theorem path_monitor_memory {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a) (t : ℕ) :
    ((pathMonitor M hr p v).run x y (t+1)).state.2 =
      pathMemory hr p v ((pathMonitor M hr p v).run x y t).state
        (M.emission x y t) := by
  let D := pathMonitor M hr p v
  let c := D.run x y t
  change (D.next x y c).state.2 = pathMemory hr p v c.state (M.emission x y t)
  rw [← path_monitor_emission M hr p v x y t]
  change (D.next x y c).state.2 =
    pathMemory hr p v c.state (Sum.elim id id (D.readLabel x y c))
  cases h : M.table c.state.1 <;>
    simp [D,pathMonitor,CompleteDriver.next,CompleteDriver.readLabel,h]

private theorem path_monitor_phase {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a) (t : ℕ) :
    ((pathMonitor M hr p v).run x y t).state.2.1.val = t%r := by
  induction t with
  | zero =>
    change 0 = 0%r
    exact (Nat.zero_mod r).symm
  | succ t ih =>
    have h := congrArg (fun z : Fin r × Bool => z.1.val)
      (path_monitor_memory M hr p v x y t)
    change ((pathMonitor M hr p v).run x y (t+1)).state.2.1.val =
      ((((pathMonitor M hr p v).run x y t).state.2.1.val)+1)%r at h
    rw [h,ih,Nat.mod_add_mod]

private theorem path_monitor_block_phase {a q r : ℕ}
    (M : CompleteDriver a a (Fin q)) (hr : 0 < r) (p : Fin q)
    (v : Fin r → Fin a) (x y : ℕ → Fin a) (i j : ℕ) (hj : j < r) :
    ((pathMonitor M hr p v).run x y (i*r+j)).state.2.1 = ⟨j,hj⟩ := by
  apply Fin.ext
  rw [path_monitor_phase, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

private def blockTest {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (p : Fin q) (v : Fin r → Fin a) (j i : ℕ) : Prop :=
  (M.run x y (i*r)).state = p ∧
    ∀ k : Fin r, k.val < j → M.emission x y (i*r+k.val) = v k

private theorem block_test_zero {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (p : Fin q) (v : Fin r → Fin a) (i : ℕ) :
    blockTest M x y p v 0 i ↔ (M.run x y (i*r)).state = p := by
  constructor
  · exact And.left
  · intro h
    exact ⟨h,fun k hk => (Nat.not_lt_zero k.val hk).elim⟩

private theorem block_test_succ {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (p : Fin q) (v : Fin r → Fin a) (i j : ℕ) (hj : j < r) :
    blockTest M x y p v (j+1) i ↔
      blockTest M x y p v j i ∧ M.emission x y (i*r+j) = v ⟨j,hj⟩ := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun k hk => h.2 k (by omega)⟩,h.2 ⟨j,hj⟩ (Nat.lt_succ_self j)⟩
  · rintro ⟨h,hc⟩
    refine ⟨h.1,?_⟩
    intro k hk
    by_cases hlt : k.val < j
    · exact h.2 k hlt
    · have he : k = ⟨j,hj⟩ := by
        apply Fin.ext
        change k.val = j
        omega
      rw [he]
      exact hc

/-- The flag at an interior block phase is exactly the conjunction
of the start-state test and all preceding symbol tests. -/
private theorem path_monitor_test {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a) (i j : ℕ)
    (hj : j < r) :
    pathMatch p ((pathMonitor M hr p v).run x y (i*r+j)).state ↔
      blockTest M x y p v j i := by
  classical
  induction j with
  | zero =>
    have hz : ((pathMonitor M hr p v).run x y (i*r+0)).state.2.1.val = 0 :=
      congrArg Fin.val (path_monitor_block_phase M hr p v x y i 0 hr)
    unfold pathMatch
    rw [ite_eq_left hz,path_monitor_control,block_test_zero,Nat.add_zero]
  | succ j ih =>
    have hjr : j < r := by omega
    have hp := path_monitor_block_phase M hr p v x y i (j+1) hj
    have hprior := path_monitor_block_phase M hr p v x y i j hjr
    have hm := congrArg Prod.snd (path_monitor_memory M hr p v x y (i*r+j))
    change ((pathMonitor M hr p v).run x y (i*r+(j+1))).state.2.2 =
      decide (pathMatch p ((pathMonitor M hr p v).run x y (i*r+j)).state ∧
        M.emission x y (i*r+j) =
          v ((pathMonitor M hr p v).run x y (i*r+j)).state.2.1) at hm
    have hn : ((pathMonitor M hr p v).run x y (i*r+(j+1))).state.2.1.val ≠ 0 := by
      rw [hp]
      exact Nat.succ_ne_zero j
    unfold pathMatch
    rw [ite_eq_right hn,hm,hprior,decide_eq_true_iff,ih hjr]
    exact (block_test_succ M x y p v i j hjr).symm

private def pathActive {q r : ℕ} (p : Fin q) (j : ℕ) : Finset (PathControl q r) := by
  classical
  exact Finset.univ.filter (fun s => s.2.1.val = j ∧ pathMatch p s)

private theorem path_active_mem {q r : ℕ} (p : Fin q) (j : ℕ) (s : PathControl q r) :
    s ∈ pathActive p j ↔ s.2.1.val = j ∧ pathMatch p s := by
  classical
  unfold pathActive
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

private theorem path_state_aligned {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a)
    (j : ℕ) (hj : j < r) (N : ℕ) :
    (r : ℝ)*frequency (fun t => ((pathMonitor M hr p v).run x y t).state ∈
      pathActive p j) (N*r) =
      frequency (blockTest M x y p v j) N := by
  apply aligned_event_frequency r j hj
  intro i s hs
  rw [path_active_mem, path_monitor_block_phase M hr p v x y i s hs]
  apply and_congr_right
  intro he
  have heq : s = j := he
  rw [heq]
  exact path_monitor_test M hr p v x y i j hj

private theorem path_letter_aligned {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a)
    (j : ℕ) (hj : j < r) (N : ℕ) :
    (r : ℝ)*frequency (fun t => ((pathMonitor M hr p v).run x y t).state ∈
      pathActive p j ∧ (pathMonitor M hr p v).emission x y t = v ⟨j,hj⟩) (N*r) =
        frequency (blockTest M x y p v (j+1)) N := by
  apply aligned_event_frequency r j hj
  intro i s hs
  rw [path_active_mem, path_monitor_block_phase M hr p v x y i s hs,
    path_monitor_emission]
  rw [and_assoc]
  apply and_congr_right
  intro he
  have heq : s = j := he
  rw [heq, path_monitor_test M hr p v x y i j hj, ← block_test_succ M x y p v i j hj]

/-! ### Aligned block limits -/

/-- One more successful letter multiplies the limiting prefix
frequency by 1/a. This discrepancy uses the exact aligned cutoff,
including the transition which wraps the phase clock. -/
private theorem path_block_discrepancy {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a)
    (h : UniversalLocalBalance x y) (j : ℕ) (hj : j < r) :
    Tendsto (fun N => frequency (blockTest M x y p v (j+1)) N -
        frequency (blockTest M x y p v j) N / (a : ℝ)) atTop (𝓝 0) := by
  let D := pathMonitor M hr p v
  have hB := finite_localBalance D x y h
  have ht := path_letter_discrepancy D x y hB (pathActive p j) (v ⟨j,hj⟩)
  have hh := (tendsto_const_nhds (x := (r : ℝ))).mul
    (ht.comp (path_horizon_tendsto r hr))
  rw [mul_zero] at hh
  refine hh.congr (fun N => ?_)
  change (r : ℝ) *
    (frequency (fun t => (D.run x y t).state ∈ pathActive p j ∧
      D.emission x y t = v ⟨j,hj⟩) (N*r) -
      frequency (fun t => (D.run x y t).state ∈ pathActive p j) (N*r)/(a : ℝ)) = _
  rw [mul_sub, ← mul_div_assoc, path_letter_aligned M hr p v x y j hj N,
    path_state_aligned M hr p v x y j hj N]

/-- Block-start state frequencies converge. The auxiliary target
word is immaterial, since the phase-zero trial ignores the flag. -/
private theorem path_start_limit {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (ha : 0 < a) (hr : 0 < r) (p : Fin q) (x y : ℕ → Fin a)
    (h : UniversalLocalBalance x y) :
    ∃ L : ℝ, Tendsto (fun N => frequency (fun i =>
      (M.run x y (i*r)).state = p) N) atTop (𝓝 L) := by
  let v : Fin r → Fin a := fun _ => ⟨0,ha⟩
  let D := pathMonitor M hr p v
  have hB := finite_localBalance D x y h
  obtain ⟨L,hL⟩ := path_state_set_limit D ha x y hB (pathActive p 0)
  have ht := (tendsto_const_nhds (x := (r : ℝ))).mul
    (hL.comp (path_horizon_tendsto r hr))
  refine ⟨(r : ℝ)*L,ht.congr (fun N => ?_)⟩
  change (r : ℝ)*frequency (fun t => (D.run x y t).state ∈ pathActive p 0) (N*r) = _
  exact (path_state_aligned M hr p v x y 0 hr N).trans
    (path_frequency_congr _ _ (block_test_zero M x y p v) N)

private theorem path_start_mass {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (x y : ℕ → Fin a) (π : Fin q → ℝ)
    (hπ : ∀ p, Tendsto (fun N => frequency (fun i =>
      (M.run x y (i * r)).state = p) N) atTop (𝓝 (π p))) :
    ∑ p, π p = 1 := by
  classical
  have ht := tendsto_finsetSum Finset.univ (fun p _ => hπ p)
  have he (N : ℕ) (hN : 1 ≤ N) :
      (∑ p : Fin q, frequency (fun i => (M.run x y (i*r)).state = p) N) = 1 := by
    have hs := frequency_partition (fun i => (M.run x y (i*r)).state)
      (Finset.univ : Finset (Fin q)) (fun _ => True) N
    have heq : (∑ p : Fin q, frequency (fun i => (M.run x y (i*r)).state = p) N) =
        frequency (fun _ => True) N := by
      simpa only [Finset.mem_univ,true_and,and_true] using hs.symm
    rw [heq,event_frequency_eq_sum]
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp [hNr]
  have hone : Tendsto (fun N => ∑ p : Fin q,
      frequency (fun i => (M.run x y (i*r)).state = p) N) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (he N hN).symm
  exact tendsto_nhds_unique ht hone

private theorem path_prefix_limit {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (hr : 0 < r) (p : Fin q) (v : Fin r → Fin a)
    (x y : ℕ → Fin a) (h : UniversalLocalBalance x y) (L : ℝ)
    (hL : Tendsto (fun N => frequency (fun i =>
      (M.run x y (i * r)).state = p) N) atTop (𝓝 L)) :
    ∀ j ≤ r, Tendsto (fun N => frequency (blockTest M x y p v j) N)
      atTop (𝓝 (L*((a : ℝ)^j)⁻¹)) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [pow_zero, inv_one, mul_one]
    exact hL.congr (fun N => path_frequency_congr _ _
      (fun i => (block_test_zero M x y p v i).symm) N)
  | succ j ih =>
    intro hj
    have hjr : j < r := by omega
    have ht := (path_block_discrepancy M hr p v x y h j hjr).add
      ((ih hjr.le).div_const (a : ℝ))
    have he : 0 + (L*((a : ℝ)^j)⁻¹)/(a : ℝ) =
        L*((a : ℝ)^(j+1))⁻¹ := by
      rw [zero_add,pow_succ,div_eq_mul_inv,mul_inv,mul_assoc]
    rw [he] at ht
    exact ht.congr (fun N => sub_add_cancel _ _)

private theorem path_block_word {a q r : ℕ} (M : CompleteDriver a a (Fin q))
    (p : Fin q) (v : Fin r → Fin a) (x y : ℕ → Fin a) (i : ℕ) :
    blockTest M x y p v r i ↔
      (M.run x y (i*r)).state = p ∧
        prefixList (fun j => M.emission x y (i*r+j)) r = List.ofFn v := by
  unfold blockTest
  apply and_congr_right
  intro _
  change (∀ k : Fin r, k.val < r → M.emission x y (i*r+k.val) = v k) ↔
    List.ofFn (fun k : Fin r => M.emission x y (i*r+k.val)) = List.ofFn v
  rw [List.ofFn_inj,funext_iff]
  constructor
  · intro h k
    exact h k k.isLt
  · intro h k _
    exact h k

/-- Block-frequency lemma of Theorem 1, in fact for every word
without the inverse-trace premise (existence is Lemma 13). -/
theorem aligned_path_word_limits {a q : ℕ} (M : CompleteDriver a a (Fin q))
    (ha : 0 < a) (x y : ℕ → Fin a) (h : UniversalLocalBalance x y)
    (r : ℕ) (hr : 0 < r) :
    ∃ π : Fin q → ℝ, (∑ p, π p) = 1 ∧
      ∀ (p : Fin q) (v : Fin r → Fin a),
        Tendsto (fun N => frequency (fun i => (M.run x y (i*r)).state = p ∧
          prefixList (fun j => M.emission x y (i*r+j)) r = List.ofFn v) N)
          atTop (𝓝 (π p*((a : ℝ)^r)⁻¹)) := by
  classical
  choose π hπ using fun p : Fin q => path_start_limit M ha hr p x y h
  refine ⟨π,path_start_mass M x y π hπ,?_⟩
  intro p v
  have ht := path_prefix_limit M hr p v x y h (π p) (hπ p) r le_rfl
  exact ht.congr (fun N => path_frequency_congr _ _ (path_block_word M p v x y) N)

/-- The unchanged finite path law, with one common normalized family
of block-start weights for all emitted words. -/
theorem AlignedPathLawStatement_holds : AlignedPathLawStatement := by
  classical
  intro a ha x y h q M r hr
  obtain ⟨π,hπ,hw⟩ := aligned_path_word_limits M (by omega) x y h r hr
  refine ⟨π,hπ,?_⟩
  intro w hlen p _es _hes
  let v : Fin r → Fin a := fun i => w.get (Fin.cast hlen.symm i)
  have hv : List.ofFn v = w := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans hlen.symm
    · intro i hi _
      exact List.getElem_ofFn hi
  have ht := hw p v
  rw [hv] at ht
  refine ht.congr (fun N => ?_)
  unfold frequency
  apply congrArg (fun n : ℕ => (n : ℝ) / (N : ℝ))
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

end

end Agafonov.Becher.A3
