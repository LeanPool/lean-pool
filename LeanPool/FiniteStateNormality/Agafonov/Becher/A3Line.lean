/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Balance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Line schedules and universal fairness

Álvarez, Becher and Carton, JCSS 103 (2019), Lemma 6 and
Proposition 8. Project line states to the current control, and
push a stationary class law forward along this projection.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

namespace CompleteDriver

variable {a b : ℕ} {Q R : Type}

open Classical in
/-- The control immediately after the edge represented by a line state. -/
def lineControl (M : CompleteDriver a b Q) (o : Option M.LegalEdge) : Q :=
  o.elim M.start M.edgeDestination

open Classical in
theorem lineControl_some (M : CompleteDriver a b Q) (e : M.LegalEdge) :
    M.lineControl (some e) = M.edgeDestination e := rfl

open Classical in
theorem legal_target_destination (M : CompleteDriver a b Q) (e : M.LegalEdge) :
    M.target e.val.1 e.val.2 = some (M.edgeDestination e) := by
  rcases e with ⟨⟨p,c⟩,hc⟩
  cases h : M.table p with
  | inl f =>
    cases c with
    | inl z => simp [edgeDestination, target, h]
    | inr z => simp [allowed, h] at hc
  | inr f =>
    cases c with
    | inl z => simp [allowed, h] at hc
    | inr z => simp [edgeDestination, target, h]

open Classical in
theorem line_table_left (M : CompleteDriver a b Q)
    (o : Option M.LegalEdge) (f : Fin a → Q)
    (h : M.table (M.lineControl o) = .inl f) :
    M.line.table o =
      .inl (fun c => some ⟨(M.lineControl o, .inl c), by simp [allowed, h]⟩) := by
  simp only [lineControl] at h
  simp only [line, lineControl]
  split
  · rfl
  · rename_i g hg
    have hbad := h.symm.trans hg
    cases hbad

open Classical in
theorem line_table_right (M : CompleteDriver a b Q)
    (o : Option M.LegalEdge) (f : Fin b → Q)
    (h : M.table (M.lineControl o) = .inr f) :
    M.line.table o =
      .inr (fun c => some ⟨(M.lineControl o, .inr c), by simp [allowed, h]⟩) := by
  simp only [lineControl] at h
  simp only [line, lineControl]
  split
  · rename_i g hg
    have hbad := h.symm.trans hg
    cases hbad
  · rfl

open Classical in
/-- Expose the entire table match before specializing a letter constructor. -/
theorem target_eq_table_match (N : CompleteDriver a b Q)
    (p : Q) (c : Fin a ⊕ Fin b) :
    N.target p c =
      (match N.table p, c with
      | .inl f, .inl z => some (f z)
      | .inr f, .inr z => some (f z)
      | _, _ => none) := rfl

open Classical in
theorem line_target_legal (M : CompleteDriver a b Q)
    (o : Option M.LegalEdge) (c : Fin a ⊕ Fin b)
    (hc : M.allowed (M.lineControl o) c) :
    M.line.target o c = some (some ⟨(M.lineControl o,c),hc⟩) := by
  cases h : M.table (M.lineControl o) with
  | inl f =>
    cases c with
    | inl z => rw [M.line.target_eq_table_match o (.inl z), M.line_table_left o f h]
    | inr z => simp [allowed, h] at hc
  | inr f =>
    cases c with
    | inl z => simp [allowed, h] at hc
    | inr z => rw [M.line.target_eq_table_match o (.inr z), M.line_table_right o f h]

open Classical in
theorem line_target_illegal (M : CompleteDriver a b Q)
    (o : Option M.LegalEdge) (c : Fin a ⊕ Fin b)
    (hc : ¬ M.allowed (M.lineControl o) c) :
    M.line.target o c = none := by
  cases h : M.table (M.lineControl o) with
  | inl f =>
    cases c with
    | inl z => simp [allowed, h] at hc
    | inr z => rw [M.line.target_eq_table_match o (.inr z), M.line_table_left o f h]
  | inr f =>
    cases c with
    | inl z => rw [M.line.target_eq_table_match o (.inl z), M.line_table_right o f h]
    | inr z => simp [allowed, h] at hc

open Classical in
theorem line_target_edge_iff (M : CompleteDriver a b Q)
    (o : Option M.LegalEdge) (c : Fin a ⊕ Fin b) (e : M.LegalEdge) :
    M.line.target o c = some (some e) ↔ (M.lineControl o,c) = e.val := by
  classical
  by_cases hc : M.allowed (M.lineControl o) c
  · rw [M.line_target_legal o c hc]
    constructor
    · intro h
      exact congrArg Subtype.val (Option.some.inj (Option.some.inj h))
    · intro h
      exact congrArg (fun z : M.LegalEdge => some (some z)) (Subtype.ext h)
  · rw [M.line_target_illegal o c hc]
    constructor
    · intro h
      cases h
    · intro h
      have he := e.property
      rw [← h] at he
      exact (hc he).elim

open Classical in
theorem line_target_map (M : CompleteDriver a b Q)
    (o : Option M.LegalEdge) (c : Fin a ⊕ Fin b) :
    (M.line.target o c).map M.lineControl = M.target (M.lineControl o) c := by
  classical
  by_cases hc : M.allowed (M.lineControl o) c
  · rw [M.line_target_legal o c hc]
    exact (M.legal_target_destination ⟨(M.lineControl o,c),hc⟩).symm
  · rw [M.line_target_illegal o c hc]
    cases h : M.table (M.lineControl o) with
    | inl f =>
      cases c with
      | inl z => simp [allowed, h] at hc
      | inr z => simp [target, h]
    | inr f =>
      cases c with
      | inl z => simp [target, h]
      | inr z => simp [allowed, h] at hc

open Classical in
theorem line_degree (M : CompleteDriver a b Q) (o : Option M.LegalEdge) :
    M.line.degree o = M.degree (M.lineControl o) := by
  cases h : M.table (M.lineControl o) with
  | inl f => simp [degree, M.line_table_left o f h, h]
  | inr f => simp [degree, M.line_table_right o f h, h]

open Classical in
/-- Lemma 6: adjacency to a legal edge is determined by its source. -/
theorem line_adj_edge_iff (M : CompleteDriver a b Q)
    (o : Option M.LegalEdge) (e : M.LegalEdge) :
    M.line.Adj o (some e) ↔ M.lineControl o = e.val.1 := by
  constructor
  · rintro ⟨c,hc⟩
    exact congrArg Prod.fst ((M.line_target_edge_iff o c e).mp hc)
  · intro h
    exact ⟨e.val.2, (M.line_target_edge_iff o e.val.2 e).mpr (Prod.ext h rfl)⟩

open Classical in
/-- The initial line state has no incoming edges (Lemma 6). -/
theorem line_no_adj_none (M : CompleteDriver a b Q) (o : Option M.LegalEdge) :
    ¬ M.line.Adj o none := by
  classical
  rintro ⟨c,hc⟩
  by_cases h : M.allowed (M.lineControl o) c
  · rw [M.line_target_legal o c h] at hc
    cases hc
  · rw [M.line_target_illegal o c h] at hc
    cases hc

open Classical in
theorem line_adj_project (M : CompleteDriver a b Q)
    {o r : Option M.LegalEdge} (h : M.line.Adj o r) :
    M.Adj (M.lineControl o) (M.lineControl r) := by
  obtain ⟨c,hc⟩ := h
  have hm := M.line_target_map o c
  rw [hc] at hm
  exact ⟨c,hm.symm⟩

open Classical in
theorem line_reaches_project (M : CompleteDriver a b Q)
    {o r : Option M.LegalEdge} (h : M.line.Reaches o r) :
    M.Reaches (M.lineControl o) (M.lineControl r) :=
  Relation.ReflTransGen.lift M.lineControl (fun _ _ h => M.line_adj_project h) _ _ h

open Classical in
theorem line_lift_adj (M : CompleteDriver a b Q)
    (o : Option M.LegalEdge) {p : Q} (h : M.Adj (M.lineControl o) p) :
    ∃ r, M.line.Adj o r ∧ M.lineControl r = p := by
  obtain ⟨c,hc⟩ := h
  have hm := M.line_target_map o c
  rw [hc] at hm
  cases ht : M.line.target o c with
  | none =>
    rw [ht] at hm
    change (none : Option Q) = some p at hm
    cases hm
  | some r =>
    rw [ht] at hm
    change some (M.lineControl r) = some p at hm
    exact ⟨r,⟨c,ht⟩,Option.some.inj hm⟩

open Classical in
/-- Projection maps each closed line class to a closed original class. -/
theorem line_project_closed (M : CompleteDriver a b Q)
    (D : Set (Option M.LegalEdge)) (hD : M.line.ClosedClass D) :
    M.ClosedClass (M.lineControl '' D) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨o,ho⟩ := hD.1
    exact ⟨M.lineControl o,⟨o,ho,rfl⟩⟩
  · rintro p ⟨o,ho,rfl⟩ q ⟨r,hr,rfl⟩
    exact M.line_reaches_project (hD.2.1 o ho r hr)
  · rintro p ⟨o,ho,rfl⟩ q hq
    obtain ⟨r,hr,he⟩ := M.line_lift_adj o hq
    exact ⟨r,hD.2.2 o ho r hr,he⟩

open Classical in
theorem line_kernel_edge (M : CompleteDriver a b Q)
    (o : Option M.LegalEdge) (e : M.LegalEdge) :
    M.line.kernel o (some e) =
      if M.lineControl o = e.val.1 then (M.degree e.val.1 : ℝ)⁻¹ else 0 := by
  classical
  rcases e with ⟨⟨p,c⟩,hc⟩
  rw [M.line.kernel_letter_sum, M.line_degree]
  simp only [M.line_target_edge_iff, Prod.mk.injEq]
  by_cases h : M.lineControl o = p <;> simp [h]

open Classical in
/-- Summing the line kernel over a destination fiber recovers the
original transition probability. -/
theorem line_kernel_fiber (M : CompleteDriver a b Q) [Fintype M.LegalEdge]
    (o : Option M.LegalEdge) (p : Q) :
    (∑ r : Option M.LegalEdge, if M.lineControl r = p then M.line.kernel o r else 0) =
      M.kernel (M.lineControl o) p := by
  classical
  rw [M.kernel_letter_sum]
  calc
    _ = ∑ r : Option M.LegalEdge, ∑ c : Fin a ⊕ Fin b,
        (if M.lineControl r = p ∧ M.line.target o c = some r
          then (M.degree (M.lineControl o) : ℝ)⁻¹ else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [M.line.kernel_letter_sum, M.line_degree]
      by_cases h : M.lineControl r = p
      · rw [ite_eq_left h]
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : M.line.target o c = some r
        · have hboth : M.lineControl r = p ∧ M.line.target o c = some r := ⟨h,hc⟩
          rw [ite_eq_left hc, ite_eq_left hboth]
        · have hboth : ¬ (M.lineControl r = p ∧ M.line.target o c = some r) :=
            fun he => hc he.2
          rw [ite_eq_right hc, ite_eq_right hboth]
      · rw [ite_eq_right h]
        symm
        apply Finset.sum_eq_zero
        intro c _
        exact ite_eq_right (fun he => h he.1)
    _ = ∑ c : Fin a ⊕ Fin b, ∑ r : Option M.LegalEdge,
        (if M.lineControl r = p ∧ M.line.target o c = some r
          then (M.degree (M.lineControl o) : ℝ)⁻¹ else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      have hm := M.line_target_map o c
      cases ht : M.line.target o c with
      | none =>
        rw [ht] at hm
        change none = M.target (M.lineControl o) c at hm
        simp [← hm]
      | some r =>
        rw [ht] at hm
        change some (M.lineControl r) = M.target (M.lineControl o) c at hm
        rw [← hm, Finset.sum_eq_single r]
        · simp
        · intro s _ hs
          simp [Ne.symm hs]
        · simp

open Classical in
/-- Push edge-state weights forward to the corresponding control state. -/
def linePush (M : CompleteDriver a b Q) [Fintype M.LegalEdge]
    (w : Option M.LegalEdge → ℝ) (p : Q) : ℝ := by
  classical
  exact ∑ o, if M.lineControl o = p then w o else 0

open Classical in
theorem line_push_stationary (M : CompleteDriver a b Q)
    [Fintype Q] [Fintype M.LegalEdge]
    (w : Option M.LegalEdge → ℝ)
    (hw : w ᵥ* M.line.kernel = w) :
    M.linePush w ᵥ* M.kernel = M.linePush w := by
  classical
  funext q
  change (∑ p, M.linePush w p * M.kernel p q) = M.linePush w q
  calc
    _ = ∑ p : Q, ∑ o : Option M.LegalEdge,
        (if M.lineControl o = p then w o * M.kernel p q else 0) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [linePush, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro o _
      by_cases h : M.lineControl o = p <;> simp [h]
    _ = ∑ o : Option M.LegalEdge, w o * M.kernel (M.lineControl o) q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.sum_eq_single (M.lineControl o)]
      · simp
      · intro p _ hp
        exact ite_eq_right (Ne.symm hp)
      · simp
    _ = ∑ o : Option M.LegalEdge, ∑ r : Option M.LegalEdge,
        (if M.lineControl r = q then w o * M.line.kernel o r else 0) := by
      apply Finset.sum_congr rfl
      intro o _
      rw [← M.line_kernel_fiber o q, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : M.lineControl r = q <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      unfold linePush
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : M.lineControl r = q
      · simp only [ite_eq_left h]
        exact congrFun hw r
      · simp [h]

open Classical in
theorem line_push_law (M : CompleteDriver a b Q)
    [Fintype Q] [Fintype M.LegalEdge]
    (D : Set (Option M.LegalEdge)) (w : Option M.LegalEdge → ℝ)
    (hw : M.line.ComponentLaw D w) :
    M.ComponentLaw (M.lineControl '' D) (M.linePush w) := by
  classical
  have hnonneg (p : Q) (o : Option M.LegalEdge) :
      0 ≤ (if M.lineControl o = p then w o else 0) := by
    split
    · exact hw.1.1.1 o
    · exact le_rfl
  refine ⟨⟨⟨?_, ?_⟩, M.line_push_stationary w hw.1.2⟩, ?_, ?_⟩
  · intro p
    unfold linePush
    exact Finset.sum_nonneg (fun o _ => hnonneg p o)
  · unfold linePush
    rw [Finset.sum_comm]
    calc
      _ = ∑ o, w o := by
        apply Finset.sum_congr rfl
        intro o _
        simp
      _ = 1 := hw.1.1.2
  · rintro p ⟨o,ho,he⟩
    unfold linePush
    have hle := Finset.single_le_sum (fun r _ => hnonneg p r)
      (Finset.mem_univ o)
    rw [ite_eq_left he] at hle
    exact (hw.2.1 o ho).trans_le hle
  · intro p hp
    unfold linePush
    apply Finset.sum_eq_zero
    intro o _
    by_cases he : M.lineControl o = p
    · rw [ite_eq_left he, hw.2.2 o (fun ho => hp ⟨o,ho,he⟩)]
    · exact ite_eq_right he

open Classical in
theorem line_stationary_edge (M : CompleteDriver a b Q)
    [Fintype M.LegalEdge] (w : Option M.LegalEdge → ℝ)
    (hw : w ᵥ* M.line.kernel = w) (e : M.LegalEdge) :
    w (some e) = M.linePush w e.val.1 / (M.degree e.val.1 : ℝ) := by
  classical
  calc
    _ = ∑ o, w o * M.line.kernel o (some e) := (congrFun hw (some e)).symm
    _ = _ := by
      rw [linePush, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro o _
      rw [M.line_kernel_edge]
      by_cases h : M.lineControl o = e.val.1 <;> simp [h]

open Classical in
theorem edge_in_line_class (M : CompleteDriver a b Q)
    [Finite M.LegalEdge] (C : Set Q) (hC : M.ClosedClass C)
    (e : M.LegalEdge) (he : e.val.1 ∈ C) :
    ∃ D, M.line.ClosedClass D ∧ some e ∈ D := by
  let := Fintype.ofFinite M.LegalEdge
  obtain ⟨D,hD,r,hr,hpath⟩ := M.line.exists_reachable_closedClass (some e)
  have hd : M.lineControl (some e) ∈ C :=
    hC.2.2 _ he _ ⟨e.val.2,M.legal_target_destination e⟩
  have hrC := M.closedClass_reaches_mem hC hd (M.line_reaches_project hpath)
  have hproj := M.line_project_closed D hD
  have heq : M.lineControl '' D = C :=
    M.closedClass_eq_of_mem hproj hC ⟨r,hr,rfl⟩ hrC
  have he' : e.val.1 ∈ M.lineControl '' D := by rw [heq]; exact he
  obtain ⟨o,ho,hs⟩ := he'
  exact ⟨D,hD,hD.2.2 o ho (some e) ((M.line_adj_edge_iff o e).mpr hs)⟩

end CompleteDriver

open Classical in
/-- Lemma 6 for all nonempty input alphabets, including singleton alphabets. -/
def positiveAlphabetLineWeightStatement : Prop := by
  classical
  exact ∀ a b : ℕ, 0 < a → 0 < b → ∀ q : ℕ, ∀ M : CompleteDriver a b (Fin q),
    letI : Fintype M.LegalEdge := Fintype.ofFinite _
    ∀ π : Fin q → ℝ, ∀ le : Option M.LegalEdge → ℝ,
      M.ComponentWeight π → M.line.ComponentWeight le →
      le none = 0 ∧ ∀ e : M.LegalEdge,
        le (some e) = π e.val.1 / (M.degree e.val.1 : ℝ)

open Classical in
/-- Lemma 6: stationary component weight of a legal edge. -/
theorem positiveAlphabetLineWeight_holds : positiveAlphabetLineWeightStatement := by
  classical
  intro a b ha' hb' q M
  let : Fintype M.LegalEdge := Fintype.ofFinite _
  change ∀ (π : Fin q → ℝ) (le : Option M.LegalEdge → ℝ),
    M.ComponentWeight π → M.line.ComponentWeight le →
    le none = 0 ∧ ∀ e : M.LegalEdge,
      le (some e) = π e.val.1 / (M.degree e.val.1 : ℝ)
  intro π le hπ hle
  constructor
  · apply hle.2
    rintro ⟨D,hD,hn⟩
    let w : Option M.LegalEdge → ℝ := fun o => if o ∈ D then le o else 0
    have hw : M.line.ComponentLaw D w := hle.1 D hD
    have hstat := congrFun hw.1.2 none
    change (∑ o, w o * M.line.kernel o none) = w none at hstat
    have hz : (∑ o, w o * M.line.kernel o none) = 0 := by
      apply Finset.sum_eq_zero
      intro o _
      rw [M.line.kernel_zero_of_not_adj ha' hb' o none (M.line_no_adj_none o), mul_zero]
    exact (ne_of_gt (hw.2.1 none hn)) (hstat.symm.trans hz)
  · intro e
    by_cases he : ∃ D, M.line.ClosedClass D ∧ some e ∈ D
    · obtain ⟨D,hD,heD⟩ := he
      let C : Set (Fin q) := M.lineControl '' D
      let w : Option M.LegalEdge → ℝ := fun o => if o ∈ D then le o else 0
      have hw : M.line.ComponentLaw D w := hle.1 D hD
      have hC : M.ClosedClass C := M.line_project_closed D hD
      have hpush : M.ComponentLaw C (M.linePush w) := M.line_push_law D w hw
      have hstation := M.line_stationary_edge w hw.1.2 e
      have hs : e.val.1 ∈ C := by
        by_contra hn
        have hp := hw.2.1 (some e) heD
        rw [hstation, hpush.2.2 _ hn, zero_div] at hp
        exact (lt_irrefl _ hp)
      have huniq := M.componentLaw_unique ha' hb' C hC
        (M.linePush w) (fun p => if p ∈ C then π p else 0) hpush (hπ.1 C hC)
      rw [huniq] at hstation
      change (if some e ∈ D then le (some e) else 0) =
        (if e.val.1 ∈ C then π e.val.1 else 0) / (M.degree e.val.1 : ℝ) at hstation
      rwa [ite_eq_left heD, ite_eq_left hs] at hstation
    · have hn : ¬ ∃ C, M.ClosedClass C ∧ e.val.1 ∈ C := by
        rintro ⟨C,hC,hsrc⟩
        exact he (M.edge_in_line_class C hC e hsrc)
      rw [hle.2 _ he, hπ.2 _ hn, zero_div]

open Classical in
/-- Lemma 6 specialized to alphabets with at least two letters. -/
theorem lineWeightStatement_holds : lineWeightStatement := by
  intro a b ha hb q M
  exact positiveAlphabetLineWeight_holds a b (by omega) (by omega) q M

end
end Agafonov.Becher.A3
