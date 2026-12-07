/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic

/-! Flow Cycles for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Finset Function

namespace C153.FlowCycles

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The condition that total incoming flow equals total outgoing flow at every vertex. -/
def Balanced (F : α → α → ℝ) : Prop :=
  ∀ j, (∑ i, F i j) = ∑ i, F j i

/-- A simple closed directed cycle. The vertex list has no repetitions;
the last-to-first edge is supplied by `finRotate`. -/
structure SimpleCycle (α : Type*) where
  /-- The number of positions in the cycle. -/
  length : ℕ
  length_pos : 0 < length
  /-- The injective listing of the cycle vertices in traversal order. -/
  vertex : Fin length ↪ α

/-- Unit flow on the directed cycle edges and zero flow on every other pair. -/
def SimpleCycle.flow (c : SimpleCycle α) (i j : α) : ℝ :=
  if ∃ k, c.vertex (finRotate c.length k) = i ∧ c.vertex k = j then 1 else 0

omit [DecidableEq α] in
theorem SimpleCycle.length_le_card (c : SimpleCycle α) :
    c.length ≤ Fintype.card α := by
  simpa using Fintype.card_le_of_injective c.vertex c.vertex.injective

omit [DecidableEq α] in
theorem incoming_has_outgoing (F : α → α → ℝ)
    (hF : ∀ i j, 0 ≤ F i j) (hbal : Balanced F)
    {i j : α} (hij : 0 < F i j) : ∃ k, 0 < F k i := by
  have hrow : 0 < ∑ k, F i k := lt_of_lt_of_le hij
    (Finset.single_le_sum (fun k _ => hF i k) (Finset.mem_univ j))
  have hcol : 0 < ∑ k, F k i := by rw [hbal i]; exact hrow
  by_contra! hn
  have hnonpos : (∑ k, F k i) ≤ 0 := Finset.sum_nonpos fun k _ => hn k
  linarith

theorem exists_periodic_point {β : Type*} [Finite β] [Nonempty β]
    (f : β → β) : ∃ x, x ∈ Function.periodicPts f := by
  let x : β := Classical.choice inferInstance
  obtain ⟨a, b, heq, hne⟩ := Function.not_injective_iff.mp
    (not_injective_infinite_finite (fun n : ℕ => f^[n] x))
  have hordered : ∃ a b, a < b ∧ f^[a] x = f^[b] x := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a,b,h,heq⟩
    · exact ⟨b,a,h,heq.symm⟩
  obtain ⟨a,b,hab,heq⟩ := hordered
  refine ⟨f^[a] x, b-a, Nat.sub_pos_of_lt hab, ?_⟩
  change f^[b-a] (f^[a] x) = f^[a] x
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
  exact heq.symm

theorem iterate_rotate {β : Type*} (f : β → β) (p : β) (m : ℕ)
    (hm : 0 < m) (hperiod : f^[m] p = p) (k : Fin m) :
    f^[((finRotate m) k).val] p = f (f^[k.val] p) := by
  cases m with
  | zero => omega
  | succ r =>
    have hle : k.val ≤ r := Nat.le_of_lt_succ k.isLt
    rcases lt_or_eq_of_le hle with hk | hk
    · have hrot : ((finRotate (r+1)) k).val = k.val+1 := by
        simpa only using congrArg Fin.val (finRotate_of_lt (n := r) hk)
      rw [hrot, Function.iterate_succ_apply']
    · have hlast : k = Fin.last r := Fin.ext hk
      rw [hlast,finRotate_last]
      rw [Function.iterate_succ_apply'] at hperiod
      exact hperiod.symm

omit [DecidableEq α] in
theorem exists_positive_simple_cycle (F : α → α → ℝ)
    (hF : ∀ i j, 0 ≤ F i j) (hbal : Balanced F)
    (hne : ∃ i j, 0 < F i j) :
    ∃ c : SimpleCycle α,
      ∀ k, 0 < F (c.vertex (finRotate c.length k)) (c.vertex k) := by
  classical
  let V := {i : α // ∃ j, 0 < F j i}
  have hV : Nonempty V := by
    obtain ⟨i,j,hij⟩ := hne
    exact ⟨⟨j,i,hij⟩⟩
  have : Nonempty V := hV
  let f : V → V := fun i =>
    ⟨Classical.choose i.property,
      incoming_has_outgoing F hF hbal (Classical.choose_spec i.property)⟩
  have hf (i : V) : 0 < F (f i).val i.val := Classical.choose_spec i.property
  obtain ⟨p,hp⟩ := exists_periodic_point f
  let m := Function.minimalPeriod f p
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hp
  let v : Fin m ↪ α :=
    ⟨fun k => (f^[k.val] p).val, by
      intro a b hab
      apply Fin.ext
      exact Function.iterate_injOn_Iio_minimalPeriod a.isLt b.isLt
        (Subtype.ext hab)⟩
  refine ⟨⟨m,hm,v⟩, ?_⟩
  change ∀ k : Fin m, 0 < F (f^[((finRotate m) k).val] p).val (f^[k.val] p).val
  intro k
  have hstep := iterate_rotate f p m hm Function.iterate_minimalPeriod k
  rw [hstep]
  exact hf _

omit [Fintype α] in
theorem SimpleCycle.flow_nonneg (c : SimpleCycle α) (i j : α) : 0 ≤ c.flow i j := by
  unfold SimpleCycle.flow
  split_ifs <;> norm_num

omit [Fintype α] in
theorem SimpleCycle.flow_edge (c : SimpleCycle α) (k : Fin c.length) :
    c.flow (c.vertex (finRotate c.length k)) (c.vertex k) = 1 := by
  exact ite_eq_left ⟨k,rfl,rfl⟩

omit [Fintype α] in
theorem SimpleCycle.flow_at_source (c : SimpleCycle α) (k : Fin c.length) (i : α) :
    c.flow i (c.vertex k) = if i = c.vertex (finRotate c.length k) then 1 else 0 := by
  have hiff : (∃ l, c.vertex (finRotate c.length l) = i ∧ c.vertex l = c.vertex k) ↔
      i = c.vertex (finRotate c.length k) := by
    constructor
    · rintro ⟨l,hl,he⟩
      have : l = k := c.vertex.injective he
      subst l
      exact hl.symm
    · intro h
      exact ⟨k,h.symm,rfl⟩
  simp only [SimpleCycle.flow,hiff]

omit [Fintype α] in
theorem SimpleCycle.flow_at_target (c : SimpleCycle α) (k : Fin c.length) (j : α) :
    c.flow (c.vertex (finRotate c.length k)) j = if j = c.vertex k then 1 else 0 := by
  have hiff : (∃ l, c.vertex (finRotate c.length l) =
      c.vertex (finRotate c.length k) ∧ c.vertex l = j) ↔ j = c.vertex k := by
    constructor
    · rintro ⟨l,hl,he⟩
      have : l = k := (finRotate c.length).injective (c.vertex.injective hl)
      subst l
      exact he.symm
    · intro h
      exact ⟨k,rfl,h.symm⟩
  simp only [SimpleCycle.flow,hiff]

theorem SimpleCycle.balanced (c : SimpleCycle α) : Balanced c.flow := by
  intro j
  classical
  by_cases hj : ∃ k, c.vertex k = j
  · obtain ⟨k,rfl⟩ := hj
    have htarget : ∀ i, c.flow (c.vertex k) i =
        if i = c.vertex ((finRotate c.length).symm k) then 1 else 0 := by
      intro i
      simpa only [Equiv.apply_symm_apply] using
        c.flow_at_target ((finRotate c.length).symm k) i
    simp_rw [c.flow_at_source k, htarget]
    simp
  · have hcol : ∀ i, c.flow i j = 0 := by
      intro i
      apply ite_eq_right
      rintro ⟨k,_,hk⟩
      exact hj ⟨k,hk⟩
    have hrow : ∀ i, c.flow j i = 0 := by
      intro i
      apply ite_eq_right
      rintro ⟨k,hk,_⟩
      exact hj ⟨finRotate c.length k,hk⟩
    simp only [hcol,hrow,Finset.sum_const_zero]

/-- The ordered pairs whose flow values are strictly positive. -/
def support (F : α → α → ℝ) : Finset (α × α) :=
  Finset.univ.filter fun e => 0 < F e.1 e.2

theorem cycle_subtraction (F : α → α → ℝ)
    (hF : ∀ i j, 0 ≤ F i j) (hbal : Balanced F)
    (c : SimpleCycle α)
    (hc : ∀ k, 0 < F (c.vertex (finRotate c.length k)) (c.vertex k)) :
    ∃ w : ℝ, 0 < w ∧
      let R := fun i j => F i j - w * c.flow i j
      (∀ i j, 0 ≤ R i j) ∧ Balanced R ∧ (support R).card < (support F).card := by
  classical
  have : Nonempty (Fin c.length) := ⟨⟨0,c.length_pos⟩⟩
  obtain ⟨k,hk⟩ := Finite.exists_min
    (fun k : Fin c.length => F (c.vertex (finRotate c.length k)) (c.vertex k))
  let w := F (c.vertex (finRotate c.length k)) (c.vertex k)
  have hw : 0 < w := hc k
  let R := fun i j => F i j - w * c.flow i j
  have hR : ∀ i j, 0 ≤ R i j := by
    intro i j
    by_cases he : ∃ l, c.vertex (finRotate c.length l) = i ∧ c.vertex l = j
    · obtain ⟨l,rfl,rfl⟩ := he
      simpa only [R,c.flow_edge,mul_one] using sub_nonneg.mpr (hk l)
    · simpa only [R,SimpleCycle.flow,ite_eq_right he,mul_zero,sub_zero] using hF i j
  have hbalR : Balanced R := by
    intro j
    simp only [R,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [hbal j,c.balanced j]
  have hle : ∀ i j, R i j ≤ F i j := by
    intro i j
    exact sub_le_self _ (mul_nonneg hw.le (c.flow_nonneg i j))
  have hsub : support R ⊆ support F := by
    intro e he
    simp only [support,Finset.mem_filter,Finset.mem_univ,true_and] at he ⊢
    exact lt_of_lt_of_le he (hle _ _)
  have hzero : R (c.vertex (finRotate c.length k)) (c.vertex k) = 0 := by
    simp only [R,c.flow_edge,mul_one,w,sub_self]
  have hstrict : support R ⊂ support F := by
    refine ⟨hsub, ?_⟩
    intro hrev
    have hedge : (c.vertex (finRotate c.length k),c.vertex k) ∈ support F := by
      simpa only [support,Finset.mem_filter,Finset.mem_univ,true_and] using hc k
    have := hrev hedge
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, hzero,
      lt_self_iff_false] at this
  exact ⟨w,hw,hR,hbalR,Finset.card_lt_card hstrict⟩

/-- Every finite nonnegative circulation is a finite positive weighted sum
of simple cycle flows. Length-one loops are allowed in this general theorem. -/
theorem balanced_decomposition (F : α → α → ℝ)
    (hF : ∀ i j, 0 ≤ F i j) (hbal : Balanced F) :
    ∃ cs : List (ℝ × SimpleCycle α),
      (∀ p ∈ cs, 0 < p.1) ∧
      ∀ i j, F i j = (cs.map fun p => p.1 * p.2.flow i j).sum := by
  classical
  suffices hall : ∀ n : ℕ, ∀ F : α → α → ℝ,
      (∀ i j, 0 ≤ F i j) → Balanced F → (support F).card = n →
      ∃ cs : List (ℝ × SimpleCycle α),
        (∀ p ∈ cs, 0 < p.1) ∧
        ∀ i j, F i j = (cs.map fun p => p.1 * p.2.flow i j).sum by
    exact hall (support F).card F hF hbal rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hF hbal hcard
    by_cases hz : ∀ i j, F i j = 0
    · exact ⟨[],by simp,by simpa using hz⟩
    have hne : ∃ i j, 0 < F i j := by
      push Not at hz
      obtain ⟨i,j,hij⟩ := hz
      exact ⟨i,j,lt_of_le_of_ne (hF i j) (Ne.symm hij)⟩
    obtain ⟨c,hc⟩ := exists_positive_simple_cycle F hF hbal hne
    obtain ⟨w,hw,hR,hbalR,hsmall⟩ := cycle_subtraction F hF hbal c hc
    let R := fun i j => F i j - w * c.flow i j
    obtain ⟨cs,hpos,heq⟩ := ih (support R).card (by simpa only [← hcard] using hsmall)
      R hR hbalR rfl
    refine ⟨(w,c)::cs, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · subst p
        exact hw
      · exact hpos p hp
    · intro i j
      simp only [List.map_cons,List.sum_cons]
      rw [← heq i j]
      change F i j = w * c.flow i j + (F i j - w * c.flow i j)
      ring

/-- With zero diagonal, every cycle in the decomposition has at least two
vertices, and every cycle length is at most the number of states. -/
theorem balanced_decomposition_no_loops (F : α → α → ℝ)
    (hF : ∀ i j, 0 ≤ F i j) (hbal : Balanced F) (hdiag : ∀ i, F i i = 0) :
    ∃ cs : List (ℝ × SimpleCycle α),
      (∀ p ∈ cs, 0 < p.1) ∧
      (∀ i j, F i j = (cs.map fun p => p.1 * p.2.flow i j).sum) ∧
      ∀ p ∈ cs, 2 ≤ p.2.length ∧ p.2.length ≤ Fintype.card α := by
  classical
  obtain ⟨cs,hpos,heq⟩ := balanced_decomposition F hF hbal
  refine ⟨cs,hpos,heq,?_⟩
  intro p hp
  refine ⟨?_,p.2.length_le_card⟩
  by_contra hn
  have hlen : p.2.length = 1 := by have := p.2.length_pos; omega
  let k : Fin p.2.length := ⟨0,p.2.length_pos⟩
  have hrot : finRotate p.2.length k = k := by
    have : Subsingleton (Fin p.2.length) := hlen ▸ inferInstance
    exact Subsingleton.elim _ _
  have hedge : p.2.flow (p.2.vertex k) (p.2.vertex k) = 1 := by
    simpa only [hrot] using p.2.flow_edge k
  have hnonneg : ∀ x ∈ cs.map (fun q => q.1 * q.2.flow (p.2.vertex k) (p.2.vertex k)),
      (0 : ℝ) ≤ x := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (hpos q hq).le (q.2.flow_nonneg _ _)
  have hle := List.single_le_sum hnonneg
    (p.1 * p.2.flow (p.2.vertex k) (p.2.vertex k))
    (List.mem_map.mpr ⟨p,hp,rfl⟩)
  rw [← heq, hdiag, hedge, mul_one] at hle
  exact (hpos p hp).not_ge hle

omit [Fintype α] in
theorem SimpleCycle.flow_eq_sum (c : SimpleCycle α) (i j : α) :
    c.flow i j = ∑ k : Fin c.length,
      if c.vertex (finRotate c.length k) = i ∧ c.vertex k = j then (1 : ℝ) else 0 := by
  classical
  by_cases he : ∃ k, c.vertex (finRotate c.length k) = i ∧ c.vertex k = j
  · obtain ⟨k,hk⟩ := he
    rw [SimpleCycle.flow,ite_eq_left ⟨k,hk⟩]
    symm
    rw [Finset.sum_eq_single k]
    · exact ite_eq_left hk
    · intro l _ hl
      apply ite_eq_right
      intro h
      exact hl (c.vertex.injective (h.2.trans hk.2.symm))
    · simp
  · rw [SimpleCycle.flow,ite_eq_right he]
    symm
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right fun hk => he ⟨k,hk⟩




end C153.FlowCycles
