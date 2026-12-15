/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment
public import LeanPool.BurnsideX.ART.Word.Powers
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Bounding a power through the actual pieces of a literal window -/

@[expose] public section

namespace ART

/-- A factor of a nonconstant periodic word cannot stay in a single
constant run for a whole period, independently of its starting phase. -/
theorem constant_run_overlap_lt_period {α : Type*} (period u : List α)
    (N K : ℕ) (c : α)
    (hnonconstant : ∀ d : α, period ≠ List.replicate period.length d)
    (hperiod : u <:+: (List.replicate N period).flatten)
    (hrun : u <:+: List.replicate K c) : u.length < period.length := by
  by_contra hshort
  obtain ⟨P, Q, hcut, hprefix⟩ := exists_cyclic_cut_prefix_of_long_factor
    period u N hperiod (by omega)
  apply hnonconstant c
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, ?_⟩
  intro x hx
  have hxcut : x ∈ Q ++ P := by
    rw [hcut, List.mem_append] at hx
    exact List.mem_append.mpr hx.symm
  exact (List.mem_replicate.mp (hrun.subset (hprefix.subset hxcut))).2

/-- The same factor meets fewer than two periods in a word consisting
of two constant runs. Either run may be empty. -/
theorem two_constant_runs_overlap_lt_two_periods {α : Type*}
    (period u : List α) (N K L : ℕ) (c d : α)
    (hnonconstant : ∀ e : α, period ≠ List.replicate period.length e)
    (hperiod : u <:+: (List.replicate N period).flatten)
    (hruns : u <:+: List.replicate K c ++ List.replicate L d) :
    u.length < 2 * period.length := by
  rcases List.infix_append_iff_ne_nil.mp hruns with hleft | hright | hcross
  · have h := constant_run_overlap_lt_period period u N K c hnonconstant hperiod hleft
    omega
  · have h := constant_run_overlap_lt_period period u N L d hnonconstant hperiod hright
    omega
  · obtain ⟨v, w, _, _, hsplit, hv, hw⟩ := hcross
    have hvu : v <:+: u := by rw [hsplit]; exact List.infix_append_left
    have hwu : w <:+: u := by rw [hsplit]; exact List.infix_append_right
    have hvbound := constant_run_overlap_lt_period period v N K c
      hnonconstant (hvu.trans hperiod) hv.isInfix
    have hwbound := constant_run_overlap_lt_period period w N L d
      hnonconstant (hwu.trans hperiod) hw.isInfix
    rw [hsplit, List.length_append]
    omega

/-- Split the SAME observed factor at the actual block boundaries. The
capacity of a block bounds every common factor with the observed word. -/
theorem shared_infix_length_le_sum_block_capacities {α : Type*}
    (source : List α) (blocks : List (List α)) (capacity : List α → ℕ)
    (hblocks : ∀ B ∈ blocks, ∀ u : List α,
      u <:+: source → u <:+: B → u.length ≤ capacity B) :
    ∀ u : List α, u <:+: source → u <:+: blocks.flatten →
      u.length ≤ (blocks.map capacity).sum := by
  revert hblocks
  induction blocks with
  | nil =>
    intro _ u _ hu
    have h := hu.length_le
    simpa only [List.flatten_nil, List.length_nil, List.map_nil, List.sum_nil] using h
  | cons B Bs ih =>
    intro hblocks u hu hword
    have htail : ∀ C ∈ Bs, ∀ v : List α,
        v <:+: source → v <:+: C → v.length ≤ capacity C :=
      fun C hC v hv hCv => hblocks C (List.mem_cons_of_mem B hC) v hv hCv
    change u <:+: B ++ Bs.flatten at hword
    simp only [List.map_cons, List.sum_cons]
    rcases List.infix_append_iff_ne_nil.mp hword with hleft | hright | hcross
    · exact (hblocks B List.mem_cons_self u hu hleft).trans (Nat.le_add_right _ _)
    · exact (ih htail u hu hright).trans (Nat.le_add_left _ _)
    · obtain ⟨v, w, _, _, hsplit, hv, hw⟩ := hcross
      have hvu : v <:+: u := by rw [hsplit]; exact List.infix_append_left
      have hwu : w <:+: u := by rw [hsplit]; exact List.infix_append_right
      have hvBound := hblocks B List.mem_cons_self v (hvu.trans hu) hv.isInfix
      have hwBound := ih htail w (hwu.trans hu) hw.isInfix
      simpa only [hsplit, List.length_append] using Nat.add_le_add hvBound hwBound

/-- If every actual block shares less than two periods with the power,
the exponent is less than twice the number of blocks. This is an interval
length argument, not a count of unrelated occurrences. -/
theorem power_exponent_lt_twice_block_count {α : Type*}
    (period : List α) (N : ℕ) (blocks : List (List α))
    (hperiod : 0 < period.length) (hne : blocks ≠ [])
    (hblocks : ∀ B ∈ blocks, ∀ u : List α,
      u <:+: (List.replicate N period).flatten → u <:+: B →
        u.length < 2 * period.length)
    (hpower : (List.replicate N period).flatten <:+: blocks.flatten) :
    N < 2 * blocks.length := by
  have hcap := shared_infix_length_le_sum_block_capacities
    (List.replicate N period).flatten blocks (fun _ => 2 * period.length - 1)
    (fun B hB u hu hv => by have h := hblocks B hB u hu hv; omega)
    (List.replicate N period).flatten (List.infix_refl _) hpower
  have hsum : (blocks.map (fun _ => 2 * period.length - 1)).sum =
      blocks.length * (2 * period.length - 1) := by
    clear hcap hblocks hpower hne
    induction blocks with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul]
    | cons B Bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
      omega
  rw [hsum] at hcap
  have hstrict : blocks.length * (2 * period.length - 1) <
      blocks.length * (2 * period.length) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (List.length_pos_iff.mpr hne)
  have hlength : (List.replicate N period).flatten.length = N * period.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  rw [hlength] at hcap
  have hfinal : N * period.length < (2 * blocks.length) * period.length := by
    calc
      _ < blocks.length * (2 * period.length) := hcap.trans_lt hstrict
      _ = _ := by simp only [Nat.mul_assoc, Nat.mul_left_comm blocks.length 2]
  exact (Nat.mul_lt_mul_right hperiod).mp hfinal

end ART
