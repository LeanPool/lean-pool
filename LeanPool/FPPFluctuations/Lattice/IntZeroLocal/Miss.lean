/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! Compact terminal intervals have positive miss probability at a fixed starting
position, by the finite-cover argument in intrinsic.tex, lines 449–450. -/

public section

open Filter MeasureTheory Set

namespace FPPLattice

/-- A compact starting window tests the zero projection by a closed event. -/
theorem int_zero_projection_window_eq_hit (I Y : Set ℝ) (γ : ℝ) :
    {E : intEpiSpace | (intZeroProjection E Y γ ∩ I).Nonempty} =
      {E : intEpiSpace | intEpiHit E I Y γ 0} := by
  ext E
  constructor
  · rintro ⟨x, ⟨y, hy, hxy⟩, hx⟩
    exact ⟨x, hx, y, hy, by simpa only [zero_add] using hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, ⟨y, hy, by simpa only [zero_add] using hxy⟩, hx⟩

theorem int_zero_projection_point_eq_hit (x : ℝ) (Y : Set ℝ) (γ : ℝ) :
    {E : intEpiSpace | x ∈ intZeroProjection E Y γ} =
      {E : intEpiSpace | intEpiHit E (Icc x x) Y γ 0} := by
  rw [← int_zero_projection_window_eq_hit, Icc_self]
  ext E
  constructor
  · intro hx
    exact ⟨x, hx, mem_singleton x⟩
  · rintro ⟨y, hy, h⟩
    exact (mem_singleton_iff.mp h) ▸ hy

private def intZeroTerminalGraph (x γ : ℝ) (Y : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun y : ℝ => (x, y, γ * (y - x))) '' Y

private theorem int_isCompact_zeroTerminalGraph {Y : Set ℝ} (hY : IsCompact Y) (x γ : ℝ) :
    IsCompact (intZeroTerminalGraph x γ Y) :=
  hY.image (continuous_const.prodMk
    (continuous_id.prodMk (continuous_const.mul (continuous_id.sub continuous_const))))

private theorem int_miss_zeroTerminalGraph (E : intEpiSpace) (x γ : ℝ) (Y : Set ℝ) :
    E ∈ intMiss (intZeroTerminalGraph x γ Y) ↔ x ∉ intZeroProjection E Y γ := by
  constructor
  · rintro h ⟨y, hy, hxy⟩
    exact h (x, y, γ * (y - x)) ⟨y, hy, rfl⟩ hxy
  · rintro h _ ⟨y, hy, rfl⟩ hxy
    exact h ⟨y, hy, hxy⟩

private theorem int_isClosed_fixed_start_zero_fiber (E : intEpiSpace) (x γ : ℝ) :
    IsClosed {y : ℝ | intEpiReach E x y (γ * (y - x))} := by
  let f : ℝ → OnePoint (ℝ × ℝ × ℝ) := fun y => ↑((x, y, γ * (y - x)) : ℝ × ℝ × ℝ)
  have hf : Continuous f := OnePoint.continuous_coe.comp (continuous_const.prodMk
    (continuous_id.prodMk (continuous_const.mul (continuous_id.sub continuous_const))))
  exact E.isCompact.isClosed.preimage hf

private theorem int_exists_positive_zero_terminal_neighborhood_miss
    (P : Measure intEpiSpace) (x y γ : ℝ)
    (hxy : ¬ ∀ᵐ E ∂P, intEpiReach E x y (γ * (y - x))) :
    ∃ r : ℝ, 0 < r ∧ 0 < P (intMiss (intZeroTerminalGraph x γ (Icc (y - r) (y + r)))) := by
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  by_contra! h
  have hn (n : ℕ) : P (intMiss (intZeroTerminalGraph x γ (Icc (y - r n) (y + r n)))) = 0 :=
    le_antisymm (h (r n) (hr n)) bot_le
  apply hxy
  apply ae_iff.mpr
  refine measure_mono_null (t := ⋃ n : ℕ,
    intMiss (intZeroTerminalGraph x γ (Icc (y - r n) (y + r n)))) ?_ (measure_iUnion_null hn)
  intro E hE
  have hopen := (int_isClosed_fixed_start_zero_fiber E x γ).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y hE
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine mem_iUnion.mpr ⟨n, (int_miss_zeroTerminalGraph E x γ _).mpr ?_⟩
  rintro ⟨z, hz, hxz⟩
  have hdist : dist z y ≤ r n := by
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  exact hball (Metric.mem_ball.mpr (hdist.trans_lt hn)) hxz

private theorem int_positive_miss_finset_union {ι : Type*}
    (P : Measure intEpiSpace) [IsProbabilityMeasure P]
    (hpos : ∀ U V : Set (ℝ × ℝ × ℝ), IsCompact U → IsCompact V →
      P (intMiss U) * P (intMiss V) ≤ P (intMiss (U ∪ V)))
    (s : Finset ι) (U : ι → Set (ℝ × ℝ × ℝ)) (hU : ∀ i, IsCompact (U i))
    (hmiss : ∀ i, 0 < P (intMiss (U i))) :
    0 < P (intMiss (⋃ i ∈ s, U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, iUnion_false, iUnion_empty]
      rw [show intMiss ∅ = univ by ext; simp [intMiss], measure_univ]
      exact zero_lt_one
  | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      exact (ENNReal.mul_pos (hmiss i).ne' ih.ne').trans_le
        (hpos _ _ (hU i) (s.finite_toSet.isCompact_biUnion fun j _ => hU j))

/-- The probability of missing the entire compact terminal window from a fixed point is positive. -/
theorem int_positive_zero_projection_point_miss
    (P : Measure intEpiSpace) [IsProbabilityMeasure P] (x γ : ℝ)
    (hpos : ∀ U V : Set (ℝ × ℝ × ℝ), IsCompact U → IsCompact V →
      P (intMiss U) * P (intMiss V) ≤ P (intMiss (U ∪ V)))
    (hno : ∀ y : ℝ, ¬ ∀ᵐ E ∂P, intEpiReach E x y (γ * (y - x)))
    (Y : Set ℝ) (hY : IsCompact Y) :
    0 < P {E : intEpiSpace | x ∉ intZeroProjection E Y γ} := by
  classical
  choose r hr hmiss using fun y => int_exists_positive_zero_terminal_neighborhood_miss P x y γ (hno
    y)
  let O (y : ℝ) := Ioo (y - r y) (y + r y)
  let U (y : ℝ) := intZeroTerminalGraph x γ (Icc (y - r y) (y + r y))
  have hcover : Y ⊆ ⋃ y, O y := fun y _ =>
    mem_iUnion.mpr ⟨y, sub_lt_self _ (hr y), lt_add_of_pos_right _ (hr y)⟩
  obtain ⟨s, hs⟩ := hY.elim_finite_subcover O (fun _ => isOpen_Ioo) hcover
  have hpositive := int_positive_miss_finset_union P hpos s U
    (fun _ => int_isCompact_zeroTerminalGraph isCompact_Icc x γ) hmiss
  refine hpositive.trans_le (measure_mono ?_)
  rintro E hE ⟨y, hy, hxy⟩
  obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp (hs hy)
  exact hE (x, y, γ * (y - x))
    (mem_iUnion₂.mpr ⟨u, hu, y, Ioo_subset_Icc_self hyu, rfl⟩) hxy

end FPPLattice
