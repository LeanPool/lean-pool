/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendriteArcAttachments
public import LeanPool.TopologyByExample.Theorems.ContinuumwiseDenseSets

/-!
# Retained countable ports on successive arc attachments

The compact linear cover of the old space extends by adding the new interval.
Its rational-coordinate points are enumerated by retaining the old ports at
even indices and placing the rational points of the new interval at odd
indices. The resulting ports meet every nondegenerate subcontinuum.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory

/-- The rational points of the closed unit interval. -/
def rationalIntervalSet : Set I := (Subtype.val : I → ℝ) ⁻¹' range (fun q : ℚ ↦ (q : ℝ))

/-- Rational interval points form a countable set. -/
theorem countable_rationalIntervalSet : rationalIntervalSet.Countable :=
  (countable_range (fun q : ℚ ↦ (q : ℝ))).preimage Subtype.val_injective

/-- Zero is a rational interval point. -/
theorem zero_mem_rationalIntervalSet : (0 : I) ∈ rationalIntervalSet := ⟨0, by simp⟩

/-- A sequence enumerating precisely all rational interval points. -/
def rationalIntervalPort : ℕ → I :=
  (countable_rationalIntervalSet.exists_eq_range ⟨0, zero_mem_rationalIntervalSet⟩).choose

/-- The rational port sequence has the specified range. -/
theorem range_rationalIntervalPort : range rationalIntervalPort = rationalIntervalSet :=
  (countable_rationalIntervalSet.exists_eq_range ⟨0, zero_mem_rationalIntervalSet⟩).choose_spec.symm

namespace ArcAttachment

variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable (D : CountableLinearCover X) (p : X)

/-- The horizontal lift of an old compact cover member. -/
def basePiece (n : ℕ) : Set (Space p) := {z | height p z = 0 ∧ projection p z ∈ D.piece n}

omit [CompactSpace X] in
/-- Each horizontal cover member is closed. -/
theorem isClosed_basePiece (n : ℕ) : IsClosed (basePiece D p n) :=
  (isClosed_eq (height p).continuous continuous_const).inter
    ((D.compact n).isClosed.preimage (projection p).continuous)

/-- The old coordinate is continuous on the lifted piece. -/
def baseCoordinate (n : ℕ) : C(basePiece D p n, ℝ) :=
  (D.coordinate n).comp
    ⟨fun z ↦ ⟨projection p z.val, z.property.2⟩,
      ((projection p).continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [CompactSpace X] in
/-- The lifted coordinate is injective. -/
theorem injective_baseCoordinate (n : ℕ) : Function.Injective (baseCoordinate D p n) := by
  intro z w he
  have hx := congrArg Subtype.val (D.injective n he)
  exact Subtype.ext (Subtype.ext (Prod.ext hx (z.property.1.trans w.property.1.symm)))

/-- An actual compact linear cover of the attached space. -/
def linearCover : CountableLinearCover (Space p) where
  piece
    | 0 => projection p ⁻¹' {p}
    | n + 1 => basePiece D p n
  compact
    | 0 => (isClosed_singleton.preimage (projection p).continuous).isCompact
    | n + 1 => (isClosed_basePiece D p n).isCompact
  covers z := by
    rcases z.property with ht | hx
    · obtain ⟨n, hn⟩ := D.covers z.val.1
      exact ⟨n + 1, ht, hn⟩
    · exact ⟨0, hx⟩
  coordinate
    | 0 => ⟨fun z ↦ (height p z.val : ℝ),
        continuous_subtype_val.comp ((height p).continuous.comp continuous_subtype_val)⟩
    | n + 1 => baseCoordinate D p n
  injective
    | 0 => by
      intro z w he
      exact Subtype.ext (Subtype.ext
        (Prod.ext (z.property.trans w.property.symm) (Subtype.ext he)))
    | n + 1 => injective_baseCoordinate D p n

/-- Retain the old ports and enumerate the new interval's rational points. -/
def nextPort (q : ℕ → X) (n : ℕ) : Space p :=
  if n % 2 = 0 then base p (q (n / 2)) else arm p (rationalIntervalPort (n / 2))

omit [CompactSpace X] in
/-- Even ports retain the old points exactly. -/
theorem nextPort_even (q : ℕ → X) (n : ℕ) : nextPort p q (2 * n) = base p (q n) := by
  have hm : 2 * n % 2 = 0 := by omega
  have hd : 2 * n / 2 = n := by omega
  simp only [nextPort, hm, hd, ↓reduceIte]

omit [CompactSpace X] in
/-- Odd ports enumerate the new interval's rational points. -/
theorem nextPort_odd (q : ℕ → X) (n : ℕ) :
    nextPort p q (2 * n + 1) = arm p (rationalIntervalPort n) := by
  have hm : (2 * n + 1) % 2 ≠ 0 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  simp only [nextPort, hm, hd, ↓reduceIte]

/-- The new ports contain all rational-coordinate points of the new cover. -/
theorem rationalSet_subset_range_nextPort (q : ℕ → X)
    (hq : D.rationalSet ⊆ range q) : (linearCover D p).rationalSet ⊆ range (nextPort p q) := by
  intro z hz
  obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hz
  cases n with
  | zero =>
    have hrat : height p y.val ∈ rationalIntervalSet := hy
    obtain ⟨k, hk⟩ := range_rationalIntervalPort ▸ hrat
    refine ⟨2 * k + 1, ?_⟩
    rw [nextPort_odd, hk]
    exact Subtype.ext (Prod.ext y.property.symm rfl)
  | succ n =>
    have hrat : projection p y.val ∈ D.rationalSet := mem_iUnion.mpr
      ⟨n, ⟨projection p y.val, y.property.2⟩, hy, rfl⟩
    obtain ⟨k, hk⟩ := hq hrat
    refine ⟨2 * k, ?_⟩
    rw [nextPort_even, hk]
    exact Subtype.ext (Prod.ext rfl y.property.1.symm)

end ArcAttachment
end TopologyByExample.DendriteTheory
