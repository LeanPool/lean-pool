/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.Cone.Sector

/-! # Sector in the Probe Calculus development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Sector

/-- Sectors with disjoint interiors. -/
def Apart (I J : Sector) : Prop :=
  I.hi ≤ J.lo ∨ J.hi ≤ I.lo

/-- Split I into J followed by K. -/
def Split (I J K : Sector) : Prop :=
  I.lo = J.lo ∧ J.hi = K.lo ∧ K.hi = I.hi

/-- Partition of I in a finite set of sectors. -/
structure Partition (I : Sector) (p : Finset Sector) : Prop where
  le : ∀ ⦃J⦄, J ∈ p → J ≤ I
  apart : ∀ ⦃J⦄, J ∈ p → ∀ ⦃K⦄, K ∈ p → J ≠ K → J.Apart K
  cover : ∀ r ∈ I, ∃ J ∈ p, r ∈ J

variable {I J K : Sector}

theorem Apart.symm (h : I.Apart J) : J.Apart I := or_comm.mp h

theorem Split.left_le (h : I.Split J K) : J ≤ I :=
  le_iff.mpr ⟨h.1.le, h.2.1.le.trans (K.lt.le.trans h.2.2.le)⟩

theorem Split.right_le (h : I.Split J K) : K ≤ I :=
  le_iff.mpr ⟨h.1.le.trans (J.lt.le.trans h.2.1.le), h.2.2.le⟩

theorem Split.apart (h : I.Split J K) : J.Apart K := .inl h.2.1.le

end OAI.NumberTheory.Beal.Cone.Sector
