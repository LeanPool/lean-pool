/-
Copyright (c) 2026 Florent Tariolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Tariolle
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.SevenCosines.HTCheck

/-! # Analysis of the mixed-axis case -/

@[expose] public section

namespace Sept
noncomputable section
open Check
variable {E : Type} [Field E] [CharP E 2]

/-- The algebraic constraints on mixed-axis parameters used in the polynomial certificates. -/
def mixedRelations (r s l u : E) : Prop :=
  let t := r + l ^ 2 + l
  let a := r + 1 + l ^ 2
  let b := r + s + l
  let c := t * s ^ 2 + (r + l) * s
  let d := u * b + t * a
  let j := u + t * (b + 1)
  let m := u * (s ^ 2 + s) + t * c
  a * u + j * u + d ^ 2 = 0 ∧ (b + 1) * u + m * u + d * j = 0 ∧ c * u + d * m = 0

theorem mixed_zero (r s l u : E) (h : mixedRelations r s l u)
    (h' : mixedRelations r s (l + 1) u) : u = 0 := by
  unfold mixedRelations at h h'
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨h3, h4, h5⟩ := h'
  have hu : ev r s l u HTt0 = 0 := by
    apply certHT
    · rw [← h0]
      clear h0 h1 h2 h3 h4 h5
      simp only [HTg0, ev, mono]
      grind only
    · rw [← h1]
      clear h0 h1 h2 h3 h4 h5
      simp only [HTg1, ev, mono]
      grind only
    · rw [← h2]
      clear h0 h1 h2 h3 h4 h5
      simp only [HTg2, ev, mono]
      grind only
    · rw [← h3]
      clear h0 h1 h2 h3 h4 h5
      simp only [HTg3, ev, mono]
      grind only
    · rw [← h4]
      clear h0 h1 h2 h3 h4 h5
      simp only [HTg4, ev, mono]
      grind only
    · rw [← h5]
      clear h0 h1 h2 h3 h4 h5
      simp only [HTg5, ev, mono]
      grind only
  simpa [HTt0, ev, mono] using hu

end
end Sept
