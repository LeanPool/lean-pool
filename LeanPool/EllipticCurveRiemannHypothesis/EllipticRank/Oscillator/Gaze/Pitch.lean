/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Wind.Notate
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Gaze.Tick

/-! # Frets and locked tone values -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

/-- A list of pitches covering locked values in [−Q 800, Q 800]. -/
abbrev Fret := HFin (QN 805)

theorem card_fret : hcard Fret = QN 805 := by standardize; simp

@[brief] theorem terse_fret : ∀ i : Fret, Terse i :=
  terse_card (by brief) (by rw [card_fret]; trop)

/-- The tone value of the fret `i`, equal to `(hval i - Q 803)` times `mesh`. -/
@[internal] def toneHz (i : Fret) : ℝˢ := (hval i - Q 803)*mesh

theorem Locked.fret {x : ℝˢ} (k : Locked x) (a : |x| ≤ Q 800) :
    ∃ i : Fret, toneHz i = x := by
  obtain ⟨i,rfl⟩ := k
  have h : 0 ≤ (i:ℝˢ) + QN 803 ∧ (i : ℝˢ) + QN 803 < QN 805 := by trop
  unfold toneHz Q
  standardize with h
  norm_cast at h
  rename_i b d
  refine ⟨⟨Int.toNat (i+b),?_⟩,?_⟩
  · omega
  · congr 1; dsimp; rw [sub_eq_iff_eq_add]; norm_cast; omega

theorem Locked.terse {x : ℝˢ} (k : Locked x) (a : |x| ≤ Q 800) :
    Terse x := by
  obtain ⟨i,rfl⟩ := k.fret a
  brief

theorem mark_volume : (hcard Marker : ℝˢ) = m := by
  rw [← markerCount_cast]
  standardize; rw [Nat.card_fin]

theorem terse_frets : ∀ i : Marker ⟶ᵢ Fret, Terse i := by
  apply terse_info (by brief)
  rw [info_array,info,card_fret,mark_volume,QN_cast]; trop

theorem terse_string (x : Marker ⟶ᵢ fixed ℝ)
    (h : ∀ j, Locked (x j)) (b : ∀ j, |x j| ≤ Q 800) :
    Terse x := by
  have a : ∀ j, ∃ i : Fret, toneHz i = x j := fun _ => (h _).fret (b _)
  obtain ⟨i,e⟩ : ∃ i : Marker ⟶ᵢ Fret, x = opack (fun j => toneHz (i j)) := by
    standardize with a; choose i e using a; exact ⟨i,(funext e).symm⟩
  rw [e]; brief [terse_frets i]

end OAI.NumberTheory.RankCircuits.Ramp
