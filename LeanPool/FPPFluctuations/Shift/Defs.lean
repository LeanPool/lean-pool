/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import LeanPool.FPPFluctuations.Array.Defs

/-!
# Proposition `shift`: frames of outcomes, the contact mass, and the copy predicates

Source: `paper/growth.tex` l.99–150 (eq. `count` for `J(h)`; the proof of Proposition `shift`:
relevant unit squares meet
the strip after a 2-thickening, A-labelled squares are copied one step up by `e₂`).
-/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.Shift

universe u

open Strip

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The frame of one outcome of a setting with deterministic bounds `m ≤ ρ ≤ M`. -/
def frameOf (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (ω : X.Ω) : Frame m M where
  σ := X.ρ ω
  n := n
  a := a
  b := b
  bounds := ⟨hm, X.measurable_ρ.comp (measurable_const.prodMk measurable_id),
    fun x => (hX ω x).1, fun x => (hX ω x).2⟩
  one_le_n := hn
  lt := hab

/-- `J(h) = ∫_ℝ E ∑_p 1_{E_p(h,c)} dc` (eq. `count`), in `[0, ∞]`. -/
def contactMass (X : Setting.{u} 1) {m M : ℝ} (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ c, ∫⁻ ω, ∑' p : ℤ × ℤ,
    ((frameOf X hm hX n a b hn hab ω).contacts h c).indicator (fun _ => (1 : ℝ≥0∞)) p ∂X.P

/-- `F(a)` as a random variable. -/
def flatRV (X : Setting.{u} 1) (M n a : ℝ) (ω : X.Ω) : ℝ := flat M (X.ρ ω) n a

/-- A unit cell is relevant when its 2-thickening meets the strip. -/
def relevantCell (n : ℝ) (i : ℤ × ℤ) : Prop :=
  (Metric.cthickening 2 (Array.cell i) ∩ strip n).Nonempty

/-- The part of the strip within distance 2 of a cell. -/
def cellK (n : ℝ) (i : ℤ × ℤ) : Set (Pt 1) := Metric.cthickening 2 (Array.cell i) ∩ strip n

/-- The destination of a cell: one step up (`e₂`) if labelled `A` (`true`), itself otherwise. -/
def dest (lab : ℤ × ℤ → Bool) (i : ℤ × ℤ) : ℤ × ℤ := if lab i then i + (0, 1) else i

end FPPFluctuations.Shift
