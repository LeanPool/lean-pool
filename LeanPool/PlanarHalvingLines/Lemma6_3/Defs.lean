/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Lemma6_3.SegModel
public import LeanPool.PlanarHalvingLines.Process

/-! # The segment and label hypotheses of Lemma 6.3 -/

@[expose] public section

noncomputable section


namespace Halving
namespace Lemma63

open Finset Process LowerBound

variable {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C]

open Classical in
/-- The yof given by `(π.S g * π.x (π.P g) - π.y (π.P g)) - π.S g * x0 + y0`. -/
def Yof (π : Proc N Φ C) (x0 y0 : ℝ) (g : Φ) : ℝ :=
  (π.S g * π.x (π.P g) - π.y (π.P g)) - π.S g * x0 + y0

open Classical in
/--
The cond h given by `fun g' => if g' ∈ hAt π.model l g then π.model.μ g' / π.model.toFilt.am
(3 * l) g else 0`.
-/
def condH (π : Proc N Φ C) (l : ℕ) (g : Φ) : Φ → ℝ :=
  fun g' => if g' ∈ hAt π.model l g then π.model.μ g' / π.model.toFilt.am (3 * l) g else 0

open Classical in
/-- The uniform condition on hyp l62 used in the lemma6 3 argument. -/
def HypL62 (π : Proc N Φ C) (q c2 c3 c5 α : ℝ) : Prop :=
  ∀ (l : ℕ) (g : Φ) (u0 : ℝ), 0 ≤ u0 → 0 < π.model.μ g → ∀ (x0 y0 : ℝ) (Fs : Finset Φ),
    DispHyp (condH π l g) Fs (Yof π x0 y0) α u0 →
    (∑ g' ∈ hAt π.model l g with (2 : ℝ) ^ (-(c2 * u0)) < π.model.toFilt.cond (3 * l) g',
        π.model.μ g') ≤ α / 4 * π.model.toFilt.am (3 * l) g →
    (1 / q) * (∑ g' ∈ hAt π.model l g, π.model.μ g' * π.model.tl l g')
        + (c3 * u0 - c5) * π.model.toFilt.am (3 * l) g
      ≤ ∑ g' ∈ hAt π.model l g, π.model.μ g' * Real.logb 2 (π.rr (3 * l) g' / π.rr (3 * l + 1) g')
open Classical in
/-- The heavy lab data in the lemma6 3 construction. -/
def heavyLab : Lab N → Prop
  | .heavy _ _ _ => True
  | _ => False

open Classical in
/-- The far lab data in the lemma6 3 construction. -/
def farLab : Lab N → Prop
  | .heavy _ fx fy => fx = true ∧ fy = true
  | _ => False

open Classical in
/-- The class mass given by `π.model.toFilt.am (3 * (l + 1)) g / ∑ g' ∈ π.atom l g, π.μ g'`. -/
def classMass (π : Proc N Φ C) (l : ℕ) (g : Φ) : ℝ :=
  π.model.toFilt.am (3 * (l + 1)) g / ∑ g' ∈ π.atom l g, π.μ g'

open Classical in
/-- The uniform condition on hyp disp used in the lemma6 3 argument. -/
def HypDisp (π : Proc N Φ C) (hH : π.Hyp) (α : ℝ) : Prop :=
  ∀ (l : ℕ) (g : Φ), 0 < π.μ g → Proc.Over hH l g → farLab (π.recOf l g).lab →
    (2 : ℝ) ^ (-(2 * π.Dsc l g)) ≤ classMass π l g →
    ∃ (x0 y0 : ℝ) (Fs : Finset Φ),
      DispHyp (condH π (l + 1) g) Fs (Yof π x0 y0) α (π.Cc * π.Dsc l g / 2)

end Lemma63
end Halving
