/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: footprint object and retraction. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Template
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Footprint
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Giant
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSum

/-! # Footprint as a finite set of sites -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Igneous ScaleSeq

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- The footprint finite set of sites at the bounds `spanMax` and `depthMax`. -/
@[internal] def footprint : HFinset (fixed Spec.Site) :=
  ★[B := spanMax,D := depthMax](Spec.footprint B D)

theorem footprint_card : (HFinset.card footprint : ℝˢ) ≤ Q 2 := by
  have b : (HFinset.card footprint : ℝˢ) ≤ 2 * (2 : ℝˢ)^depthMax * ((spanMax:ℝˢ)+1) := by
    standardize; rw [mul_comm _ (_ ^ _),← pow_succ]
    exact_mod_cast (Spec.footprint_card ..)
  rw [← Q_pow_two] at b
  trop

instance : topS.Light footprint := ⟨by trop [footprint_card]⟩

/-- The type of elements of the footprint. -/
abbrev Foot := ISub (HFinset.pred footprint)

instance : Testable Foot := Scale.Small.testable topS _

open Classical in
/-- The element of the footprint at the site `v`, or the inlet when `v` is not in the footprint. -/
@[internal] def foot (v : Site) : Foot :=
  ★[B := spanMax, D := depthMax](
   if t : v ∈ Spec.footprint B D then ⟨v,t⟩ else ⟨_,Spec.inlet_mem ..⟩)

instance : Nonempty Foot := ⟨foot inlet⟩

theorem inlet_mem : inlet ∈ footprint := by standardize; exact Spec.inlet_mem ..

theorem atFoot {v : Site} (m : v ∈ footprint) : ival (foot v) = v := by
  standardize with m; simp [m]

namespace Template.Good
variable {e : Template} (h : e.Good) {v : Site}
include h

theorem mem (t : e.On v) : v ∈ footprint := by standardize with h t; exact h.mem t

theorem foot_iff : e.On (ival (foot v)) ↔ e.On v := by
  by_cases m : v ∈ footprint
  · rw [atFoot m]
  have n : ¬ e.On v := fun t => m (h.mem t)
  have : ival (foot v) = inlet := by standardize with m; simp [m]
  simp [this,n,e.inlet_off]

theorem foot_wire (t : e.On v) (i) :
    ival (foot (e.wire v i)) = e.wire v i := by
  apply atFoot
  have : e.prev v ∈ footprint ∧ e.next v ∈ footprint := by
    by_cases w : e.mode v = .ignite
    · obtain ⟨a,b⟩ := h.ignite t w; rw [a,b]; exact ⟨inlet_mem,inlet_mem⟩
    exact ⟨h.mem (h.arcs t w).1,h.mem (h.arcs t w).2⟩
  cases i
  · exact this.1
  · exact this.2
  · exact h.mem (h.back t)

end Template.Good
end OAI.NumberTheory.RankCircuits.Dynamo
