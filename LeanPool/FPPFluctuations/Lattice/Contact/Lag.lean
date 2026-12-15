/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Contact.Defs
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two strict witnesses bound the difference of the separate minima and the range of lags. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

namespace StripCompetition

variable (K : StripCompetition)

private theorem add_V_le_U_add_three_mul_of_dist_le (ω : Config 1) {c h : ℝ} (hh : 0 ≤ h)
    {p x : Vertex 1} (hp : K.D ω c p + K.V ω p ≤ K.U ω c + (h : EReal))
    (hpx : stripTime 0 K.N ω p x ≤ ENNReal.ofReal h) :
    K.D ω c x + K.V ω x ≤ K.U ω c + ((3 * h : ℝ) : EReal) := by
  have hd : (stripTime 0 K.N ω p x : EReal) ≤ (h : EReal) := by
    simpa only [EReal.coe_ennreal_ofReal, max_eq_left hh] using
      EReal.coe_ennreal_strictMono.monotone hpx
  have hD := (K.D_le_D_add ω c p x).trans (add_le_add_right hd _)
  have hx : stripTime 0 K.N ω x p < ⊤ := by
    rw [stripTime_symm _ _ _ x p]
    exact hpx.trans_lt ENNReal.ofReal_lt_top
  have hV : K.V ω x ≤ (h : EReal) + K.V ω p :=
    (termCost_le_add _ _ _ hx).trans (add_le_add_left (by rwa [stripTime_symm _ _ _ x p]) _)
  have hreorder : K.D ω c p + (h : EReal) + ((h : EReal) + K.V ω p) =
      (K.D ω c p + K.V ω p) + ((h : EReal) + (h : EReal)) := by ac_rfl
  calc
    K.D ω c x + K.V ω x ≤ _ := add_le_add hD hV
    _ = _ := hreorder
    _ ≤ (K.U ω c + (h : EReal)) + ((h : EReal) + (h : EReal)) := add_le_add_left hp _
    _ = _ := by
      have hsum : h + (h + h) = 3 * h := by ring
      rw [add_assoc, ← EReal.coe_add h h, ← EReal.coe_add h (h + h), hsum]

/-- A contact fixes the lag up to `3h` (lattice.tex eq. `ctimes` l.243–245; aperture.tex l.224). -/
theorem famMin_le_add_of_isContact (ω : Config 1) {c h : ℝ} (hh : 0 ≤ h) {p : Vertex 1}
    (hp : K.IsContact ω c h p) :
    famMin K.N ω K.I₁ K.G₁ K.F ≤ famMin K.N ω K.I₂ K.G₂ K.F + ((c + 3 * h : ℝ) : EReal) ∧
      famMin K.N ω K.I₂ K.G₂ K.F + (c : EReal) ≤
        famMin K.N ω K.I₁ K.G₁ K.F + ((3 * h : ℝ) : EReal) := by
  obtain ⟨hnear, ⟨x₁, hd₁, hx₁⟩, ⟨x₂, hd₂, hx₂⟩⟩ := hp
  have heq₁ : K.D ω c x₁ = K.A₁ ω x₁ := min_eq_left hx₁.le
  have heq₂ : K.D ω c x₂ = K.A₂ ω c x₂ := min_eq_right hx₂.le
  have hbound₁ := K.add_V_le_U_add_three_mul_of_dist_le ω hh hnear hd₁
  have hbound₂ := K.add_V_le_U_add_three_mul_of_dist_le ω hh hnear hd₂
  rw [heq₁] at hbound₁
  rw [heq₂] at hbound₂
  have hmin₁ := (famMin_le_famArrival_add_termCost K.N ω K.I₁ K.G₁ K.F x₁
    (hx₁.trans_le le_top)).trans hbound₁
  have hmin₂ := (famMin_le_famArrival_add_termCost K.N ω K.I₂ (fun i => K.G₂ i + c) K.F x₂
    (hx₂.trans_le le_top)).trans hbound₂
  have hU₁ : K.U ω c ≤ famMin K.N ω K.I₁ K.G₁ K.F := min_le_left _ _
  have hU₂ : K.U ω c ≤ famMin K.N ω K.I₂ (fun i => K.G₂ i + c) K.F := min_le_right _ _
  rw [famMin_add_lag] at hmin₂ hU₂
  refine ⟨?_, hmin₂.trans (add_le_add_left hU₁ _)⟩
  rw [EReal.coe_add, ← add_assoc]
  exact hmin₁.trans (add_le_add_left hU₂ _)

/-- For a fixed field the lags admitting a contact have measure at most `6h` (aperture.tex l.224).
-/
theorem volume_setOf_exists_isContact_le (ω : Config 1) {h : ℝ} (hh : 0 ≤ h)
    (h₁ : famMin K.N ω K.I₁ K.G₁ K.F ≠ ⊥) (h₁' : famMin K.N ω K.I₁ K.G₁ K.F ≠ ⊤)
    (h₂ : famMin K.N ω K.I₂ K.G₂ K.F ≠ ⊥) (h₂' : famMin K.N ω K.I₂ K.G₂ K.F ≠ ⊤) :
    volume {c : ℝ | ∃ p, K.IsContact ω c h p} ≤ ENNReal.ofReal (6 * h) := by
  let a := (famMin K.N ω K.I₁ K.G₁ K.F).toReal
  let b := (famMin K.N ω K.I₂ K.G₂ K.F).toReal
  have ha : (a : EReal) = famMin K.N ω K.I₁ K.G₁ K.F := EReal.coe_toReal h₁' h₁
  have hb : (b : EReal) = famMin K.N ω K.I₂ K.G₂ K.F := EReal.coe_toReal h₂' h₂
  have hsub : {c : ℝ | ∃ p, K.IsContact ω c h p} ⊆ Icc (a - b - 3 * h) (a - b + 3 * h) := by
    rintro c ⟨p, hp⟩
    obtain ⟨hl, hu⟩ := K.famMin_le_add_of_isContact ω hh hp
    rw [← ha, ← hb, ← EReal.coe_add b (c + 3 * h), EReal.coe_le_coe_iff] at hl
    rw [← ha, ← hb, ← EReal.coe_add b c, ← EReal.coe_add a (3 * h),
      EReal.coe_le_coe_iff] at hu
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  ring

end StripCompetition
end FPPLattice
