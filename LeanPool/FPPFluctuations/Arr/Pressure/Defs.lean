/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs

/-! # Cell infima for the prelimit pressure estimate -/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper Set

namespace FPPFluctuations.Arr

universe u

/-- The prelimit cell minimum of (pressure) for the time pair `(0, r)`. -/
def cellMinPrelim (X : Setting.{u} 1) (L A r h : ℝ) (j : ℤ) (ω : X.Ω) : ℝ :=
  ⨅ (x : Set.Icc (-h / 2) (h / 2)) (y : Set.Icc (h * j - h / 2) (h * j + h / 2)),
    prelimReal X L A ω 0 r ((x : ℝ), (y : ℝ))

/-- The free cell infimum up to the slope cutoff, and the scaled deterministic
lower bound beyond it (growth.tex l.288). -/
def cellMinTrunc (X : Setting.{u} 1) (L A r h B₀ c₀ : ℝ) (j : ℤ) (ω : X.Ω) : ℝ :=
  if |(j : ℝ)| * h * arrW L A ≤ B₀ * r * L then cellMinPrelim X L A r h j ω
  else c₀ * |(j : ℝ)| * h * arrW L A / A

/-- A lower bound valid at every pair in the cells also bounds their infimum. -/
theorem le_pressure_cellInf {a b c d t : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ × ℝ → ℝ}
    (ht : ∀ x : Icc a b, ∀ y : Icc c d, t ≤ f (x, y)) :
    t ≤ ⨅ (x : Icc a b) (y : Icc c d), f (x, y) := by
  let : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  let : Nonempty (Icc c d) := ⟨⟨c, left_mem_Icc.mpr hcd⟩⟩
  exact le_ciInf fun x => le_ciInf (ht x)

/-- A continuous endpoint function bounds its cell infimum at every endpoint pair. -/
theorem pressure_cellInf_le {a b c d : ℝ} {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (x : Icc a b) (y : Icc c d) :
    (⨅ (x' : Icc a b) (y' : Icc c d), f (x', y')) ≤ f (x, y) := by
  obtain ⟨t, ht⟩ := (isCompact_Icc.prod isCompact_Icc).bddBelow_image hf.continuousOn
  have hlow (x' : Icc a b) (y' : Icc c d) : t ≤ f (x', y') :=
    ht (mem_image_of_mem f ⟨x'.property, y'.property⟩)
  have hlo (x' : Icc a b) : t ≤ ⨅ y' : Icc c d, f (x', y') := by
    have : Nonempty (Icc c d) := ⟨y⟩
    exact le_ciInf (hlow x')
  exact (ciInf_le ⟨t, forall_mem_range.mpr hlo⟩ x).trans
    (ciInf_le ⟨t, forall_mem_range.mpr (hlow x)⟩ y)

end FPPFluctuations.Arr
