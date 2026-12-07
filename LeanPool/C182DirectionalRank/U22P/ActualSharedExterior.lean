/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.PhysicalPocketSector

/-! Manuscript shared-exterior-mode lemma on a cap and an aligned line of
interior frequency boxes. The domains are full, closed physical Paley–Wiener
sectors (null Fourier mass off each actual pocket), not an artificial span.
No postulated trial maps or exterior matching hypothesis. -/

@[expose] public section
noncomputable section
namespace U22P
open C182Rank MeasureTheory Set Filter
/-- The trial coefficient array indexed by transverse rows and normal packet degrees. -/
abbrev trialArray (d M n : ℕ) := rowIndex (d+1) M → Fin (n+1) → ℂ

theorem trialArray_dim (d M n : ℕ) :
    Module.finrank ℂ (trialArray d M n) = (M+1)^(d+1)*(n+1) := by
  unfold trialArray rowIndex
  rw [Module.finrank_pi_fintype]
  simp

/-- Restrict a physical pocket-sector field to the exterior `B` in L². -/
def exteriorRestriction (d : ℕ) (Ω B : Set (TensorSpace (d + 1) × ℝ)) :
    pocketSector d Ω →L[ℂ] exteriorL2 (volume : Measure (TensorSpace (d+1))) B :=
  (restrictL2 (capMeasure d) B).comp (pocketSector d Ω).subtypeL

private theorem absorb_sqrt {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ R : ℝ in atTop,
    Real.sqrt (8*Real.exp (-κ*R)) ≤ Real.exp (-((κ/4)*R)) := by
  filter_upwards [eventually_ge_atTop ((2*Real.log 8)/κ)] with R hR
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
  rw [Real.sq_sqrt (by positivity),sq,←Real.exp_add,←Real.exp_log (by norm_num : (0:ℝ)<8),
      ←Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith only [(div_le_iff₀ hκ).mp hR])

end U22P
