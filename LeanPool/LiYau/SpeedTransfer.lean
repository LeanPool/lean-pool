/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.SpeedChengYau
public import LeanPool.LiYau.Form.UniformLY

/-! # Elliptic transfer with a constant depending on the distortion and input bound -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau


namespace SpeedChange

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] [ProperSpace Y] [GeodesicSpace Y] [BorelSpace Y]
  {G : HeatKernelSpace X} {H : HeatKernelSpace Y} (T : SpeedChange G H)



open FormData.IsDirichlet

/-- The volume, Poincaré, and local weak Cheng–Yau conditions used in speed transfer. -/
def Condition {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] (B : HeatKernelSpace Z)
    (P : Set Z → (Z → ℝ) → Prop) (R C : ℝ) : Prop :=
  VolumeBound B.μ R C ∧ PoincR0 B.μ B.Γ B.Floc R C ∧ WeakCY B P R C

/-- The transformed volume-doubling constant. -/
noncomputable def volumeCost (k c : ℝ) :=
  k ^ 2 * (c ^ 2 * Real.exp (4 * Real.log c * (2 * k)))

/-- The transformed Poincaré constant. -/
noncomputable def piCost (k c : ℝ) :=
  let v := volumeCost k c
  let M := v ^ 2 * Real.exp (4 * Real.log v * 3) *
    (v * (1 / (8 * k)) ^ (-Real.logb 2 v))
  let D := v ^ 2 * Real.exp (4 * Real.log v * 4)
  64 * (2*k*Real.sqrt (max c 0))^2 * (M*D)

/-- One constant dominating the three costs of the speed-change comparison. -/
noncomputable def cost (k c : ℝ) := max 1 (max (volumeCost k c) (max (piCost k c) (2*k*c)))

omit [ProperSpace X] [BorelSpace X] [ProperSpace Y] in
theorem transfer {P : Set X → (X → ℝ) → Prop} {Q : Set Y → (Y → ℝ) → Prop}
    (mono : ∀ U V f, U ⊆ V → P V f → P U f)
    (harm : ∀ U f, Q U f → P (T.e ⁻¹' U) (f ∘ T.e))
    {R C : ℝ} (hr : 0 < R) (hc : 1 ≤ C) (h : Condition G P R C) :
    Condition H Q (T.a*R) (cost (T.b/T.a) C) := by
  let k := T.b/T.a
  have v : T.cH C = volumeCost k C := by unfold cH volumeCost k; rw [mul_div_assoc]
  have p : T.CPH C C = piCost k C := by unfold CPH MT DT; rw [v]; rfl
  have i : T.cH C ≤ cost k C := v.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  have j : T.CPH C C ≤ cost k C := p.le.trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have l : 2*k*C ≤ cost k C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨VolumeBound.mono (T.doubling hc h.1) i,?_,?_⟩
  · intro o r a b W op m f q e u
    exact (T.poincare hr hc h.1 h.2.1 o r a b W op m f q e u).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right j
        (sq_nonneg _))) zero_le)
  intro o r a b f q e
  exact (T.weakCY mono harm hr h.2.2 o r a b f q e).mono fun _ hx =>
    hx.trans (div_le_div_of_nonneg_right l a.le)

end SpeedChange
end LiYau
