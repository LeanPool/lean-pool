/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.MeasureTheory.PiCurry
public import LeanPool.BornVolume.Volume.MomentMarginalUniform
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# The squared moduli of a standard Gaussian on `ℝ^(N×2)` are `Exp(1/2)^{⊗N}`

The map `y ↦ (i ↦ y(i,0)² + y(i,1)²)` pushes the standard Gaussian on `ℝ^(N×2)` to the `N`-fold
product of the exponential law with rate `1/2`. The proof regroups the product index with
`map_curryProd_pi` (`PiCurry.lean`) and applies `Measure.pi_map_pi` with the one-block fact

```
(fun w : Fin 2 → ℝ => (w 0)² + (w 1)²)∗ gaussianReal^{⊗2} = expHalf.
```
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BornVolume

/-- The single-block squared-norm map on `Fin 2 → ℝ`. -/
noncomputable def gBlock : (Fin 2 → ℝ) → ℝ := fun w => (w 0) ^ 2 + (w 1) ^ 2

lemma measurable_gBlock : Measurable gBlock := by unfold gBlock; fun_prop

/-- The single-block squared norm pushes two independent standard Gaussians to the
rate-one-half exponential law. -/
theorem gBlock_map_pi :
    Measure.map gBlock (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) = expHalf := by
  unfold gBlock expHalf
  have hmap := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin 2) 1
  simpa only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat,
    NNReal.coe_one, one_mul, Measure.map_id', TauCeti.Probability.chiSquaredMeasure_two] using hmap

/-- The per-block squared-norm map `y ↦ (i ↦ y(i,0)² + y(i,1)²)`
pushes the standard Gaussian on `ℝ^{N×2}` (`gaussianReal^{⊗(N×2)}`) to the `N`-fold
product `Exp(1/2)^{⊗N}`. -/
theorem blockSqNormCurry_map_pi {N : ℕ} :
    Measure.map (fun y : (Fin N × Fin 2) → ℝ => fun i => (y (i, 0)) ^ 2 + (y (i, 1)) ^ 2)
      (Measure.pi (fun _ : Fin N × Fin 2 => gaussianReal 0 1))
      = Measure.pi (fun _ : Fin N => expHalf) := by
  have hcurry : Measurable (fun y : (Fin N × Fin 2) → ℝ => fun i j => y (i, j)) := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    exact measurable_pi_apply (i, j)
  have hblock : Measurable
      (fun w : Fin N → Fin 2 → ℝ => fun i => gBlock (w i)) := by
    apply measurable_pi_iff.mpr; intro i
    exact measurable_gBlock.comp (measurable_pi_apply i)
  have hcomp : (fun y : (Fin N × Fin 2) → ℝ => fun i => (y (i, 0)) ^ 2 + (y (i, 1)) ^ 2)
      = (fun w : Fin N → Fin 2 → ℝ => fun i => gBlock (w i))
          ∘ (fun y : (Fin N × Fin 2) → ℝ => fun i j => y (i, j)) := by
    funext y; rfl
  rw [hcomp, ← Measure.map_map hblock hcurry,
    map_curryProd_pi (ν := fun _ : Fin N × Fin 2 => gaussianReal 0 1)]
  rw [Measure.pi_map_pi (f := fun _ : Fin N => gBlock)
    (fun _ => measurable_gBlock.aemeasurable)]
  simp only [gBlock_map_pi]

end BornVolume
