/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.BornVolume.Volume.MomentMarginalUniform
public import LeanPool.BornVolume.MeasureTheory.PiCurry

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

/-- The single-block squared norm pushes the 2-fold standard Gaussian to
`Exp(1/2)`: `(fun w => w₀² + w₁²)∗ gaussianReal^{⊗2} = expHalf`. The `Fin 2 → ℝ`
form of `sqNorm_map_gaussian2` (`MomentMarginalUniform.lean`), routed through
`measurePreserving_piFinTwo` and `gaussian2_eq_prod`. -/
theorem gBlock_map_pi :
    Measure.map gBlock (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) = expHalf := by
  have hpiftwo : gBlock
      = (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ∘ (MeasurableEquiv.piFinTwo (fun _ => ℝ)) := by
    funext w
    simp only [gBlock, Function.comp_apply, MeasurableEquiv.piFinTwo_apply]
  rw [hpiftwo, ← Measure.map_map (by fun_prop) (MeasurableEquiv.piFinTwo (fun _ => ℝ)).measurable,
    (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).map_eq,
    ← gaussian2_eq_prod, sqNorm_map_gaussian2]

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
  -- per-factor map: `map (fun w i => gBlock (w i)) (pi μ) = pi (fun i => map gBlock (μ i))`.
  have hsf : ∀ _i : Fin N,
      SigmaFinite (Measure.map gBlock (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1))) := by
    intro _i; rw [gBlock_map_pi]; infer_instance
  rw [Measure.pi_map_pi (f := fun _ : Fin N => gBlock)
    (fun _ => measurable_gBlock.aemeasurable)]
  simp only [gBlock_map_pi]

end BornVolume
