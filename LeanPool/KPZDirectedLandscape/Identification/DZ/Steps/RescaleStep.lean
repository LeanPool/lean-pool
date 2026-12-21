/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Steps
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.RescaleStepField

import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.RescaleStepLaw
import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.GridComposition
import LeanPool.KPZDirectedLandscape.Identification.Existence.IsDLLaw

/-!
# DZ's "without loss of generality `s = 0`, `t = 1`" (`RescaleStepStatement`)

Dauvergne–Zhang (arXiv:2412.13032, §3.2, first paragraph) prove Proposition 3.7 on the unit
slab only. For a slab `[s, t]` put `q = (t - s)^{1/3}` and `Φ = rescaleStepField s q`, so that
`fieldAt K s t x y = q · fieldAt (Φ K) 0 1 (x / q²) (y / q²)`. The image of a pre-landscape
under `Φ` is again a pre-landscape (`isDLLaw_rescaleStepLaw`, with the transported DOV law as the
`Φ`-invariant comparison law), and the transported DOV law is `Φ`-invariant
(`map_rescaleStepField_dovFieldLaw`). The unit-slab statement for the image then gives the
statement on `[s, t]`.
-/

public section

open MeasureTheory

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport KPZIdentification.Existence
  PathLaws.DL.Draft

/-- A unit-slab vector of the rescaled field, scaled back, is the slab vector on `[s, t]`. -/
theorem slabVector_eq_rescaleStep {s t q : ℝ} (hst : s < t) (hq : 0 < q) (hq3 : q ^ 3 = t - s)
    {k : ℕ} (x y : Fin k → ℝ) :
    (fun K : Field => fun i => fieldAt K s t hst (x i) (y i)) =
      (fun v : Fin k → ℝ => fun i => q * v i) ∘
        (fun K : Field => fun i => fieldAt K 0 1 zero_lt_one (x i / q ^ 2) (y i / q ^ 2)) ∘
          rescaleStepField s q hq := by
  have hq2 : q ^ 2 ≠ 0 := by positivity
  funext K i
  change fieldAt K s t hst (x i) (y i) =
    q * fieldAt (rescaleStepField s q hq K) 0 1 zero_lt_one (x i / q ^ 2) (y i / q ^ 2)
  rw [fieldAt_rescaleStepField, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul, mul_div_cancel₀ _ hq2,
    mul_div_cancel₀ _ hq2]
  exact fieldAt_congr (by ring) (by rw [hq3]; ring) _ _ _ _

/-- **DZ's reduction to the unit slab.** Proposition 3.7 on `[0, 1]` for every pre-landscape
gives it on every slab `[s, t]`. -/
theorem rescaleStepStatement_holds : RescaleStepStatement := by
  intro P hP hM hunit μ hμ s t hst k x y
  have hts : 0 < t - s := sub_pos.mpr hst
  set q : ℝ := (t - s) ^ ((1 : ℝ) / 3) with hqdef
  have hq : 0 < q := Real.rpow_pos_of_pos hts _
  have hq3 : q ^ 3 = t - s := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hts.le]
    norm_num
  have hν := isDLLaw_dovFieldLaw_of_marginalFact P hP hM
  have hinv := map_rescaleStepField_dovFieldLaw hP s q hq
  have h01 := hunit _ (isDLLaw_rescaleStepLaw s q hq hμ hν hinv) k (fun i => x i / q ^ 2)
    (fun i => y i / q ^ 2)
  rw [toMeasure_rescaleStepLaw] at h01
  have hΦ := measurable_rescaleStepField s q hq
  have hV : Measurable fun K : Field => fun i => fieldAt K 0 1 zero_lt_one (x i / q ^ 2)
      (y i / q ^ 2) :=
    Measurable.of_eval fun i => (continuous_eval_const _).measurable
  have hS : Measurable fun v : Fin k → ℝ => fun i => q * v i :=
    Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  rw [slabVector_eq_rescaleStep hst hq hq3 x y, ← Measure.map_map hS (hV.comp hΦ),
    ← Measure.map_map hV hΦ, h01, ← Measure.map_map hS (hV.comp hΦ),
    ← Measure.map_map hV hΦ, hinv]

end KPZIdentification.DZ

end
