/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeCommonCellTilt

/-! Equality of the selector's individual response and the original two-period stationary cell. -/
@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector.Common
open StationaryExp SpeedChange.OneSided

variable (L : ℝ) [hL : Fact (0 < L)] (d : AddCircle L →ᵇ ℝ) {ι : Type*} [Fintype ι] (i : ι)
  (b m e : ℝ) {lo : ℝ} (hl : 0 < lo) (h : ∀ x, lo ≤ d x)

theorem correlation_pullback (hd : (∫ x in 0..L, d (x : AddCircle L)) = L) (n : ℤ) :
    nativeStationaryCorrelation L d hl h b m e n =
      ∫ z,
        density L d z.1.1 *
          trajectoryCos L n
            (projectTime L d i b m e hl h z.1, z.2) ∂Blend.drawLaw ι (Fin 2) haar := by
  let _ := tilt_prob L d ι (fun x => hl.le.trans (h x)) hd
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have hm :=
    (projectTime_preserves L d i b m e hl h hd).prod (MeasurePreserving.id (expMeasure 1))
  have hw :
    Measurable
      (fun x : Horizontal × BlockNoise ι (Fin 2) => ENNReal.ofReal (density L d x.1)) :=
    ((density L d).continuous.measurable.comp measurable_fst).ennreal_ofReal
  rw [nativeStationaryCorrelation, ← hm.map_eq,
    integral_map hm.aemeasurable (measurable_trajectoryCos L n).aestronglyMeasurable, tilt,
    prod_withDensity_left hw]
  have eq :=
    integral_withDensity_eq_integral_toReal_smul (μ := Blend.drawLaw ι (Fin 2) haar) (f :=
      fun z => ENNReal.ofReal (density L d z.1.1)) (hw.comp measurable_fst)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
      (fun z => trajectoryCos L n (projectTime L d i b m e hl h z.1, z.2))
  have nn (x : Horizontal) : 0 ≤ density L d x := hl.le.trans (h _)
  simpa only [ENNReal.toReal_ofReal (nn _), smul_eq_mul] using! eq

/-- The visible drift and the drift divided by `L` in the selector coordinate. -/
def drift (L b : ℝ) : CellVector :=
  ![b, b / L]
/-- The two noise columns with visible-only noise and shared rescaled cell noise. -/
def diffusion (L m e : ℝ) : Fin 2 → CellVector :=
  ![![Real.sqrt 2 * Real.sqrt e, 0],
    ![Real.sqrt 2 * Real.sqrt m, Real.sqrt 2 * Real.sqrt m / L]]

variable (J : ι → CellVector) (σ : ι → Fin 2 → CellVector) (hj : J i = drift L b)
  (hs : σ i = diffusion L m e)

omit hL [Fintype ι] in
include hj hs in
theorem visible_path (x : BlockNoise ι (Fin 2)) (t : ℝ≥0) :
    (cellPath J σ i x).1 t 0 = (upperCellDriftedPath b m e (pair i x)).1 t 0 := by
  simp [cellPath, hj, hs, drift, diffusion, pair, upperCellDriftedPath, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, upperCellFactor]
  ring

omit [Fintype ι] in
include hj hs in
theorem hidden_path (x : BlockNoise ι (Fin 2)) (t : ℝ≥0) :
    scale L ((cellPath J σ i x).1 t 1 : SelectorCircle) =
      ((upperCellDriftedPath b m e (pair i x)).1 t 1 : AddCircle L) := by
  rw [scale, AddCircle.equivAddCircle_apply_mk]
  congr 1
  simp [cellPath, hj, hs, drift, diffusion, pair, upperCellDriftedPath, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, upperCellFactor]
  field_simp [hL.out.ne']

variable [Nonempty ι] (D : Cells ι Horizontal) (hd : D.d i = density L d)

omit [Nonempty ι] in
include hj hs hd in
theorem separate_time (x : Horizontal × BlockNoise ι (Fin 2)) (u : ℝ≥0) :
    cellTime J σ quotient continuous_quotient (D.d i) D.hl (D.hd i) i u x.1 x.2 =
      upperCellInverseTime L d hl h u (project L i b m e x) := by
  have a :=
    scaled_inverseTime (halfLinePhysicalFlow quotient continuous_quotient)
      (upperCellPhysicalFlow L) (cellDensity (D.d i)) (upperCellPathDensity L d) D.hl
      (fun z => D.hd i z.1) hl (fun z => h (upperCellHiddenStart L z)) 1
      (x.1, cellPath J σ i x.2) (project L i b m e x)
  rw [← one_mul (cellTime _ _ _ _ _ _ _ _ _ _ _)]
  refine a ?_ u
  intro t
  rw [NNReal.coe_one, one_mul, one_mul]
  change
    D.d i (x.1 + quotient ((cellPath J σ i x.2).1 t)) =
      d
        ((show AddCircle L from start L x.1 1) +
          ((upperCellDriftedPath b m e (pair i x.2)).1 t 1 : AddCircle L))
  rw [hd, start_hidden]
  change d (scale L (x.1.2 + ((cellPath J σ i x.2).1 t 1 : SelectorCircle))) = _
  rw [map_add, hidden_path L i b m e J σ hj hs]

include hj hs hd in
theorem separate_eq_stationary (hmass : (∫ x in 0..L, d (x : AddCircle L)) = L) (n : ℕ) :
    D.separate J σ quotient continuous_quotient haar 0 n i =
      nativeStationaryCorrelation L d hl h b m e (n : ℤ) := by
  rw [correlation_pullback L d i b m e hl h hmass]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change
    D.d i z.1.1 *
        Real.cos
          ((n : ℝ) *
            (cellPath J σ i z.1.2).1
              (cellTime J σ quotient continuous_quotient (D.d i) D.hl (D.hd i) i z.2.toNNReal
                z.1.1 z.1.2)
              0) =
      density L d z.1.1 *
        Real.cos
          (((n : ℤ) : ℝ) *
            (upperCellDriftedPath b m e (pair i z.1.2)).1
              (upperCellInverseTime L d hl h z.2.toNNReal (project L i b m e z.1)) 0)
  rw [separate_time L d i b m e hl h J σ hj hs D hd z.1, visible_path L i b m e J σ hj hs, hd,
    Int.cast_natCast]

end C201.AppendixB.Selector.Common
