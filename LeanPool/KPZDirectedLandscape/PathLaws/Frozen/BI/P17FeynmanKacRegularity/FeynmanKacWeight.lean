/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P17FeynmanKacRegularity.SmoothFeynmanKacData
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P1VectorFiltration.BrownianVectorEval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.OccupationTimeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Feynman kac weight -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The exponential of the terminal log weight and the accumulated potential along the path. -/
noncomputable def feynmanKacWeight {ι : Type*} [Fintype ι]
    (D : SmoothFeynmanKacData ι) (q : ℝ≥0) (x : EuclideanSpace ℝ ι)
    (w : ι → C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp ((∫ u : Iic q, D.potential (x + brownianVectorEval u.val w)
    ∂occupationTimeMeasure q) + D.terminalLog (x + brownianVectorEval q w))

end PathLaws

end
