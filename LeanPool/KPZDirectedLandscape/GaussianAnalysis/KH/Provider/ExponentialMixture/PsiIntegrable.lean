/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.KH.ExponentialMixture.Theta
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.Real
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.RealAux

/-! # Psi integrable -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff

namespace GaussianAnalysis

/-- The literal integrand defining `Ψ^ε` is integrable;
Z, `eq:mollification`. This routine fact keeps the definition sorry-free. -/
theorem psi_integrable_provider (φ : RealMollifier) (ε : {r : ℝ // 0 < r}) (r : ℝ) :
    Integrable (fun z => theta φ ε (r - z) * φ.rescale ε z) := by
  obtain ⟨hs, he, hn, ht, hi, hm⟩ := φ.rescale_properties_provider ε
  have htheta : Continuous (theta φ ε) :=
    (even_probability_primitive hs he hn hi hm).2.1.continuous
  have hc : HasCompactSupport (φ.rescale ε) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure ht
  have hf : Continuous (fun z => theta φ ε (r - z) * φ.rescale ε z) :=
    (htheta.comp (continuous_const.sub continuous_id)).mul hs.continuous
  exact hf.integrable_of_hasCompactSupport hc.mul_left

end GaussianAnalysis
