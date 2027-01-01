/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GehrB
public import LeanPool.MandelbrotLocalConnectivity.ParamFacts

/-! # The top theorem without `ParamFacts.HybHol`

Compared with `mlc₄₉`: that a hybrid equivalence is holomorphic in the interior of the filled
Julia set is proved (`Gehr.hybHol`), from Gehring's theorem that the metric definition of
quasiconformality implies the analytic one (`Gehr.MQc.hasWeakFDerivOn`), and Weyl's lemma. -/

public section

open Set Filter Topology Metric Complex MeasureTheory

namespace MLC.Gehr

/--
**A hybrid equivalence is holomorphic in the interior of the filled Julia set.** Only the
continuity, the injectivity, the metric condition and the last clause of `HybVia` are used.
-/
theorem hybHol : ParamFacts.HybHol :=
  by
  rintro ψ g K y ⟨N, H, h1, h2, h3, h4, h5, -, -, -, h6⟩
  exact
    MQc.holomorphic' ⟨h1, h3, h4, h5⟩ isOpen_interior (interior_subset.trans h2)
      (ae_restrict_of_ae_restrict_of_subset interior_subset h6)

end MLC.Gehr

namespace MLC
open scoped Real
open MLC.Primitive MLC.SatFam MLC.Prim

end MLC
