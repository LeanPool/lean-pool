/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TrTop2
public import LeanPool.MandelbrotLocalConnectivity.LyC3

/-! # The top theorem with one hypothesis

`mlc₈₁`: the hypotheses from [Lyu99] and [DH85] (`LyuLeaves`, `LyuCodim`, `DH4`, `Lyu411`,
`Lyu53F`) are removed: near a map with class `y ∈ ∂M` the class is a hypersurface, and the
quadratic family is transverse to it; proved directly (`Ly.uniqLine`, `Lg.graphs`,
`Ly.lyu417B_graphs`, `Ly.transverseB`), without the leaves of [Lyu99].
The one hypothesis left is a part of [Dudko-Lyubich 2026, Theorem B]. -/

public section

namespace MLC

/--
**MLC, conditional on one hypothesis.** `Wr.DLSat b`: `M` is locally connected at every infinitely
renormalizable parameter all of whose small copies are, from some period on, satellite copies with
relative periods `≤ b`. ACCEPTED: a part of [Dudko-Lyubich 2026, Theorem B] (`Wr.dlSat_of_hDL`).
-/
theorem mlc₈₁ (hDL : ∀ b, Wr.DLSat b) : LocallyConnectedSpace M :=
  Bd.mlc_uniq Ly.uniqLine hDL

/-- the same from Theorem B of Dudko and Lyubich for all bounded types -/
theorem mlc_of_dudko_lyubich
    (hDL : ∀ (c : M) b, TuningData.FeigType (renPeriods c) b → LCAt c) :
    LocallyConnectedSpace M :=
  mlc₈₁ (Wr.dlSat_of_hDL hDL)

/-- the hypothesis is not only sufficient but necessary -/
theorem mlc_iff : LocallyConnectedSpace M ↔ ∀ b, Wr.DLSat b := ⟨Wr.dlSat_of_mlc, mlc₈₁⟩

end MLC
