/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TrH
public import LeanPool.MandelbrotLocalConnectivity.YzCp
public import LeanPool.MandelbrotLocalConnectivity.PbTop
public import LeanPool.MandelbrotLocalConnectivity.BdTop
public import LeanPool.MandelbrotLocalConnectivity.LgD
public import LeanPool.MandelbrotLocalConnectivity.LyB4

/-! # The top theorem without the theorem of Yoccoz

`mlc₈₀`: the citation `Lit.YocCite` ([Hub93, Theorem III]) is removed. What is proved of Yoccoz's
theorem: `M` is locally connected at every parameter that is not infinitely renormalizable, except
possibly at countably many (parabolic and Misiurewicz) parameters; these are covered by
`Bd.lcAt_of_countable` at the end.
-/

public section

namespace MLC
open MLC.HC MLC.Tun

/--
What is left when [Lyu99] is replaced by the direct proof at `∂M`: `Ly.UniqLine`, which is proved
(`Ly.uniqLine`), and the citation `Wr.DLSat`.
-/
theorem Bd.mlc_uniq (hU : Ly.UniqLine) (hDL : ∀ b, Wr.DLSat b) : LocallyConnectedSpace M :=
  have hG := Lg.graphs Ly.mating hU
  have O :=
    Bd.out₁_of Tn.dht (Ly.lyu417B_graphs hG) fun F =>
      Ly.transverseB hG F.renorm F.fin F.period
  Bd.mlc_graphs (Tr.ren Tn.dht O) hG hDL

end MLC
