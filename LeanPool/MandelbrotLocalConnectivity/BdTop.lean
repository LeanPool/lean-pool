/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BdG
public import LeanPool.MandelbrotLocalConnectivity.BdH
public import LeanPool.MandelbrotLocalConnectivity.LtC
public import LeanPool.MandelbrotLocalConnectivity.YzCp

/-! # `MLC` from `Ren`, `UniqLine` and `DLSat`

`Bd.mlc_three`: `MLC` from three statements. `Ren` (finitely renormalizable parameters, a part of
Yoccoz's theorem) and `Ly.UniqLine` (near a map with class in `∂M`, a class meets the lines of one
direction at most once) are proved (`Tr.ren`, `Ly.uniqLine`), `Wr.DLSat` is a part of
[Dudko-Lyubich 2026, Theorem B]. The top theorem is `mlc₈₁` (MLC/LyTop.lean).
-/

public section

namespace MLC.Bd

theorem mlc_graphs (h2 : Ren) (hG : Ly.Graphs) (hDL : ∀ b, Wr.DLSat b) : LocallyConnectedSpace M :=
  mlc_lyu Yoc.core h2 hDL (Ly.lyu417B_graphs hG) fun F => Ly.transverseB hG F.renorm F.fin F.period

end MLC.Bd
