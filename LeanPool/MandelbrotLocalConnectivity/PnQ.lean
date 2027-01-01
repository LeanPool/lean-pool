/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PnP
public import LeanPool.MandelbrotLocalConnectivity.PnJ
public import LeanPool.MandelbrotLocalConnectivity.NcZ

/-!
# `MarkS` for every base

`notes-review/AL-blueprint-B.md`, T14; `AL-blueprint-A.md`, B7 and B9.

* `marks_all`: **every `Stage` has markings**, in the form `Nc.MarkS` that `Nc.al_all` takes; for
  all `J`, also `J = 0`.
* `Marks.metrics`, `Marks.lift`: the theorems `star_metrics` and `star_lift` for the markings of
  `Marks`, so to every `Stage` (`stage_marks`); the other hypotheses are on the canonical
  rectangles only.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory

namespace MLC.Pn
open MLC.StarRot MLC.Prim MLC.Funnel MLC.Surf MLC.CanonProof MLC.Nc MLC.Tw MLC.Fl MLC.Wd
  MLC.Rg MLC.FinOrb
open MLC.Tun (Kn)

theorem marks_all : MarkS fun _ => True :=
  fun b c n t t' ρ y H J l p _ U C L Y pr fs is _ S =>
  by
  obtain ⟨d, N, n', s, s', σ, v, q, _, θ, Θs, -, rfl, M⟩ := stage_marks H S
  refine
    ⟨d, n', s, s', σ, v, l - (J - 1), q, ‹_›, _, θ, Θs, M.lvs, by have := M.two_le; omega,
      M.per, M.top, M.nest, M.bdd, M.pair 0, M.mrk, M.tm, M.fill_sub, M.maps, ?_⟩
  rintro z ⟨i, rfl⟩ j hj
  exact M.adj i j hj

end MLC.Pn
