/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
  Kepler/Assembly — Top-Level End-to-End Assembly Spine (Route B2 `StaticPeel` + `DenseCore` S7).

  Directly wires:
  1. `nonlinearInequalities : TheNonlinearInequalities` (`Kepler.Nli.Assembly.Nli`)
  2. `linearProgrammingResultsTightS7 : LinearProgrammingResultsOn tameArchiveListsS7`
     (`Kepler.LP.StaticBridge.LpNodesS7`, 576 surviving S2b graphs, 8,666 leaves)
  3. `goodListArchiveS7 : AllGoodList tameArchiveListsS7` (`Kepler.LP.StaticBridge.LpNodesS7`)
  4. `static_tame_classification_s7 : StaticTameClassification tameArchiveListsS7`
     (`Kepler.Graphs.StaticPeel.StaticCapstoneBridge`, all 4 families `Tri ∪ Quad ∪ Pent ∪ Hex S7`)
  5. `textCapstone : TextCapstone` (`Kepler.Text.Capstone`)

  into `Kepler.Assembly.the_kepler_conjecture_from_interfaces : TheKeplerConjecture`.

  Trust: 100% True Standard Three (`[propext, Classical.choice, Quot.sound]`),
  ZERO `sorryAx`, ZERO `native_decide`, ZERO legacy `JCAJYDU` / `Hypermap.Part02` /
  `TameSpine` / `Tame.Reduction` / `PlaneGraphs` / `ProdCert` / `*IsoCert` imports!
-/
module

public import LeanPool.Kepler.Statement
public import LeanPool.Kepler.Graphs.GoodList.GoodListDefs
public import LeanPool.Kepler.LP.StaticBridge.IdLists
public import LeanPool.Kepler.LP.StaticBridge.LpIneqProps
public import LeanPool.Kepler.Text.Capstone
public import LeanPool.Kepler.Graphs.StaticPeel.StaticCapstoneBridge
public import LeanPool.Kepler.LP.StaticBridge.LpNodesS7
public import LeanPool.Kepler.Nli.Assembly.Nli

/-!
# Assembly of the Kepler counting bound

This module connects the geometric reductions, tame-graph classification,
linear programming bounds, and nonlinear inequality certificates.
-/

@[expose] public section

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/-! ## 1. Named Projections of `Contravening` and `TheNonlinearInequalities` -/

theorem proj_nliContrav_Packing (V : Set V3) (hc : Contravening V) :
    Packing V := hc.1

theorem proj_nliContrav_BallAnnulus (V : Set V3) (hc : Contravening V) :
    V ⊆ ballAnnulus := hc.2.1

theorem proj_nliContrav_ScriptL (V : Set V3) (hc : Contravening V) :
    scriptL V > 12 := hc.2.2.1

theorem proj_nliContrav_ScriptLMax (V : Set V3) (hc : Contravening V) :
    ∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V :=
  hc.2.2.2.1

theorem proj_nliContrav_Card (V : Set V3) (hc : Contravening V) :
    V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 := hc.2.2.2.2.1

theorem proj_nliContrav_SurroundedESTD (V : Set V3) (hc : Contravening V) :
    ∀ v ∈ V, surroundedNode V (ESTD V) v := hc.2.2.2.2.2.1

theorem proj_nliContrav_SurroundedECTC (V : Set V3) (hc : Contravening V) :
    ∀ v ∈ V, surroundedNode V (ECTC V) v ∨ ‖v‖ = 2 := hc.2.2.2.2.2.2

theorem proj_nli_PackNonlinearNonOx3q1h (h : TheNonlinearInequalities) :
    pack_nonlinear_non_ox3q1h := h.1

theorem proj_nli_Ox3q1hP25 (h : TheNonlinearInequalities) : ox3q1hP25 := h.2.1

theorem proj_nli_LpIneqs (h : TheNonlinearInequalities) : LpIneqs := h.2.2.1

theorem proj_nli_PackIneqDefA (h : TheNonlinearInequalities) : PackIneqDefA :=
  h.2.2.2

theorem linearProgrammingResultsOf (_hnl : TheNonlinearInequalities)
    (hcert : ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ tameArchiveLists → FanHypermapIsoList V hfan L → ¬Contravening V) :
    LinearProgrammingResults :=
  fun V hfan ⟨_, _, ⟨L, hLa, hiso⟩⟩ => hcert V hfan L hLa hiso

/-! ## 2. Interface Assembly Layer -/

/-- **Interface 1 (NLI)**: All 4 active components proved in True Standard Three. -/
theorem nonlinearInequalities : TheNonlinearInequalities :=
  ⟨nliPackNonlinearNonOx3q1h, nliOx3q1h, nliLpIneqs, nliPackIneqDefA⟩

/-- Full `576`-graph S2b archive `AllGoodList` (pure kernel True Standard Three). -/
theorem goodListArchive : AllGoodList tameArchiveLists :=
  Kepler.Text.LP.DenseCore.goodListArchiveS7

/-- **Interface 2 (DenseCore S7 hLP)**: Closes all `576` surviving S2b graphs of
`tameArchiveListsS7`
in True Standard Three (`[propext, Classical.choice, Quot.sound]`). -/
theorem linearProgrammingResultsTightS7 :
    LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7 :=
  fun V hfan ⟨hlpineq, hmain, ⟨L, hLa, hiso⟩⟩ =>
    Kepler.LP.StaticBridge.lpArchiveCertificatesTightS7Static hlpineq hmain V hfan L hLa hiso

/-! ## 3. Route B2 `StaticPeel` + `DenseCore` S7 End-to-End Assembly -/

/-- **Route B2 `StaticPeel` + `DenseCore` S7 assembly theorem**: wires
`static_tame_classification_s7`, `goodListArchiveS7`, and `linearProgrammingResultsTightS7`
directly into `textCapstone`. -/
theorem assemblyS7 (hNL : TheNonlinearInequalities)
    (hLP : LinearProgrammingResultsOn Kepler.Text.LP.DenseCore.tameArchiveListsS7)
    (hTC : TextCapstone) : TheKeplerConjecture :=
  hTC Kepler.Text.LP.DenseCore.tameArchiveListsS7
    ⟨Kepler.Graphs.StaticPeel.static_tame_classification_s7,
      ⟨Kepler.Text.LP.DenseCore.goodListArchiveS7, hLP⟩, hNL⟩

/-- **Unconditional End-to-End Kepler Conjecture (`the_kepler_conjecture_from_interfaces`)**:
True Standard Three, ZERO `sorryAx`, ZERO `native_decide`, ZERO legacy `JCAJYDU`/`PlaneGraphs`. -/
theorem the_kepler_conjecture_from_interfaces : TheKeplerConjecture :=
  assemblyS7 nonlinearInequalities linearProgrammingResultsTightS7 textCapstone

end Kepler.Assembly

end
