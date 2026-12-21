/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Capstone
public import LeanPool.Kepler.Graphs.StaticPeel.AllClassification
public import LeanPool.Kepler.Graphs.StaticPeel.Tight.AzimTauBridge

/-!
# Static Capstone Bridge

Kepler 2.0 Route B2 + Wave 3B (`B7`) Unified `StaticPeel` → `Assembly` / `DenseCore` Capstone Bridge
  (`Kepler.Graphs.StaticPeel.StaticCapstoneBridge`).

  Directly wires:
  - `Kepler.Text.Tame.Tight.contravening_staticTame_and_s7` (unified `StaticTamePlanarHypermap`
    + S7 uniform-floor witness, ZERO `KcblrqcIneqDef`, ZERO `TameLp.TamePlanarHypermap`,
    ZERO `TameLp.MQMSMAB'`)
  - `Kepler.Text.Tame.Static.tamePlanarS7_to_staticFgraph` + `static_tame_classification_all_fgraph`
    (all 4 families `Tri ∪ Quad ∪ Pent ∪ Hex S7`, pure-kernel Iso-DAG)
  - `Kepler.Text.LP.DenseCore.tameTightS7_fgraph_iso_mem_s7` (pure `fgraph`-level S7 filter)
  directly into `Kepler.Assembly.StaticTameClassification
  Kepler.Text.LP.DenseCore.tameArchiveListsS7`
  and `Kepler.Assembly.textCapstone`.

  True Standard Three: `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/

@[expose] public section


attribute [-instance] Kepler.Text.dartDecEq2 Kepler.Text.dartDecEq3

namespace Kepler.Graphs.StaticPeel

open Classical
open Kepler.Geom Kepler.Text Kepler.Text.Fan
open Kepler.Assembly (ESTD Contravening LpIneqs
  HypermapIso IsHypermapOfList StaticTameClassification)
open Kepler.Graphs (fgraph inIso)
open Kepler.Text.Tame.Static
open Kepler.Text.Tame.Tight
open Kepler.Text.LP.DenseCore (tameArchiveListsS7)

/-! ## §1 `IsHypermapOfList L (HL L hL)` & Instance Transport -/

/-- `HL L hL` (`hypermapOfListStatic L hL`) satisfies `Kepler.Assembly.IsHypermapOfList L`. -/
theorem isHypermapOfList_HL (L : fgraph ℕ) (hL : Kepler.Assembly.GoodList L) :
    IsHypermapOfList L (HL L hL) where
  darts_eq := by
    ext d
    simp only [Finset.mem_coe, Set.mem_ofPred_eq]
    exact mem_darts_HL_iff hL
  edgeMap_eq := fun d hd => edgeMap_HL hL ((mem_darts_HL_iff hL).mp hd)
  nodeMap_eq := fun d hd => nodeMap_HL hL ((mem_darts_HL_iff hL).mp hd)
  faceMap_eq := fun d hd => faceMap_HL hL ((mem_darts_HL_iff hL).mp hd)

/-- Transport `(kcH V hfan).Iso H'` (over `dartDecEq3`) to
`HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) H'` (over `instDecidableEqProd`). -/
theorem kcH_iso_to_fanHypermapIso
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) {H' : Hypermap (ℕ × ℕ)}
    (hiso : @Hypermap.Iso (V3 × V3) Kepler.Text.dartDecEq3 (ℕ × ℕ) _ (kcH V hfan) H') :
    HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) H' := by
  obtain ⟨f, hbij, hcomm⟩ := hiso
  have hdarts_tl : (↑(@Hypermap.darts (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfan)) : Set (V3 ×
    V3)) =
      ↑(hypermapOfFan 0 V (ESTD V) hfan).darts :=
    congrArg SetLike.coe (@TameLp.dartsTl_eq V (ESTD V) hfan)
  have hedge_tl := @TameLp.edgeMapTl_eq V (ESTD V) hfan
  have hnode_tl := @TameLp.nodeMapTl_eq V (ESTD V) hfan
  have hface_tl := @TameLp.faceMapTl_eq V (ESTD V) hfan
  refine ⟨f, hdarts_tl ▸ hbij, fun x hx => ?_⟩
  have hx_tl : x ∈ @Hypermap.darts (V3 × V3) Kepler.Text.dartDecEq3 (kcH V hfan) := by
    have hxS : x ∈ (↑(hypermapOfFan 0 V (ESTD V) hfan).darts : Set (V3 × V3)) := hx
    rw [← hdarts_tl] at hxS; exact hxS
  have hc := hcomm x hx_tl
  refine ⟨?_, ?_, ?_⟩
  · exact hc.1.trans (congrArg f (congrFun (congrArg DFunLike.coe hedge_tl) x))
  · exact hc.2.1.trans (congrArg f (congrArg DFunLike.coe hnode_tl |> congrFun <| x))
  · exact hc.2.2.trans (congrArg f (congrFun (congrArg DFunLike.coe hface_tl) x))

/-! ## §2 Master Route B2 + `B7` `StaticPeel` S7 Tame-Classification Theorem -/

/-- Direct `fgraph`-level S7 classification corollary for any contravening fan. -/
theorem contravening_staticFgraph_s7
    (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∃ (L : fgraph ℕ) (hL : Kepler.Assembly.GoodList L),
      IsHypermapOfList L (HL L hL) ∧
      HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) (HL L hL) ∧
      Kepler.Graphs.StaticCert.tameTightS7_fgraph L ∧
      inIso L {y | y ∈ tameArchiveListsS7} := by
  let : DecidableEq (V3 × V3) := Kepler.Text.dartDecEq3
  obtain ⟨hstp, hS7⟩ := contravening_staticTame_and_s7_tau V hfan hc hlpineq hmain
  have hmax6 : ∀ x ∈ (kcH V hfan).darts, ((kcH V hfan).face x).ncard ≤ 6 :=
    fun x hx => (hstp.2.2.2.2.2.2.1 x hx).2
  obtain ⟨L, hL, hUniq, hGN, hisoKc, hRest, htameL, _⟩ :=
    tamePlanarS7_to_staticFgraph hstp ⟨_, hS7⟩ (maxFace := 6) hmax6
  obtain ⟨W⟩ := azimTauWitness_of_contravening V hfan hc hlpineq hmain hstp hS7 hUniq hGN hisoKc
  have hinS7 : inIso L {y | y ∈ tameArchiveListsS7} :=
    static_tame_classification_all_fgraph hUniq hGN hRest htameL W
  exact ⟨L, hL, isHypermapOfList_HL L hL, kcH_iso_to_fanHypermapIso V hfan hisoKc, htameL, hinS7⟩

/-- **Route B2 + `B7` End-to-End S7 Tame Classification (`static_tame_classification_s7`)**:
Directly maps any contravening fan `(V, ESTD V)` to a `GoodList` static `fgraph ℕ` `L`
with `IsHypermapOfList L (HL L hL)`, `HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) (HL L hL)`,
and `inIso L {y | y ∈ tameArchiveListsS7}` — ZERO `KcblrqcIneqDef`, ZERO `TameLp.MQMSMAB'`! -/
theorem static_tame_classification_s7 : StaticTameClassification tameArchiveListsS7 := by
  intro V hfanV hcV hlpineq hmain
  obtain ⟨L, hL, hisoList, hisoFan, _, hinS7⟩ :=
    contravening_staticFgraph_s7 V hfanV hcV hlpineq hmain
  exact ⟨L, hL, HL L hL, hisoList, hisoFan, hinS7⟩

end Kepler.Graphs.StaticPeel
