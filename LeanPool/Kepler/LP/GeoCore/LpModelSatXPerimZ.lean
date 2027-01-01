/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpModelSatXDebt (crossdiag), LpModelSatXGapDict (crossdiag), LpModelSatXPerimZ
-- (numeric core)
module

public import LeanPool.Kepler.LP.GeoCore.LpModelSatX
public import LeanPool.Kepler.Text.Local.TameLp.ConvexLocalAssembly

/-! ### Section: `LpModelSatXDebt` (live `crossdiag` subset) -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.ModelX.Debt

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX

/-- HOL `crossdiag_list` conclusion at the row's atoms. -/
def CrossdiagListCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
    + azimDart ctx.V ctx.E
        (ctx.g (ctx.gdata.nextDart (GraphData.oppDart (dk ctx.gdata 3 i))))
    - 0.4 * (y1Fan (ctx.g (dk ctx.gdata 3 i)) - 2)
    + 0.49688 * (y2Fan (ctx.g (ctx.gdata.nextDart (GraphData.oppDart (dk ctx.gdata 3 i))))
        + y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
        + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
        + y6Fan (ctx.g (ctx.gdata.nextDart (GraphData.oppDart (dk ctx.gdata 3 i)))) - 8)
    - (y4Fan ctx.V ctx.E (ctx.g (ctx.gdata.prevDart (dk ctx.gdata 3 i))) - sqrt8)

/-- **`crossdiag` template**: the list statement's conclusion implies the row. -/
theorem mSatRX_crossdiag_of_core (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hcore : CrossdiagListCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .crossdiag i) := by
  let _ := hi
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  unfold CrossdiagListCore at hcore
  rw [hs8] at hcore
  unpack_row
  norm_num
  linarith

end Kepler.Text.LP.GeoCore.ModelX.Debt
end

/-! ### Section: `LpModelSatXGapDict` (live `crossdiag` subset) -/
section
namespace Kepler.Text.LP.GeoCore.ModelX.GapDict

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Assembly
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.Debt

/-- `e_list`/`oppDart` transport: `g (oppDart d) = (g d).2, (g d).1`. -/
theorem g_oppDart (ctx : LpGeoCtx) (d : Nat × Nat) :
    ctx.g (GraphData.oppDart d) = ((ctx.g d).2, (ctx.g d).1) := by
  unfold GraphData.oppDart
  rw [ctx.hgdec, ctx.hgdec]

/-- `oppDart` preserves the good-list dart set (`GoodList` swap field). -/
theorem oppDart_mem (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    GraphData.oppDart d ∈ listOfDarts ctx.L :=
  ctx.hL.2.2 d hd

/-- `nextDart` preserves the good-list dart set. -/
theorem nextDart_mem (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    ctx.gdata.nextDart d ∈ listOfDarts ctx.L := by
  have h : ctx.gdata.nextDart d = fList ctx.L d :=
    graphData_nextDart_eq_fList hd
  rw [h]
  exact fList_mem_darts ctx.hL.1 hd

/-- **`crossdiag` dictionary**: `g (nextDart (oppDart d)) = f (e (g d))`. -/
theorem crossdiag_d2 (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    ctx.g (ctx.gdata.nextDart (GraphData.oppDart d))
      = fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g d)) := by
  rw [ctx.g_nextDart (oppDart_mem ctx hd), g_oppDart]
  have hgd1 : ctx.g d ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hd
  have hE : eFanPairExt ctx.V ctx.E (ctx.g d) = ((ctx.g d).2, (ctx.g d).1) := by
    unfold eFanPairExt eFanPair
    rw [ite_eq_left hgd1]
  rw [hE]

/-- **`crossdiag` fan core** — the conclusion of HOL `crossdiag_fan`. -/
def CrossdiagFanCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
    + azimDart ctx.V ctx.E
        (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))
    - 0.4 * (y1Fan (ctx.g (dk ctx.gdata 3 i)) - 2)
    + 0.49688 *
        (y2Fan (fFanPairExt 0 ctx.V ctx.E
            (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))
          + y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
          + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
          + y6Fan (fFanPairExt 0 ctx.V ctx.E
              (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) - 8)
    - (y4Fan ctx.V ctx.E
        (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
          (ctx.g (dk ctx.gdata 3 i))) - sqrt8)

theorem crossdiagListCore_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hcore : CrossdiagFanCore ctx i) :
    CrossdiagListCore ctx i := by
  have hd := ctx.dk_mem_darts hi
  unfold CrossdiagFanCore at hcore
  unfold CrossdiagListCore
  rw [crossdiag_d2 ctx hd, ctx.g_prevDart hd]
  exact hcore

theorem mSatRX_crossdiag_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hcore : CrossdiagFanCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .crossdiag i) :=
  mSatRX_crossdiag_of_core ctx hi (crossdiagListCore_of_fanCore ctx hi hcore)

end Kepler.Text.LP.GeoCore.ModelX.GapDict
end

/-! ### Section: `LpModelSatXPerimZ` (numeric core) -/
section
namespace Kepler.Text.LP.GeoCore.ModelX.PerimZ

/-- **Numeric core**: four edges in `[2, 2.52]` with perimeter `≤ 8.472`
have `y6*y8 + y9*y5 < 9` (sharp: the box maximum is `8.9997`). -/
theorem perimZ_numeric_core {y5 y6 y8 y9 : ℝ}
    (h5a : (2 : ℝ) ≤ y5) (h5b : y5 ≤ 2.52)
    (h6a : (2 : ℝ) ≤ y6) (h6b : y6 ≤ 2.52)
    (h8a : (2 : ℝ) ≤ y8) (h8b : y8 ≤ 2.52)
    (h9a : (2 : ℝ) ≤ y9) (h9b : y9 ≤ 2.52)
    (hs : y5 + y6 + y8 + y9 ≤ (8.472 : ℝ)) :
    y6 * y8 + y9 * y5 < (9 : ℝ) := by
  let _ := h5b
  let _ := h6b
  let _ := h8b
  let _ := h9b
  set U := y6 + y8
  set V := y9 + y5
  have hUV_lo : (4 : ℝ) ≤ U + V - 4 := by linarith
  have hUV_hi : U + V - 4 ≤ (4.472 : ℝ) := by linarith
  have hsq_uv : (U + V - 4) ^ 2 ≤ (4.472 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith) hUV_hi
  have hprod_uv : 0 ≤ (U - 4) * (V - 4) := mul_nonneg (by linarith) (by linarith)
  have hsq1 : 0 ≤ (y6 - y8) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (y9 - y5) ^ 2 := sq_nonneg _
  have hid : 4 * (y6 * y8 + y9 * y5) =
      (U + V - 4) ^ 2 + 16 - 2 * ((U - 4) * (V - 4)) - (y6 - y8) ^ 2 - (y9 - y5) ^ 2 := by
    simp only [U, V]; ring
  linarith

end Kepler.Text.LP.GeoCore.ModelX.PerimZ
end
