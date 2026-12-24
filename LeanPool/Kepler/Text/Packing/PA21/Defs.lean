/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: Defs, GrkCell3
module

public import LeanPool.Kepler.Nli.Kernels.TextBridges.IneqClosureDefs
public import LeanPool.Kepler.Text.Packing.MarchalCells.GammaXBounds
public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import LeanPool.Kepler.Text.Packing.Tskajxy.Cell3Gamma
public import LeanPool.Kepler.Text.Trig.SphereKit

/-! ## Sphere.hl toolkit (atn2-merge, docs/atn2-merge-plan.md §5.3)

The verbatim hub-lane kit copy (`atn2`/`deltaXf`/`deltaX4f`/`dihXf`/`dihY`/
`solY`/`volXf`/`volY`/`vol3r`/`vol3f`/`gamma3f` and the duplicate
`HJKDESR1a_1cell`) is gone: the canonical numeric kit is
`Kepler.Text.SphereKit` — which declares it in this same `Kepler.Text`
namespace, so the plain names keep resolving — and the vol/gamma family plus
`HJKDESR1a_1cell` come from the hub PackingAuto20, imported above. -/

@[expose] public section

/-! ### Section: `Defs` -/
section
namespace Kepler.Text

open Kepler.Geom Set
open scoped Matrix

/-- HOL `gamma2_x_div_azim_v2` (TSKAJXY3.hl:2065-2068, the file's single
`new_definition`; placed here because `GRKIBMP_concl` below mentions it). -/
noncomputable def gamma2DivAzimuthAtSquaredLength (m x : ℝ) : ℝ :=
  (8 - x) * Real.sqrt x / 24 -
    (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt x / Real.sqrt 8) -
      (8 * mm2 / Real.pi) * m * lfun (Real.sqrt x / 2))

/-! ## Upstream definitional payload (bodies absent from local sources) -/

-- HOL `bis` (sphere.hl:360): already public in Kepler.Text.PackingAuto5.lean:65.

/--
HOL `eta_y` (sphere.hl:131-135): `eta_x` at squared lengths, i.e.
`sqrt(x1*x2*x3/ups_x …)` (True Entity = `IneqClosureDefs.etaY`, Single Source).
-/
noncomputable def etaAtEdgeLengths (y4 y5 y6 : ℝ) : ℝ := etaY y4 y5 y6

/-- HOL `h0cut` (Merge_ineq.hl).  Reconstruction: the unique `if`-body
with `lmfun x = h0cut (2 * x) * lfun x` (the upstream `lmfun_h0cut` used
inside GAMMAX_GAMMA2_X): for `x <= 2 * h0` the factor is `1`, else `0`. -/
noncomputable def h0cut (x : ℝ) : ℝ := if x ≤ 2 * h0 then 1 else 0

/-! ## Merge_ineq bank: the 19 TSKAJXY consumption slices (MERGE-INEQ
wave 0, docs/merge-ineq-channel.md §2.2)

HOL `pack_nonlinear_non_ox3q1h` (merge_ineq.hl:118-122) is the
conjunction of the 81-entry `packing_ineq_data` filter over the Ineq
database (`IdLists.lean:43-126 packNonlinearNonOx3q1hIds`).  Per charter
§2.0 route A' the bank is re-bodied here as: the 19 entries consumed by
TSKAJXY (`tsk_required_ineq`, TSKAJXY3.hl:2240-2249 = `cell3_hyp`
(merge_ineq.hl:3490-3495) @ `tsk_hyp` (:1370-1377) @ GRKIBMP (:3795)),
materialized verbatim in arrow form (HOL `Sphere.ineq` boxes unfolded;
charter §6.2), plus one honest 62-entry rest leaf.  Entry naming:
`bank_` + the idv string whitespace-squeezed; each docstring carries the
HOL idv and its ineq.hl registration line.  Conjunction order = the
consumer groups, not the HOL prepend order — registered reconciliation
(charter §4.3 item 8). -/

/-- HOL `eulerA_x` (sphere.hl:830-833): verbatim the let-bound `a` of
`sol_euler_x_div_sqrtdelta` (IneqClosureDefs.solEulerXDivSqrtdelta,
with `sqrt(x1*x2*x3)` split into the three-factor product of eulerA_x). -/
noncomputable def eulerAX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 +
    Real.sqrt x1 * (x2 + x3 - x4) / 2 +
    Real.sqrt x2 * (x1 + x3 - x5) / 2 +
    Real.sqrt x3 * (x1 + x2 - x6) / 2

/-- HOL `gamma2_x1_div_a_v2` (nonlin_def.hl:346-347):
`promote1_to_6 (gamma2_x_div_azim_v2 m)`, the six-variable lift. -/
noncomputable def gamma2x1DivAV2 (m : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 _x2 _x3 _x4 _x5 _x6 => gamma2DivAzimuthAtSquaredLength m x1

/-- HOL ineq entry `QZECFIC wt0` (ineq.hl:1372).  Box
[1,1]³×[2.01,2hmin]×[2,2hmin]². -/
def bankQZECFICwt0 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2.01 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 < yOfX (gamma3fXDivSqrtdelta 1 1 1) y1 y2 y3 y4 y5 y6

/-- HOL ineq entry `QZECFIC wt0 corner` (ineq.hl:1389).  Box
[1,1]³×[2,2.01]³. -/
def bankQZECFICwt0corner : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2 ≤ y4 → y4 ≤ 2.01 → 2 ≤ y5 → y5 ≤ 2.01 → 2 ≤ y6 → y6 ≤ 2.01 →
    0 ≤ yOfX (gamma3fXDivSqrtdelta 1 1 1) y1 y2 y3 y4 y5 y6

/-- HOL ineq entry `QZECFIC wt0 sqrt8` (ineq.hl:1406).  Box
[1,1]³×[2hplus,√8]×[2,2hmin]×[2,2hmin]. -/
def bankQZECFICwt0sqrt8 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 < yOfX (gamma3fXDivSqrtdelta 0 1 1) y1 y2 y3 y4 y5 y6 ∨
      etaAtEdgeLengths y4 y5 y6 ^ 2 > 2

/-- HOL ineq entry `QZECFIC wt1` (ineq.hl:1425).  Box
[√2,√2]³×[2hmin,2hplus]×[2,2hmin]×[2,2hmin]. -/
def bankQZECFICwt1 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Real.sqrt 2 ≤ y1 → y1 ≤ Real.sqrt 2 →
    Real.sqrt 2 ≤ y2 → y2 ≤ Real.sqrt 2 → Real.sqrt 2 ≤ y3 → y3 ≤ Real.sqrt 2 →
    2 * hminus ≤ y4 → y4 ≤ 2 * hplus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    yOfX (gamma3fXDivSqrtdelta (h0cut y4) 1 1) y1 y2 y3 y4 y5 y6 >
        0.008 * yOfX dih4XDivSqrtdeltaPosbranch y1 y2 y3 y4 y5 y6 ∨
      etaAtEdgeLengths y4 y5 y6 ^ 2 > 2

/-- HOL ineq entry `QZECFIC wt2 A` (ineq.hl:1443).  Box
[√2,√2]³×[2hmin,√8]×[2hmin,√8]×[2,2hmin]. -/
def bankQZECFICwt2A : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Real.sqrt 2 ≤ y1 → y1 ≤ Real.sqrt 2 →
    Real.sqrt 2 ≤ y2 → y2 ≤ Real.sqrt 2 → Real.sqrt 2 ≤ y3 → y3 ≤ Real.sqrt 2 →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 * hminus ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1) y1 y2 y3 y4 y5 y6 / 2 >
        0.008 * yOfX dih4XDivSqrtdeltaPosbranch y1 y2 y3 y4 y5 y6 ∨
      etaAtEdgeLengths y4 y5 y6 ^ 2 > 2

/-- HOL ineq entry `CIHTIUM` (ineq.hl:1462).  Box [1,1]³×[2hmin,√8]³. -/
def bankCIHTIUM : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 * hminus ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 * hminus ≤ y6 → y6 ≤ Real.sqrt 8 →
    etaAtEdgeLengths y4 y5 y6 ^ 2 > 2

/-- HOL ineq entry `TSKAJXY-GXSABWC DIV` (ineq.hl:359).  x-space entry
(variables are squared lengths).  Box
[2.8²,8]×[4,2.01²]×[4,2.01²]×[2.8²,8]×[4,2.01²]×[4,2.01²]. -/
def bankTSKAJXYGXSA : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, (2.8 : ℝ) ^ 2 ≤ x1 → x1 ≤ 8 →
    4 ≤ x2 → x2 ≤ 2.01 ^ 2 → 4 ≤ x3 → x3 ≤ 2.01 ^ 2 →
    (2.8 : ℝ) ^ 2 ≤ x4 → x4 ≤ 8 → 4 ≤ x5 → x5 ≤ 2.01 ^ 2 →
    4 ≤ x6 → x6 ≤ 2.01 ^ 2 →
    1 / 12 - (2 * mm1 / Real.pi) *
        (solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6) +
      (8 * mm2 / Real.pi) *
        (ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6) ≥ 0 ∨
      deltaX x1 x2 x3 x4 x5 x6 < 0
-- SF-51 (2026-10-24): inner-parenthesis sign restored to HOL ineq.hl:359
-- `1/12 - ((2 mm1/π)·Σsol - (8 mm2/π)·Σldih)`; the earlier transcription dropped the
-- parenthesis (`1/12 - X - Y`), a strictly stronger leaf the HOL certificate does not
-- prove and inconsistent with the `+` sign in `gamma4fgcy_div_sqrtdelta` (merge_ineq.hl:1160).

/-- HOL ineq entry `TSKAJXY-delta_x4` (ineq.hl:341).  x-space entry.  Box
[4,2.01²]×[4,2.01²]×[2.8²,8]×[4,2.01²]×[4,2.01²]×[2.8²,8]. -/
def bankTSKAJXYdx4 : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, 4 ≤ x1 → x1 ≤ 2.01 ^ 2 → 4 ≤ x2 → x2 ≤ 2.01 ^ 2 →
    (2.8 : ℝ) ^ 2 ≤ x3 → x3 ≤ 8 → 4 ≤ x4 → x4 ≤ 2.01 ^ 2 →
    4 ≤ x5 → x5 ≤ 2.01 ^ 2 → (2.8 : ℝ) ^ 2 ≤ x6 → x6 ≤ 8 →
    0 < deltaX4 x1 x2 x3 x4 x5 x6

/-- HOL ineq entry `TSKAJXY-eulerA` (ineq.hl:324).  x-space entry.  Box
[2.8²,8]×[4,2.01²]×[4,2.01²]×[2.8²,8]×[4,2.01²]×[4,2.01²]. -/
def bankTSKAJXYeulerA : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, (2.8 : ℝ) ^ 2 ≤ x1 → x1 ≤ 8 →
    4 ≤ x2 → x2 ≤ 2.01 ^ 2 → 4 ≤ x3 → x3 ≤ 2.01 ^ 2 →
    (2.8 : ℝ) ^ 2 ≤ x4 → x4 ≤ 8 → 4 ≤ x5 → x5 ≤ 2.01 ^ 2 →
    4 ≤ x6 → x6 ≤ 2.01 ^ 2 →
    0 < eulerAX x1 x2 x3 x4 x5 x6

/-- HOL ineq entry `TSKAJXY-XLLIPLS` (ineq.hl:304).  Box
[2hplus,√8]×[2,2.01]×[2,2.01]×[2hplus,2.8]×[2,2.01]×[2,2.01]. -/
def bankTSKAJXYXLLIPLS : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2 ≤ y2 → y2 ≤ 2.01 → 2 ≤ y3 → y3 ≤ 2.01 →
    2 * hplus ≤ y4 → y4 ≤ 2.8 → 2 ≤ y5 → y5 ≤ 2.01 → 2 ≤ y6 → y6 ≤ 2.01 →
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

/-- HOL ineq entry `TSKAJXY-WKGUESB sym` (ineq.hl:281).  Box
[2hplus,√8]×[2.01,2hmin]×[2,2hmin]×[2hplus,√8]×[2,2hmin]×[2,2hmin]. -/
def bankTSKAJXYWKGUESBsym : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2.01 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ∨
      y2 < y3 ∨ y2 < y5 ∨ y2 < y6 ∨ y1 < y4

/-- HOL ineq entry `TSKAJXY-IYOUOBF sharp v2` (ineq.hl:242).  Box
[2hplus,√8]×[2,2.001]×[2,2.001]×[2,2hmin]×[2,2.001]×[2,2.001]. -/
def bankTSKAJXYIYOUOBFsharpv2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2 ≤ y2 → y2 ≤ 2.001 → 2 ≤ y3 → y3 ≤ 2.001 → 2 ≤ y4 → y4 ≤ 2 * hminus →
    2 ≤ y5 → y5 ≤ 2.001 → 2 ≤ y6 → y6 ≤ 2.001 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

/-- HOL ineq entry `TSKAJXY-IYOUOBF sym` (ineq.hl:223).  Box
[2hplus,√8]×[2.001,2hmin]×[2,2hmin]×[2,2hmin]×[2,2hmin]×[2,2hmin]. -/
def bankTSKAJXYIYOUOBFsym : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2.001 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ∨ y2 < y3 ∨ y2 < y5 ∨ y2 < y6

/-- HOL ineq entry `TSKAJXY-RIBCYXU sym` (ineq.hl:183).  Box
[2.001,2hmin]×[2,2hmin]⁵. -/
def bankTSKAJXYRIBCYXUsym : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2.001 ≤ y1 → y1 ≤ 2 * hminus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ∨
      y1 < y2 ∨ y1 < y3 ∨ y1 < y4 ∨ y1 < y5 ∨ y1 < y6 ∨
      y2 < y3 ∨ y2 < y5 ∨ y2 < y6

/-- HOL ineq entry `TSKAJXY-RIBCYXU sharp` (ineq.hl:165).  Box
[2,2.001]⁶. -/
def bankTSKAJXYRIBCYXUsharp : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 ≤ y1 → y1 ≤ 2.001 → 2 ≤ y2 → y2 ≤ 2.001 →
    2 ≤ y3 → y3 ≤ 2.001 → 2 ≤ y4 → y4 ≤ 2.001 → 2 ≤ y5 → y5 ≤ 2.001 →
    2 ≤ y6 → y6 ≤ 2.001 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

/-- HOL ineq entry `TSKAJXY-TADIAMB` (ineq.hl:127).  Box
[2hplus,√8]×[2hplus,√8]×[2,√8]⁴. -/
def bankTSKAJXYTADIAMB : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2 * hplus ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    2 < yOfX rad2X y1 y2 y3 y4 y5 y6

/-- HOL ineq entry `GRKIBMP A V2` (ineq.hl:1520).  Box
[2,2hplus]×[1,1]⁵. -/
def bankGRKIBMPAV2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 ≤ y1 → y1 ≤ 2 * hplus → 1 ≤ y2 → y2 ≤ 1 →
    1 ≤ y3 → y3 ≤ 1 → 1 ≤ y4 → y4 ≤ 1 → 1 ≤ y5 → y5 ≤ 1 → 1 ≤ y6 → y6 ≤ 1 →
    0.008 < yOfX (gamma2x1DivAV2 (h0cut y1)) y1 y2 y3 y4 y5 y6

-- RESOLVED (GRKIBMP A V2 hand-proof lane, 2026-10-12): the entry is proved
-- analytically below as `bank_GRKIBMPAV2_proof` — no certificate data needed.
-- Route (scout §2.2): h0cut split at 2*h0; m=1 arm linear-lfun with the
-- sharpened seed `arccos(1/3) ≤ 1231/1000` (two-sided `mm1` enclosure); m=0
-- arm reuses the B V2 factored kernel (`p21_av2_grk_factor`).  Assembly:
-- `nliGrkBank := ⟨bank_GRKIBMPAV2_proof, bank_GRKIBMPBV2_proof⟩` closes the
-- grk slice (the old "needs ε-margin/weak encoding" note is obsolete).

/-- HOL ineq entry `GRKIBMP B V2` (ineq.hl:1537).  Box
[2hplus,√8]×[1,1]⁵. -/
def bankGRKIBMPBV2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 → 1 ≤ y4 → y4 ≤ 1 →
    1 ≤ y5 → y5 ≤ 1 → 1 ≤ y6 → y6 ≤ 1 →
    0 ≤ yOfX (gamma2x1DivAV2 0) y1 y2 y3 y4 y5 y6

/-- HOL `cell3_hyp` (merge_ineq.hl:3490-3495). -/
def cell3Bank : Prop :=
  bankQZECFICwt0 ∧ bankQZECFICwt0corner ∧ bankQZECFICwt0sqrt8 ∧
    bankQZECFICwt1 ∧ bankQZECFICwt2A ∧ bankCIHTIUM

/-- HOL `tsk_hyp` (merge_ineq.hl:1370-1377, string order). -/
def tskBank : Prop :=
  bankTSKAJXYGXSA ∧ bankTSKAJXYIYOUOBFsharpv2 ∧ bankTSKAJXYIYOUOBFsym ∧
    bankTSKAJXYRIBCYXUsharp ∧ bankTSKAJXYRIBCYXUsym ∧ bankTSKAJXYTADIAMB ∧
    bankTSKAJXYWKGUESBsym ∧ bankTSKAJXYXLLIPLS ∧ bankTSKAJXYdx4 ∧
    bankTSKAJXYeulerA

/-- HOL bank entries `GRKIBMP A V2` ∧ `GRKIBMP B V2`
(`add_hyp` order, merge_ineq.hl:3795). -/
def grkBank : Prop := bankGRKIBMPAV2 ∧ bankGRKIBMPBV2

/-! ## Remaining 62 Entries of the 81-Entry `packNonlinearNonOx3q1hIds` Registry

Explicit box-inequality definitions (40 literal entries from `ineq.hl` plus
22 generated entries: 16 `ZTGIJCF4` and 6 `QITNPEA1`) in arrow form matching
the 19-entry consumer slice of `pack_nonlinear_non_ox3q1h`. -/

/-- HOL ineq entry `6096597438 b` (ineq.hl:1661).  Box [3,64]×[1,1]⁵. -/
def bank6096597438b : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, 3 ≤ x1 → x1 ≤ 64 → 1 ≤ x2 → x2 ≤ 1 → 1 ≤ x3 → x3 ≤ 1 →
    1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asn797k x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x1 + 0.506 * lfun 1 + 1

/--
HOL ineq entry `6096597438 a` (ineq.hl:1650). Box [1] (single variant `h`).
-/
def bank6096597438a : Prop :=
  ∀ h : ℝ, 1 ≤ h → h ≤ 1 → 0.591 - 0.0331 * 64 + 0.506 * lfun 1 + 1 < 0

/-- HOL ineq entry `1965189142 a` (ineq.hl:1598).  Box
[1.0,1.26]×[3,34]×[1,1]⁴. -/
def bank1965189142a : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 3 ≤ x2 → x2 ≤ 34 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asnFnhk x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x2 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6

/--
HOL ineq entry `1965189142 34` (ineq.hl:1587).  Box [1.0,1.26]×[1,1]⁵.
The G4 certificate is in the library (`Kepler.Interval.Cases.C1965189142x34`), glued to the
still-to-work cable wave.
-/
def bank1965189142x34 : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 1 ≤ x2 → x2 ≤ 1 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    0.591 - 0.0331 * 34 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6 < 0

/-- HOL ineq entry `JSPEVYT` (ineq.hl:1495).  Box
[1,1]³×[2hmin,√8]²×[2,√8]. -/
def bankJSPEVYT : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 * hminus ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    etaAtEdgeLengths y4 y5 y6 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `IXPOTPA` (ineq.hl:1265).  Box
[2hmin,2hplus]×[2,2hmin]²×[√8,4hmin]×[2,2hmin]². -/
def bankIXPOTPA : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    Real.sqrt 8 ≤ y4 → y4 ≤ 4 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    deltaY y1 y2 y3 y4 y5 y6 < 0 ∨ delta4Y y1 y2 y3 y4 y5 y6 > 0 ∨
      4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 <
        3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 ∨
      4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 >
        6.45 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 ∨
      etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨ etaAtEdgeLengths y1 y3 y5 ^ 2 > 1.34 ^ 2 ∨
      yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 > 3 * 0.0057

/-- HOL ineq entry `TXQTPVC` (ineq.hl:1241).  Box
[2hmin,2hplus]×[2,2hmin]²×[2,√8]×[2,2hmin]². -/
def bankTXQTPVC : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 > 3 * 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 ∨ dihY y1 y2 y3 y4 y5 y6 > 2.089 ∨
      dihY y1 y2 y3 y4 y5 y6 < 1.946 ∨
      etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨ etaAtEdgeLengths y1 y3 y5 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `PEMKWKU` (ineq.hl:1169).  Box
[2hmin,2hplus]×[2,√8]×[2,2hmin]×[2,√8]×[2,2hmin]×[2,√8]. -/
def bankPEMKWU : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 ∨ dihY y1 y2 y3 y4 y5 y6 > 1.074 ∨
      etaAtEdgeLengths y1 y2 y6 ^ 2 > 2 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 < 1.34 ^ 2 ∨
      etaAtEdgeLengths y1 y3 y5 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `TEWNSCJ` (ineq.hl:1146).  Box
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]². -/
def bankTEWNSCJ : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 ∨
      etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨ etaAtEdgeLengths y1 y3 y5 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `QITNPEA  5400790175 b` (ineq.hl:1121).  Box
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]². -/
def bankQITNPEA5400790175b : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb +
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2

/--
HOL ineq entry `QITNPEA  5400790175 a` (ineq.hl:1103).
-/
def bankQITNPEA5400790175a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 < 1.34 ^ 2

/--
HOL ineq entry `QITNPEA 3848804089` (ineq.hl:1059).  Box
[2hmin, 2hplus] x [2,2hmin]5 (y4 limits [2,2hmin]).
-/
def bankQITNPEA3848804089 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.161517 +
      0.119482 * dihY y1 y2 y3 y4 y5 y6 > 0

/--
HOL ineq entry `QITNPEA 6206775865` (ineq.hl:1023).
-/
def bankQITNPEA6206775865 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.0142852 -
      0.00609451 * dihY y1 y2 y3 y4 y5 y6 > 0

/-- HOL ineq entry `QITNPEA 5653753305` (ineq.hl:1004).  Box
[2hmin,2hplus]×[2,2hmin]⁵. -/
def bankQITNPEA5653753305 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.0659 -
      0.042 * dihY y1 y2 y3 y4 y5 y6 > 0

/--
HOL ineq entry `BIXPCGW 9455898160` (ineq.hl:985).  Box
[2hmin, 2hplus] x [2,2hmin] 5. HOL literally `-- #0.00569` (double negative = 0.00569).
-/
def bankBIXPCGW9455898160 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > -0.00569

/-- HOL ineq entry `FWGKMBZ` (ineq.hl:967).  Box
[2hmin,2hplus]×[2,√8]⁵. -/
def bankFWGKMBZ : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    yOfX deltaX y1 y2 y3 y4 y5 y6 > 0

/-- HOL ineq entry `FHBVYXZ b` (ineq.hl:942).  Box
[2hmin,2hplus]×[2,2hmin]⁵. -/
def bankFHBVYXZb : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun > 0 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 1.34 ^ 2

/--
HOL ineq entry `FHBVYXZ a` (ineq.hl:914).
-/
def bankFHBVYXZa : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 < 1.34 ^ 2

/--
HOL ineq entry `FHBVYXZv2 a` (ineq.hl:888).
-/
def bankFHBVYXZv2a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ etaAtEdgeLengths y1 y3 y5 ^ 2 < 1.34 ^ 2

/-- HOL ineq entry `QITNPEA 2134082733` (ineq.hl:864).  Box
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]². -/
def bankQITNPEA2134082733 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
        0.119482 * dihY y1 y2 y3 y4 y5 y6 > 0 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-! ### `QITNPEA1` Generated Family (6 Entries; `ineq.hl:827-862`)

Parameterized over `i3 ∈ {1, 2}`, `i4 ∈ {0, 1, 2}` with box endpoints from
`[2, 2*hmin, 2*hplus, √8]` and weight `w = 1 + subcritical_count`. -/

/--
The lower endpoints for template indices 0, 1, and 2 are `2`, `2 * hminus`, and `2 * hplus`.
-/
noncomputable def bankQITNPEA1lo : ℕ → ℝ :=
  fun i => if i = 0 then 2 else if i = 1 then 2 * hminus else 2 * hplus

/--
The upper endpoints for template indices 0, 1, and 2 are `2 * hminus`, `2 * hplus`, and `√8`.
-/
noncomputable def bankQITNPEA1hi : ℕ → ℝ :=
  fun i => if i = 0 then 2 * hminus else if i = 1 then 2 * hplus else Real.sqrt 8

/--
Both generated families use the indicator of index 1 to count subcritical edges.
-/
def bankGenMid : ℕ → ℝ := fun i => if i = 1 then 1 else 0

/--
QITNPEA1 Parametric Template (ineq.hl:829-838 quote-by-word).
-/
def bankQITNPEA1tmpl (i3 i4 : ℕ) : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    2 * hminus ≤ y1 → y1 ≤ 2 * hplus → 2 ≤ y2 → y2 ≤ 2 * hminus →
    bankQITNPEA1lo i3 ≤ y3 → y3 ≤ bankQITNPEA1hi i3 →
    bankQITNPEA1lo i4 ≤ y4 → y4 ≤ bankQITNPEA1hi i4 →
    2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun /
        (1 + bankGenMid i3 + bankGenMid i4) > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/--
HOL idv `QITNPEA1 2 2 9063653052 A` (ineq.hl:845-862 Cycle).
-/
def bank_QITNPEA1_2_2 : Prop := bankQITNPEA1tmpl 2 2
/-- HOL idv `QITNPEA1 2 1 9063653052 A`. -/
def bank_QITNPEA1_2_1 : Prop := bankQITNPEA1tmpl 2 1
/-- HOL idv `QITNPEA1 2 0 9063653052 A`. -/
def bankQITNPEA1At2At0 : Prop := bankQITNPEA1tmpl 2 0
/-- HOL idv `QITNPEA1 1 2 9063653052 A`. -/
def bank_QITNPEA1_1_2 : Prop := bankQITNPEA1tmpl 1 2
/-- HOL idv `QITNPEA1 1 1 9063653052 A`. -/
def bank_QITNPEA1_1_1 : Prop := bankQITNPEA1tmpl 1 1
/-- HOL idv `QITNPEA1 1 0 9063653052 A`. -/
def bankQITNPEA1At1At0 : Prop := bankQITNPEA1tmpl 1 0

/--
At index 2 the interval is `[2 * hplus, √8]`. The instance `(2, 1)` has weight 2.
-/
example : bankQITNPEA1lo 2 = 2 * hplus ∧ bankQITNPEA1hi 2 = Real.sqrt 8 ∧
    1 + bankGenMid 2 + bankGenMid 1 = 2 := by
  norm_num [bankQITNPEA1lo, bankQITNPEA1hi, bankGenMid]

/-- HOL ineq entry `QITNPEA 9939613598` (ineq.hl:798).  Box
[2hmin,2hplus]×[2,2hmin]³×[2hplus,√8]×[2,2hmin]². -/
def bankQITNPEA9939613598 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.00457511 -
        0.00609451 * dihY y1 y2 y3 y4 y5 y6 > 0 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `BIXPCGW 7274157868 a` (ineq.hl:776).  Box
[2hmin,2hplus]×[2,2hmin]³×[2hplus,√8]×[2,2hmin]². -/
def bankBIXPCGW7274157868a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057 ∨
      dihY y1 y2 y3 y4 y5 y6 < 2.3

/--
HOL ineq entry `BIXPCGW 1738910218 a2` (ineq.hl:739). Box and `BIXPCGW b`.
-/
def bankBIXPCGW1738910218a2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ 2 * hplus → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 < 2.3

/-- HOL ineq entry `BIXPCGW 7080972881 a2` (ineq.hl:721).  Box
[2hmin,2hplus]×[2hmin,√8]×[2,√8]⁴. -/
def bankBIXPCGW7080972881a2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 * hminus ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 < 2.3

/-- HOL ineq entry `BIXPCGW 6652007036 a2` (ineq.hl:701).  Box
[2hmin,2hplus]×[2,√8]⁵. -/
def bankBIXPCGW6652007036a2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 < 2.8

/-- HOL ineq entry `GLFVCVK4 2477216213 y4supercrit` (ineq.hl:649).  Box
[2hmin,2hplus]×[2,2h0]×[2,2hmin]×[2hplus,√8]×[2,2hmin]². -/
def bankGLFVCVK4y4supercrit : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * h0 → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 > 0.0057 ∨
      etaAtEdgeLengths y1 y2 y6 ^ 2 < 1.34 ^ 2 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `GLFVCVK4a 8328676778` (ineq.hl:586).  Box
[2hmin,2hplus]×[2,2hmin]²×[2hmin,2hplus]×[2,2hmin]². -/
def bankGLFVCVK4a8328676778 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hminus ≤ y4 → y4 ≤ 2 * hplus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpForceY y1 y2 y3 y4 y5 y6 >
      0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `GLFVCVK4 2477216213` (ineq.hl:559).  Box
[2hmin,2hplus]×[2,√8]⁵. -/
def bankGLFVCVK4 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨
      norm2hh y1 y2 y3 y4 y5 y6 < (hplus - hminus) ^ 2 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `MKFKQWU` (ineq.hl:502).  Box
[2hmin,2hplus]×[2hmin,√8]²×[2,√8]×[2hmin,√8]². -/
def bankMKFKQWU : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 * hminus ≤ y2 → y2 ≤ Real.sqrt 8 → 2 * hminus ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 * hminus ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 * hminus ≤ y6 → y6 ≤ Real.sqrt 8 →
    yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-! ### `ZTGIJCF4` Generated Family (16 Entries; `ineq.hl:456-499`)

Parameterized over `i3, i4, i5, i6 ∈ {0, 1}` with box endpoints from
`[2, 2*hmin, √8]`, weight `w = 1 + subcritical_count`, and bump indicator
`m = 1` iff `w = 2 ∧ i4 = 1`. -/

/--
The lower endpoints for template indices 0 and 1 are `2` and `2 * hminus`.
-/
noncomputable def bankZTGIJCF4lo : ℕ → ℝ := fun i => if i = 0 then 2 else 2 * hminus

/--
The upper endpoints for template indices 0 and 1 are `2 * hminus` and `√8`.
-/
noncomputable def bankZTGIJCF4hi : ℕ → ℝ := fun i => if i = 0 then 2 * hminus else Real.sqrt 8

/--
ZTTGIJCF4 Parameteric Template (template_F4 quote-by-word; w/m expands by `mk_ineq_F4`).
-/
def bankZTGIJCF4tmpl (i3 i4 i5 i6 : ℕ) : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    2 * hminus ≤ y1 → y1 ≤ 2 * hplus → 2 ≤ y2 → y2 ≤ 2 * hminus →
    bankZTGIJCF4lo i3 ≤ y3 → y3 ≤ bankZTGIJCF4hi i3 →
    bankZTGIJCF4lo i4 ≤ y4 → y4 ≤ bankZTGIJCF4hi i4 →
    bankZTGIJCF4lo i5 ≤ y5 → y5 ≤ bankZTGIJCF4hi i5 →
    bankZTGIJCF4lo i6 ≤ y6 → y6 ≤ bankZTGIJCF4hi i6 →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun /
        (1 + bankGenMid i3 + bankGenMid i4 + bankGenMid i5 + bankGenMid i6) +
      (if 1 + bankGenMid i3 + bankGenMid i4 + bankGenMid i5 + bankGenMid i6 = 2 ∧
          i4 = 1 then 1 else 0 : ℝ) * betaBumpLb >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
    yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/--
HOL idv `ZTGIJCF4 1 1 1 1 1821661595` (ineq.hl:486-499 Cycle).
-/
def bank_ZTGIJCF4_1_1_1_1 : Prop := bankZTGIJCF4tmpl 1 1 1 1
/-- HOL idv `ZTGIJCF4 1 1 1 0 1821661595`. -/
def bankZTGIJCF4At1At1At1At0 : Prop := bankZTGIJCF4tmpl 1 1 1 0
/-- HOL idv `ZTGIJCF4 1 1 0 1 1821661595`. -/
def bank_ZTGIJCF4_1_1_0_1 : Prop := bankZTGIJCF4tmpl 1 1 0 1
/-- HOL idv `ZTGIJCF4 1 1 0 0 1821661595`. -/
def bankZTGIJCF4At1At1At0At0 : Prop := bankZTGIJCF4tmpl 1 1 0 0
/-- HOL idv `ZTGIJCF4 1 0 1 1 1821661595`. -/
def bank_ZTGIJCF4_1_0_1_1 : Prop := bankZTGIJCF4tmpl 1 0 1 1
/-- HOL idv `ZTGIJCF4 1 0 1 0 1821661595`. -/
def bankZTGIJCF4At1At0At1At0 : Prop := bankZTGIJCF4tmpl 1 0 1 0
/-- HOL idv `ZTGIJCF4 1 0 0 1 1821661595`. -/
def bank_ZTGIJCF4_1_0_0_1 : Prop := bankZTGIJCF4tmpl 1 0 0 1
/-- HOL idv `ZTGIJCF4 1 0 0 0 1821661595`. -/
def bankZTGIJCF4At1At0At0At0 : Prop := bankZTGIJCF4tmpl 1 0 0 0
/-- HOL idv `ZTGIJCF4 0 1 1 1 1821661595`. -/
def bank_ZTGIJCF4_0_1_1_1 : Prop := bankZTGIJCF4tmpl 0 1 1 1
/-- HOL idv `ZTGIJCF4 0 1 1 0 1821661595`. -/
def bankZTGIJCF4At0At1At1At0 : Prop := bankZTGIJCF4tmpl 0 1 1 0
/-- HOL idv `ZTGIJCF4 0 1 0 1 1821661595`. -/
def bank_ZTGIJCF4_0_1_0_1 : Prop := bankZTGIJCF4tmpl 0 1 0 1
/-- HOL idv `ZTGIJCF4 0 1 0 0 1821661595`. -/
def bankZTGIJCF4At0At1At0At0 : Prop := bankZTGIJCF4tmpl 0 1 0 0
/-- HOL idv `ZTGIJCF4 0 0 1 1 1821661595`. -/
def bank_ZTGIJCF4_0_0_1_1 : Prop := bankZTGIJCF4tmpl 0 0 1 1
/-- HOL idv `ZTGIJCF4 0 0 1 0 1821661595`. -/
def bankZTGIJCF4At0At0At1At0 : Prop := bankZTGIJCF4tmpl 0 0 1 0
/-- HOL idv `ZTGIJCF4 0 0 0 1 1821661595`. -/
def bank_ZTGIJCF4_0_0_0_1 : Prop := bankZTGIJCF4tmpl 0 0 0 1
/-- HOL idv `ZTGIJCF4 0 0 0 0 1821661595`. -/
def bankZTGIJCF4At0At0At0At0 : Prop := bankZTGIJCF4tmpl 0 0 0 0

/--
Sample endpoint, weight, and branch calculations for the template.
-/
example : bankZTGIJCF4lo 0 = 2 ∧ bankZTGIJCF4hi 0 = 2 * hminus ∧
    bankZTGIJCF4lo 1 = 2 * hminus ∧ bankZTGIJCF4hi 1 = Real.sqrt 8 ∧
    1 + bankGenMid 0 + bankGenMid 0 + bankGenMid 0 + bankGenMid 0 = 1 ∧
    (if 1 + bankGenMid 0 + bankGenMid 1 + bankGenMid 0 + bankGenMid 0 = 2 ∧
        (1 : ℕ) = 1 then 1 else 0 : ℝ) = 1 ∧
    (if 1 + bankGenMid 1 + bankGenMid 1 + bankGenMid 1 + bankGenMid 1 = 2 ∧
        (1 : ℕ) = 1 then 1 else 0 : ℝ) = 0 := by
  norm_num [bankZTGIJCF4lo, bankZTGIJCF4hi, bankGenMid]

/--
Generating family examples apply to a pure template (speech-level faithful machine anchor: 16+6
instance by `rfl`
Simplified to visible box type)
-/
example : bankZTGIJCF4At0At1At0At0 = bankZTGIJCF4tmpl 0 1 0 0 := rfl
example : bankQITNPEA1At2At0 = bankQITNPEA1tmpl 2 0 := rfl

/-- HOL ineq entry `GCKBQEA` (ineq.hl:1352).  Box [2hmin,2hplus]×[2,√8]⁵. -/
def bankGCKBQEA : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 > 0.606

/--
HOL ineq entry `RQWUDDU` (ineq.hl:1332).
-/
def bankRQWUDDU : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 > 0.76 ∨ etaAtEdgeLengths y1 y2 y6 ^ 2 > 2 ∨
      etaAtEdgeLengths y1 y3 y5 ^ 2 > 2

/--
Flyspeck references: `pack_nonlinear_rest`, merge_ineq.hl:118-134.
Article 62 of the Article, except for 19 consumption slices: article by article in a visible box,
order =
IdLists.lean `packNonlinearNonOx3q1hIds` registration order.
Flyspeck references: `bank_*`.
-/
def packNonlinearRest : Prop :=
  bank6096597438b ∧ bank6096597438a ∧ bank1965189142a ∧ bank1965189142x34 ∧
    bankJSPEVYT ∧ bankIXPOTPA ∧ bankTXQTPVC ∧
    bankPEMKWU ∧ bankTEWNSCJ ∧ bankQITNPEA5400790175b ∧
    bankQITNPEA5400790175a ∧ bankQITNPEA3848804089 ∧
    bankQITNPEA6206775865 ∧ bankQITNPEA5653753305 ∧
    bankBIXPCGW9455898160 ∧ bankFWGKMBZ ∧
    bankFHBVYXZb ∧ bankFHBVYXZa ∧ bankFHBVYXZv2a ∧ bankQITNPEA2134082733 ∧
    bank_QITNPEA1_2_2 ∧ bank_QITNPEA1_2_1 ∧ bankQITNPEA1At2At0 ∧
    bank_QITNPEA1_1_2 ∧ bank_QITNPEA1_1_1 ∧ bankQITNPEA1At1At0 ∧
    bankQITNPEA9939613598 ∧ bankBIXPCGW7274157868a ∧
    bankBIXPCGW1738910218a2 ∧ bankBIXPCGW7080972881a2 ∧
    bankBIXPCGW6652007036a2 ∧
    bankGLFVCVK4y4supercrit ∧
    bankGLFVCVK4a8328676778 ∧ bankGLFVCVK4 ∧
    bankMKFKQWU ∧ bank_ZTGIJCF4_1_1_1_1 ∧ bankZTGIJCF4At1At1At1At0 ∧
    bank_ZTGIJCF4_1_1_0_1 ∧ bankZTGIJCF4At1At1At0At0 ∧ bank_ZTGIJCF4_1_0_1_1 ∧
    bankZTGIJCF4At1At0At1At0 ∧ bank_ZTGIJCF4_1_0_0_1 ∧ bankZTGIJCF4At1At0At0At0 ∧
    bank_ZTGIJCF4_0_1_1_1 ∧ bankZTGIJCF4At0At1At1At0 ∧ bank_ZTGIJCF4_0_1_0_1 ∧
    bankZTGIJCF4At0At1At0At0 ∧ bank_ZTGIJCF4_0_0_1_1 ∧ bankZTGIJCF4At0At0At1At0 ∧
    bank_ZTGIJCF4_0_0_0_1 ∧ bankZTGIJCF4At0At0At0At0 ∧
    bankGCKBQEA ∧ bankRQWUDDU

/-- HOL `pack_nonlinear_non_ox3q1h` (merge_ineq.hl:118-122).  Structured
form (MERGE-INEQ wave 0, route A'): the 19 TSKAJXY consumption slices
(§1.2 table) + the 62-entry rest leaf.  Against the 81-entry HOL bank
this differs by conjunction reordering + rest folding — registered
reconciliation (charter §4.3 item 8). -/
def packNonlinearNonOx3q1h : Prop :=
  cell3Bank ∧ tskBank ∧ grkBank ∧ packNonlinearRest

/-- HOL `tsk_hyp` (body was `sorry`; now the tsk slice bank). -/
def tskHyp : Prop := tskBank

/-- Named projection of the cell3 slice group (no bare `.1` chains;
charter §6.5). -/
theorem proj_cell3_bank (h : packNonlinearNonOx3q1h) : cell3Bank := h.1

/-- Named projection of the tsk slice group. -/
theorem proj_tsk_bank (h : packNonlinearNonOx3q1h) : tskBank := h.2.1

/-- Named projection of the GRKIBMP slice group. -/
theorem proj_grk_bank (h : packNonlinearNonOx3q1h) : grkBank := h.2.2.1

/-- HOL `frustum u v h a` (vol1.hl; 4th argument inert, kept for arity):
the slab `0 <= (x-u).dot(v-u) <= h * norm(v-u)`.  Reconstructed from use
sites (FRUSTT_RCONE_GE, MCELL2_VOL_SPLIT_EXPLICIT). -/
def frustum (u v : V3) (h _a : ℝ) : Set V3 :=
  {x : V3 | 0 ≤ (x - u) ⬝ᵥ (v - u) ∧ (x - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖}

/-- HOL `frustt u v h a` (vol1.hl): `frustum u v h a ∩ rcone_gt u v a`.
Reconstructed from use sites. -/
def frustt (u v : V3) (h a : ℝ) : Set V3 :=
  frustum u v h a ∩ rconeGt u v a

/-! ## TSKAJXY2.hl: the 0/3/4-cell special case -/

/-- HOL `cell3_from_ineq` (TSKAJXY2.hl:61-70). -/
def cell3FromIneq : Prop :=
  ∀ y4 y5 y6 : ℝ, 2 ≤ y4 → 2 ≤ y5 → 2 ≤ y6 →
    y4 ≤ 2 * Real.sqrt 2 → y5 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 →
    etaAtEdgeLengths y4 y5 y6 < Real.sqrt 2 → 0 ≤ gamma3f y4 y5 y6 (Real.sqrt 2) lmfun

/-- HOL `GRKIBMP_concl` (TSKAJXY2.hl:73-75). -/
def GRKIBMPConcl : Prop :=
  ∀ y : ℝ, 2 ≤ y → y ≤ Real.sqrt 8 → 0 ≤ gamma2DivAzimuthAtSquaredLength (h0cut y) (y * y)

/-- HOL `tsk_hyp_new` (TSKAJXY2.hl:77-78). -/
def tskHypNew : Prop := GRKIBMPConcl ∧ cell3FromIneq ∧ tskHyp

/- HOL `cell3_from_ineq_thm` — its declaration block was moved verbatim
(pure block move; statement and docstring byte-identical) to the end of the
wave-2a kit below, after `mi_REAL_WLOG_SIMPLEX_3d`, so the wave-2b proof can
consume the `mi_*` kit (Lean has no forward references; the HOL source makes
the same move: the theorem sits at merge_ineq.hl:3507, after its kit at
:2873-3425).  See `cell3_from_ineq_thm` below. -/

end Kepler.Text
end

/-! ### Section: `GrkCell3` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Matrix

/-! ## GRKIBMP dispatcher and analytic proofs of `bank_GRKIBMPAV2` / `bank_GRKIBMPBV2` -/

theorem p21_h0cutA (y : ℝ) (hy : y ≤ 2 * h0) : h0cut y = 1 := by
  simp only [h0cut, hy, ↓reduceIte]

theorem p21_h0cutB (y : ℝ) (hy : 2 * h0 < y) : h0cut y = 0 := by
  simp only [h0cut, not_le.mpr hy, ↓reduceIte]

theorem p21_h0_lt_hplus : h0 < hplus := by norm_num [h0, hplus]

theorem GRKIBMP : grkBank → GRKIBMPConcl := by
  rintro ⟨hA, hB⟩ y hy2 hy8
  rcases lt_or_ge y (2 * hplus) with hlt | hge
  · have hA1 := hA y 1 1 1 1 1 hy2 hlt.le le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    change 0.008 < gamma2DivAzimuthAtSquaredLength (h0cut y) (y * y) at hA1
    linarith
  · rw [p21_h0cutB y (by linarith [p21_h0_lt_hplus])]
    exact hB y 1 1 1 1 1 hge hy8 le_rfl le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl le_rfl

private theorem p21_arccos_one_third_le_1231 : Real.arccos (1 / 3 : ℝ) ≤ 1231 / 1000 := by
  set u : ℝ := 1231 / 6000
  have hsb := Real.sin_ge_sub_cube (by norm_num [u] : (0 : ℝ) ≤ u)
  have hsq : (u - u ^ 3 / 6) ^ 2 ≤ (Real.sin u) ^ 2 :=
    pow_le_pow_left₀ (by norm_num [u]) hsb 2
  have hcw : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq u]
  have hcwUB : Real.cos (2 * u) ≤ 1 - 2 * (u - u ^ 3 / 6) ^ 2 := by rw [hcw]; linarith
  have hsinle : Real.sin u ≤ u := (Real.sin_lt (by norm_num [u])).le
  have hsin2 : Real.sin u ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by
    have hlow : (0 : ℝ) ≤ u - u ^ 3 / 6 := by norm_num [u]
    linarith) hsinle 2
  have hcwLB : (1 : ℝ) / 2 ≤ Real.cos (2 * u) := by
    have : Real.sin u ^ 2 ≤ 1 / 4 := hsin2.trans (by norm_num [u])
    rw [hcw]; linarith
  have hmono : 4 * Real.cos (2 * u) ^ 3 - 3 * Real.cos (2 * u) ≤
      4 * (1 - 2 * (u - u ^ 3 / 6) ^ 2) ^ 3 - 3 * (1 - 2 * (u - u ^ 3 / 6) ^ 2) := by
    set x := Real.cos (2 * u)
    set y := 1 - 2 * (u - u ^ 3 / 6) ^ 2
    have hdiff : 4 * y ^ 3 - 3 * y - (4 * x ^ 3 - 3 * x) =
        (y - x) * (4 * (x ^ 2 + y * x + y ^ 2) - 3) := by ring
    have : 0 ≤ (y - x) * (4 * (x ^ 2 + y * x + y ^ 2) - 3) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hcosT : Real.cos (1231 / 1000) ≤ (1 : ℝ) / 3 := by
    rw [show (1231 : ℝ) / 1000 = 3 * (2 * u) by norm_num [u], Real.cos_three_mul]
    have hfin : 4 * (1 - 2 * (u - u ^ 3 / 6) ^ 2) ^ 3 - 3 * (1 - 2 * (u - u ^ 3 / 6) ^ 2) ≤ 1 / 3 :=
      by
      norm_num [u]
    linarith
  have hstep := Real.arccos_le_arccos hcosT
  rwa [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d2])] at hstep

private theorem p21_av2_arcsin_le_17_50 : Real.arcsin (1 / 3 : ℝ) ≤ 17 / 50 := by
  refine (Real.arcsin_le_iff_le_sin ⟨by norm_num, by norm_num⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_d2]⟩).mpr ?_
  linarith [Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 17 / 50),
    show (1 : ℝ) / 3 ≤ 17 / 50 - (17 / 50) ^ 3 / 6 by norm_num]

private theorem p21_av2_sol0_le : sol0 ≤ 551408 / 1000000 := by
  change 3 * Real.arccos (1 / 3) - Real.pi ≤ _
  linarith [p21_arccos_one_third_le_1231, Real.pi_gt_d6]

private theorem p21_av2_sol0_ge : 550796 / 1000000 ≤ sol0 := by
  change _ ≤ 3 * Real.arccos (1 / 3) - Real.pi
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [p21_av2_arcsin_le_17_50, Real.pi_gt_d6]

private theorem p21_av2_tau0_ge : 1538208 / 1000000 ≤ tau0 := by
  change _ ≤ 4 * Real.pi - 20 * sol0
  linarith [p21_av2_sol0_le, Real.pi_gt_d6]

private theorem p21_av2_tau0_le : tau0 ≤ 155048 / 100000 := by
  change 4 * Real.pi - 20 * sol0 ≤ _
  linarith [p21_av2_sol0_ge, Real.pi_lt_d4]

private theorem p21_av2_tau0_pos : (0 : ℝ) < tau0 := by linarith [p21_av2_tau0_ge]

private theorem p21_av2_mm1_le : mm1 ≤ 507 / 500 := by
  have hs8u : Real.sqrt 8 ≤ 282843 / 100000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hn1 : sol0 * Real.sqrt 8 ≤ (551408 : ℝ) / 1000000 * (282843 / 100000) :=
    mul_le_mul p21_av2_sol0_le hs8u (by norm_num) (by positivity)
  exact (div_le_iff₀ p21_av2_tau0_pos).mpr (by linarith [p21_av2_tau0_ge])

private theorem p21_av2_mm1_ge : 5023 / 5000 ≤ mm1 := by
  have hs8lo : (7071 : ℝ) / 2500 < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hn1 : (550796 : ℝ) / 1000000 * (7071 / 2500) ≤ sol0 * Real.sqrt 8 :=
    mul_le_mul p21_av2_sol0_ge hs8lo.le (by norm_num) (by linarith [p21_av2_sol0_ge])
  exact (le_div_iff₀ p21_av2_tau0_pos).mpr (by linarith [p21_av2_tau0_le])

private theorem p21_av2_grk_factor (y1 : ℝ) : (8 - y1 * y1) * y1 / 24
      - 2 * (2 * mm1 / Real.pi) * (1 - y1 / Real.sqrt 8)
    = (Real.sqrt 8 - y1)
      * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)) := by
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs8 : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  linear_combination -(y1 * Real.pi * Real.sqrt 8) * hsq8

private theorem p21_gamma2_zero_eq (y1 : ℝ) (hy0 : 0 ≤ y1) :
    gamma2DivAzimuthAtSquaredLength 0 (y1 * y1) =
      (Real.sqrt 8 - y1) * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)) := by
  change (8 - y1 * y1) * Real.sqrt (y1 * y1) / 24
    - (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt (y1 * y1) / Real.sqrt 8)
      - (8 * mm2 / Real.pi) * 0 * lfun (Real.sqrt (y1 * y1) / 2)) = _
  rw [Real.sqrt_mul_self hy0, mul_zero, zero_mul, sub_zero]
  exact p21_av2_grk_factor y1

theorem bank_GRKIBMPBV2_proof : bankGRKIBMPBV2 := by
  intro y1 _ _ _ _ _ hy1 hy8 _ _ _ _ _ _ _ _ _ _
  have h0y1 : 0 ≤ y1 := by linarith [show (0 : ℝ) < hplus by norm_num [hplus]]
  change 0 ≤ gamma2DivAzimuthAtSquaredLength 0 (y1 * y1)
  rw [p21_gamma2_zero_eq y1 h0y1]
  refine mul_nonneg (by linarith) ?_
  have hs8ge : (2.828 : ℝ) < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h2hp : (2 : ℝ) * hplus = 2.6508 := by norm_num [hplus]
  have hC : (3.14 * 2.828 : ℝ) ≤ Real.pi * Real.sqrt 8 :=
    mul_le_mul hpi.le hs8ge.le (by norm_num) (by positivity)
  have hnum : (128 : ℝ) ≤ (Real.sqrt 8 + 2 * hplus) * (2 * hplus) * (Real.pi * Real.sqrt 8) := by
    rw [h2hp]
    have hE : (Real.sqrt 8 + 2.6508) * 2.6508 * (Real.pi * Real.sqrt 8) =
        2.6508 * (Real.sqrt 8 * Real.sqrt 8) * Real.pi + 2.6508 ^ 2 * (Real.pi * Real.sqrt 8) := by
          ring
    rw [hE, Real.mul_self_sqrt (by norm_num)]
    linarith
  have hmono : (Real.sqrt 8 + 2 * hplus) * (2 * hplus) ≤ (Real.sqrt 8 + y1) * y1 :=
    mul_le_mul (by linarith) hy1 (by linarith) (by positivity)
  have hchain : (96 : ℝ) * mm1 < (Real.sqrt 8 + y1) * y1 * (Real.pi * Real.sqrt 8) := by
    have := mul_le_mul_of_nonneg_right hmono (by positivity : (0 : ℝ) ≤ Real.pi * Real.sqrt 8)
    linarith [p21_av2_mm1_le]
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem p21_av2_arm1 (y1 : ℝ) (hy2 : 2 ≤ y1) (hle : y1 ≤ 2 * h0) :
    (0.008 : ℝ) < gamma2DivAzimuthAtSquaredLength 1 (y1 * y1) := by
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hy0 : (0 : ℝ) ≤ y1 := by linarith
  have h252 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have h26 : (2 : ℝ) * (h0 - 1) = 0.52 := by norm_num [h0]
  have hlf2 : lfun (y1 / 2) = (2 * h0 - y1) / (2 * (h0 - 1)) := by
    change (h0 - y1 / 2) / (h0 - 1) = _; have : (h0 : ℝ) - 1 ≠ 0 := by norm_num [h0]
    field_simp
  have hexp : gamma2DivAzimuthAtSquaredLength 1 (y1 * y1) =
      (8 - y1 * y1) * y1 / 24 - 4 * mm1 / Real.pi
      + 4 * mm1 / (Real.pi * Real.sqrt 8) * y1
      + 8 * mm2 / (Real.pi * (2 * (h0 - 1))) * (2 * h0 - y1) := by
    change (8 - y1 * y1) * Real.sqrt (y1 * y1) / 24
      - (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt (y1 * y1) / Real.sqrt 8)
        - (8 * mm2 / Real.pi) * 1 * lfun (Real.sqrt (y1 * y1) / 2)) = _
    rw [Real.sqrt_mul_self hy0, mul_one, hlf2]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hs8 : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hh0 : (h0 : ℝ) - 1 ≠ 0 := by norm_num [h0]
    field_simp; ring
  rw [hexp]
  have hg : (1 : ℝ) / 3 - (y1 - 2) * (73904 / 10000 / 24) ≤ (8 - y1 * y1) * y1 / 24 := by
    have hq : y1 * y1 + 2 * y1 - 4 ≤ 73904 / 10000 := by nlinarith
    have : (8 - y1 * y1) * y1 / 24 = 1 / 3 - (y1 - 2) * ((y1 * y1 + 2 * y1 - 4) / 24) := by ring
    rw [this]; nlinarith
  have hpN : 4 * mm1 / Real.pi ≤ 12917 / 10000 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [p21_av2_mm1_le])
  have hpP : (45215 : ℝ) / 100000 ≤ 4 * mm1 / (Real.pi * Real.sqrt 8) := by
    have hs8u : Real.sqrt 8 ≤ 28285 / 10000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hU : Real.pi * Real.sqrt 8 ≤ 3.1416 * (28285 / 10000) :=
      mul_le_mul hpi2.le hs8u (by norm_num) (by positivity)
    exact (le_div_iff₀ (by positivity)).mpr (by linarith [p21_av2_mm1_ge])
  have hq2 : (1214 : ℝ) / 10000 ≤ 8 * mm2 / (Real.pi * (2 * (h0 - 1))) := by
    have hsq2 : (1.4142 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hprod : (163176 : ℝ) / 1000000 * 1.4142 ≤ (6 * sol0 - Real.pi) * Real.sqrt 2 :=
      mul_le_mul (by linarith [p21_av2_sol0_ge]) hsq2.le (by norm_num) (by linarith
        [p21_av2_sol0_ge])
    have hmm2 : (31 : ℝ) / 1250 ≤ mm2 :=
      (le_div_iff₀ (by linarith [p21_av2_tau0_pos])).mpr (by linarith [p21_av2_tau0_le])
    rw [h26]; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hpP' := mul_le_mul_of_nonneg_right hpP hy0
  have hq' := mul_le_mul_of_nonneg_right hq2 (show (0 : ℝ) ≤ 2 * h0 - y1 by linarith)
  linarith

private theorem p21_av2_arm0 (y1 : ℝ) (hgt : 2 * h0 < y1) (hhp : y1 ≤ 2 * hplus) :
    (0.008 : ℝ) < gamma2DivAzimuthAtSquaredLength 0 (y1 * y1) := by
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h26508 : (2 : ℝ) * hplus = 2.6508 := by norm_num [hplus]
  have h252 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have hs8lo : (2.8284 : ℝ) < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [p21_gamma2_zero_eq y1 (by linarith)]
  have e2 : (0.1776 : ℝ) ≤ Real.sqrt 8 - y1 := by linarith
  have hB1 : ((2.8284 : ℝ) + 2.52) * 2.52 ≤ (Real.sqrt 8 + y1) * y1 :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hB2 : 4 * mm1 / (Real.pi * Real.sqrt 8) ≤ 4565 / 10000 := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have hpU : 3.141592 * 2.8284 ≤ Real.pi * Real.sqrt 8 :=
      mul_le_mul hpi1.le hs8lo.le (by norm_num) (by positivity)
    linarith [p21_av2_mm1_le]
  nlinarith

theorem bank_GRKIBMPAV2_proof : bankGRKIBMPAV2 := by
  intro y1 _ _ _ _ _ hy2 hhp _ _ _ _ _ _ _ _ _ _
  change 0.008 < gamma2DivAzimuthAtSquaredLength (h0cut y1) (y1 * y1)
  rcases le_or_gt y1 (2 * h0) with hle | hgt
  · rw [p21_h0cutA y1 hle]; exact p21_av2_arm1 y1 hy2 hle
  · rw [p21_h0cutB y1 hgt]; exact p21_av2_arm0 y1 hgt hhp

/-! ## Cell3 kit (merge_ineq.hl) -/

private theorem mi_sqrt2_lb : (1.414213 : ℝ) < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

private theorem mi_sqrt2_ub : Real.sqrt 2 < 1.414214 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem mi_sqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem mi_eta_y_nn (y4 y5 y6 : ℝ) (_h : 0 ≤ upsX (y4 * y4) (y5 * y5) (y6 * y6)) :
    0 ≤ etaAtEdgeLengths y4 y5 y6 := Real.sqrt_nonneg _

theorem mi_eta_y_sym (y1 y2 y3 : ℝ) :
    etaAtEdgeLengths y1 y2 y3 = etaAtEdgeLengths y2 y1 y3 ∧
      etaAtEdgeLengths y1 y2 y3 = etaAtEdgeLengths y1 y3 y2 := by
  constructor <;> (change etaX _ _ _ = etaX _ _ _; simp only [etaX, upsX]; congr 1; ring)

theorem mi_UPS_X_POS (y1 y2 y3 : ℝ) (h1 : 2 ≤ y1) (h1' : y1 < 4) (h2 : 2 ≤ y2)
    (h2' : y2 < 4) (h3 : 2 ≤ y3) (h3' : y3 < 4) :
    0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) := by
  have : upsX (y1 * y1) (y2 * y2) (y3 * y3) =
      (y1 + y2 + y3) * (-y1 + y2 + y3) * (y1 - y2 + y3) * (y1 + y2 - y3) := by
    simp only [upsX]; ring
  rw [this]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem mi_sqrt_lt_sqrt2 {t : ℝ} (_ht : 0 ≤ t) :
    Real.sqrt t < Real.sqrt 2 ↔ t < 2 := by
  rw [Real.sqrt_lt' (Real.sqrt_pos.mpr (by norm_num)), Real.sq_sqrt (by norm_num)]

theorem mi_cell_3_delta_x_eta_x (x4 x5 x6 : ℝ) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6)
    (hu : 0 < upsX x4 x5 x6) :
    (0 < deltaX 2 2 2 x4 x5 x6 ↔ etaX x4 x5 x6 < Real.sqrt 2) := by
  have hD : deltaX 2 2 2 x4 x5 x6 = 2 * upsX x4 x5 x6 - x4 * x5 * x6 := by
    simp only [deltaX, upsX]; ring
  rw [hD, show etaX x4 x5 x6 = Real.sqrt (x4 * x5 * x6 / upsX x4 x5 x6) from rfl,
    mi_sqrt_lt_sqrt2 (by positivity), div_lt_iff₀ hu]
  constructor <;> intro h <;> linarith

theorem mi_etaY_lt_sqrt2_delta (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 < 4)
    (h5 : 2 ≤ y5) (h5' : y5 < 4) (h6 : 2 ≤ y6) (h6' : y6 < 4)
    (het : etaAtEdgeLengths y4 y5 y6 < Real.sqrt 2) :
    0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) :=
  (mi_cell_3_delta_x_eta_x (y4 * y4) (y5 * y5) (y6 * y6) (by positivity) (by positivity)
    (by positivity) (mi_UPS_X_POS y4 y5 y6 h4 h4' h5 h5' h6 h6')).mpr het

theorem mi_ETA_Y_BOUNDS (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : etaAtEdgeLengths y4 y5 y6 < Real.sqrt 2) :
    0 < upsX (y4 * y4) (y5 * y5) (y6 * y6) ∧
      0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
  have h84 : Real.sqrt 8 < 4 := by rw [mi_sqrt8_eq]; linarith [mi_sqrt2_ub]
  exact ⟨mi_UPS_X_POS y4 y5 y6 h4 (by linarith) h5 (by linarith) h6 (by linarith),
    mi_etaY_lt_sqrt2_delta y4 y5 y6 h4 (by linarith) h5 (by linarith) h6 (by linarith) het⟩

private theorem mi_ETA_Y_LE_IMP_LT (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : etaAtEdgeLengths y4 y5 y6 < Real.sqrt 2) : y4 < Real.sqrt 8 := by
  by_contra hcon
  have hsq : y4 * y4 = 8 := by
    rw [le_antisymm h4' (le_of_not_gt hcon), Real.mul_self_sqrt (by norm_num)]
  have hd := (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h4' h5 h5' h6 h6' het).2
  rw [hsq, show deltaX 2 2 2 8 (y5 * y5) (y6 * y6) = -2 * (y5 * y5 + y6 * y6 - 8) ^ 2 by
    simp only [deltaX]; ring] at hd
  nlinarith [sq_nonneg (y5 * y5 + y6 * y6 - 8)]

theorem mi_ETA_Y_LE_IMP_LT_ALL (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : etaAtEdgeLengths y4 y5 y6 < Real.sqrt 2) :
    y4 < Real.sqrt 8 ∧ y5 < Real.sqrt 8 ∧ y6 < Real.sqrt 8 := by
  have h54 : etaAtEdgeLengths y5 y4 y6 < Real.sqrt 2 := (mi_eta_y_sym y4 y5 y6).1 ▸ het
  have h64 : etaAtEdgeLengths y6 y5 y4 < Real.sqrt 2 := by
    rw [← (mi_eta_y_sym y6 y4 y5).2, ← (mi_eta_y_sym y4 y6 y5).1, ← (mi_eta_y_sym y4 y5 y6).2]
    exact het
  exact ⟨mi_ETA_Y_LE_IMP_LT y4 y5 y6 h4 h4' h5 h5' h6 h6' het,
    mi_ETA_Y_LE_IMP_LT y5 y4 y6 h5 h5' h4 h4' h6 h6' h54,
    mi_ETA_Y_LE_IMP_LT y6 y5 y4 h6 h6' h5 h5' h4 h4' h64⟩

theorem mi_lmfun_h0cut (y : ℝ) : lmfun (y / 2) = lfun (y / 2) * h0cut y := by
  unfold lmfun lfun h0cut
  by_cases hy : y ≤ 2 * h0
  · simp [hy, show y / 2 ≤ h0 by linarith]
  · simp [hy, show ¬ y / 2 ≤ h0 by linarith]

/-! ## `hminus` crossing and `y_bounds` -/

private theorem mi_hminus_exists :
    ∃ x, 1.2 ≤ x ∧ x < 1.3 ∧ marchalQuartic x = lmfun x := by
  have hden : (0 : ℝ) < (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have : hplus = 1.3254 := rfl; nlinarith [mi_sqrt2_lb]
  have hcont : Continuous fun h : ℝ => marchalQuartic h - lfun h := by
    unfold marchalQuartic lfun
    have hh0 : (h0 : ℝ) - 1 ≠ 0 := by norm_num [h0]
    have hden' : (Real.sqrt 2 - 1) * 5 * (hplus - 1) ≠ 0 := hden.ne'
    fun_prop (disch := assumption)
  have hneg : marchalQuartic 1.2 - lfun 1.2 < 0 := by
    have : lfun 1.2 = 3 / 13 := by unfold lfun h0; norm_num
    rw [this, sub_lt_zero]
    change (Real.sqrt 2 - 1.2) * (1.2 - hplus) * (9 * 1.2 ^ 2 - 17 * 1.2 + 3)
      / ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) < 3 / 13
    rw [div_lt_iff₀ hden, show hplus = 1.3254 from rfl]; linarith [mi_sqrt2_lb, mi_sqrt2_ub]
  have hpos : 0 < marchalQuartic 1.26 - lfun 1.26 := by
    have : lfun 1.26 = 0 := by unfold lfun h0; norm_num
    rw [this, sub_zero]
    change 0 < (Real.sqrt 2 - 1.26) * (1.26 - hplus) * (9 * 1.26 ^ 2 - 17 * 1.26 + 3)
      / ((Real.sqrt 2 - 1) * 5 * (hplus - 1))
    refine div_pos ?_ hden
    have : hplus = 1.3254 := rfl; nlinarith [mi_sqrt2_lb]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (by norm_num : (1.2 : ℝ) ≤ 1.26)
    hcont.continuousOn ⟨hneg.le, hpos.le⟩
  refine ⟨x, hx.1, by linarith [hx.2], ?_⟩
  have hx0 : x ≤ h0 := hx.2
  simp only [lmfun, hx0, ↓reduceIte]
  exact sub_eq_zero.mp hfx

theorem mi_hminus_prop :
    1.2 ≤ hminus ∧ hminus < 1.3 ∧ marchalQuartic hminus = lmfun hminus :=
  Classical.epsilon_spec mi_hminus_exists

theorem mi_hminus_lt_h0 : hminus < h0 := by
  by_contra hcon
  obtain ⟨hm1, hm2, hm3⟩ := mi_hminus_prop
  have hge : h0 ≤ hminus := le_of_not_gt hcon
  have hl0 : lmfun hminus = 0 := by
    unfold lmfun; split_ifs with h
    · rw [le_antisymm h hge, sub_self, zero_div]
    · rfl
  have hmq : 0 < marchalQuartic hminus := by
    unfold marchalQuartic
    have hhp : hplus = 1.3254 := rfl
    have hden : (0 : ℝ) < (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by nlinarith [mi_sqrt2_lb]
    refine div_pos ?_ hden
    have hq : 9 * hminus ^ 2 - 17 * hminus + 3 < 0 := by nlinarith
    rw [mul_assoc]
    exact mul_pos (by linarith [mi_sqrt2_lb]) (mul_pos_of_neg_of_neg (by linarith) hq)
  linarith

theorem mi_two_hminus_le_two_h0 : 2 * hminus ≤ 2 * h0 := by linarith [mi_hminus_lt_h0]
theorem mi_two_le_two_hminus : 2 ≤ 2 * hminus := by linarith [mi_hminus_prop.1]
theorem mi_two_hminus_le_sqrt8 : 2 * hminus ≤ Real.sqrt 8 := by
  rw [mi_sqrt8_eq]; linarith [mi_hminus_prop.2.1, mi_sqrt2_lb]
theorem mi_two_hminus_le_two_sqrt2 : 2 * hminus ≤ 2 * Real.sqrt 2 := by
  rw [← mi_sqrt8_eq]; exact mi_two_hminus_le_sqrt8
theorem mi_two_hplus_le_two_sqrt2 : 2 * hplus ≤ 2 * Real.sqrt 2 := by
  have : hplus = 1.3254 := rfl; linarith [mi_sqrt2_lb]
theorem mi_201_le_two_h0 : (2.01 : ℝ) ≤ 2 * h0 := by norm_num [h0]
theorem mi_201_le_sqrt8 : (2.01 : ℝ) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; linarith [mi_sqrt2_lb]

theorem mi_y_bounds (y : ℝ) :
    (y ≤ 2 * hminus → y ≤ Real.sqrt 8) ∧
      (y ≤ Real.sqrt 8 → y ≤ 2 * Real.sqrt 2) ∧
      (y ≤ 2 * Real.sqrt 2 → y < 4) ∧
      (y < 2 * hminus → y ≤ 2 * hminus) ∧
      (y < 2 * hminus → y ≤ 2 * Real.sqrt 2) ∧
      (2 ≤ y → 0 < y) ∧
      (2 * hminus ≤ y → 2 ≤ y) ∧
      (2 ≤ y → 0 ≤ y) ∧
      (2 * hminus ≤ y → 0 ≤ y) ∧
      (y ≤ 2 * hminus → y ≤ 2 * h0) ∧
      (y ≤ 2 * hplus → y ≤ 2 * Real.sqrt 2) :=
  ⟨fun h => h.trans mi_two_hminus_le_sqrt8,
   fun h => mi_sqrt8_eq ▸ h,
   fun h => by linarith [mi_sqrt2_ub],
   le_of_lt,
   fun h => h.le.trans mi_two_hminus_le_two_sqrt2,
   fun h => by linarith,
   fun h => mi_two_le_two_hminus.trans h,
   fun h => by linarith,
   fun h => by linarith [mi_two_le_two_hminus],
   fun h => h.trans mi_two_hminus_le_two_h0,
   fun h => h.trans mi_two_hplus_le_two_sqrt2⟩

/-! ## Positivity of `dih_y_div_sqrtdelta` and `gamma3f` arg3 invariance -/

theorem mi_dihXDivSqrtdeltaPosbranch_nn (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : 0 < x1) (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    0 ≤ dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  have ht : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 := by positivity
  refine mul_nonneg (by positivity) ?_
  simp only [matan, ht.ne', ht, ↓reduceIte]
  exact (div_pos (Real.arctan_pos.mpr (Real.sqrt_pos.mpr ht)) (Real.sqrt_pos.mpr ht)).le

theorem mi_delta_x4_pos (x4 x5 x6 : ℝ) (h4 : 4 ≤ x4) (h5 : 4 ≤ x5) (h6 : 0 < x6)
    (h8 : x6 < 8) : 0 < deltaX4 x6 2 x5 2 x4 2 := by
  rw [show deltaX4 x6 2 x5 2 x4 2 = x6 * (x4 + x5 - x6) by simp only [deltaX4]; ring]
  exact mul_pos h6 (by linarith)

theorem mi_dih_y_div_sqrtdelta_pos (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h5 : 2 ≤ y5)
    (h6 : 2 ≤ y6) (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2)
    (h6' : y6 ≤ 2 * Real.sqrt 2) (het : etaAtEdgeLengths y4 y5 y6 < Real.sqrt 2) :
    0 ≤ yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
      y4 y5 y6 := by
  rw [← mi_sqrt8_eq] at h4' h5' h6'
  obtain ⟨hlt4, -, -⟩ := mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h4' h5 h5' h6 h6' het
  obtain ⟨-, hd⟩ := mi_ETA_Y_BOUNDS y4 y5 y6 h4 h4' h5 h5' h6 h6' het
  have hsq4 : y4 * y4 < 8 := by
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
  change 0 ≤ dihXDivSqrtdeltaPosbranch (y4 * y4) (Real.sqrt 2 * Real.sqrt 2) (y6 * y6)
    (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2)
  rw [Real.mul_self_sqrt (by norm_num)]
  refine mi_dihXDivSqrtdeltaPosbranch_nn _ _ _ _ _ _ (by positivity) ?_ ?_
  · rwa [show deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 =
      deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) by simp only [deltaX]; ring]
  · exact mi_delta_x4_pos (y5 * y5) (y6 * y6) (y4 * y4) (by nlinarith) (by nlinarith)
      (by positivity) hsq4

theorem mi_gamma3fXDivSqrtdelta_arg3 (m4 m5 m6 x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma3fXDivSqrtdelta m4 m5 m6 x1 x2 x3 x4 x5 x6
      = gamma3fXDivSqrtdelta m4 m5 m6 1 1 1 x4 x5 x6 := rfl

theorem mi_gamma3fYDivSqrtdelta_arg3 (m4 m5 m6 : ℝ → ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (gamma3fXDivSqrtdelta (m4 y4) (m5 y5) (m6 y6)) y1 y2 y3 y4 y5 y6
      = yOfX (gamma3fXDivSqrtdelta (m4 y4) (m5 y5) (m6 y6)) 1 1 1 y4 y5 y6 := rfl

end Kepler.Text
end
