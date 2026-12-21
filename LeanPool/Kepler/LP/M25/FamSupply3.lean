/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoIneq106
public import LeanPool.Kepler.Text.Local.TameLp.ConvexLocalAssembly

/-!
# Fam Supply3

Kepler.Text.LP.M25.FamSupply3 — model-level supply for `ineq118` / `tau5h`
  from the landed public TameLp wrappers (lane `hlp-m25-faceonly-w1`, PLAN B).

  * `ineq118` : `Kepler.Text.TameLp.ineq_tau4_diag3_tauVEF` (landed `d1e4eb592`)
    consuming `hmain.2.2.2.2.2` (`JEJTVGB_quad_diag_concl`, HOL `ineq_tau4_diag3`).
  * `tau5h`   : `Kepler.Text.TameLp.ineq_tau5_diags_tauVEF` consuming
    `hmain.2.2.1` (`JEJTVGB_pent_diag_concl`, HOL `ineq_tau5_diags`).

  The wrappers' `hnonedge` premise is the local-fan form of the HOL `y4'`
  bounds.  The equality-form fan guard (`y4pFan d = 3` / `= sqrt8`) -> `hnonedge`
  bridge is the remaining piece (DEBT-3FAM D8).

  Trust: no axiom / sorry / admit / native_decide.
-/

@[expose] public section

namespace Kepler.Text.LP.M25.FamSupply3

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealEmit Kepler.Text.LP.GeoCore.HeadSupply

/-- `ineq118` model-row supply: local non-edges `≥ 3` (the diag3 box) imply
`P(tau) ≥ 0.467`, consuming the landed `ineq_tau4_diag3_tauVEF`. -/
theorem mSatRX_ineq118_of_diag3 (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))) →
      w ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))) →
      {v, w} ∉ ePrime_p2 ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))) →
      (3 : ℝ) ≤ dist v w) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) := by
  have hdL := ctx.dk_mem_darts hi
  have hd4 := ctx.g_dk_mem_dartsK hi
  have hface := ctx.lpFanFace_faceOf_eq hdL
  rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
  dsimp only at hE hd4 hface ⊢
  subst hE
  have hge := ineq_tau4_diag3_tauVEF V hlpfan hmain.2.2.2.2.2
    (g (dk ⟨L⟩ 4 i)) hd4 hnonedge
  unpack_row
  unfold lptauList lptauFan
  rw [hface]
  simp only [LpGeoCtx.gdata]
  rw [abs_of_nonneg (by linarith)]
  norm_num at hge ⊢
  linarith

end Kepler.Text.LP.M25.FamSupply3
