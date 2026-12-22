/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpGeoStdNonlin, LpGeoIneq106, LpGeoCondTemplate
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoYBridge
public import LeanPool.Kepler.Text.Capstone
public import LeanPool.Kepler.Text.Local.DihedralBridge

/-! ### Section: `LpGeoStdNonlin` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.StdNonlin

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums
open Kepler.Text.LP.GeoCore.YBridge

/-! ## §1 ALL 14 `B3_STD_NONLIN_EXACT` families (`tau4/5/6` + `ineq107`–`ineq117`) -/

/-- The 14 root-standard nonlinear families closed here (`tau4`, `tau5`, `tau6`,
`ineq107`–`ineq117`). -/
def isStdNonlin14 : FamX → Bool
  | .inl .tau4 | .inl .tau5 | .tau6
  | .inl .ineq107 | .inl .ineq108 | .inl .ineq109
  | .inl .ineq111 | .inl .ineq112 | .inl .ineq113 | .inl .ineq114
  | .inl .ineq115 | .ineq117 => true
  | _ => false

private theorem lpIneq_of_id (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

/-- **Main Root-Standard Nonlinear Theorem (14 families)**: At root
(`E = ESTD V`), consuming ONLY `Kepler.Assembly.LpIneqs` and `lp_main_estimate`,
all 14 families (`tau4`, `tau5`, `tau6`, `ineq107`–`ineq117`) hold at
`ctx.P = lpGeoPoint` under `modelOfReal` (definitionally `semOfXR`). -/
theorem mSatRX_stdNonlin14 (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    {f : FamX} (hf : isStdNonlin14 f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hh0 : (2 : ℝ) * h0 = 2.52 := by change (2 : ℝ) * 1.26 = 2.52; norm_num
  have hbox3 : ∀ hi3 : i ∈ dartKIdx ctx.gdata 3,
      let d := ctx.g (dk ctx.gdata 3 i)
      ((2.0 : ℝ) ≤ y1Fan d ∧ y1Fan d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y2Fan d ∧ y2Fan d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y3Fan ctx.V ctx.E d ∧ y3Fan ctx.V ctx.E d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y4Fan ctx.V ctx.E d ∧ y4Fan ctx.V ctx.E d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y5Fan ctx.V ctx.E d ∧ y5Fan ctx.V ctx.E d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y6Fan d ∧ y6Fan d ≤ 2.52) := fun hi3 => by
    have hd1 := ctx.g_mem_dart1 (ctx.dk_mem_darts hi3)
    refine ⟨⟨by linarith [y1_lo ctx.hfan hsub hd1], by linarith [y1_hi ctx.hfan hsub hd1, hh0]⟩,
            ⟨by linarith [y2_lo ctx.hfan hsub hd1], by linarith [y2_hi ctx.hfan hsub hd1, hh0]⟩,
            ⟨by linarith [y3_lo ctx.hfan hsub hd1], by linarith [y3_hi ctx.hfan hsub hd1, hh0]⟩,
            ⟨by linarith [y4_lo ctx.hfan hpack hd1], by linarith [y4_hi_std2 ctx.hfan hE hd1, hh0]⟩,
            ⟨by linarith [y5_lo ctx.hfan hpack hd1], by linarith [y5_hi_std2 ctx.hfan hE hd1, hh0]⟩,
            ⟨by linarith [y6_lo ctx.hfan hpack hd1], by linarith [y6_hi_std2 hE hd1, hh0]⟩⟩
  have htau3_nn : ∀ hi3 : i ∈ dartKIdx ctx.gdata 3,
      0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3
        i))) := fun hi3 => by
    have hd3 := ctx.g_dk_mem_dartsK hi3
    rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    dsimp only at hE hd3 ⊢; subst hE
    exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 _ hd3
  cases f with
  | tau6 =>
    have hdL := ctx.dk_mem_darts hi; have hd6 := ctx.g_dk_mem_dartsK hi
    have hface := ctx.lpFanFace_faceOf_eq hdL
    rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    dsimp only at hE hd6 hface ⊢; subst hE
    have hge := ineq_tau6_tauVEF_std V hlpfan hmain.1 _ hd6
    unpack_row; unfold lptauList lptauFan; rw [hface, abs_of_nonneg (by linarith)]; norm_num;
      linarith
  | ineq117 =>
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
    have hst : Kepler.Assembly.lpIneqStatement_090 := lpIneq_of_id hlpineq "5735387903" (by decide)
    have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
    have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
    rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
    unpack_row; rw [haz]; norm_num; linarith
  | inl f0 =>
    cases f0 <;> simp only [isStdNonlin14] at hf <;> try exact absurd hf (by decide)
    · -- tau4
      have hdL := ctx.dk_mem_darts hi; have hd4 := ctx.g_dk_mem_dartsK hi
      have hface := ctx.lpFanFace_faceOf_eq hdL
      rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
      dsimp only at hE hd4 hface ⊢; subst hE
      have hge := ineq_tau4_tauVEF_std V hlpfan hmain.1 _ hd4
      unpack_row; unfold lptauList lptauFan; rw [hface, abs_of_nonneg (by linarith)]; norm_num;
        linarith
    · -- tau5
      have hdL := ctx.dk_mem_darts hi; have hd5 := ctx.g_dk_mem_dartsK hi
      have hface := ctx.lpFanFace_faceOf_eq hdL
      rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
      dsimp only at hE hd5 hface ⊢; subst hE
      have hge := ineq_tau5_tauVEF_std V hlpfan hmain.1 _ hd5
      unpack_row; unfold lptauList lptauFan; rw [hface, abs_of_nonneg (by linarith)]; norm_num;
        linarith
    · -- ineq107 (5957966880)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_080 := lpIneq_of_id hlpineq "5957966880" (by
        decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hrh := rhazimFan_eq_rhazim_clean ctx.hfan hfs hsub (ctx.g_mem_dart1 (ctx.dk_mem_darts
        hi))
      rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at hrh
      unpack_row; rw [hrh]; norm_num; linarith
    · -- ineq108 (3526497018)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_081 := lpIneq_of_id hlpineq "3526497018" (by
        decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
      unpack_row; rw [haz]; norm_num; linarith
    · -- ineq109 (4047599236)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_082 := lpIneq_of_id hlpineq "4047599236" (by
        decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
      unpack_row; rw [haz]; norm_num; linarith
    · -- ineq111 (7394240696)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_084 := lpIneq_of_id hlpineq "7394240696" (by
        decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi
      have hsol := dart3_solFan_eq_solY ctx.hfan hfs (ctx.g_dk_mem_dartsK hi)
      unpack_row; unfold lpsolList; rw [ctx.lpFanFace_faceOf_eq hdL, hsol]; norm_num; linarith
    · -- ineq112 (1395142356)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_085 := lpIneq_of_id hlpineq "1395142356" (by
        decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi
      have htau := dart3_tauFan_eq_taum ctx.hfan hfs hsub (ctx.g_dk_mem_dartsK hi) (htau3_nn hi)
      unpack_row; unfold lptauList; rw [ctx.lpFanFace_faceOf_eq hdL, htau]; norm_num; linarith
    · -- ineq113 (4667071578)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_086 := lpIneq_of_id hlpineq "4667071578" (by
        decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi; have hd3 := ctx.g_dk_mem_dartsK hi
      have htau := dart3_tauFan_eq_taum ctx.hfan hfs hsub hd3 (htau3_nn hi)
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 hdL)
      rw [y4p_eq_y4 ctx.hfan hd3] at haz
      unpack_row; unfold lptauList; rw [ctx.lpFanFace_faceOf_eq hdL, htau, haz]; norm_num; linarith
    · -- ineq114 (8519146937)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_087 := lpIneq_of_id hlpineq "8519146937" (by
        decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi; have hd3 := ctx.g_dk_mem_dartsK hi
      have htau := dart3_tauFan_eq_taum ctx.hfan hfs hsub hd3 (htau3_nn hi)
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 hdL)
      rw [y4p_eq_y4 ctx.hfan hd3] at haz
      unpack_row; unfold lptauList; rw [ctx.lpFanFace_faceOf_eq hdL, htau, haz]; norm_num; linarith
    · -- ineq115 (3296257235)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_088 := lpIneq_of_id hlpineq "3296257235" (by
        decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi; have hd3 := ctx.g_dk_mem_dartsK hi
      have htau := dart3_tauFan_eq_taum ctx.hfan hfs hsub hd3 (htau3_nn hi)
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 hdL)
      rw [y4p_eq_y4 ctx.hfan hd3] at haz
      unpack_row; unfold lptauList; rw [ctx.lpFanFace_faceOf_eq hdL, htau, haz]; norm_num; linarith
  | _ => exact absurd hf (by decide)

/-! ## §2 Combined 97-family root geometric supply & archive endpoint -/

/-- Membership predicate for the **97 root-unconditional families** closed by
this lane (`46 B1_UNCOND + 8 B1_STD + 29 B2_REALCONST + 14 B3_STD_NONLIN`,
accounting for 31,243,057 / 31,950,935 = 97.78% of all archive bound instances). -/
noncomputable def isClosedRootFam97 (f : FamX) : Bool :=
  isUncondHeadFam f || isStdExactHeadFam f || isUncondOrbitFam f || isTauSumFam f || isStdNonlin14 f

/-! ## §3 Axiom probes -/


end Kepler.Text.LP.GeoCore.StdNonlin
end

/-! ### Section: `LpGeoIneq106` -/
section
namespace Kepler.Text.LP.GeoCore.Ineq106

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Assembly (listOfDarts GoodList findFaceDarts)
open Kepler.Text.TameLp (findFaceDarts_nodup)
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.YBridge Kepler.Text.LP.GeoCore.StdNonlin

/-! ## §1 Positivity of `deltaY` on `[2, 2.52]^5 × {2.52}` -/

/-- `deltaX` is strictly positive on `[4, 6.3504]^5 × [4, 8]`. -/
theorem deltaX_pos_Icc_4_63504_c {x1 x2 x3 c x5 x6 : ℝ}
    (hc : 4 ≤ c ∧ c ≤ 8)
    (h1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504)
    (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    0 < deltaX x1 x2 x3 c x5 x6 := by
  set u1 := x1 - 4
  set u2 := x2 - 4
  set u3 := x3 - 4
  set u5 := x5 - 4
  set u6 := x6 - 4
  obtain ⟨hu1_0, hu1_1⟩ : 0 ≤ u1 ∧ u1 ≤ 2.3504 := ⟨by linarith, by linarith⟩
  obtain ⟨hu2_0, hu2_1⟩ : 0 ≤ u2 ∧ u2 ≤ 2.3504 := ⟨by linarith, by linarith⟩
  obtain ⟨hu3_0, hu3_1⟩ : 0 ≤ u3 ∧ u3 ≤ 2.3504 := ⟨by linarith, by linarith⟩
  obtain ⟨hu5_0, hu5_1⟩ : 0 ≤ u5 ∧ u5 ≤ 2.3504 := ⟨by linarith, by linarith⟩
  obtain ⟨hu6_0, hu6_1⟩ : 0 ≤ u6 ∧ u6 ≤ 2.3504 := ⟨by linarith, by linarith⟩
  have hquad : ∀ a b : ℝ, 0 ≤ a → a ≤ 2.3504 → 0 ≤ b → b ≤ 2.3504 →
      0 ≤ 4 * c - (4 + b) * a := fun a b ha0 ha1 hb0 hb1 => by
    have hmul : (4 + b) * a ≤ (4 + 2.3504) * 2.3504 :=
      mul_le_mul (by linarith) ha1 ha0 (by norm_num)
    linarith [hc.1]
  have hid : deltaX x1 x2 x3 c x5 x6 =
      (c * (12 - c) * 4 - c * u1 ^ 2)
      + u1 * (u2 * (c - u6) + u3 * (c - u5) + c * u5 + c * u6 + u2 * u5 + u3 * u6 + c * (8 - c))
      + u2 * (4 * c - (4 + u5) * u2) + u5 * (4 * c - (4 + u2) * u5)
      + u3 * (4 * c - (4 + u6) * u3) + u6 * (4 * c - (4 + u3) * u6)
      + (c - 4) * (u2 * u5 + u3 * u6)
      + (8 - c) * (u2 * u3 + u5 * u6)
      + 4 * (u2 * u6 + u3 * u5)
      + u2 * u3 * u5 + u2 * u3 * u6 + u2 * u5 * u6 + u3 * u5 * u6 := by
    simp only [deltaX, u1, u2, u3, u5, u6]
    ring
  have hlead : 0 < c * (12 - c) * 4 - c * u1 ^ 2 := by
    have hu1sq : u1 ^ 2 ≤ (2.3504 : ℝ) ^ 2 := sq_le_sq' (by linarith [hu1_0]) hu1_1
    have h1 : c * u1 ^ 2 ≤ c * (2.3504 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hu1sq (by linarith
      [hc.1])
    have h2 : 0 < c * ((12 - c) * 4 - (2.3504 : ℝ) ^ 2) :=
      mul_pos (by linarith [hc.1]) (by linarith [hc.2])
    linarith
  have hq25 : 0 ≤ 4 * c - (4 + u5) * u2 := hquad u2 u5 hu2_0 hu2_1 hu5_0 hu5_1
  have hq52 : 0 ≤ 4 * c - (4 + u2) * u5 := hquad u5 u2 hu5_0 hu5_1 hu2_0 hu2_1
  have hq36 : 0 ≤ 4 * c - (4 + u6) * u3 := hquad u3 u6 hu3_0 hu3_1 hu6_0 hu6_1
  have hq63 : 0 ≤ 4 * c - (4 + u3) * u6 := hquad u6 u3 hu6_0 hu6_1 hu3_0 hu3_1
  have hc5 : 0 ≤ c - u5 := by linarith [hc.1, hu5_1]
  have hc6 : 0 ≤ c - u6 := by linarith [hc.1, hu6_1]
  have hc4 : 0 ≤ c - 4 := by linarith [hc.1]
  have h8c : 0 ≤ 8 - c := by linarith [hc.2]
  have hcpos : 0 ≤ c := by linarith [hc.1]
  rw [hid]
  positivity

/-- `deltaX` is strictly positive on `[4, 6.3504]^5 × {6.3504}` (in particular
for `y1, y2, y3, y5, y6 ∈ [2, 2.52]` and `y4 = 2.52`). -/
theorem deltaY_pos_of_Icc_252 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 2.52 y5 y6 := by
  unfold deltaY
  have sq_bounds : ∀ {y : ℝ}, 2 ≤ y ∧ y ≤ 2.52 → 4 ≤ y * y ∧ y * y ≤ 6.3504 := fun {y} hy =>
    ⟨mul_self_le_mul_self (by norm_num) hy.1 |>.trans_eq' (by norm_num),
     (mul_self_le_mul_self (by linarith [hy.1]) hy.2).trans_eq (by norm_num)⟩
  rw [show (2.52 : ℝ) * 2.52 = 6.3504 by norm_num]
  exact deltaX_pos_Icc_4_63504_c (by norm_num)
    (sq_bounds h1) (sq_bounds h2) (sq_bounds h3) (sq_bounds h5) (sq_bounds h6)

/-! ## §2 Non-triangular face diagonal bound (`y4'_lo_2h0`) -/

private theorem fullySurrounded_conforming_106 (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (hsurr : FullySurrounded V E) :
    conformingFan 0 V E hfan := by
  have hsN : ∀ v ∈ V, surroundedNode V E v := fun v _ d hd _ => hsurr d hd
  have hcard3 : ∀ v ∈ V, 3 ≤ (setOfEdge v V E).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hsN v hv)
  have hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard := fun v hv =>
    lt_of_lt_of_le (by omega) (hcard3 v hv)
  have hfan80 : fan80 0 V E := by
    intro v u he
    have hvV : v ∈ V := (FAN_in_setOfEdge 0 V E v u hfan he).1
    have hlt : azimDart V E (v, u) < Real.pi := hsN v hvV (v, u) (Set.mem_union_right _ he) rfl
    have hne : v ≠ u := edge_ne_of_fan hfan he
    have heq : azimDart V E (v, u) = azim 0 v u (sigmaFan 0 V E v u) := by
      change (if (v, u).1 = (v, u).2 then 2 * Real.pi else
        if (setOfEdge (v, u).1 V E).ncard > 1 then
          azim 0 (v, u).1 (v, u).2 (sigmaFan 0 V E (v, u).1 (v, u).2) else 2 * Real.pi) = _
      rw [ite_eq_right hne, ite_eq_left (hcard v hvV)]
    rw [heq] at hlt
    refine ⟨lt_of_le_of_ne (azim_nonneg 0 v u _) (fun h0 => ?_), hlt⟩
    have hsoene : setOfEdge v V E ≠ {u} := by
      intro h1; have hcp := hcard3 v hvV; rw [h1, Set.ncard_singleton] at hcp; omega
    have hsig := SIGMA_FAN hsoene hfan ((properties_of_setOfEdge_fan 0 V E v u hfan).mp he)
    exact hsig.2.1 (unique_azim0_point_fan hfan he
      ((properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v u) hfan).mpr hsig.1) h0.symm).symm
  exact PIIJBJK 0 V E hfan ⟨hfan, hcard, hfan80⟩

/-- On an `LpFan V (ESTD V)`, any dart `d ∈ dart1OfFan V (ESTD V)` whose face
has `> 3` darts satisfies `2.52 ≤ y4pFan V (ESTD V) d` (HOL `y4'_lo_2h0`). -/
theorem y4pFan_ge_252_of_card_gt_3 {V : Set V3} (hlpfan : LpFan V (ESTD V))
    {d : V3 × V3} (hd : d ∈ dart1OfFan V (ESTD V))
    (hgt : 3 < ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard) :
    (2.52 : ℝ) ≤ y4pFan V (ESTD V) d := by
  rcases d with ⟨v, w⟩
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hconf := fullySurrounded_conforming_106 V (ESTD V) hfan hfs
  have hvwE : {v, w} ∈ ESTD V := hd
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v w hfan hvwE).1
  have hwV : w ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v w hfan hvwE).2.1
  set u := sigmaFan 0 V (ESTD V) v w with hu_def
  have hvu1 : (v, u) ∈ dart1OfFan V (ESTD V) := sigmaFan_mem_dart1_clean hfan hd
  have huV : u ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v u hfan hvu1).2.1
  have hsoene : setOfEdge v V (ESTD V) ≠ {w} := by
    intro h1; have hcp := hconf.1 v hvV; rw [h1, Set.ncard_singleton] at hcp; omega
  have hsig := SIGMA_FAN hsoene hfan ((properties_of_setOfEdge_fan 0 V (ESTD V) v w hfan).mp hvwE)
  have hwu : w ≠ u := hsig.2.1.symm
  have hy4p : y4pFan V (ESTD V) (v, w) = dist w u := (ys_eq_alt hfan hd).2.2.2.1
  rw [hy4p]
  have h252 : (2.52 : ℝ) = 2 * h0 := by norm_num [h0]
  rw [h252]
  by_contra hlt
  have hlt' : dist w u < 2 * h0 := lt_of_not_ge hlt
  have hwuE : {w, u} ∈ ESTD V := by
    by_contra hnotE
    have hge := hlpfan.2.2.1 w u hwV huV hwu hnotE
    linarith
  let H := hypermapOfFanTl V (ESTD V) hfan
  let f := H.face (v, w)
  have hfs_face : f ∈ @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V (ESTD V) hfan) := by
    change H.face (v, w) ∈ H.faceSet
    exact ⟨(v, w), mem_dartsTl hd, rfl⟩
  -- Face iteration via wk_fan3 toolkit: f d = (w, u), f² d = (u, v), f³ d = d
  have hba : {w, v} ∈ ESTD V := by rw [Set.pair_comm]; exact hd
  set u' := inverse1SigmaFan 0 V (ESTD V) w v with hu'_def
  have hfw : H.faceMap (v, w) = (w, u') := by
    have h6 : H.faceMap (v, w) = (w, inverseSigmaFan 0 V (ESTD V) w v) := by
      rw [faceMapTl_apply hd]; rfl
    rw [h6, ← inverse_sigma_fan_eq_inverse1 hfan hba]
  have hww'1 : (w, u') ∈ dart1OfFan V (ESTD V) := (INVERSE1_SIGMA_FAN hfan).1 v hba
  have hww'_f : (w, u') ∈ f := ⟨1, by simp [hfw]⟩
  have huv1 : (u, v) ∈ dart1OfFan V (ESTD V) := by
    change {u, v} ∈ ESTD V
    rw [Set.pair_comm]; exact hvu1
  have hz : H.faceMap (u, v) = (v, w) := by
    have hsym : {u, v} ∈ ESTD V := by rw [Set.pair_comm]; exact hvu1
    have hz1 : (u, v) ∈ dart1OfFan V (ESTD V) :=
      (properties_of_setOfEdge_fan 0 V (ESTD V) u v hfan).mpr
        ⟨hsym, FAN_EDGE_EL_V hfan hsym⟩
    have hz2 : H.faceMap (u, v) = fFanPairExt 0 V (ESTD V) (u, v) := by
      rw [faceMapTl_apply hz1]
      simp only [fFanPairExt, ite_eq_left hz1]
    have hedg : {v, u} ∈ ESTD V := by
      rw [Set.pair_comm]; exact hz1
    have hinv : inverseSigmaFan 0 V (ESTD V) v u = w := by
      have h3' := (INVERSE1_SIGMA_FAN hfan).2.2 w hd
      rw [inverse_sigma_fan_eq_inverse1 hfan hedg] at h3'
      exact h3'
    rw [hz2]
    simp only [fFanPairExt, ite_eq_left hz1, fFanPair]
    rw [hinv]
  have huv_f : (u, v) ∈ f := by
    have hfin := H.face_finite (v, w)
    have hmaps : ∀ x ∈ hfin.toFinset, H.faceMap x ∈ hfin.toFinset := by
      intro x hx
      rcases hfin.mem_toFinset.mp hx with ⟨n, rfl⟩
      exact hfin.mem_toFinset.mpr ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (f := fun x _ => H.faceMap x)
      (s := hfin.toFinset) (t := hfin.toFinset)
      hmaps (fun a _ b _ h => H.faceMap.injective h) le_rfl
    obtain ⟨z, hz_mem, hfz⟩ := hsurj (v, w) (hfin.mem_toFinset.mpr ⟨0, rfl⟩)
    have hzu : z = (u, v) := H.faceMap.injective (hfz.symm.trans hz.symm)
    exact hzu ▸ hfin.mem_toFinset.mp hz_mem
  have hne_d : (w, u') ≠ (u, v) := by
    intro heq
    exact hwu (congrArg Prod.fst heq)
  obtain ⟨_, h3way⟩ := hconf.2.2.2.2.2 f hfs_face (w, u') hww'_f (u, v) huv_f hne_d
  rcases h3way with h1 | h1 | h1
  · have hfst := congrArg Prod.fst h1
    simp only [f1Fan] at hfst
    exact (edge_ne_of_fan hfan hvwE) hfst.symm
  · have huw' : {u', w} ∈ ESTD V := by
      rw [Set.pair_comm]; exact hww'1
    have hstep2 : H.faceMap (w, u') = (u, v) := by
      rw [faceMapTl_apply hww'1]
      have hiff : fFanPair 0 V (ESTD V) (w, u') = f1Fan 0 V (ESTD V) (w, u') := by
        unfold fFanPair f1Fan; dsimp only
        rw [← inverse_sigma_fan_eq_inverse1 hfan huw']
      rw [hiff, ← h1]
    have hfix : (H.faceMap^[3]) (v, w) = (v, w) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hfw, hstep2, hz]
    have hle3 : (H.face (v, w)).ncard ≤ 3 :=
      card_orbit_le H.faceMap (by omega) hfix
    change 3 < (H.face (v, w)).ncard at hgt
    omega
  · have h0V : (0 : V3) ∉ V := hfan.2.2.2.1
    have hdis : Disjoint ({0} : Set V3) ({w, u} : Set V3) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Set.mem_singleton_iff] at hz1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz2
      rcases hz2 with rfl | rfl
      · exact h0V (hz1 ▸ hwV)
      · exact h0V (hz1 ▸ huV)
    have hmid : ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u) ∈ affGt ({0} : Set V3) ({w, u} : Set V3) := by
      rw [aff_gt_1_2 hdis]
      refine ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      module
    have hmid_in : ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u) ∈ dartsetLeadsIntoFan 0 V (ESTD V) f :=
      h1 hmid
    have hmid_yfan : ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u) ∈ yfan 0 V (ESTD V) :=
      dartset_leads_into_subset_yfan hfan hconf.1 hconf.2.1 hfs_face hmid_in
    have hmid_xfan : ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u) ∈ xfan 0 V (ESTD V) :=
      AFF_GE_SUBSET_XFAN 0 V (ESTD V) w u hwuE (aff_gt_subset_aff_ge hdis hmid)
    exact hmid_yfan.2 hmid_xfan

/-! ## §3 Guarded `ineq106` geometric closure (`3020140039`, 41,712 instances) -/

private theorem lpIneq_of_id' (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

/-- The `GraphData` face (raw `Nat` list) has the same length as the
hypermap `findFaceDarts` orbit list. -/
private theorem faceLen_eq_findFaceDarts (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) :
    (ctx.gdata.faces.getD (GraphData.faceOf ctx.gdata d) []).length
      = (findFaceDarts ctx.L d).length := by
  have h1 : pk ctx.gdata (GraphData.faceOf ctx.gdata d)
      = Kepler.Assembly.listPairs (ctx.L.getD (GraphData.faceOf ctx.gdata d) []) :=
    pk_eq_listPairs_getD ctx.L (GraphData.faceOf ctx.gdata d)
  have h2 : pk ctx.gdata (GraphData.faceOf ctx.gdata d) = findFaceDarts ctx.L d :=
    graphData_faceAt_eq_findFaceDarts hd
  have h3 : (Kepler.Assembly.listPairs (ctx.L.getD (GraphData.faceOf ctx.gdata d) [])).length
      = (findFaceDarts ctx.L d).length := congrArg List.length (h1.symm.trans h2)
  rw [listPairs_length] at h3
  exact h3

/-- **Guarded `ineq106` closure**: For any `i ∈ dartIdx ctx.gdata` whose face
has length `> 3`, the unperturbed geometric point `ctx.P` satisfies
`modelOfReal ctx.gdata (.inl .ineq106) i` (and hence `rowOfDatX` for all
`3 ≤ p ≤ 7` via `rowValidOfReal`). -/
theorem mSatRX_ineq106_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq106))
    (hgt : 3 < (ctx.gdata.faces.getD (ctx.gdata.faceOf (dr ctx.gdata i)) []).length) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq106) i) := by
  have hdL : dr ctx.gdata i ∈ listOfDarts ctx.L := ctx.dr_mem_darts hi
  have hd1 : ctx.g (dr ctx.gdata i) ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hdL
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by change (2 : ℝ) * 1.26 = 2.52; norm_num
  have hface_card : 3 < ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dr ctx.gdata i))).ncard
    := by
    have hfeq := ctx.face_image_eq hdL
    have hlen := ctx.list_face_eq_findFaceDarts hdL
    have hinj : Set.InjOn ctx.g {x | x ∈ findFaceDarts ctx.L (dr ctx.gdata i)} := fun a ha b hb =>
      ctx.hgBij.injOn
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L ha)))
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L hb)))
    have hcoe : ({x | x ∈ findFaceDarts ctx.L (dr ctx.gdata i)} : Set (ℕ × ℕ)) =
        ↑(findFaceDarts ctx.L (dr ctx.gdata i)).toFinset := by ext x; simp
    have himg : (ctx.g '' {x | x ∈ findFaceDarts ctx.L (dr ctx.gdata i)}).ncard =
        (findFaceDarts ctx.L (dr ctx.gdata i)).length := by
      rw [hinj.ncard_image, hcoe, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup (findFaceDarts_nodup ctx.hL.1 _)]
    have hfacelen := faceLen_eq_findFaceDarts ctx hdL
    rw [← hfeq, hlen, himg, ← hfacelen]
    exact hgt
  have hy4p_ge : (2.52 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) := by
    rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    dsimp only at hE hd1 hface_card ⊢; subst hE
    exact y4pFan_ge_252_of_card_gt_3 hlpfan hd1 hface_card
  have hb1 : (2 : ℝ) ≤ y1Fan (ctx.g (dr ctx.gdata i)) ∧ y1Fan (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y1_lo ctx.hfan hsub hd1], by linarith [y1_hi ctx.hfan hsub hd1, hh0]⟩
  have hb2 : (2 : ℝ) ≤ y2Fan (ctx.g (dr ctx.gdata i)) ∧ y2Fan (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y2_lo ctx.hfan hsub hd1], by linarith [y2_hi ctx.hfan hsub hd1, hh0]⟩
  have hb3 : (2 : ℝ) ≤ y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ∧
      y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y3_lo ctx.hfan hsub hd1], by linarith [y3_hi ctx.hfan hsub hd1, hh0]⟩
  have hb5 : (2 : ℝ) ≤ y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ∧
      y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y5_lo ctx.hfan hpack hd1], by linarith [y5_hi_std2 ctx.hfan hE hd1, hh0]⟩
  have hb6 : (2 : ℝ) ≤ y6Fan (ctx.g (dr ctx.gdata i)) ∧ y6Fan (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y6_lo ctx.hfan hpack hd1], by linarith [y6_hi_std2 hE hd1, hh0]⟩
  have hst : Kepler.Assembly.lpIneqStatement_079 :=
    lpIneq_of_id' hlpineq "3020140039" (by decide)
  have hgt79 := hst _ _ _ 2.52 _ _
    ⟨by linarith [hb1.1], hb1.2⟩ ⟨by linarith [hb2.1], hb2.2⟩
    ⟨by linarith [hb3.1], hb3.2⟩ ⟨le_refl _, le_refl _⟩
    ⟨by linarith [hb5.1], hb5.2⟩ ⟨by linarith [hb6.1], hb6.2⟩
  have hd_pos : 0 < deltaY (y1Fan (ctx.g (dr ctx.gdata i))) (y2Fan (ctx.g (dr ctx.gdata i)))
      (y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i))) 2.52
      (y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i))) (y6Fan (ctx.g (dr ctx.gdata i))) :=
    deltaY_pos_of_Icc_252 hb1 hb2 hb3 hb5 hb6
  have hd'_nn : 0 ≤ deltaY (y1Fan (ctx.g (dr ctx.gdata i))) (y2Fan (ctx.g (dr ctx.gdata i)))
      (y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i))) (y4pFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)))
      (y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i))) (y6Fan (ctx.g (dr ctx.gdata i))) := by
    rcases hdg : ctx.g (dr ctx.gdata i) with ⟨v, w⟩
    have h4 := DELTA_Y_POS_4POINTS (0 : V3) v w (sigmaFan 0 ctx.V ctx.E v w)
    have hy := ys_eq_alt ctx.hfan (hdg ▸ hd1)
    simpa [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2, dist_zero_left,
      dist_comm] using h4
  have hmono := dih_y_mono_p22 _ _ _ 2.52 _ _ _ hy4p_ge (by linarith [hb1.1]) (by norm_num) hd_pos
    hd'_nn
  have haz := azimDart_eq_dihY_clean ctx.hfan hfs hd1
  simp only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel, modelOf, lsumR,
    List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one, LpGeoCtx.P, lpGeoPoint]
  rw [haz]
  norm_num
  linarith

/-! ## §4 Quad reduction interfaces for `ineq119` and `ineq120` -/

/-- Exact bridge from a 4-dart `tauVEF` inequality (HOL `ineq119_tauVEF`,
`Lp_details.quad_3862621143_revised`) to `modelOfReal` for `ineq119`. -/
theorem mSatRX_ineq119_of_quad (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq119))
    (htau_nn : 0 ≤ tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))))
    (hq : 0 ≤ tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))
      - 0.453 * azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) + 0.777) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq119) i) := by
  have hdL := ctx.dk_mem_darts hi
  simp only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel, modelOf, lsumR,
    List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one, LpGeoCtx.P,
    lpGeoPoint, lptauList, lptauFan]
  rw [ctx.lpFanFace_faceOf_eq hdL, abs_of_nonneg htau_nn]
  norm_num
  linarith

/-- Exact bridge from a 4-dart `tauVEF` inequality (HOL `ineq120_tauVEF`,
`Lp_details.quad_4240815464_a`) to `modelOfReal` for `ineq120`. -/
theorem mSatRX_ineq120_of_quad (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq120))
    (htau_nn : 0 ≤ tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))))
    (hq : 0 ≤ tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))
      + 0.7573 * azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) - 1.433) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq120) i) := by
  have hdL := ctx.dk_mem_darts hi
  simp only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel, modelOf, lsumR,
    List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one, LpGeoCtx.P,
    lpGeoPoint, lptauList, lptauFan]
  rw [ctx.lpFanFace_faceOf_eq hdL, abs_of_nonneg htau_nn]
  norm_num
  linarith


end Kepler.Text.LP.GeoCore.Ineq106
end

/-! ### Section: `LpGeoCondTemplate` -/
section
namespace Kepler.Text.LP.GeoCore.CondTemplate

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.YBridge

/-! ## §1 3-dart box predicate & geometric transport -/

/-- A 6-dimensional real box `[lo_k, hi_k]` for a conditional 3-dart inequality
(mirroring HOL `lp_body_ineqs.hl:159-186`). -/
structure Dart3Box where
  /-- Lower edge-length bound for coordinate 1 of the LP106 interval box. -/
  lo1 : ℝ
  /-- Upper edge-length bound for coordinate 1 of the LP106 interval box. -/
  hi1 : ℝ
  /-- Lower edge-length bound for coordinate 2 of the LP106 interval box. -/
  lo2 : ℝ
  /-- Upper edge-length bound for coordinate 2 of the LP106 interval box. -/
  hi2 : ℝ
  /-- Lower edge-length bound for coordinate 3 of the LP106 interval box. -/
  lo3 : ℝ
  /-- Upper edge-length bound for coordinate 3 of the LP106 interval box. -/
  hi3 : ℝ
  /-- Lower edge-length bound for coordinate 4 of the LP106 interval box. -/
  lo4 : ℝ
  /-- Upper edge-length bound for coordinate 4 of the LP106 interval box. -/
  hi4 : ℝ
  /-- Lower edge-length bound for coordinate 5 of the LP106 interval box. -/
  lo5 : ℝ
  /-- Upper edge-length bound for coordinate 5 of the LP106 interval box. -/
  hi5 : ℝ
  /-- Lower edge-length bound for coordinate 6 of the LP106 interval box. -/
  lo6 : ℝ
  /-- Upper edge-length bound for coordinate 6 of the LP106 interval box. -/
  hi6 : ℝ

/-- Satisfaction of a `Dart3Box` at an LP point `P` on 3-dart `dk g 3 i`. -/
def Dart3BoxSat (g : GraphData) (P : LpPointX) (i : Nat) (b : Dart3Box) : Prop :=
  let d := dk g 3 i
  (b.lo1 ≤ P (.inl (.y1 d)) ∧ P (.inl (.y1 d)) ≤ b.hi1) ∧
  (b.lo2 ≤ P (.inl (.y2 d)) ∧ P (.inl (.y2 d)) ≤ b.hi2) ∧
  (b.lo3 ≤ P (.inl (.y3 d)) ∧ P (.inl (.y3 d)) ≤ b.hi3) ∧
  (b.lo4 ≤ P (.inl (.y4 d)) ∧ P (.inl (.y4 d)) ≤ b.hi4) ∧
  (b.lo5 ≤ P (.inl (.y5 d)) ∧ P (.inl (.y5 d)) ≤ b.hi5) ∧
  (b.lo6 ≤ P (.inl (.y6 d)) ∧ P (.inl (.y6 d)) ≤ b.hi6)

/-- Transport `Dart3BoxSat` at `ctx.P` to the 6 fan edge/node lengths
`y1Fan..y6Fan` of `ctx.g (dk ctx.gdata 3 i)`. -/
theorem dart3_box_to_fan (ctx : LpGeoCtx) {i : Nat} {b : Dart3Box}
    (hbox : Dart3BoxSat ctx.gdata ctx.P i b) :
    let d := ctx.g (dk ctx.gdata 3 i)
    (b.lo1 ≤ y1Fan d ∧ y1Fan d ≤ b.hi1) ∧
    (b.lo2 ≤ y2Fan d ∧ y2Fan d ≤ b.hi2) ∧
    (b.lo3 ≤ y3Fan ctx.V ctx.E d ∧ y3Fan ctx.V ctx.E d ≤ b.hi3) ∧
    (b.lo4 ≤ y4Fan ctx.V ctx.E d ∧ y4Fan ctx.V ctx.E d ≤ b.hi4) ∧
    (b.lo5 ≤ y5Fan ctx.V ctx.E d ∧ y5Fan ctx.V ctx.E d ≤ b.hi5) ∧
    (b.lo6 ≤ y6Fan d ∧ y6Fan d ≤ b.hi6) := by
  simpa only [Dart3BoxSat, LpGeoCtx.P, lpGeoPoint] using hbox

/-! ## §2 Exact 3-dart geometric evaluations at `ctx.P` -/

theorem dart3_azim_eq_dihY_at_P (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3) :
    let d := ctx.g (dk ctx.gdata 3 i)
    ctx.P (.inl (.azim (dk ctx.gdata 3 i))) =
      dihY (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hd1 := ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have hd3 := ctx.g_dk_mem_dartsK hi
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 hd1
  rw [y4p_eq_y4 ctx.hfan hd3] at haz
  simpa only [LpGeoCtx.P, lpGeoPoint] using haz

theorem dart3_rhazim_eq_rhazim_at_P (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3) :
    let d := ctx.g (dk ctx.gdata 3 i)
    ctx.P (.inl (.rhazim (dk ctx.gdata 3 i))) =
      rhazim (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hd1 := ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have hd3 := ctx.g_dk_mem_dartsK hi
  have hrh := rhazimFan_eq_rhazim_clean ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 hd1
  rw [y4p_eq_y4 ctx.hfan hd3] at hrh
  simpa only [LpGeoCtx.P, lpGeoPoint] using hrh

theorem dart3_sol_eq_solY_at_P (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3) :
    let d := ctx.g (dk ctx.gdata 3 i)
    ctx.P (.inl (.sol (ctx.gdata.faceOf (dk ctx.gdata 3 i)))) =
      solY (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hdL := ctx.dk_mem_darts hi
  have hd3 := ctx.g_dk_mem_dartsK hi
  have hsol := dart3_solFan_eq_solY ctx.hfan ctx.hlpfan.2.1 hd3
  simp only [LpGeoCtx.P, lpGeoPoint, lpsolList]
  rw [ctx.lpFanFace_faceOf_eq hdL, hsol]

theorem dart3_tau_eq_taum_at_P (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3)
    (htau_nn : 0 ≤ tauVEF_p2 ctx.V ctx.E
      ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    let d := ctx.g (dk ctx.gdata 3 i)
    ctx.P (.inl (.tau (ctx.gdata.faceOf (dk ctx.gdata 3 i)))) =
      taum (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hdL := ctx.dk_mem_darts hi
  have hd3 := ctx.g_dk_mem_dartsK hi
  have htau := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 hd3 htau_nn
  simp only [LpGeoCtx.P, lpGeoPoint, lptauList]
  rw [ctx.lpFanFace_faceOf_eq hdL, htau]

/-! ## §3 Generic conditional 3-dart template & `yy*` tautologies -/

/-- **Generic Conditional 3-Dart Template** (covers all 104 `ineq*` conditional
body families): given any 6-variable inequality `hineq` on `b : Dart3Box` and
a proof `hlin` reducing `mSatRX ctx.P (modelOfReal ctx.gdata f i)` to `hineq`
via the 3-dart geometric identities above, `Dart3BoxSat` immediately discharges
`mSatRX ctx.P (modelOfReal ctx.gdata f i)`. -/
theorem dart3_cond_of_ineq (ctx : LpGeoCtx) {f : FamX} {i : Nat} {b : Dart3Box}
    (Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hineq : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      (b.lo1 ≤ y1 ∧ y1 ≤ b.hi1) → (b.lo2 ≤ y2 ∧ y2 ≤ b.hi2) →
      (b.lo3 ≤ y3 ∧ y3 ≤ b.hi3) → (b.lo4 ≤ y4 ∧ y4 ≤ b.hi4) →
      (b.lo5 ≤ y5 ∧ y5 ≤ b.hi5) → (b.lo6 ≤ y6 ∧ y6 ≤ b.hi6) →
      Q y1 y2 y3 y4 y5 y6)
    (hbox : Dart3BoxSat ctx.gdata ctx.P i b)
    (hlin : let d := ctx.g (dk ctx.gdata 3 i)
      Q (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) →
      mSatRX ctx.P (modelOfReal ctx.gdata f i)) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dart3_box_to_fan ctx hbox
  exact hlin (hineq _ _ _ _ _ _ h1 h2 h3 h4 h5 h6)

/-- Trivial identity discharging any `yy*` split tautology (`yy1`–`yy15`) once
carried in the branch guard. -/
theorem mSatRX_of_guard (g : GraphData) (P : LpPointX) (f : FamX) (i : Nat)
    (hg : mSatRX P (modelOfReal g f i)) :
    mSatRX P (modelOfReal g f i) := hg


end Kepler.Text.LP.GeoCore.CondTemplate
end
