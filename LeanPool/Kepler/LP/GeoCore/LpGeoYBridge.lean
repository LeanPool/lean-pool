/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpGeoHeadSupply, LpGeoOrbitSums, LpGeoYBridge
module

public import LeanPool.Kepler.LP.GeoCore.LpGraphIsoBridge
public import LeanPool.Kepler.Text.Local.DihedralBridge
public import LeanPool.Kepler.Text.Local.FullySurroundedSlice
public import LeanPool.Kepler.Text.Local.PolarPerimeter

/-! ### Section: `LpGeoHeadSupply` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.HeadSupply

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP Kepler.Text.LP.G5
open GraphData (oppDart)
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge

/-! ## §1 Fan-side arithmetic helpers -/

theorem lmfun_le_one_of_ge_one {t : ℝ} (ht : 1 ≤ t) : lmfun t ≤ 1 := by
  unfold lmfun
  split
  · have hh0 : (0 : ℝ) < h0 - 1 := by change (0 : ℝ) < 1.26 - 1; norm_num
    rw [div_le_iff₀ hh0]
    have : h0 = 1.26 := rfl
    nlinarith
  · norm_num

theorem lplnFan_eq_linear {v : V3} (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0) :
    lplnFan v = ((lndefM : ℚ) : ℝ) - ((inv052M : ℚ) : ℝ) * lpynFan v := by
  unfold lplnFan lpynFan lmfun lndefM inv052M
  have hh0 : h0 = 1.26 := rfl
  rw [ite_eq_left (by rw [hh0] at hv ⊢; linarith)]
  rw [hh0]; norm_num; ring

theorem lprhoFan_eq_exact {v : V3} (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0) :
    lprhoFan v = 1 + lpConst1 * (1 - lplnFan v) := by
  have hle : lplnFan v ≤ 1 := lmfun_le_one_of_ge_one (by unfold lpynFan; linarith [hv.1])
  have hpos : 0 ≤ 1 + lpConst1 * (1 - lplnFan v) := by
    have := mul_nonneg lpConst1_nonneg_clean (show 0 ≤ 1 - lplnFan v by linarith)
    linarith
  exact abs_of_nonneg hpos

theorem lprhoFan_bounds {v : V3} (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0) :
    1 ≤ lprhoFan v ∧ lprhoFan v ≤ 1 + lpConst1 := by
  rw [lprhoFan_eq_exact hv]
  have h0 : 0 ≤ lplnFan v := lmfun_nonneg _
  have h1 : lplnFan v ≤ 1 := lmfun_le_one_of_ge_one (by unfold lpynFan; linarith [hv.1])
  have hm0 := mul_nonneg lpConst1_nonneg_clean h0
  have hm1 := mul_nonneg lpConst1_nonneg_clean (show 0 ≤ 1 - lplnFan v by linarith)
  constructor <;> linarith

/-! ## §2 Dispatch predicates & helper macro -/

/-- The 54 unconditional head families (`46 B1_UNCOND_EXACT + 8 non-sum B2_UNCOND_REALCONST`)
that hold for EVERY `LpGeoCtx` (root or split graph). -/
noncomputable def isUncondHeadFam : FamX → Bool
  | .inl .yn_lo | .inl .yn_hi | .inl .ln_lo | .inl .ln_hi
  | .inl .ln_def | .inl .ln_def_neg | .inl .rho_lo | .inl .rho_hi
  | .inl .rho_def | .rho_def_neg
  | .inl .tau_lo | .sol_lo
  | .inl .azim_lo | .inl .azim_hi
  | .inl .rhazim_lo | .inl .rhazim_hi
  | .inl .ye_lo | .inl .y1_lo | .inl .y1_hi | .inl .y2_lo | .inl .y2_hi
  | .inl .y3_lo | .inl .y3_hi | .inl .y4_lo | .inl .y5_lo | .inl .y6_lo
  | .inl .edge_sym | .inl .edge_sym_neg
  | .inl .y1_def | .inl .y1_def_neg | .inl .y2_def | .inl .y2_def_neg
  | .inl .y3_def | .inl .y3_def_neg | .inl .y4_def | .inl .y4_def_neg
  | .inl .y5_def | .inl .y5_def_neg | .inl .y6_def | .inl .y6_def_neg
  | .inl .RHA | .inl .RHB => true
  | _ => false

/-- The 8 root-standard (`E = ESTD V`) exact head families (`B1_STD_EXACT`). -/
noncomputable def isStdExactHeadFam : FamX → Bool
  | .inl .ye_hi | .yy10 | .inl .y4_hi | .inl .y5_hi | .inl .y6_hi
  | .y8_hi | .y9_hi | .inl .tau_hi => true
  | _ => false

/-- Expand a real linear-programming row and normalize its rational coefficients. -/
macro (name := unpackRow) "unpack_row" : tactic =>
  `(tactic| (
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
      LpGeoCtx.P, lpGeoPoint, List.map_cons, List.map_nil, lsumR, add_zero,
      Rat.cast_neg, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_div,
      Rat.cast_add, Rat.cast_mul, one_mul, neg_one_mul, mul_one]))

/-! ## §3 ALL 54 unconditional head families (`46 B1_UNCOND_EXACT + 8 B2`) -/

/-- **Main Unconditional Head Theorem (54 families)**: For ANY `LpGeoCtx`
(root OR split graph!), all 54 unconditional head/bound/def/symmetry/RHA/RHB
families hold at `ctx.P = lpGeoPoint` under `modelOfReal`. -/
theorem mSatRX_uncondHead (ctx : LpGeoCtx) {f : FamX}
    (hf : isUncondHeadFam f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hh0 : (2 : ℝ) * h0 = 2.52 := by change (2 : ℝ) * 1.26 = 2.52; norm_num
  cases f with
  | inl f0 =>
    cases f0 <;> simp only [isUncondHeadFam] at hf <;> try exact absurd hf (by decide)
    · -- rho_def
      unpack_row; rw [lprhoFan_eq_exact (yk_norm_v hsub (ctx.h_el_mem_V hi))]; linarith
    · -- ln_def
      unpack_row; rw [lplnFan_eq_linear (yk_norm_v hsub (ctx.h_el_mem_V hi))]; linarith
    · -- ln_def_neg
      unpack_row; rw [lplnFan_eq_linear (yk_norm_v hsub (ctx.h_el_mem_V hi))]; linarith
    · -- ln_hi
      unpack_row
      exact lmfun_le_one_of_ge_one (by unfold lpynFan; linarith [(yk_norm_v hsub (ctx.h_el_mem_V
        hi)).1])
    · -- ln_lo
      unpack_row; unfold lplnFan; linarith [lmfun_nonneg (lpynFan (ctx.h (el ctx.gdata i)) / 2)]
    · -- azim_hi
      unpack_row; exact le_of_lt (hfs _ (Set.mem_union_right _ (ctx.g_mem_dart1 (ctx.dr_mem_darts
        hi))))
    · -- azim_lo
      unpack_row; linarith [azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata i))]
    · -- rhazim_hi
      have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
      have hrho := (lprhoFan_bounds (yk_norm_v hsub (yk_in_dart_inV ctx.hfan hd1).1)).2
      have haz : azimDart ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ≤ Real.pi :=
        le_of_lt (hfs _ (Set.mem_union_right _ hd1))
      have h1 : lprhoFan (ctx.g (dr ctx.gdata i)).1 * azimDart ctx.V ctx.E (ctx.g (dr ctx.gdata i))
          ≤ (1 + lpConst1) * Real.pi :=
        mul_le_mul hrho haz (azimDart_nonneg _ _ _) (by linarith [lpConst1_nonneg_clean])
      have h2 : (1 + lpConst1) * Real.pi = Real.pi + sol0 := by
        unfold lpConst1; field_simp [ne_of_gt Real.pi_pos]
      unpack_row; change lprhoFan _ * azimDart _ _ _ ≤ _; linarith
    · -- rhazim_lo
      unpack_row
      have h0 : 0 ≤ lprhazimFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) :=
        ctx.nonnegP (.inl (.rhazim (dr ctx.gdata i)))
      linarith
    · -- rho_hi
      unpack_row; exact (lprhoFan_bounds (yk_norm_v hsub (ctx.h_el_mem_V hi))).2
    · -- rho_lo
      unpack_row; linarith [(lprhoFan_bounds (yk_norm_v hsub (ctx.h_el_mem_V hi))).1]
    · -- tau_lo
      unpack_row
      have h0 : 0 ≤ lptauList ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i := ctx.nonnegP (.inl (.tau i))
      linarith
    · -- yn_lo
      unpack_row; unfold lpynFan; linarith [(yk_norm_v hsub (ctx.h_el_mem_V hi)).1]
    · -- yn_hi
      unpack_row; unfold lpynFan; norm_num; linarith [(yk_norm_v hsub (ctx.h_el_mem_V hi)).2, hh0]
    · -- ye_lo
      unpack_row; unfold lpyeFan; linarith [yk_pack_dist ctx.hfan hpack (ctx.g_mem_dart1
        (ctx.dr_mem_darts hi))]
    · -- y1_def
      unpack_row; unfold y1Fan lpynFan; rw [ctx.hgdec]; linarith
    · -- y1_def_neg
      unpack_row; unfold y1Fan lpynFan; rw [ctx.hgdec]; linarith
    · -- y2_def
      unpack_row; unfold y2Fan lpynFan; rw [ctx.hgdec]; linarith
    · -- y2_def_neg
      unpack_row; unfold y2Fan lpynFan; rw [ctx.hgdec]; linarith
    · -- y3_def
      unpack_row; unfold y3Fan lpynFan; rw [← ctx.g_prevDart (ctx.dr_mem_darts hi), ctx.hgdec];
        linarith
    · -- y3_def_neg
      unpack_row; unfold y3Fan lpynFan; rw [← ctx.g_prevDart (ctx.dr_mem_darts hi), ctx.hgdec];
        linarith
    · -- y4_def
      unpack_row; unfold y4Fan lpyeFan; rw [← ctx.g_nextDart (ctx.dr_mem_darts hi)]; linarith
    · -- y4_def_neg
      unpack_row; unfold y4Fan lpyeFan; rw [← ctx.g_nextDart (ctx.dr_mem_darts hi)]; linarith
    · -- y5_def
      unpack_row; unfold y5Fan lpyeFan; rw [← ctx.g_prevDart (ctx.dr_mem_darts hi)]; linarith
    · -- y5_def_neg
      unpack_row; unfold y5Fan lpyeFan; rw [← ctx.g_prevDart (ctx.dr_mem_darts hi)]; linarith
    · -- y6_def
      unpack_row; unfold y6Fan lpyeFan; linarith
    · -- y6_def_neg
      unpack_row; unfold y6Fan lpyeFan; linarith
    · -- y1_lo..y6_lo, y1_hi..y3_hi
      unpack_row; linarith [y1_lo ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; norm_num; linarith [y1_hi ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)),
      hh0]
    · unpack_row; linarith [y2_lo ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; norm_num; linarith [y2_hi ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)),
      hh0]
    · unpack_row; linarith [y3_lo ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; norm_num; linarith [y3_hi ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)),
      hh0]
    · unpack_row; linarith [y4_lo ctx.hfan hpack (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; linarith [y5_lo ctx.hfan hpack (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; linarith [y6_lo ctx.hfan hpack (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · -- RHA
      have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
      have hrho := (lprhoFan_bounds (yk_norm_v hsub (yk_in_dart_inV ctx.hfan hd1).1)).1
      have hmul := mul_le_mul_of_nonneg_right hrho (azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata
        i)))
      unpack_row; change azimDart _ _ _ + -(lprhoFan _ * azimDart _ _ _) ≤ 0; linarith
    · -- RHB
      have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
      have hrho := (lprhoFan_bounds (yk_norm_v hsub (yk_in_dart_inV ctx.hfan hd1).1)).2
      have hmul := mul_le_mul_of_nonneg_right hrho (azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata
        i)))
      unpack_row; change lprhoFan _ * azimDart _ _ _ + -(1 + lpConst1) * azimDart _ _ _ ≤ 0;
        linarith
    · -- edge_sym
      unpack_row; unfold lpyeFan oppDart; rw [ctx.hgdec, ctx.hgdec, dist_comm]; linarith
    · -- edge_sym_neg
      unpack_row; unfold lpyeFan oppDart; rw [ctx.hgdec, ctx.hgdec, dist_comm]; linarith
  | rho_def_neg =>
    unpack_row; rw [lprhoFan_eq_exact (yk_norm_v hsub (ctx.h_el_mem_V hi))]; linarith
  | sol_lo =>
    unpack_row
    have h0 : 0 ≤ lpsolList ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i := ctx.nonnegP (.inl (.sol i))
    linarith
  | _ => exact absurd hf (by decide)

/-! ## §4 ALL 8 root-standard exact head families (`B1_STD_EXACT`) -/

theorem lpFanFace_mem_faceSet (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ faceIdx ctx.gdata) :
    lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i ∈
      (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceSet := by
  have hlt : i < ctx.L.length := List.mem_range.mp hi
  have hl_mem : ctx.L[i] ∈ ctx.L := List.getElem_mem hlt
  have hget : ctx.gdata.faces.getD i [] = ctx.L[i] := by
    change ctx.L.getD i [] = ctx.L[i]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hpos : 0 < (Kepler.Assembly.listPairs ctx.L[i]).length := by
    rw [listPairs_length]; exact List.length_pos_of_ne_nil (ctx.hL.2.1 _ hl_mem)
  have hrep_in_lp : repDart ctx.gdata i ∈ Kepler.Assembly.listPairs ctx.L[i] := by
    unfold repDart
    rw [hget, graphData_listPairs_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  have hrep_L : repDart ctx.gdata i ∈ listOfDarts ctx.L := by
    unfold listOfDarts; rw [List.mem_flatten]
    exact ⟨Kepler.Assembly.listPairs ctx.L[i], List.mem_map_of_mem hl_mem, hrep_in_lp⟩
  exact ⟨ctx.g (repDart ctx.gdata i), ctx.g_mem_dartsTl hrep_L, rfl⟩

/-- Direct standard-three `PerimeterBound` from `FAN_PERIMETER_LE_2PI` + `p21_hL_of_fullySurrounded`
(replaces obsolete `Kepler.Text.TameLpPerimeter.fully_surrounded_perimeter_bound'`). -/
theorem fully_surrounded_perimeter_bound_direct (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (hsurr : FullySurrounded V E) :
    PerimeterBound V E hfan := by
  intro f hf
  obtain ⟨d, hd, rfl⟩ := p20_face_representation (hypermapOfFanTl V E hfan) hf
  have hcl := p21_hL_of_fullySurrounded hfan hsurr d hd
  have hhedge : ∀ v ∈ vPrime_p2 V ((hypermapOfFanTl V E hfan).face d),
      ∃ w, {v, w} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face d) :=
    LOCAL_FAN_IMP_HEDGE hcl.1
  have hfin : ((hypermapOfFanTl V E hfan).face d).Finite :=
    orbitMap_finite (hypermapOfFanTl V E hfan).faceMap_permutes d
  rw [perimSumFaceArc V E _ hcl.1 hhedge hfin]
  rw [← FAN_PERIMETER hcl.1 hhedge]
  exact Kepler.Text.Local.FAN_PERIMETER_LE_2PI_of_fully_surrounded hcl hhedge
    (p21_azimInFan_lt_pi_of_fullySurrounded hfan hsurr d hd)

/-- Unconditional `Tame9a` on `hypermapOfFanTl V (ESTD V) hfan` for any contravening fan. -/
theorem contravening_tame9a (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) : Tame9a (hypermapOfFanTl V (ESTD V) hfan) :=
  CRTTXAT (fun V' hfan' hc' => JGTDEBU4 V' hc' hfan') V hc hfan
    (fully_surrounded_perimeter_bound_direct V (ESTD V) hfan
      (contravening_lp_fan_of_fan V hfan hc).2.1)

/-- Helper for `tau_hi` at `E = ESTD V`. -/
private theorem tau_hi_estd {V : Set V3} {hfan : FAN 0 V (ESTD V)}
    (hlpfan : LpFan V (ESTD V)) (hc : Kepler.Assembly.Contravening V)
    (hmain : lp_main_estimate) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFanTl V (ESTD V) hfan).faceSet) :
    |tauVEF_p2 V (ESTD V) f| ≤ ((tgtM : ℚ) : ℝ) := by
  have h9a : Tame9a (hypermapOfFanTl V (ESTD V) hlpfan.1) :=
    contravening_tame9a V hlpfan.1 hc
  have hadm1 := MQMSMAB_adm1 V hlpfan hmain h9a
  have hnonneg : ∀ f' ∈ (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet,
      0 ≤ tauVEF_p2 V (ESTD V) f' := by
    rintro f' ⟨d, hd, rfl⟩
    have hdt := hadm1 d hd
    have hd0 : 0 ≤ dTame ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard := by
      unfold dTame tgt
      split
      · norm_num
      · split
        · norm_num
        · split
          · norm_num
          · split <;> norm_num
    exact le_trans hd0 hdt
  have hfinFS : (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet.Finite :=
    (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet_finite
  have hle_sum : tauVEF_p2 V (ESTD V) f
      ≤ setSum (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet
          (fun f' => tauVEF_p2 V (ESTD V) f') := by
    rw [setSum, dite_eq_left hfinFS]
    exact Finset.single_le_sum (fun x hx => hnonneg x (hfinFS.mem_toFinset.mp hx))
      (hfinFS.mem_toFinset.mpr hf)
  have hsum := sum_tauVEF_upper_bound V (ESTD V) hlpfan.1 hlpfan.2.1 (le_of_lt hc.2.2.1)
  rw [abs_of_nonneg (hnonneg _ hf)]
  have htgt_eq : tgt = ((tgtM : ℚ) : ℝ) := by unfold tgt tgtM; norm_num
  linarith [four_pi_sub_20_sol0_lt_tgt]

/-- **Main Root-Standard Exact Head Theorem (8 families: `ye_hi, yy10, y4_hi,
y5_hi, y6_hi, y8_hi, y9_hi, tau_hi`)**: At root (`E = ESTD V`, `Contravening V`,
`lp_main_estimate`), all 8 `B1_STD_EXACT` families hold at `ctx.P = lpGeoPoint`. -/
theorem mSatRX_stdExactHead (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V) (hmain : lp_main_estimate)
    {f : FamX} (hf : isStdExactHeadFam f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  have hh0 : (2 : ℝ) * h0 = 2.52 := by change (2 : ℝ) * 1.26 = 2.52; norm_num
  cases f with
  | inl f0 =>
    cases f0 <;> simp only [isStdExactHeadFam] at hf <;> try exact absurd hf (by decide)
    · -- tau_hi
      have hf_mem := lpFanFace_mem_faceSet ctx hi
      rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
      dsimp only at hE hc hf_mem ⊢
      subst hE
      unpack_row; exact tau_hi_estd hlpfan hc hmain hf_mem
    · unpack_row; unfold lpyeFan; exact (yk_in_std hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))).2
    · unpack_row; exact y4_hi_std ctx.hfan hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))
    · unpack_row; exact y5_hi_std ctx.hfan hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))
    · unpack_row; exact y6_hi_std hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))
  | y8_hi =>
    unpack_row; norm_num; linarith [y8_hi_std ctx.hfan hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)),
      hh0]
  | y9_hi =>
    unpack_row; norm_num; linarith [y9_hi_std ctx.hfan hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)),
      hh0]
  | yy10 =>
    unpack_row; unfold lpyeFan; norm_num
    linarith [(yk_in_std hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))).1, hh0]
  | _ => exact absurd hf (by decide)

/-! ## §5 Guarded `RHBLO` and `RHBHI` (HOL `lp_ineqs_proofs.vhl:1359-1379`) -/

theorem mSatRX_RHBLO_guarded (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartIdx ctx.gdata)
    (hguard : ctx.P (.inl (.yn (dr ctx.gdata i).1)) ≤ 2.18) :
    mSatRX ctx.P (modelOfReal ctx.gdata .RHBLO i) := by
  have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
  have hv := yk_norm_v ctx.hlpfan.2.2.2.1 (yk_in_dart_inV ctx.hfan hd1).1
  have hyn : lpynFan (ctx.g (dr ctx.gdata i)).1 ≤ 2.18 := by
    unfold lpynFan; rw [ctx.hgdec]; exact hguard
  have hrho : lprhoFan (ctx.g (dr ctx.gdata i)).1 ≤ lpRho218 := by
    rw [lprhoFan_eq_exact hv, lplnFan_eq_linear hv]
    unfold lpRho218 lndefM inv052M
    have hlin : (1 : ℝ) - ((2.52 / 0.52 : ℝ) - (1 / 0.52 : ℝ) * lpynFan (ctx.g (dr ctx.gdata i)).1)
      ≤ 9 / 26 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlin lpConst1_nonneg_clean
    norm_num at hmul ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_right hrho (azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata
    i)))
  unpack_row; change lprhoFan _ * azimDart _ _ _ + -lpRho218 * azimDart _ _ _ ≤ 0; linarith

theorem mSatRX_RHBHI_guarded (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartIdx ctx.gdata)
    (hguard : 2.18 ≤ ctx.P (.inl (.yn (dr ctx.gdata i).1))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .RHBHI i) := by
  have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
  have hv := yk_norm_v ctx.hlpfan.2.2.2.1 (yk_in_dart_inV ctx.hfan hd1).1
  have hyn : 2.18 ≤ lpynFan (ctx.g (dr ctx.gdata i)).1 := by
    unfold lpynFan; rw [ctx.hgdec]; exact hguard
  have hrho : lpRho218 ≤ lprhoFan (ctx.g (dr ctx.gdata i)).1 := by
    rw [lprhoFan_eq_exact hv, lplnFan_eq_linear hv]
    unfold lpRho218 lndefM inv052M
    have hlin : (9 / 26 : ℝ) ≤ (1 : ℝ) - ((2.52 / 0.52 : ℝ) - (1 / 0.52 : ℝ) * lpynFan (ctx.g (dr
      ctx.gdata i)).1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlin lpConst1_nonneg_clean
    norm_num at hmul ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_right hrho (azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata
    i)))
  unpack_row; change lpRho218 * azimDart _ _ _ + -(lprhoFan _ * azimDart _ _ _) ≤ 0; linarith

/-! ## §6 Axiom probes -/


end Kepler.Text.LP.GeoCore.HeadSupply
end

/-! ### Section: `LpGeoOrbitSums` -/
section
namespace Kepler.Text.LP.GeoCore.OrbitSums

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listPairs listOfDarts findFaceDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply

/-! ## §1 Node-orbit sums (`azim_sum/_neg`, `rhazim_sum/_neg`) -/

private theorem node_image_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ctx.g '' (hypermapOfList ctx.L ctx.hL).node d
      = (hypermapOfFanTl ctx.V ctx.E ctx.hfan).node (ctx.g d) := by
  have hdH : d ∈ (hypermapOfList ctx.L ctx.hL).darts := List.mem_toFinset.mpr hd
  have hiter : ∀ n : ℕ,
      (hypermapOfFanTl ctx.V ctx.E ctx.hfan).nodeMap^[n] (ctx.g d)
        = ctx.g ((hypermapOfList ctx.L ctx.hL).nodeMap^[n] d) ∧
      (hypermapOfList ctx.L ctx.hL).nodeMap^[n] d ∈ (hypermapOfList ctx.L ctx.hL).darts := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hdH⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
          (ctx.hcomm _ ih.2).2.1]
      refine ⟨rfl, ?_⟩
      by_contra hnot
      have hfix := (hypermapOfList ctx.L ctx.hL).nodeMap_permutes _ hnot
      have hinj := (hypermapOfList ctx.L ctx.hL).nodeMap.injective hfix
      exact hnot (hinj.symm ▸ ih.2)
  ext y
  constructor
  · rintro ⟨x, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by simpa [Equiv.Perm.coe_pow] using (hiter n).1⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(hypermapOfList ctx.L ctx.hL).nodeMap^[n] d,
      ⟨n, by simp [Equiv.Perm.coe_pow]⟩,
      by simpa [Equiv.Perm.coe_pow] using (hiter n).1.symm⟩

private theorem nodeDarts_eq_node_orbit (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ nodeIdx ctx.gdata) :
    ∃ d0 ∈ listOfDarts ctx.L,
      d0.1 = el ctx.gdata i ∧
      (ctx.gdata.nodeDarts (el ctx.gdata i)).Nodup ∧
      ctx.g '' (↑(ctx.gdata.nodeDarts (el ctx.gdata i)).toFinset : Set (ℕ × ℕ))
        = (hypermapOfFanTl ctx.V ctx.E ctx.hfan).node (ctx.g d0) := by
  set x := el ctx.gdata i
  have hx_el : x ∈ Kepler.Text.TameLp.elementsOfList ctx.L := by
    have h1 := ctx.el_mem_elements hi
    rw [Point.mem_elements] at h1
    exact (List.mem_eraseDups).mpr h1
  have hmem_ns : {d | d ∈ listOfDarts ctx.L ∧ d.1 = x} ∈ nodesOfListSet ctx.L :=
    ⟨x, hx_el, rfl⟩
  rw [← ctx.hnodes] at hmem_ns
  rcases hmem_ns with ⟨d0, hd0H, hd0_eq⟩
  have hd0L : d0 ∈ listOfDarts ctx.L := List.mem_toFinset.mp hd0H
  have hd0_in : d0 ∈ orbitMap (hypermapOfList ctx.L ctx.hL).nodeMap d0 := ⟨0, rfl⟩
  rw [hd0_eq] at hd0_in
  have hnod : (ctx.gdata.nodeDarts x).Nodup := by
    unfold GraphData.nodeDarts
    rw [LpGeoCtx.gdata, graphData_darts_eq]
    exact ctx.hL.1.filter _
  have hcoe : (↑(ctx.gdata.nodeDarts x).toFinset : Set (ℕ × ℕ))
      = (hypermapOfList ctx.L ctx.hL).node d0 := by
    change _ = orbitMap (hypermapOfList ctx.L ctx.hL).nodeMap d0
    rw [hd0_eq]; ext d
    simp only [Finset.mem_coe, List.mem_toFinset, GraphData.nodeDarts,
      LpGeoCtx.gdata, graphData_darts_eq, List.mem_filter, beq_iff_eq, Set.mem_ofPred_eq]
  refine ⟨d0, hd0L, hd0_in.2, hnod, ?_⟩
  rw [hcoe, node_image_eq ctx hd0L]

/-- Exact geometric node sum: `∑_{d ∈ nodeDarts x} azim(d) = 2π`. -/
theorem lsumR_nodeDarts_azim (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ nodeIdx ctx.gdata) :
    lsumR ((ctx.gdata.nodeDarts (el ctx.gdata i)).map (fun d => ctx.P (.inl (.azim d))))
      = 2 * Real.pi := by
  obtain ⟨d0, hd0L, _, hnod, himg⟩ := nodeDarts_eq_node_orbit ctx hi
  have hfin : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).node (ctx.g d0)).Finite :=
    orbitMap_finite (hypermapOfFanTl ctx.V ctx.E ctx.hfan).nodeMap_permutes (ctx.g d0)
  have hbij : Set.BijOn ctx.g (↑(ctx.gdata.nodeDarts (el ctx.gdata i)).toFinset : Set (ℕ × ℕ))
      ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).node (ctx.g d0)) := by
    refine ⟨fun d hd => himg ▸ Set.mem_image_of_mem _ hd, ?_, fun y hy => by
      rw [← himg] at hy; exact hy⟩
    intro a ha b hb hab
    have haL : a ∈ listOfDarts ctx.L := by
      have := List.mem_toFinset.mp ha
      simp only [GraphData.nodeDarts, LpGeoCtx.gdata, graphData_darts_eq, List.mem_filter] at this
      exact this.1
    have hbL : b ∈ listOfDarts ctx.L := by
      have := List.mem_toFinset.mp hb
      simp only [GraphData.nodeDarts, LpGeoCtx.gdata, graphData_darts_eq, List.mem_filter] at this
      exact this.1
    exact ctx.hgBij.injOn (Finset.mem_coe.mpr (List.mem_toFinset.mpr haL))
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr hbL)) hab
  rw [lsumR_map_toFinset _ _ hnod]
  have htr := lsumR_bijOn (F := fun y => azimDart ctx.V ctx.E y) (f := ctx.g)
    (ctx.gdata.nodeDarts (el ctx.gdata i)) hnod _ hbij hfin
  change ∑ d ∈ (ctx.gdata.nodeDarts (el ctx.gdata i)).toFinset, azimDart ctx.V ctx.E (ctx.g d) = _
  rw [htr]
  have hsum := SUM_AZIM_DART_NODE_TL ctx.hfan (ctx.g_mem_dart1 hd0L)
    (fun d hd _ => ctx.hlpfan.2.1 d hd)
  rw [setSum, dite_eq_left hfin] at hsum
  exact hsum

/-- Exact geometric node sum: `∑_{d ∈ nodeDarts x} rhazim(d) = 2π · rho(x)`. -/
theorem lsumR_nodeDarts_rhazim (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ nodeIdx ctx.gdata) :
    lsumR ((ctx.gdata.nodeDarts (el ctx.gdata i)).map (fun d => ctx.P (.inl (.rhazim d))))
      = 2 * Real.pi * ctx.P (.inl (.rho (el ctx.gdata i))) := by
  have hpt : ∀ d ∈ ctx.gdata.nodeDarts (el ctx.gdata i),
      ctx.P (.inl (.rhazim d)) = ctx.P (.inl (.rho (el ctx.gdata i))) * ctx.P (.inl (.azim d)) := by
    intro d hd
    have hd1 : d.1 = el ctx.gdata i := by
      simp only [GraphData.nodeDarts, List.mem_filter, beq_iff_eq] at hd; exact hd.2
    change lprhoFan (ctx.g d).1 * azimDart ctx.V ctx.E (ctx.g d)
      = lprhoFan (ctx.h (el ctx.gdata i)) * azimDart ctx.V ctx.E (ctx.g d)
    rw [ctx.hgdec, hd1]
  have hfac : ∀ l : List (ℕ × ℕ),
      (∀ d ∈ l, ctx.P (.inl (.rhazim d)) = ctx.P (.inl (.rho (el ctx.gdata i))) * ctx.P (.inl (.azim
        d))) →
      lsumR (l.map (fun d => ctx.P (.inl (.rhazim d))))
        = ctx.P (.inl (.rho (el ctx.gdata i))) * lsumR (l.map (fun d => ctx.P (.inl (.azim d)))) :=
          by
    intro l hl
    induction l with
    | nil => simp [lsumR]
    | cons a t ih =>
      simp only [List.map_cons, lsumR]
      rw [hl a (List.mem_cons_self ..), ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
      ring
  rw [hfac _ hpt, lsumR_nodeDarts_azim ctx hi]; ring

/-! ## §2 Face-orbit sums (`sol_sum3..6`, `tau_sum3..6`, `sol_hi`) -/

private theorem sol_nonneg_clean (x : V3) (C : Set V3) : 0 ≤ sol x C := by
  unfold sol
  split
  · rename_i h
    exact div_nonneg (mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg)
      (pow_nonneg (le_of_lt (Classical.choose_spec h).1) 3)
  · exact le_refl 0

private theorem fullySurrounded_conforming_local (V : Set V3) (E : Set (Set V3))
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

/-- Under `FAN + FullySurrounded`, on any face `f ∈ faceSet`, `lpsolFan V E f`
equals both `sol 0 (dartsetLeadsIntoFan 0 V E f)` and the un-abs sum
`∑ azimDart - f.ncard * π + 2π`, and is bounded above by `4π`. -/
theorem lpsolFan_face_spec {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) :
    ∃ hfin : f.Finite,
      lpsolFan V E f = (∑ d ∈ hfin.toFinset, azimDart V E d) - (f.ncard : ℝ) * Real.pi + 2 * Real.pi
        ∧
      lpsolFan V E f ≤ 4 * Real.pi := by
  classical
  set H := hypermapOfFanTl V E hfan
  have hconf := fullySurrounded_conforming_local V E hfan hfs
  have hfeq2 : H.faceSet = @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) := rfl
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hfin : (H.face d0).Finite := H.face_finite d0
  have hdartmem : ∀ y ∈ H.face d0, y ∈ dartOfFan V E := fun y hy =>
    Set.mem_union_right _ (dartsTl_mem (H.face_subset_darts hd0 hy))
  have hA : ∀ y ∈ H.face d0, azimDart V E y = azimFan 0 V E y.1 y.2 := by
    intro y hy
    have hlt : azimDart V E y < Real.pi := hfs y (hdartmem y hy)
    have hyne : y.1 ≠ y.2 := by
      intro heq
      have h2 : azimDart V E y = 2 * Real.pi := by simp only [azimDart, ite_eq_left heq]
      linarith [Real.pi_pos]
    change (if y.1 = y.2 then 2 * Real.pi else azimFan 0 V E y.1 y.2) = _
    rw [ite_eq_right hyne]
  have h5 := hconf.2.2.2.2.1 (H.face d0) (by rw [← hfeq2]; exact ⟨d0, hd0, rfl⟩)
  have hsol_eq : sol 0 (dartsetLeadsIntoFan 0 V E (H.face d0))
      = (∑ x ∈ hfin.toFinset, azimDart V E x) - ((H.face d0).ncard : ℝ) * Real.pi + 2 * Real.pi :=
        by
    have h6 := h5.2.2
    have hz : ∑ᶠ y ∈ H.face d0, (azimFan 0 V E y.1 y.2 - Real.pi)
        = ∑ x ∈ hfin.toFinset, (azimFan 0 V E x.1 x.2 - Real.pi) := by
      conv_lhs => rw [← hfin.coe_toFinset, finsum_mem_coe_finset]
    have hS1 : ∑ x ∈ hfin.toFinset, azimFan 0 V E x.1 x.2
        = ∑ x ∈ hfin.toFinset, azimDart V E x :=
      Finset.sum_congr rfl fun x hx => (hA x (hfin.mem_toFinset.mp hx)).symm
    rw [hz, Finset.sum_sub_distrib, hS1, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card (H.face d0) hfin] at h6
    linarith
  have hsol_nn : 0 ≤ (∑ x ∈ hfin.toFinset, azimDart V E x)
      - ((H.face d0).ncard : ℝ) * Real.pi + 2 * Real.pi := by
    rw [← hsol_eq]; exact sol_nonneg_clean 0 _
  have hlpsol : lpsolFan V E (H.face d0)
      = (∑ x ∈ hfin.toFinset, azimDart V E x) - ((H.face d0).ncard : ℝ) * Real.pi + 2 * Real.pi :=
        by
    unfold lpsolFan
    rw [dite_eq_left hfin, abs_of_nonneg hsol_nn]
  have hle4 : lpsolFan V E (H.face d0) ≤ 4 * Real.pi := by
    rw [hlpsol, ← hsol_eq]
    have h4pi := SUM_SOL_IN_FACE_SET_EQ_4PI hfan hconf
    have hfinFS : H.faceSet.Finite := H.faceSet_finite
    have hsum : ∑ f' ∈ hfinFS.toFinset, sol 0 (dartsetLeadsIntoFan 0 V E f') = 4 * Real.pi := by
      have h1 : ∑ᶠ f' ∈ H.faceSet, sol 0 (dartsetLeadsIntoFan 0 V E f') = 4 * Real.pi := by
        simpa only [← hfeq2] using h4pi
      rw [← hfinFS.coe_toFinset, finsum_mem_coe_finset] at h1
      exact h1
    rw [← hsum]
    exact Finset.single_le_sum (fun x _ => sol_nonneg_clean 0 _)
      (hfinFS.mem_toFinset.mpr ⟨d0, hd0, rfl⟩)
  exact ⟨hfin, hlpsol, hle4⟩

private theorem face_pk_bij (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ faceIdx ctx.gdata) :
    (pk ctx.gdata i).Nodup ∧
    (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i).Finite ∧
    Set.BijOn ctx.g (↑(pk ctx.gdata i).toFinset : Set (ℕ × ℕ))
      (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i) ∧
    (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i).ncard = (ctx.L.getD i []).length := by
  have hlt : i < ctx.L.length := List.mem_range.mp hi
  have hl_mem : ctx.L[i] ∈ ctx.L := List.getElem_mem hlt
  have hget : ctx.L.getD i [] = ctx.L[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hpk_eq : pk ctx.gdata i = Kepler.Assembly.listPairs ctx.L[i] := by
    rw [LpGeoCtx.gdata, pk_eq_listPairs_getD, hget]
  have hpos : 0 < (pk ctx.gdata i).length := by
    rw [hpk_eq, listPairs_length]; exact List.length_pos_of_ne_nil (ctx.hL.2.1 _ hl_mem)
  have hrep_in : repDart ctx.gdata i ∈ pk ctx.gdata i := by
    unfold repDart
    have hf : GraphData.listPairs (ctx.gdata.faces.getD i []) = pk ctx.gdata i := by
      rw [graphData_listPairs_eq, hpk_eq]
      change Kepler.Assembly.listPairs (ctx.L.getD i []) = _
      rw [hget]
    rw [hf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  have hrep_L : repDart ctx.gdata i ∈ listOfDarts ctx.L := by
    unfold listOfDarts; rw [List.mem_flatten]
    exact ⟨Kepler.Assembly.listPairs ctx.L[i], List.mem_map_of_mem hl_mem, hpk_eq ▸ hrep_in⟩
  have hfind : findFaceDarts ctx.L (repDart ctx.gdata i) = pk ctx.gdata i :=
    hpk_eq ▸ findFaceDarts_eq_of_mem ctx.hL.1 hl_mem (hpk_eq ▸ hrep_in)
  have hnod : (pk ctx.gdata i).Nodup := hfind ▸ findFaceDarts_nodup ctx.hL.1 _
  have hface_eq : lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i
      = ctx.g '' (↑(pk ctx.gdata i).toFinset : Set (ℕ × ℕ)) := by
    unfold lpFanFace; rw [← ctx.face_image_eq hrep_L, ctx.list_face_eq_findFaceDarts hrep_L, hfind]
    congr 1; ext x; simp
  have hinj : Set.InjOn ctx.g (↑(pk ctx.gdata i).toFinset : Set (ℕ × ℕ)) := fun a ha b hb =>
    ctx.hgBij.injOn
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L (hfind.symm ▸
        List.mem_toFinset.mp ha))))
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L (hfind.symm ▸
        List.mem_toFinset.mp hb))))
  exact ⟨hnod, (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face_finite _,
    ⟨fun x hx => hface_eq.symm ▸ Set.mem_image_of_mem _ hx, hinj, fun y hy => hface_eq ▸ hy⟩,
    by rw [hface_eq, hinj.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod,
           hpk_eq, listPairs_length, hget]⟩

/-- Exact face `azim` sum for any `k`-face (`i ∈ faceKIdx g k`). -/
theorem lsumR_pk_azim (ctx : LpGeoCtx) {k i : Nat} (hi : i ∈ faceKIdx ctx.gdata k) :
    lsumR ((pk ctx.gdata i).map (fun d => ctx.P (.inl (.azim d))))
      = ctx.P (.inl (.sol i)) + ((k : ℝ) - 2) * Real.pi := by
  have hi_f : i ∈ faceIdx ctx.gdata := (List.mem_filter.mp hi).1
  have hlen : (ctx.L.getD i []).length = k := beq_iff_eq.mp (List.mem_filter.mp hi).2
  obtain ⟨hnod, _, hbij, hcard⟩ := face_pk_bij ctx hi_f
  obtain ⟨hfin2, hsol, _⟩ := lpsolFan_face_spec ctx.hfan ctx.hlpfan.2.1 (lpFanFace_mem_faceSet ctx
    hi_f)
  rw [lsumR_map_toFinset _ _ hnod]
  have htr := lsumR_bijOn (F := fun y => azimDart ctx.V ctx.E y) (f := ctx.g)
    (pk ctx.gdata i) hnod _ hbij hfin2
  change ∑ d ∈ (pk ctx.gdata i).toFinset, azimDart ctx.V ctx.E (ctx.g d) = _
  rw [htr]
  change _ = lpsolFan ctx.V ctx.E (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i) + _
  rw [hsol, hcard, hlen]; ring

/-- Exact face `rhazim` sum for any `k`-face where `0 ≤ tauVEF_p2`. -/
theorem lsumR_pk_rhazim (ctx : LpGeoCtx) {k i : Nat} (hi : i ∈ faceKIdx ctx.gdata k)
    (htau_nn : 0 ≤ tauVEF_p2 ctx.V ctx.E (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i)) :
    lsumR ((pk ctx.gdata i).map (fun d => ctx.P (.inl (.rhazim d))))
      = ctx.P (.inl (.tau i)) + ((k : ℝ) - 2) * (Real.pi + sol0) := by
  have hi_f : i ∈ faceIdx ctx.gdata := (List.mem_filter.mp hi).1
  have hlen : (ctx.L.getD i []).length = k := beq_iff_eq.mp (List.mem_filter.mp hi).2
  obtain ⟨hnod, hfin, hbij, hcard⟩ := face_pk_bij ctx hi_f
  rw [lsumR_map_toFinset _ _ hnod]
  have htr := lsumR_bijOn (F := fun y => lprhazimFan ctx.V ctx.E y) (f := ctx.g)
    (pk ctx.gdata i) hnod _ hbij hfin
  change ∑ d ∈ (pk ctx.gdata i).toFinset, lprhazimFan ctx.V ctx.E (ctx.g d) = _
  rw [htr]
  change _ = |tauVEF_p2 ctx.V ctx.E (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i)| + _
  rw [abs_of_nonneg htau_nn]
  unfold tauVEF_p2
  rw [setSum, dite_eq_left hfin, hcard, hlen]
  have hsum_eq : ∑ x ∈ hfin.toFinset, lprhazimFan ctx.V ctx.E x
      = ∑ x ∈ hfin.toFinset, azimDart ctx.V ctx.E x * (1 + sol0 / Real.pi * (1 - lmfun (hDart_p2
        x))) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_f := hfin.mem_toFinset.mp hx
    obtain ⟨d0, hd0, heq⟩ := lpFanFace_mem_faceSet ctx hi_f
    have hx_f' : x ∈ (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face d0 := by
      change x ∈ orbitMap (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap d0
      rw [heq]; exact hx_f
    have hx1 : x ∈ dart1OfFan ctx.V ctx.E :=
      dartsTl_mem ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face_subset_darts hd0 hx_f')
    have hv := yk_norm_v ctx.hlpfan.2.2.2.1 (yk_in_dart_inV ctx.hfan hx1).1
    have hrho := lprhoFan_eq_exact hv
    change lprhoFan x.1 * azimDart ctx.V ctx.E x = _
    rw [hrho]
    unfold lpConst1 lplnFan lpynFan hDart_p2; ring
  rw [hsum_eq]; ring

/-! ## §3 Unified dispatch for all 21 `B2_UNCOND_REALCONST` orbit-sum/sol_hi families -/

/-- The 13 unconditional orbit-sum & `sol_hi` families (valid for ANY `LpGeoCtx`). -/
def isUncondOrbitFam : FamX → Bool
  | .inl .azim_sum | .inl .azim_sum_neg | .inl .rhazim_sum | .inl .rhazim_sum_neg
  | .inl .sol_sum3 | .inl .sol_sum3_neg | .inl .sol_sum4 | .inl .sol_sum4_neg
  | .inl .sol_sum5 | .inl .sol_sum5_neg | .inl .sol_sum6 | .inl .sol_sum6_neg
  | .sol_hi => true
  | _ => false

/-- The 8 face `tau_sum` families (`tau_sum3..6`, `tau_sum3..6_neg`). -/
def isTauSumFam : FamX → Bool
  | .inl .tau_sum3 | .inl .tau_sum3_neg | .inl .tau_sum4 | .inl .tau_sum4_neg
  | .inl .tau_sum5 | .inl .tau_sum5_neg | .inl .tau_sum6 | .inl .tau_sum6_neg => true
  | _ => false

private theorem lsumR_map_one {α : Type} (l : List α) (f : α → ℝ) :
    lsumR (l.map (fun d => (1 : ℝ) * f d)) = lsumR (l.map f) :=
  lsumR_map_congr l _ _ (fun _ _ => one_mul _)

private theorem lsumR_map_neg_one {α : Type} (l : List α) (f : α → ℝ) :
    lsumR (l.map (fun d => (-1 : ℝ) * f d)) = -lsumR (l.map f) := by
  induction l with
  | nil => simp [lsumR]
  | cons a t ih => simp only [List.map_cons, lsumR, ih]; ring

/-- **Main Unconditional Orbit-Sum Theorem (13 families)**: All 4 node sums,
all 8 `sol_sum3..6/_neg` face sums, and `sol_hi` hold at `ctx.P` under `modelOfReal`. -/
theorem mSatRX_uncondOrbit (ctx : LpGeoCtx) {f : FamX}
    (hf : isUncondOrbitFam f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  cases f with
  | sol_hi =>
    obtain ⟨_, _, hle4⟩ := lpsolFan_face_spec ctx.hfan ctx.hlpfan.2.1 (lpFanFace_mem_faceSet ctx hi)
    simp only [mSatRX, modelOfReal, LpGeoCtx.P, lpGeoPoint, List.map_cons, List.map_nil,
      lsumR, one_mul, add_zero]
    exact hle4
  | inl f0 =>
    cases f0 <;> simp only [isUncondOrbitFam] at hf <;>
      first
      | exact absurd hf (by decide)
      | (simp only [mSatRX, modelOfReal, List.map_map, Function.comp_def]
         first | rw [lsumR_map_one, lsumR_nodeDarts_azim ctx hi]
               | rw [lsumR_map_neg_one, lsumR_nodeDarts_azim ctx hi])
      | (simp only [mSatRX, modelOfReal, List.map_cons, List.map_map, Function.comp_def, lsumR]
         first | rw [lsumR_map_one, lsumR_nodeDarts_rhazim ctx hi]
               | rw [lsumR_map_neg_one, lsumR_nodeDarts_rhazim ctx hi]
         linarith)
      | (simp only [mSatRX, modelOfReal, List.map_cons, List.map_map, Function.comp_def, lsumR]
         first | rw [lsumR_map_one, lsumR_pk_azim ctx hi]
               | rw [lsumR_map_neg_one, lsumR_pk_azim ctx hi]
         push_cast; linarith)
  | _ => exact absurd hf (by decide)

/-- **Main `tau_sum` Theorem (8 families)**: All 8 `tau_sum3..6/_neg` families
hold at `ctx.P` under `modelOfReal` whenever `lp_tau` holds on `faceSet`. -/
theorem mSatRX_tauSums (ctx : LpGeoCtx)
    (hlptau : ∀ f ∈ (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceSet, 0 ≤ tauVEF_p2 ctx.V ctx.E f)
    {f : FamX} (hf : isTauSumFam f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  cases f with
  | inl f0 =>
    cases f0 <;> simp only [isTauSumFam] at hf <;>
      first
      | exact absurd hf (by decide)
      | (have ht := hlptau _ (lpFanFace_mem_faceSet ctx (List.mem_filter.mp hi).1)
         simp only [mSatRX, modelOfReal, List.map_cons, List.map_map, Function.comp_def, lsumR]
         first | rw [lsumR_map_one, lsumR_pk_rhazim ctx hi ht]
               | rw [lsumR_map_neg_one, lsumR_pk_rhazim ctx hi ht]
         push_cast; linarith)
  | _ => exact absurd hf (by decide)

/-- Root `lp_tau` discharge: at `E = ESTD V`, `Contravening V + lp_main_estimate`
gives `0 ≤ tauVEF_p2 V (ESTD V) f` for every face `f ∈ faceSet`. -/
theorem lp_tau_estd {V : Set V3} {hfan : FAN 0 V (ESTD V)}
    (hlpfan : LpFan V (ESTD V)) (hc : Kepler.Assembly.Contravening V)
    (hmain : lp_main_estimate) :
    ∀ f ∈ (hypermapOfFanTl V (ESTD V) hfan).faceSet, 0 ≤ tauVEF_p2 V (ESTD V) f := by
  have h9a : Tame9a (hypermapOfFanTl V (ESTD V) hlpfan.1) :=
    Kepler.Text.LP.GeoCore.HeadSupply.contravening_tame9a V hlpfan.1 hc
  have hadm1 := MQMSMAB_adm1 V hlpfan hmain h9a
  rintro f ⟨d, hd, rfl⟩
  have hdt := hadm1 d hd
  have hd0 : 0 ≤ dTame ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard := by
    unfold dTame tgt
    split
    · norm_num
    · split
      · norm_num
      · split
        · norm_num
        · split <;> norm_num
  exact le_trans hd0 hdt

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.OrbitSums
end

/-! ### Section: `LpGeoYBridge` -/
section
namespace Kepler.Text.LP.GeoCore.YBridge

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums

/-! ## §1 Regular-tetrahedron `const1 = lpConst1` and `ly` bridge -/

theorem dihY_all_two : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]; norm_num [hdx, hdx4]
  have hsqrt2 : Real.sqrt (2048 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 1024 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.arctan (1 / (2 * Real.sqrt 2))) = 1 / 3 := by
    rw [Real.sin_arctan]
    have hden : (1 : ℝ) + (1 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      rw [one_div_pow, mul_pow, hsq2]; norm_num
    have hr8 : Real.sqrt (9 / 8) = 3 / (2 * Real.sqrt 2) := by
      have hval : (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 := by
        rw [div_pow, mul_pow, hsq2]
        norm_num
      rw [hval, Real.sqrt_sq (by positivity)]
    rw [hden, hr8]; field_simp
  have hθ : Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := by
    rw [← hs]; obtain ⟨hm1, hm2⟩ := Real.arctan_mem_Ioo (1 / (2 * Real.sqrt 2))
    exact Real.arcsin_sin' ⟨le_of_lt hm1, le_of_lt hm2⟩
  have hv : atn2 (32 * Real.sqrt 2) (-16) = -(Real.arcsin (1 / 3)) := by
    have h1s : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by
      norm_num)
    have hbr : |(-16 : ℝ)| < 32 * Real.sqrt 2 := by
      rw [abs_of_neg (by norm_num : (-16 : ℝ) < 0), neg_neg]; linarith
    have hconv : (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by field_simp; ring
    simp only [atn2, hbr, ite_true, hconv, Real.arctan_neg, ← hθ]
  rw [hd, hsqrt2, hv, Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3)]; ring

theorem const1_eq_lpConst1 : const1 = lpConst1 := by
  change (dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 - Real.pi) / Real.pi
      = (3 * Real.arccos (1 / 3) - Real.pi) / Real.pi
  rw [dihY_all_two]; ring

theorem ly_eq_lmfun_clean {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 2 * h0) : ly y = lmfun (y / 2) := by
  have hh0 : h0 = 1.26 := rfl
  unfold ly lmfun; rw [ite_eq_left (by rw [hh0]; linarith), hh0]
  have hden : (2.52 : ℝ) - 2 = 0.52 := by norm_num
  rw [hden]; field_simp; ring

/-! ## §2 `azimDart = dihY` and `lprhazimFan = rhazim` -/

theorem sigmaFan_mem_dart1_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E :=
  (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr
    (sigma_fan_in_setOfEdge hfan (FAN_in_setOfEdge 0 V E v w hfan hd).2.2.1)

theorem azimDart_eq_dihV_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart V E (v, w) = dihV 0 v w (sigmaFan 0 V E v w) := by
  have hπ : azimDart V E (v, w) < Real.pi := hfs (v, w) (Set.mem_union_right _ hd)
  by_cases hnc : (setOfEdge v V E).ncard > 1
  · have hbr : azimDart V E (v, w) = azim 0 v w (sigmaFan 0 V E v w) := by
      change (if (v : V3) = w then 2 * Real.pi else if (setOfEdge v V E).ncard > 1 then
        azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi) = _
      rw [ite_eq_right (edge_ne_of_fan hfan hd), ite_eq_left hnc]
    rw [hbr] at hπ
    exact hbr.trans (azim_dihv_same (hfan.2.2.2.2.1 {v, w} hd)
      (hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} (sigmaFan_mem_dart1_clean hfan hd)) hπ)
  · have h2pi : azimDart V E (v, w) = 2 * Real.pi := by
      change (if (v : V3) = w then 2 * Real.pi else if (setOfEdge v V E).ncard > 1 then
        azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi) = _
      rw [ite_eq_right (edge_ne_of_fan hfan hd), ite_eq_right hnc]
    rw [h2pi] at hπ; linarith [Real.pi_pos]

theorem dihV_eq_dihY_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    dihV 0 v w (sigmaFan 0 V E v w) =
      dihY ‖v‖ ‖w‖ ‖sigmaFan 0 V E v w‖ (dist w (sigmaFan 0 V E v w))
        (dist v (sigmaFan 0 V E v w)) (dist v w) := by
  have hm := DIHV_EQ_DIH_Y_4PT_B 0 v w (sigmaFan 0 V E v w)
    (hfan.2.2.2.2.1 {v, w} hd)
    (hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} (sigmaFan_mem_dart1_clean hfan hd))
  rw [hm]; simp only [dist_zero_left]

theorem azimDart_eq_dihY_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart V E (v, w) =
      dihY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) := by
  rw [azimDart_eq_dihV_clean hfan hfs hd, dihV_eq_dihY_clean hfan hd]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ys_eq hfan hd
  rw [h1, h2, h3, h4, h5, h6]

theorem rhazimFan_eq_rhazim_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    lprhazimFan V E (v, w) =
      rhazim (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) := by
  have hb := yk_norm_v hsub (yk_in_dart_inV hfan hd).1
  have hrho := lprhoFan_eq_exact hb
  change lprhoFan v * azimDart V E (v, w) = _
  rw [hrho, azimDart_eq_dihY_clean hfan hfs hd]
  unfold rhazim rhoICD y1Fan
  rw [const1_eq_lpConst1, ly_eq_lmfun_clean hb]
  unfold lplnFan lpynFan; ring

/-! ## §3 3-face cycle & `solY` / `taum` bridges -/

/-- Self-contained 3-face cycle lemma (public replacement for `TameLp.wk_fan3`). -/
theorem fan3_cycle {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    let u := sigmaFan 0 V E v w
    (hypermapOfFanTl V E hfan).face (v, w) = {(v, w), (w, u), (u, v)} ∧
    sigmaFan 0 V E w u = v ∧ sigmaFan 0 V E u v = w ∧
    (w, u) ∈ dart1OfFan V E ∧ (u, v) ∈ dart1OfFan V E := by
  set H := hypermapOfFanTl V E hfan
  set u := sigmaFan 0 V E v w
  have huv1 : (u, v) ∈ dart1OfFan V E := by
    have hvu := sigmaFan_mem_dart1_clean hfan hd
    change {u, v} ∈ E; rw [Set.pair_comm]; exact hvu
  have hfu : H.faceMap (u, v) = (v, w) := by
    rw [faceMapTl_apply huv1]; unfold fFanPair
    have hinv := (INVERSE1_SIGMA_FAN hfan).2.2 w hd
    have hedg : {v, u} ∈ E := by rw [Set.pair_comm]; exact huv1
    rw [← inverse_sigma_fan_eq_inverse1 hfan hedg, hinv]
  have hba : {w, v} ∈ E := by rw [Set.pair_comm]; exact hd
  set u' := inverse1SigmaFan 0 V E w v
  have hfw : H.faceMap (v, w) = (w, u') := by
    rw [faceMapTl_apply hd]; unfold fFanPair; dsimp only
    rw [← inverse_sigma_fan_eq_inverse1 hfan hba]
  have hwu' : (w, u') ∈ dart1OfFan V E := (INVERSE1_SIGMA_FAN hfan).1 v hba
  have hσwu' : sigmaFan 0 V E w u' = v := (INVERSE1_SIGMA_FAN hfan).2.1 v hba
  have hu'w : {u', w} ∈ E := by rw [Set.pair_comm]; exact hwu'
  set u'' := inverse1SigmaFan 0 V E u' w
  have hf2 : H.faceMap (w, u') = (u', u'') := by
    rw [faceMapTl_apply hwu']; unfold fFanPair; dsimp only
    rw [← inverse_sigma_fan_eq_inverse1 hfan hu'w]
  have hne01 : (v, w) ≠ (w, u') := fun h => edge_ne_of_fan hfan hd (congrArg Prod.fst h)
  have hne12 : (w, u') ≠ (u', u'') := fun h => edge_ne_of_fan hfan hwu' (congrArg Prod.fst h)
  have hne02 : (v, w) ≠ (u', u'') := by
    intro h
    have hf3 : (H.faceMap ^ 2) (v, w) = (v, w) := by
      simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', hfw, hf2, ← h]
    have hsub : H.face (v, w) ⊆ {(v, w), (w, u')} := by
      rintro x ⟨n, rfl⟩
      have hstep : ∀ k, (H.faceMap ^ (2 * k)) (v, w) = (v, w) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, Equiv.Perm.mul_apply, ih, hf3]
      have hmod : (H.faceMap ^ n) (v, w) = (H.faceMap ^ (n % 2)) (v, w) := by
        conv_lhs => rw [← Nat.div_add_mod n 2, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hstep]
      rw [hmod]
      have hlt2 : n % 2 < 2 := Nat.mod_lt n (by omega)
      interval_cases (n % 2) <;> simp [hfw]
    have hle2 : (H.face (v, w)).ncard ≤ ({(v, w), (w, u')} : Set (V3 × V3)).ncard :=
      Set.ncard_le_ncard hsub (by simp)
    have h2 : ({(v, w), (w, u')} : Set (V3 × V3)).ncard ≤ 2 :=
      le_trans (Set.ncard_insert_le _ _) (by simp)
    omega
  have h3sub : ({(v, w), (w, u'), (u', u'')} : Set (V3 × V3)) ⊆ H.face (v, w) := by
    intro x hx; rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using hfw⟩
    · exact ⟨2, by simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', hfw, hf2]⟩
  have hcard3 : ({(v, w), (w, u'), (u', u'')} : Set (V3 × V3)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02]),
        Set.ncard_insert_of_notMem (by simp [hne12]), Set.ncard_singleton]
  have hfeq0 : H.face (v, w) = {(v, w), (w, u'), (u', u'')} :=
    (Set.eq_of_subset_of_ncard_le h3sub (by omega) (H.face_finite _)).symm
  have hu_mem : (u, v) ∈ H.face (v, w) := by
    have hfin := H.face_finite (v, w)
    have hmaps : ∀ x ∈ hfin.toFinset, H.faceMap x ∈ hfin.toFinset := by
      intro x hx
      rcases hfin.mem_toFinset.mp hx with ⟨n, rfl⟩
      exact hfin.mem_toFinset.mpr ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (f := fun x _ => H.faceMap x)
      (s := hfin.toFinset) (t := hfin.toFinset)
      hmaps (fun a _ b _ h => H.faceMap.injective h) le_rfl
    obtain ⟨z, hz, hfz⟩ := hsurj (v, w) (hfin.mem_toFinset.mpr ⟨0, rfl⟩)
    have hzu : z = (u, v) := H.faceMap.injective (hfz.symm.trans hfu.symm)
    exact hzu ▸ hfin.mem_toFinset.mp hz
  rw [hfeq0] at hu_mem
  have hu_ne1 : (u, v) ≠ (v, w) := fun h => edge_ne_of_fan hfan huv1 (congrArg Prod.fst h)
  have hu_ne2 : (u, v) ≠ (w, u') := fun h => hne02 (by have := congrArg H.faceMap h; rwa [hfu, hf2]
    at this)
  have hu_eq : (u, v) = (u', u'') := by
    rcases hu_mem with h | h | h
    · exact absurd h hu_ne1
    · exact absurd h hu_ne2
    · exact h
  have hu'u : u' = u := (congrArg Prod.fst hu_eq).symm
  have hu''v : u'' = v := (congrArg Prod.snd hu_eq).symm
  have hσuv : sigmaFan 0 V E u v = w := by
    have h1 := (INVERSE1_SIGMA_FAN hfan).2.1 w hu'w
    change sigmaFan 0 V E u' u'' = w at h1
    rwa [hu'u, hu''v] at h1
  exact ⟨by rw [hfeq0, hu'u, hu''v], hu'u ▸ hσwu', hσuv, hu'u ▸ hwu', huv1⟩

private theorem dart3_three_azims {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd3 : (v, w) ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    let u := sigmaFan 0 V E v w
    let y1 := y1Fan (v, w); let y2 := y2Fan (v, w); let y3 := y3Fan V E (v, w)
    let y4 := y4Fan V E (v, w); let y5 := y5Fan V E (v, w); let y6 := y6Fan (v, w)
    (hypermapOfFanTl V E hfan).face (v, w) = {(v, w), (w, u), (u, v)} ∧
    (v, w) ≠ (w, u) ∧ (v, w) ≠ (u, v) ∧ (w, u) ≠ (u, v) ∧
    azimDart V E (v, w) = dihY y1 y2 y3 y4 y5 y6 ∧
    azimDart V E (w, u) = dihY y2 y3 y1 y5 y6 y4 ∧
    azimDart V E (u, v) = dihY y3 y1 y2 y6 y4 y5 := by
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσw, hσu, hwu, huv⟩ := fan3_cycle hfan hd1 hd3.2
  obtain ⟨h1, h2, h3, h4p, h5, h6⟩ := ys_eq hfan hd1
  have h4 : y4Fan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    rw [← y4p_eq_y4 hfan hd3, h4p]
  have hne1 : v ≠ w := edge_ne_of_fan hfan hd1
  have hne2 : w ≠ sigmaFan 0 V E v w := edge_ne_of_fan hfan hwu
  have hne3 : sigmaFan 0 V E v w ≠ v := edge_ne_of_fan hfan huv
  refine ⟨hfeq, fun h => hne1 (congrArg Prod.fst h), fun h => hne3 (congrArg Prod.fst h).symm,
    fun h => hne2 (congrArg Prod.fst h), ?_, ?_, ?_⟩
  · rw [azimDart_eq_dihV_clean hfan hfs hd1, dihV_eq_dihY_clean hfan hd1, h1, h2, h3, h4, h5, h6]
  · rw [azimDart_eq_dihV_clean hfan hfs hwu, dihV_eq_dihY_clean hfan hwu, hσw,
        h1, h2, h3, h4, h5, h6, dist_comm (sigmaFan 0 V E v w) v, dist_comm w v]
  · rw [azimDart_eq_dihV_clean hfan hfs huv, dihV_eq_dihY_clean hfan huv, hσu,
        h1, h2, h3, h4, h5, h6, dist_comm (sigmaFan 0 V E v w) w, dist_comm (sigmaFan 0 V E v w) v]

/-- HOL `dart3_sol_fan_eq_sol`: on a 3-face, `lpsolFan = solY (y1..y6)`. -/
theorem dart3_solFan_eq_solY {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {d : V3 × V3} (hd3 : d ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    lpsolFan V E ((hypermapOfFanTl V E hfan).face d) =
      solY (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d) (y5Fan V E d) (y6Fan d) := by
  rcases d with ⟨v, w⟩
  obtain ⟨hfin, hsol, _⟩ := lpsolFan_face_spec hfan hfs ⟨(v, w), hd3.1, rfl⟩
  obtain ⟨hfeq, hne12, hne13, hne23, ha1, ha2, ha3⟩ := dart3_three_azims hfan hfs hd3
  have htoF : hfin.toFinset = {(v, w), (w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)} := by
    ext x; rw [hfin.mem_toFinset]; change x ∈ (hypermapOfFanTl V E hfan).face (v, w) ↔ _; rw [hfeq];
      simp
  change lpsolFan V E (orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)) = _
  rw [hsol, htoF]
  have hnc : (orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)).ncard = 3 := hd3.2
  rw [hnc, Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton, ha1, ha2, ha3]
  unfold solY; push_cast; ring

/-- HOL `dart3_tau_fan_eq_taum`: on a 3-face with `0 ≤ tauVEF_p2`,
`lptauFan = taum (y1..y6)`. -/
theorem dart3_tauFan_eq_taum {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {d : V3 × V3} (hd3 : d ∈ dartsK 3 (hypermapOfFanTl V E hfan))
    (htau_nn : 0 ≤ tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face d)) :
    lptauFan V E ((hypermapOfFanTl V E hfan).face d) =
      taum (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d) (y5Fan V E d) (y6Fan d) := by
  rcases d with ⟨v, w⟩
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd3.1
  obtain ⟨hfeq, -, -, hwu, huv⟩ := fan3_cycle hfan hd1 hd3.2
  obtain ⟨-, hne12, hne13, hne23, ha1, ha2, ha3⟩ := dart3_three_azims hfan hfs hd3
  have hfin : ((hypermapOfFanTl V E hfan).face (v, w)).Finite :=
    (hypermapOfFanTl V E hfan).face_finite _
  have htoF : hfin.toFinset = {(v, w), (w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)} := by
    ext x; rw [hfin.mem_toFinset, hfeq]; simp
  have hv1 := yk_norm_v hsub (yk_in_dart_inV hfan hd1).1
  have hv2 := yk_norm_v hsub (yk_in_dart_inV hfan hwu).1
  have hv3 := yk_norm_v hsub (yk_in_dart_inV hfan huv).1
  obtain ⟨h1, h2, h3, -, -, -⟩ := ys_eq hfan hd1
  unfold lptauFan; rw [abs_of_nonneg htau_nn]; unfold tauVEF_p2
  rw [setSum, dite_eq_left hfin, htoF, hd3.2, Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton, ha1, ha2, ha3]
  unfold hDart_p2
  rw [← ly_eq_lmfun_clean hv1, ← ly_eq_lmfun_clean hv2, ← ly_eq_lmfun_clean hv3,
      ← h1, ← h2, ← h3]
  unfold taum solY lnazim
  rw [const1_eq_lpConst1]; unfold lpConst1
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  push_cast; field_simp [hpi]; ring


end Kepler.Text.LP.GeoCore.YBridge
end
