/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.M25.Fleet.M25PathStateSound
public import LeanPool.Kepler.LP.GeoCore.LpCrossdiagGuardBridge
public import LeanPool.Kepler.LP.GeoCore.LpModelSatXPerimZ
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import LeanPool.Kepler.LP.M25.DeltaY3

/-!
# M25Check Sound M2Geo

Kepler.Text.LP.M25.Fleet.M25CheckSoundM2Geo — General-`E` real-row supplies
  for ALL 50 `M2Fam` extra families (35 dart3 + 5 yy11..15 + 4 split4/dart +
  3 face-tau + perimZ + crossdiag + yapex_sup_flat) + `m2Row_sound_geo`,
  lane `hlp-h2b-m25-close-w1`, 2026-12-10.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section


namespace Kepler.Text.LP.M25.Fleet.Sound

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl nextEl fList GoodList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.CondTemplate
open Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.FanDeleteKit
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.GapDict
open Kepler.Text.LP.GeoCore.ModelX.PerimZ
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitListComb
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.GeoCore.SplitTau
open Kepler.Text.LP.GeoCore.TreeOKR2F
open Kepler.Text.LP.GeoCore.SplitTauPent
open Kepler.Text.LP.M3.Core
open Kepler.Text.LP.M3.Sound
open Kepler.Text.LP.M25.Fleet.Core

/-! ## §1 Basic Helpers, `deltaY` Positivity for `ineq73/74`, and `Dart3BoxSat` -/

theorem blt_of_opt {α : Type} {a b : Nat} {f : Option α}
    (h : (if Nat.blt a b then f else none).isSome = true) : a < b := by
  by_contra hlt
  have hbf : Nat.blt a b = false := by
    cases hb : Nat.blt a b with
    | false => rfl
    | true => exact absurd (Nat.blt_eq.mp hb) hlt
  rw [hbf] at h; cases h

theorem cond_of_opt {α : Type} {c : Bool} {f : Option α}
    (h : (if c then f else none).isSome = true) : c = true := by
  cases hc : c with
  | true => rfl
  | false => rw [hc] at h; cases h

private theorem ge3_of_inPairs' {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {a b : Nat} (h : inPairs ps.ge3Pairs (a, b) = true) :
    (3 : ℝ) ≤ dist (st.ctx.h a) (st.ctx.h b) := by
  obtain ⟨p, hp, hpe⟩ := (inPairs_iff _ _).mp h
  have hb := hpv.ge3_spec p hp
  rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only at h1 h2; rw [← h1, ← h2]; exact hb
  · dsimp only at h1 h2; rw [← h1, ← h2, dist_comm]; exact hb

private theorem geS8_of_inPairs' {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {a b : Nat} (h : inPairs ps.geS8Pairs (a, b) = true) :
    sqrt8 ≤ dist (st.ctx.h a) (st.ctx.h b) := by
  obtain ⟨p, hp, hpe⟩ := (inPairs_iff _ _).mp h
  have hb := hpv.geS8_spec p hp
  rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only at h1 h2; rw [← h1, ← h2]; exact hb
  · dsimp only at h1 h2; rw [← h1, ← h2, dist_comm]; exact hb

private theorem listPairs_4 (a b c e : Nat) :
    Kepler.Assembly.listPairs [a, b, c, e] = [(a, b), (b, c), (c, e), (e, a)] := rfl

private theorem listPairs_5 (a b c e g : Nat) :
    Kepler.Assembly.listPairs [a, b, c, e, g] = [(a, b), (b, c), (c, e), (e, g), (g, a)] := rfl

private theorem instBEqProd_eq_dec' :
    (instBEqProd : BEq (Nat × Nat)) = instBEqOfDecidableEq := by
  change BEq.mk _ = BEq.mk _
  congr 1

private theorem dist_le_252_of_estd' (st : LpGeoState) {u v : V3}
    (h : ({u, v} : Set V3) ∈ ESTD st.ctx.V) : dist u v ≤ 2.52 := by
  rcases h with ⟨a, b, heq, _, _, _, hle⟩
  have hdist : dist u v = dist a b := by
    rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact dist_comm _ _
  have h2 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  linarith

private theorem concave_quad_pos {a b c lo hi x : ℝ}
    (ha : a ≤ 0) (hx : lo ≤ x ∧ x ≤ hi)
    (hlo : 0 < a * lo ^ 2 + b * lo + c) (hhi : 0 < a * hi ^ 2 + b * hi + c) :
    0 < a * x ^ 2 + b * x + c := by
  have h1 : 0 ≤ (x - lo) * (hi - x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have h2 : 0 ≤ hi - lo := by linarith
  by_cases heq : lo = hi
  · have hxeq : x = lo := by linarith
    rw [hxeq]; exact hlo
  · have hpos : 0 < hi - lo := lt_of_le_of_ne h2 (fun h => heq (by linarith))
    have hcomb : (hi - lo) * (a * x ^ 2 + b * x + c) =
        (hi - x) * (a * lo ^ 2 + b * lo + c) + (x - lo) * (a * hi ^ 2 + b * hi + c) +
        (-a) * (hi - lo) * ((x - lo) * (hi - x)) := by ring
    have hpos_rhs : 0 < (hi - x) * (a * lo ^ 2 + b * lo + c) + (x - lo) * (a * hi ^ 2 + b * hi + c)
      +
        (-a) * (hi - lo) * ((x - lo) * (hi - x)) := by
      have ha' : 0 ≤ (-a) * (hi - lo) * ((x - lo) * (hi - x)) :=
        mul_nonneg (mul_nonneg (by linarith) h2) h1
      have ht1 : 0 ≤ (hi - x) * (a * lo ^ 2 + b * lo + c) := mul_nonneg (by linarith) (le_of_lt hlo)
      have ht2 : 0 ≤ (x - lo) * (a * hi ^ 2 + b * hi + c) := mul_nonneg (by linarith) (le_of_lt hhi)
      by_cases hxl : x = lo
      · subst hxl; nlinarith
      · have hgt : 0 < (x - lo) * (a * hi ^ 2 + b * hi + c) :=
          mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxl))) hhi
        linarith
    nlinarith

/-- `deltaY y1 y2 y3 sqrt8 y5 y6 > 0` on the `ineq73` box (`y1,y2,y3,y6 ∈ [2,2.52]`, `y5 ∈
[2.52,√8]`). -/
theorem deltaY_pos_ineq73 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 2.52 ≤ y5 ∧ y5 ≤ sqrt8)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 sqrt8 y5 y6 := by
  unfold deltaY
  have hs8sq : sqrt8 * sqrt8 = 8 := by unfold sqrt8; exact Real.mul_self_sqrt (by norm_num)
  rw [hs8sq]
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 : 4 ≤ x1 ∧ x1 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : 4 ≤ x2 ∧ x2 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : 4 ≤ x3 ∧ x3 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : 6.3504 ≤ x5 ∧ x5 ≤ 8 := ⟨by nlinarith, by nlinarith [hs8sq]⟩
  have hx6 : 4 ≤ x6 ∧ x6 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  -- Concave in each variable: reduce to 32 corners!
  have hstep1 : ∀ a1 a2 a3 a5 a6 : ℝ,
      (a1 = 4 ∨ a1 = 6.3504) → (a2 = 4 ∨ a2 = 6.3504) → (a3 = 4 ∨ a3 = 6.3504) →
      (a5 = 6.3504 ∨ a5 = 8) → (a6 = 4 ∨ a6 = 6.3504) →
      0 < deltaX a1 a2 a3 8 a5 a6 := by
    intro a1 a2 a3 a5 a6 h1' h2' h3' h5' h6'
    rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl <;>
      rcases h3' with rfl | rfl <;> rcases h5' with rfl | rfl <;>
      rcases h6' with rfl | rfl <;> (unfold deltaX; norm_num)
  have hstep2 : ∀ a1 a2 a3 a5 : ℝ,
      (a1 = 4 ∨ a1 = 6.3504) → (a2 = 4 ∨ a2 = 6.3504) → (a3 = 4 ∨ a3 = 6.3504) →
      (a5 = 6.3504 ∨ a5 = 8) → 0 < deltaX a1 a2 a3 8 a5 x6 := by
    intro a1 a2 a3 a5 h1' h2' h3' h5'
    have hpoly : ∀ z : ℝ, deltaX a1 a2 a3 8 a5 z =
        (-a3) * z ^ 2 + (a3 * (a1 + a2 - a3 + 8 + a5) + a1 * 8 + a2 * a5 - a1 * a2 - 8 * a5) * z +
        (a1 * 8 * (-a1 + a2 + a3 - 8 + a5) + a2 * a5 * (a1 - a2 + a3 + 8 - a5) - a2 * a3 * 8 - a1 *
          a3 * a5) :=
      fun z => by unfold deltaX; ring
    rw [hpoly]
    refine concave_quad_pos (by rcases h3' with rfl | rfl <;> norm_num) hx6 ?_ ?_
    · rw [← hpoly]; exact hstep1 a1 a2 a3 a5 4 h1' h2' h3' h5' (Or.inl rfl)
    · rw [← hpoly]; exact hstep1 a1 a2 a3 a5 6.3504 h1' h2' h3' h5' (Or.inr rfl)
  have hstep3 : ∀ a1 a2 a3 : ℝ,
      (a1 = 4 ∨ a1 = 6.3504) → (a2 = 4 ∨ a2 = 6.3504) → (a3 = 4 ∨ a3 = 6.3504) →
      0 < deltaX a1 a2 a3 8 x5 x6 := by
    intro a1 a2 a3 h1' h2' h3'
    have hpoly : ∀ z : ℝ, deltaX a1 a2 a3 8 z x6 =
        (-a2) * z ^ 2 + (a2 * (a1 - a2 + a3 + 8 + x6) + a1 * 8 + a3 * x6 - a1 * a3 - 8 * x6) * z +
        (a1 * 8 * (-a1 + a2 + a3 - 8 + x6) + a3 * x6 * (a1 + a2 - a3 + 8 - x6) - a2 * a3 * 8 - a1 *
          a2 * x6) :=
      fun z => by unfold deltaX; ring
    rw [hpoly]
    refine concave_quad_pos (by rcases h2' with rfl | rfl <;> norm_num) hx5 ?_ ?_
    · rw [← hpoly]; exact hstep2 a1 a2 a3 6.3504 h1' h2' h3' (Or.inl rfl)
    · rw [← hpoly]; exact hstep2 a1 a2 a3 8 h1' h2' h3' (Or.inr rfl)
  have hstep4 : ∀ a1 a2 : ℝ,
      (a1 = 4 ∨ a1 = 6.3504) → (a2 = 4 ∨ a2 = 6.3504) →
      0 < deltaX a1 a2 x3 8 x5 x6 := by
    intro a1 a2 h1' h2'
    have hpoly : ∀ z : ℝ, deltaX a1 a2 z 8 x5 x6 =
        (-x6) * z ^ 2 + (x6 * (a1 + a2 + 8 + x5 - x6) + a1 * 8 + a2 * x5 - a2 * 8 - a1 * x5) * z +
        (a1 * 8 * (-a1 + a2 - 8 + x5 + x6) + a2 * x5 * (a1 - a2 + 8 - x5 + x6) - a1 * a2 * x6 - 8 *
          x5 * x6) :=
      fun z => by unfold deltaX; ring
    rw [hpoly]
    refine concave_quad_pos (by linarith) hx3 ?_ ?_
    · rw [← hpoly]; exact hstep3 a1 a2 4 h1' h2' (Or.inl rfl)
    · rw [← hpoly]; exact hstep3 a1 a2 6.3504 h1' h2' (Or.inr rfl)
  have hstep5 : ∀ a1 : ℝ, (a1 = 4 ∨ a1 = 6.3504) → 0 < deltaX a1 x2 x3 8 x5 x6 := by
    intro a1 h1'
    have hpoly : ∀ z : ℝ, deltaX a1 z x3 8 x5 x6 =
        (-x5) * z ^ 2 + (x5 * (a1 + x3 + 8 - x5 + x6) + a1 * 8 + x3 * x6 - x3 * 8 - a1 * x6) * z +
        (a1 * 8 * (-a1 + x3 - 8 + x5 + x6) + x3 * x6 * (a1 - x3 + 8 + x5 - x6) - a1 * x3 * x5 - 8 *
          x5 * x6) :=
      fun z => by unfold deltaX; ring
    rw [hpoly]
    refine concave_quad_pos (by linarith) hx2 ?_ ?_
    · rw [← hpoly]; exact hstep4 a1 4 h1' (Or.inl rfl)
    · rw [← hpoly]; exact hstep4 a1 6.3504 h1' (Or.inr rfl)
  have hpoly : ∀ z : ℝ, deltaX z x2 x3 8 x5 x6 =
      (-8) * z ^ 2 + (8 * (x2 + x3 - 8 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * z +
      (x2 * x5 * (-x2 + x3 + 8 - x5 + x6) + x3 * x6 * (x2 - x3 + 8 + x5 - x6) - x2 * x3 * 8 - 8 * x5
        * x6) :=
    fun z => by unfold deltaX; ring
  rw [hpoly]
  refine concave_quad_pos (by norm_num) hx1 ?_ ?_
  · rw [← hpoly]; exact hstep5 4 (Or.inl rfl)
  · rw [← hpoly]; exact hstep5 6.3504 (Or.inr rfl)

/-- Symmetric `deltaY > 0` for `ineq74` (`y5 ∈ [2,2.52]`, `y6 ∈ [2.52,√8]`). -/
theorem deltaY_pos_ineq74 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52)
    (h6 : 2.52 ≤ y6 ∧ y6 ≤ sqrt8) :
    0 < deltaY y1 y2 y3 sqrt8 y5 y6 := by
  have hsym : deltaY y1 y2 y3 sqrt8 y5 y6 = deltaY y1 y3 y2 sqrt8 y6 y5 := by
    unfold deltaY deltaX; ring
  rw [hsym]
  exact deltaY_pos_ineq73 h1 h3 h2 h6 h5

/-- General-`E` helper: on any `LpGeoState` with `PathStateValid`, vertex norms `y1, y2, y3` lie in
`[2, 2.52]`
and `y4, y5, y6` lie in the interval dictated by `edgeClass` of `nextD`, `prevD`, `d`! -/
private theorem dart_y_bounds_of_edgeClass {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {d : Nat × Nat} (hd : d ∈ listOfDarts st.ctx.L) :
    (2 ≤ y1Fan (st.ctx.g d) ∧ y1Fan (st.ctx.g d) ≤ 2.52) ∧
    (2 ≤ y2Fan (st.ctx.g d) ∧ y2Fan (st.ctx.g d) ≤ 2.52) ∧
    (2 ≤ y3Fan st.ctx.V st.ctx.E (st.ctx.g d) ∧ y3Fan st.ctx.V st.ctx.E (st.ctx.g d) ≤ 2.52) ∧
    (edgeClass ps (st.ctx.gdata.nextDart d) = 0 → 2 ≤ y4Fan st.ctx.V st.ctx.E (st.ctx.g d) ∧ y4Fan
      st.ctx.V st.ctx.E (st.ctx.g d) ≤ 2.52) ∧
    (edgeClass ps (st.ctx.gdata.nextDart d) = 1 → 2.52 ≤ y4Fan st.ctx.V st.ctx.E (st.ctx.g d) ∧
      y4Fan st.ctx.V st.ctx.E (st.ctx.g d) ≤ sqrt8) ∧
    (edgeClass ps (st.ctx.gdata.nextDart d) = 2 → sqrt8 ≤ y4Fan st.ctx.V st.ctx.E (st.ctx.g d) ∧
      y4Fan st.ctx.V st.ctx.E (st.ctx.g d) ≤ 3) ∧
    (edgeClass ps (st.ctx.gdata.prevDart d) = 0 → 2 ≤ y5Fan st.ctx.V st.ctx.E (st.ctx.g d) ∧ y5Fan
      st.ctx.V st.ctx.E (st.ctx.g d) ≤ 2.52) ∧
    (edgeClass ps (st.ctx.gdata.prevDart d) = 1 → 2.52 ≤ y5Fan st.ctx.V st.ctx.E (st.ctx.g d) ∧
      y5Fan st.ctx.V st.ctx.E (st.ctx.g d) ≤ sqrt8) ∧
    (edgeClass ps (st.ctx.gdata.prevDart d) = 2 → sqrt8 ≤ y5Fan st.ctx.V st.ctx.E (st.ctx.g d) ∧
      y5Fan st.ctx.V st.ctx.E (st.ctx.g d) ≤ 3) ∧
    (edgeClass ps d = 0 → 2 ≤ y6Fan (st.ctx.g d) ∧ y6Fan (st.ctx.g d) ≤ 2.52) ∧
    (edgeClass ps d = 1 → 2.52 ≤ y6Fan (st.ctx.g d) ∧ y6Fan (st.ctx.g d) ≤ sqrt8) ∧
    (edgeClass ps d = 2 → sqrt8 ≤ y6Fan (st.ctx.g d) ∧ y6Fan (st.ctx.g d) ≤ 3) := by
  have hd1 := st.ctx.g_mem_dart1 hd
  have hsub := st.ctx.hlpfan.2.2.2.1
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have hnx : st.ctx.gdata.nextDart d ∈ listOfDarts st.ctx.L := by
    have hd' : d ∈ listOfDarts st.ctx.L := hd
    change ({ faces := st.ctx.L } : GraphData).nextDart d ∈ listOfDarts st.ctx.L
    rw [graphData_nextDart_eq_fList hd']
    obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hd'
    obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hdm
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by
      rw [fList, hff]
      exact nextEl_mem_of_mem hdm⟩
  have hpr : st.ctx.gdata.prevDart d ∈ listOfDarts st.ctx.L := by
    have hd' : d ∈ listOfDarts st.ctx.L := hd
    change ({ faces := st.ctx.L } : GraphData).prevDart d ∈ listOfDarts st.ctx.L
    rw [graphData_prevDart_eq_prevEl hd']
    obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hd'
    obtain ⟨fL, hfL, rfl⟩ := List.mem_map.mp hps'
    have hff := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL hdm
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL, by
      rw [hff]
      exact prevEl_mem_of_mem hdm⟩
  have hy4_eq : y4Fan st.ctx.V st.ctx.E (st.ctx.g d) =
      dist (st.ctx.h (st.ctx.gdata.nextDart d).1) (st.ctx.h (st.ctx.gdata.nextDart d).2) := by
    unfold y4Fan; rw [← st.ctx.g_nextDart hd, st.ctx.hgdec]
  have hy5_eq : y5Fan st.ctx.V st.ctx.E (st.ctx.g d) =
      dist (st.ctx.h (st.ctx.gdata.prevDart d).1) (st.ctx.h (st.ctx.gdata.prevDart d).2) := by
    unfold y5Fan; rw [← st.ctx.g_prevDart hd, st.ctx.hgdec]
  have hy6_eq : y6Fan (st.ctx.g d) = dist (st.ctx.h d.1) (st.ctx.h d.2) := by
    unfold y6Fan; rw [st.ctx.hgdec]
  have hcn := hpv.edgeClass_bounds hnx
  have hcp := hpv.edgeClass_bounds hpr
  have hcd := hpv.edgeClass_bounds hd
  refine ⟨⟨y1_lo st.ctx.hfan hsub hd1, by linarith [y1_hi st.ctx.hfan hsub hd1, h2h0]⟩,
    ⟨y2_lo st.ctx.hfan hsub hd1, by linarith [y2_hi st.ctx.hfan hsub hd1, h2h0]⟩,
    ⟨y3_lo st.ctx.hfan hsub hd1, by linarith [y3_hi st.ctx.hfan hsub hd1, h2h0]⟩,
    fun h => by rw [hy4_eq]; exact (hcn.1 h).2,
    fun h => by rw [hy4_eq]; exact hcn.2.1 h,
    fun h => by rw [hy4_eq]; exact hcn.2.2 h,
    fun h => by rw [hy5_eq]; exact (hcp.1 h).2,
    fun h => by rw [hy5_eq]; exact hcp.2.1 h,
    fun h => by rw [hy5_eq]; exact hcp.2.2 h,
    fun h => by rw [hy6_eq]; exact (hcd.1 h).2,
    fun h => by rw [hy6_eq]; exact hcd.2.1 h,
    fun h => by rw [hy6_eq]; exact hcd.2.2 h⟩

theorem dart3BoxSat_apexFlat {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 3)
    (hc4 : edgeClass ps (st.ctx.gdata.nextDart (dk st.ctx.gdata 3 i)) = 1)
    (hc5 : edgeClass ps (st.ctx.gdata.prevDart (dk st.ctx.gdata 3 i)) = 0)
    (hc6 : edgeClass ps (dk st.ctx.gdata 3 i) = 0) :
    Dart3BoxSat st.ctx.gdata st.ctx.P i BoxApexFlat := by
  have hb := dart_y_bounds_of_edgeClass hpv (st.ctx.dk_mem_darts hi)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2.1 hc4, hb.2.2.2.2.2.2.1 hc5, hb.2.2.2.2.2.2.2.2.2.1 hc6⟩

theorem dart3BoxSat_apexSupFlat {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 3)
    (hc4 : edgeClass ps (st.ctx.gdata.nextDart (dk st.ctx.gdata 3 i)) = 2)
    (hc5 : edgeClass ps (st.ctx.gdata.prevDart (dk st.ctx.gdata 3 i)) = 0)
    (hc6 : edgeClass ps (dk st.ctx.gdata 3 i) = 0) :
    Dart3BoxSat st.ctx.gdata st.ctx.P i BoxApexSupFlat := by
  have hb := dart_y_bounds_of_edgeClass hpv (st.ctx.dk_mem_darts hi)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2.2.1 hc4, hb.2.2.2.2.2.2.1 hc5, hb.2.2.2.2.2.2.2.2.2.1
    hc6⟩

theorem dart3BoxSat_apexA {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 3)
    (hc4 : edgeClass ps (st.ctx.gdata.nextDart (dk st.ctx.gdata 3 i)) = 0)
    (hc5 : edgeClass ps (st.ctx.gdata.prevDart (dk st.ctx.gdata 3 i)) = 1)
    (hc6 : edgeClass ps (dk st.ctx.gdata 3 i) = 1) :
    Dart3BoxSat st.ctx.gdata st.ctx.P i BoxApexA := by
  have hb := dart_y_bounds_of_edgeClass hpv (st.ctx.dk_mem_darts hi)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1 hc4, hb.2.2.2.2.2.2.2.1 hc5, hb.2.2.2.2.2.2.2.2.2.2.1
    hc6⟩

theorem dart3BoxSat_apexfA {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 3)
    (hc4 : edgeClass ps (st.ctx.gdata.nextDart (dk st.ctx.gdata 3 i)) = 1)
    (hc5 : edgeClass ps (st.ctx.gdata.prevDart (dk st.ctx.gdata 3 i)) = 1)
    (hc6 : edgeClass ps (dk st.ctx.gdata 3 i) = 0) :
    Dart3BoxSat st.ctx.gdata st.ctx.P i BoxApexfA := by
  have hb := dart_y_bounds_of_edgeClass hpv (st.ctx.dk_mem_darts hi)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2.1 hc4, hb.2.2.2.2.2.2.2.1 hc5, hb.2.2.2.2.2.2.2.2.2.1
    hc6⟩

theorem dart3BoxSat_apexffA {st0 : LpGeoState} {ps : PathState} {st : LpGeoState}
    (hpv : PathStateValid st0 ps st) {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 3)
    (hc4 : edgeClass ps (st.ctx.gdata.nextDart (dk st.ctx.gdata 3 i)) = 1)
    (hc5 : edgeClass ps (st.ctx.gdata.prevDart (dk st.ctx.gdata 3 i)) = 0)
    (hc6 : edgeClass ps (dk st.ctx.gdata 3 i) = 1) :
    Dart3BoxSat st.ctx.gdata st.ctx.P i BoxApexffA := by
  have hb := dart_y_bounds_of_edgeClass hpv (st.ctx.dk_mem_darts hi)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2.1 hc4, hb.2.2.2.2.2.2.1 hc5, hb.2.2.2.2.2.2.2.2.2.2.1
    hc6⟩

/-! ## §3 Four Split-Diagonal `dihY`-Monotonicity Families (`ineq104`, `ineq73`, `ineq74`,
`ineq105`) -/

/-- Exact identity: `y4pFan ctx.V ctx.E (ctx.g d) = dist (ctx.h d.2) (ctx.h (ctx.gdata.prevDart
d).1)`. -/
private theorem y4pFan_eq_dist_prev (ctx : LpGeoCtx) {d : Nat × Nat} (hd : d ∈ listOfDarts ctx.L) :
    y4pFan ctx.V ctx.E (ctx.g d) = dist (ctx.h d.2) (ctx.h (ctx.gdata.prevDart d).1) := by
  have hd1 := ctx.g_mem_dart1 hd
  have hys := (ys_eq_alt ctx.hfan hd1).2.2.2.1
  have hσ := ctx_h_w1_eq_sigma ctx hd
  have hpr : (ctx.gdata.prevDart d).1 = (prevEl (findFaceDarts ctx.L d) d).1 := by
    have hd' : d ∈ listOfDarts ctx.L := hd
    change (({ faces := ctx.L } : GraphData).prevDart d).1 = _
    rw [graphData_prevDart_eq_prevEl hd']
  rw [hys, ctx.hgdec] at *
  rw [← hσ, ← hpr]

theorem mSatRX_ineq104_gen (hlpineq : LpIneqs)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 4)
    (hc5 : edgeClass ps (st.ctx.gdata.prevDart (dk st.ctx.gdata 4 i)) = 0)
    (hc6 : edgeClass ps (dk st.ctx.gdata 4 i) = 0)
    (hge3 : inPairs ps.ge3Pairs ((dk st.ctx.gdata 4 i).2, (st.ctx.gdata.prevDart (dk st.ctx.gdata 4
      i)).1) = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .ineq104 i) := by
  have hdL := st.ctx.dk_mem_darts hi
  have hd1 := st.ctx.g_mem_dart1 hdL
  have hb := dart_y_bounds_of_edgeClass hpv hdL
  have h1 := hb.1; have h2 := hb.2.1; have h3 := hb.2.2.1
  have h5 := hb.2.2.2.2.2.2.1 hc5; have h6 := hb.2.2.2.2.2.2.2.2.2.1 hc6
  have h3_le : (3 : ℝ) ≤ y4pFan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i)) := by
    rw [y4pFan_eq_dist_prev st.ctx hdL]; exact ge3_of_inPairs' hpv hge3
  have hst : Kepler.Assembly.lpIneqStatement_077 := hlpineq "9995621667" (by decide)
  have hineq := hst (y1Fan (st.ctx.g (dk st.ctx.gdata 4 i)))
    (y2Fan (st.ctx.g (dk st.ctx.gdata 4 i))) (y3Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4
      i)))
    3 (y5Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i))) (y6Fan (st.ctx.g (dk st.ctx.gdata 4
      i)))
    ⟨by norm_num at h1 ⊢; linarith [h1.1], by norm_num at h1 ⊢; linarith [h1.2]⟩
    ⟨by norm_num at h2 ⊢; linarith [h2.1], by norm_num at h2 ⊢; linarith [h2.2]⟩
    ⟨by norm_num at h3 ⊢; linarith [h3.1], by norm_num at h3 ⊢; linarith [h3.2]⟩
    ⟨by norm_num, by norm_num⟩
    ⟨by norm_num at h5 ⊢; linarith [h5.1], by norm_num at h5 ⊢; linarith [h5.2]⟩
    ⟨by norm_num at h6 ⊢; linarith [h6.1], by norm_num at h6 ⊢; linarith [h6.2]⟩
  have hmono := dih_y_mono_p22 (y1Fan (st.ctx.g (dk st.ctx.gdata 4 i)))
    (y2Fan (st.ctx.g (dk st.ctx.gdata 4 i))) (y3Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4
      i)))
    3 (y5Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i))) (y6Fan (st.ctx.g (dk st.ctx.gdata 4
      i)))
    (y4pFan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i)))
    h3_le (by linarith [h1.1]) (by norm_num)
    (Kepler.Text.LP.M25.deltaY_pos_of_Icc_3 h1 h2 h3 h5 h6)
    (deltaY_fan_nonneg st.ctx.hfan hd1)
  have haz := azimDart_eq_dihY_clean st.ctx.hfan st.ctx.hlpfan.2.1 hd1
  unpack_row; rw [haz]; norm_num; linarith

theorem mSatRX_ineq73_gen (hlpineq : LpIneqs)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 4)
    (hc5 : edgeClass ps (st.ctx.gdata.prevDart (dk st.ctx.gdata 4 i)) = 1)
    (hc6 : edgeClass ps (dk st.ctx.gdata 4 i) = 0)
    (hge8 : inPairs ps.geS8Pairs ((dk st.ctx.gdata 4 i).2, (st.ctx.gdata.prevDart (dk st.ctx.gdata 4
      i)).1) = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .ineq73 i) := by
  have hdL := st.ctx.dk_mem_darts hi
  have hd1 := st.ctx.g_mem_dart1 hdL
  have hb := dart_y_bounds_of_edgeClass hpv hdL
  have h1 := hb.1; have h2 := hb.2.1; have h3 := hb.2.2.1
  have h5 := hb.2.2.2.2.2.2.2.1 hc5; have h6 := hb.2.2.2.2.2.2.2.2.2.1 hc6
  have h8_le : sqrt8 ≤ y4pFan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i)) := by
    rw [y4pFan_eq_dist_prev st.ctx hdL]; exact geS8_of_inPairs' hpv hge8
  have hst : Kepler.Assembly.lpIneqStatement_046 := hlpineq "181212899 3" (by decide)
  have hineq := hst (y1Fan (st.ctx.g (dk st.ctx.gdata 4 i)))
    (y2Fan (st.ctx.g (dk st.ctx.gdata 4 i))) (y3Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4
      i)))
    sqrt8 (y5Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i))) (y6Fan (st.ctx.g (dk
      st.ctx.gdata 4 i)))
    ⟨by norm_num at h1 ⊢; linarith [h1.1], by norm_num at h1 ⊢; linarith [h1.2]⟩
    ⟨by norm_num at h2 ⊢; linarith [h2.1], by norm_num at h2 ⊢; linarith [h2.2]⟩
    ⟨by norm_num at h3 ⊢; linarith [h3.1], by norm_num at h3 ⊢; linarith [h3.2]⟩
    ⟨le_refl _, le_refl _⟩
    ⟨by norm_num at h5 ⊢; linarith [h5.1], h5.2⟩
    ⟨by norm_num at h6 ⊢; linarith [h6.1], by norm_num at h6 ⊢; linarith [h6.2]⟩
  have hs8pos : (0 : ℝ) < sqrt8 := by unfold sqrt8; exact Real.sqrt_pos.mpr (by norm_num)
  have hmono := dih_y_mono_p22 (y1Fan (st.ctx.g (dk st.ctx.gdata 4 i)))
    (y2Fan (st.ctx.g (dk st.ctx.gdata 4 i))) (y3Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4
      i)))
    sqrt8 (y5Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i))) (y6Fan (st.ctx.g (dk
      st.ctx.gdata 4 i)))
    (y4pFan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i)))
    h8_le (by linarith [h1.1]) hs8pos
    (deltaY_pos_ineq73 h1 h2 h3 h5 h6)
    (deltaY_fan_nonneg st.ctx.hfan hd1)
  have haz := azimDart_eq_dihY_clean st.ctx.hfan st.ctx.hlpfan.2.1 hd1
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  rw [hs8] at hineq hmono
  unpack_row; rw [haz]; norm_num; linarith

theorem mSatRX_ineq74_gen (hlpineq : LpIneqs)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 4)
    (hc5 : edgeClass ps (st.ctx.gdata.prevDart (dk st.ctx.gdata 4 i)) = 0)
    (hc6 : edgeClass ps (dk st.ctx.gdata 4 i) = 1)
    (hge8 : inPairs ps.geS8Pairs ((dk st.ctx.gdata 4 i).2, (st.ctx.gdata.prevDart (dk st.ctx.gdata 4
      i)).1) = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .ineq74 i) := by
  have hdL := st.ctx.dk_mem_darts hi
  have hd1 := st.ctx.g_mem_dart1 hdL
  have hb := dart_y_bounds_of_edgeClass hpv hdL
  have h1 := hb.1; have h2 := hb.2.1; have h3 := hb.2.2.1
  have h5 := hb.2.2.2.2.2.2.1 hc5; have h6 := hb.2.2.2.2.2.2.2.2.2.2.1 hc6
  have h8_le : sqrt8 ≤ y4pFan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i)) := by
    rw [y4pFan_eq_dist_prev st.ctx hdL]; exact geS8_of_inPairs' hpv hge8
  have hst : Kepler.Assembly.lpIneqStatement_047 := hlpineq "181212899 2" (by decide)
  have hineq := hst (y1Fan (st.ctx.g (dk st.ctx.gdata 4 i)))
    (y2Fan (st.ctx.g (dk st.ctx.gdata 4 i))) (y3Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4
      i)))
    sqrt8 (y5Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i))) (y6Fan (st.ctx.g (dk
      st.ctx.gdata 4 i)))
    ⟨by norm_num at h1 ⊢; linarith [h1.1], by norm_num at h1 ⊢; linarith [h1.2]⟩
    ⟨by norm_num at h2 ⊢; linarith [h2.1], by norm_num at h2 ⊢; linarith [h2.2]⟩
    ⟨by norm_num at h3 ⊢; linarith [h3.1], by norm_num at h3 ⊢; linarith [h3.2]⟩
    ⟨le_refl _, le_refl _⟩
    ⟨by norm_num at h5 ⊢; linarith [h5.1], by norm_num at h5 ⊢; linarith [h5.2]⟩
    ⟨by norm_num at h6 ⊢; linarith [h6.1], h6.2⟩
  have hs8pos : (0 : ℝ) < sqrt8 := by unfold sqrt8; exact Real.sqrt_pos.mpr (by norm_num)
  have hmono := dih_y_mono_p22 (y1Fan (st.ctx.g (dk st.ctx.gdata 4 i)))
    (y2Fan (st.ctx.g (dk st.ctx.gdata 4 i))) (y3Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4
      i)))
    sqrt8 (y5Fan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i))) (y6Fan (st.ctx.g (dk
      st.ctx.gdata 4 i)))
    (y4pFan st.ctx.V st.ctx.E (st.ctx.g (dk st.ctx.gdata 4 i)))
    h8_le (by linarith [h1.1]) hs8pos
    (deltaY_pos_ineq74 h1 h2 h3 h5 h6)
    (deltaY_fan_nonneg st.ctx.hfan hd1)
  have haz := azimDart_eq_dihY_clean st.ctx.hfan st.ctx.hlpfan.2.1 hd1
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  rw [hs8] at hineq hmono
  unpack_row; rw [haz]; norm_num; linarith

theorem mSatRX_ineq105_gen (hlpineq : LpIneqs)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartIdx st.ctx.gdata)
    (hc5 : edgeClass ps (st.ctx.gdata.prevDart (dr st.ctx.gdata i)) = 0)
    (hc6 : edgeClass ps (dr st.ctx.gdata i) = 0)
    (hge8 : inPairs ps.geS8Pairs ((dr st.ctx.gdata i).2, (st.ctx.gdata.prevDart (dr st.ctx.gdata
      i)).1) = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .ineq105 i) := by
  have hdL := st.ctx.dr_mem_darts hi
  have hd1 := st.ctx.g_mem_dart1 hdL
  have hb := dart_y_bounds_of_edgeClass hpv hdL
  have h1 := hb.1; have h2 := hb.2.1; have h3 := hb.2.2.1
  have h5 := hb.2.2.2.2.2.2.1 hc5; have h6 := hb.2.2.2.2.2.2.2.2.2.1 hc6
  have h8_le : sqrt8 ≤ y4pFan st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i)) := by
    rw [y4pFan_eq_dist_prev st.ctx hdL]; exact geS8_of_inPairs' hpv hge8
  have hst : Kepler.Assembly.lpIneqStatement_078 := hlpineq "9414951439" (by decide)
  have hineq := hst (y1Fan (st.ctx.g (dr st.ctx.gdata i)))
    (y2Fan (st.ctx.g (dr st.ctx.gdata i))) (y3Fan st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i)))
    sqrt8 (y5Fan st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i))) (y6Fan (st.ctx.g (dr st.ctx.gdata
      i)))
    ⟨by norm_num at h1 ⊢; linarith [h1.1], by norm_num at h1 ⊢; linarith [h1.2]⟩
    ⟨by norm_num at h2 ⊢; linarith [h2.1], by norm_num at h2 ⊢; linarith [h2.2]⟩
    ⟨by norm_num at h3 ⊢; linarith [h3.1], by norm_num at h3 ⊢; linarith [h3.2]⟩
    ⟨le_refl _, le_refl _⟩
    ⟨by norm_num at h5 ⊢; linarith [h5.1], by norm_num at h5 ⊢; linarith [h5.2]⟩
    ⟨by norm_num at h6 ⊢; linarith [h6.1], by norm_num at h6 ⊢; linarith [h6.2]⟩
  have hs8pos : (0 : ℝ) < sqrt8 := by unfold sqrt8; exact Real.sqrt_pos.mpr (by norm_num)
  have hs8le3 : sqrt8 ≤ (3 : ℝ) := by unfold sqrt8; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by
    norm_num⟩
  have hmono := dih_y_mono_p22 (y1Fan (st.ctx.g (dr st.ctx.gdata i)))
    (y2Fan (st.ctx.g (dr st.ctx.gdata i))) (y3Fan st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i)))
    sqrt8 (y5Fan st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i))) (y6Fan (st.ctx.g (dr st.ctx.gdata
      i)))
    (y4pFan st.ctx.V st.ctx.E (st.ctx.g (dr st.ctx.gdata i)))
    h8_le (by linarith [h1.1]) hs8pos
    (deltaY_pos_sqrt8_3 h1 h2 h3 ⟨le_refl _, hs8le3⟩ h5 h6)
    (deltaY_fan_nonneg st.ctx.hfan hd1)
  have haz := azimDart_eq_dihY_clean st.ctx.hfan st.ctx.hlpfan.2.1 hd1
  unpack_row; rw [haz]; norm_num; linarith

/-! ## §4 Face-Tau (`ineq118`, `tauB4h`, `tau5h`) and `perimZ` (General `E`) -/

/-- Helper: given a face `fL` of `st.ctx.L` at index `fi` containing `d`, its fan face equals
`st.ctx.g '' {x | x ∈ listPairs fL}` and `lpFanFace fi` equals `face (st.ctx.g d)`. -/
private theorem fan_face_of_faceIdx (st : LpGeoState) {d : Nat × Nat} {fi : Nat}
    (hdL : d ∈ listOfDarts st.ctx.L) (hfi_eq : fi = st.ctx.gdata.faceOf d) :
    let fL := st.ctx.L.getD fi []
    fL ∈ st.ctx.L ∧ d ∈ Kepler.Assembly.listPairs fL ∧
    (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d) =
      st.ctx.g '' { x | x ∈ Kepler.Assembly.listPairs fL } ∧
    lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi =
      (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d) := by
  have hnd : st.ctx.gdata.darts.Nodup := (graphData_darts_eq st.ctx.L) ▸ st.ctx.hL.1
  obtain ⟨ps', hps', hdm⟩ := List.mem_flatten.mp hdL
  obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hps'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf0
  have hjeq : st.ctx.gdata.faceOf d = j := by
    have hfind : st.ctx.gdata.pairLists.findIdx? (fun f => f.contains d) = some j := by
      rw [List.findIdx?_eq_some_iff_getElem]
      have hj_pl : j < st.ctx.gdata.pairLists.length := by simpa [GraphData.pairLists,
        LpGeoCtx.gdata] using hj
      have hdm_pl : d ∈ st.ctx.gdata.pairLists[j] := by
        simp only [GraphData.pairLists, LpGeoCtx.gdata, List.getElem_map]; rwa
          [graphData_listPairs_eq]
      refine ⟨hj_pl, List.elem_eq_true_of_mem hdm_pl, fun k hkj => ?_⟩
      cases hb : st.ctx.gdata.pairLists[k].contains d with
      | false => exact Bool.false_ne_true
      | true =>
        exfalso
        have hdk : d ∈ st.ctx.gdata.pairLists[k] := List.mem_of_elem_eq_true hb
        have hsub : ∀ (l : List (List (Nat × Nat))), l.flatten.Nodup →
            ∀ {a b : Nat} (ha : a < l.length) (hb' : b < l.length), a < b → d ∈ l[a] → d ∈ l[b] →
              False := by
          intro l; induction l with
          | nil => intro _ _ _ ha; simp at ha
          | cons x xs ih =>
            intro hnd' a b ha hb' hab hda hdb
            rw [List.flatten_cons, List.nodup_append] at hnd'
            cases a with
            | zero =>
              cases b with
              | zero => omega
              | succ b' =>
                have hblt : b' < xs.length := by simpa using hb'
                exact hnd'.2.2 d hda d (List.mem_flatten.mpr ⟨xs[b'], List.getElem_mem hblt, hdb⟩)
                  rfl
            | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                exact ih hnd'.2.1 (by simpa using ha) (by simpa using hb') (by omega) hda hdb
        exact hsub st.ctx.gdata.pairLists hnd (lt_trans hkj hj_pl) hj_pl hkj hdk hdm_pl
    unfold GraphData.faceOf; rw [hfind, Option.getD_some]
  have hfij : fi = j := hfi_eq.trans hjeq
  subst hfij
  have hget : st.ctx.L.getD fi [] = st.ctx.L[fi] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hfL_mem : st.ctx.L.getD fi [] ∈ st.ctx.L := by rw [hget]; exact List.getElem_mem hj
  have hd_in : d ∈ Kepler.Assembly.listPairs (st.ctx.L.getD fi []) := by rw [hget]; exact hdm
  have hff : findFaceDarts st.ctx.L d = Kepler.Assembly.listPairs (st.ctx.L.getD fi []) :=
    Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_mem hd_in
  have himg : (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d) =
      st.ctx.g '' { x | x ∈ Kepler.Assembly.listPairs (st.ctx.L.getD fi []) } := by
    rw [← st.ctx.face_image_eq hdL, st.ctx.list_face_eq_findFaceDarts hdL, hff]
  have hlp : lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi =
      (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d) := by
    unfold lpFanFace repDart
    have hne : st.ctx.L.getD fi [] ≠ [] := st.ctx.hL.2.1 _ hfL_mem
    have hpos : 0 < (Kepler.Assembly.listPairs (st.ctx.L.getD fi [])).length := by
      rw [listPairs_length]; exact List.length_pos_of_ne_nil hne
    have hrep_mem : (GraphData.listPairs (st.ctx.gdata.faces.getD fi [])).getD 0 (0, 0) ∈
        Kepler.Assembly.listPairs (st.ctx.L.getD fi []) := by
      set ps0 := Kepler.Assembly.listPairs (st.ctx.L.getD fi [])
      have heq0 : GraphData.listPairs (st.ctx.gdata.faces.getD fi []) = ps0 :=
        graphData_listPairs_eq _
      rw [heq0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
      exact List.getElem_mem hpos
    have hrep_in_face : st.ctx.g ((GraphData.listPairs (st.ctx.gdata.faces.getD fi [])).getD 0 (0,
      0)) ∈
        (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d) := by
      rw [himg]; exact ⟨_, hrep_mem, rfl⟩
    exact (Hypermap.face_eq_of_mem _ hrep_in_face).symm
  exact ⟨hfL_mem, hd_in, himg, hlp⟩

private theorem nextEl_prevEl_of_nodup' {s : List (Nat × Nat)} (hnd : s.Nodup)
    {x : Nat × Nat} (hx : x ∈ s) :
    @nextEl (Nat × Nat) instBEqProd s (prevEl s x) = x := by
  have hidx_get : ∀ (l : List (Nat × Nat)), l.Nodup → ∀ (i : Nat) (hi : i < l.length),
      l.idxOf l[i] = i := by
    intro l; induction l with
    | nil => intro _ _ hi; simp at hi
    | cons a t ih =>
      intro hnd' i hi
      cases i with
      | zero => exact List.idxOf_cons_self
      | succ i' =>
        rw [List.nodup_cons] at hnd'
        have hi' : i' < t.length := by simpa using hi
        have hne : a ≠ t[i'] := fun he => hnd'.1 (he ▸ List.getElem_mem hi')
        rw [List.getElem_cons_succ, List.idxOf_cons_ne _ hne, ih hnd'.2 i' hi']
  have hlast_get : ∀ (l : List (Nat × Nat)) (hp : 0 < l.length) (d : Nat × Nat), l.getLastD d =
    l[l.length - 1] := by
    intro l; induction l with
    | nil => intro hp; simp at hp
    | cons a t ih =>
      cases t with
      | nil => intro _ _; rfl
      | cons b t' => intro _ d; simpa [List.getLastD] using ih (by simp) d
  have hlt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hpos : 0 < s.length := by omega
  unfold prevEl
  have hbeq_idx : ∀ y, @List.idxOf (Nat × Nat) instBEqOfDecidableEq y s = s.idxOf y :=
    fun y => congrFun (congrFun (congrArg (@List.idxOf (Nat × Nat)) instBEqProd_eq_dec'.symm) y) s
  rw [ite_eq_right (not_not.mpr hx), hbeq_idx]
  by_cases h0 : s.idxOf x = 0
  · rw [ite_eq_left h0, hlast_get s hpos x]
    have hiL : s.idxOf s[s.length - 1] = s.length - 1 := hidx_get s hnd (s.length - 1) (by omega)
    unfold nextEl; rw [ite_eq_left hiL]
    have hhd : s.headD s[s.length - 1] = s[0] := by cases s with | nil => simp at hpos | cons _ _ =>
      rfl
    rw [hhd]
    have heq : s[0] = s[s.idxOf x] := by congr 1; omega
    rw [heq]; exact List.getElem_idxOf hlt
  · rw [ite_eq_right h0]
    have hlt1 : s.idxOf x - 1 < s.length := by omega
    have hg : s.getD (s.idxOf x - 1) x = s[s.idxOf x - 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]; rfl
    rw [hg]
    have hi1 : s.idxOf s[s.idxOf x - 1] = s.idxOf x - 1 := hidx_get s hnd (s.idxOf x - 1) hlt1
    unfold nextEl; rw [ite_eq_right (by omega), hi1]
    have heq1 : s.idxOf x - 1 + 1 = s.idxOf x := by omega
    rw [heq1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_idxOf hlt

theorem mSatRX_ineq118_gen (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 4)
    (hquad : isQuad4Face ps (st.ctx.gdata.faces.getD (st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i)) [])
      = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .ineq118 i) := by
  set d := dk st.ctx.gdata 4 i
  set fi := st.ctx.gdata.faceOf d
  have hdL : d ∈ listOfDarts st.ctx.L := st.ctx.dk_mem_darts hi
  obtain ⟨hfL_mem, hd_in, himg, hlp⟩ := fan_face_of_faceIdx st hdL rfl
  have hf_eq : st.ctx.gdata.faces.getD fi [] = st.ctx.L.getD fi [] := rfl
  rw [hf_eq] at hquad
  rcases hfl : st.ctx.L.getD fi [] with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | _⟩⟩⟩⟩ <;>
    rw [hfl] at hquad hfL_mem hd_in himg <;> try (dsimp only [isQuad4Face] at hquad; cases hquad)
  simp only [isQuad4Face, Bool.and_eq_true, Nat.beq_eq] at hquad
  obtain ⟨⟨⟨⟨⟨hab0, hbc0⟩, hce0⟩, hea0⟩, hac3⟩, hbe3⟩ := hquad
  have hmem_L : ∀ x ∈ [(a, b), (b, c), (c, e), (e, a)], x ∈ listOfDarts st.ctx.L := fun x hx =>
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_mem, by simpa [listPairs_4, listPairs_5] using
      hx⟩
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have hstd : ∀ v w : V3,
      ({v, w} : Set V3) ∈ ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face
        (st.ctx.g d)) →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := by
    intro v w he'
    rcases he' with ⟨u1, u2, hpair, _, hmem⟩
    rw [himg] at hmem
    obtain ⟨x, hx, hgx⟩ := hmem
    simp only [listPairs_4, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hdist : dist v w = dist (st.ctx.h x.1) (st.ctx.h x.2) := by
      rw [st.ctx.hgdec] at hgx; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgx
      rcases Set.pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact dist_comm _ _
    rw [hdist, h2h0]
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hab0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hbc0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hce0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hea0).2
  have hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 st.ctx.V ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d)) →
      w ∈ vPrime_p2 st.ctx.V ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d)) →
      {v, w} ∉ ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g
        d)) →
      (3 : ℝ) ≤ dist v w := by
    intro v w hne hv hw hneE
    rw [vPrime_eq_fst_image st.ctx.hfan (st.ctx.g_mem_dart1 hdL), himg] at hv hw
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hv
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hw
    have hedge_in : ∀ p ∈ [(a, b), (b, c), (c, e), (e, a)],
        ({st.ctx.h p.1, st.ctx.h p.2} : Set V3) ∈
          ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d)) :=
            by
      intro p hp
      refine ⟨st.ctx.h p.1, st.ctx.h p.2, rfl, ?_, ?_⟩
      · have := st.ctx.g_mem_dart1 (hmem_L p hp); rwa [st.ctx.hgdec] at this
      · rw [himg]; exact ⟨p, by simpa [listPairs_4, listPairs_5] using hp, st.ctx.hgdec p⟩
    have he_ab := hedge_in (a, b) (by simp); have he_bc := hedge_in (b, c) (by simp)
    have he_ce := hedge_in (c, e) (by simp); have he_ea := hedge_in (e, a) (by simp)
    have hac_ge : (3 : ℝ) ≤ dist (st.ctx.h a) (st.ctx.h c) := ge3_of_inPairs' hpv hac3
    have hbe_ge : (3 : ℝ) ≤ dist (st.ctx.h b) (st.ctx.h e) := ge3_of_inPairs' hpv hbe3
    simp only [listPairs_4, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [st.ctx.hgdec x, st.ctx.hgdec y] at hne hneE ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd he_ab hneE
    · exact hac_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_ea) hneE
    · exact absurd (by rw [Set.pair_comm]; exact he_ab) hneE
    · exact absurd rfl hne
    · exact absurd he_bc hneE
    · exact hbe_ge
    · rw [dist_comm]; exact hac_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_bc) hneE
    · exact absurd rfl hne
    · exact absurd he_ce hneE
    · exact absurd he_ea hneE
    · rw [dist_comm]; exact hbe_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_ce) hneE
    · exact absurd rfl hne
  have htau := ineq_tau4_diag3_tauVEF_gen st.ctx.hlpfan hmain.2.2.2.2.2
    (st.ctx.g_dk_mem_dartsK (k := 4) hi) hstd hnonedge
  have hnn := st.hlptau (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi) (by
    rw [hlp]
    exact ⟨st.ctx.g d, (st.ctx.g_dk_mem_dartsK (k := 4) hi).1, rfl⟩)
  unpack_row
  change -|tauVEF_p2 st.ctx.V st.ctx.E
    (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi)| ≤ _
  rw [hlp, abs_of_nonneg (by rw [← hlp]; exact hnn)]
  norm_num; linarith

theorem mSatRX_tauB4h_gen (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 4)
    (hp1 : isPent1Face ps (dk st.ctx.gdata 4 i)
      { d := dk st.ctx.gdata 4 i, fi := st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i),
        flen := (st.ctx.gdata.faces.getD (st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i)) []).length,
        nextD := st.ctx.gdata.nextDart (dk st.ctx.gdata 4 i),
        prevD := st.ctx.gdata.prevDart (dk st.ctx.gdata 4 i) }
      (st.ctx.gdata.faces.getD (st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i)) []) = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .tauB4h i) := by
  set d := dk st.ctx.gdata 4 i
  set fi := st.ctx.gdata.faceOf d
  have hdL : d ∈ listOfDarts st.ctx.L := st.ctx.dk_mem_darts hi
  obtain ⟨hfL_mem, hd_in, himg, hlp⟩ := fan_face_of_faceIdx st hdL rfl
  have hf_eq : st.ctx.gdata.faces.getD fi [] = st.ctx.L.getD fi [] := rfl
  rw [hf_eq] at hp1
  rcases hfl : st.ctx.L.getD fi [] with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | _⟩⟩⟩⟩ <;>
    rw [hfl] at hp1 hfL_mem hd_in himg <;> try (dsimp only [isPent1Face] at hp1; cases hp1)
  simp only [isPent1Face, Bool.and_eq_true, Nat.beq_eq] at hp1
  obtain ⟨⟨⟨⟨⟨hac8, hbe8⟩, hc_prev⟩, hc_d⟩, hc_next⟩, hc_opp⟩ := hp1
  have hmem_L : ∀ x ∈ [(a, b), (b, c), (c, e), (e, a)], x ∈ listOfDarts st.ctx.L := fun x hx =>
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_mem, by simpa [listPairs_4, listPairs_5] using
      hx⟩
  -- Identify `prevD`, `d`, `nextD`, `(nextD.2, prevD.1)` as the 4 edges of `[a, b, c, e]`!
  have hff : findFaceDarts st.ctx.L d = [(a, b), (b, c), (c, e), (e, a)] := by
    have := Kepler.Text.TameLp.findFaceDarts_eq_of_mem st.ctx.hL.1 hfL_mem hd_in
    simpa [listPairs_4, listPairs_5] using this
  have hnd4 : [(a, b), (b, c), (c, e), (e, a)].Nodup := by
    rw [← hff]; exact Kepler.Text.TameLp.findFaceDarts_nodup st.ctx.hL.1 d
  have hnx_eq : st.ctx.gdata.nextDart d = nextEl [(a, b), (b, c), (c, e), (e, a)] d := by
    have hd' : d ∈ listOfDarts st.ctx.L := hdL
    change ({ faces := st.ctx.L } : GraphData).nextDart d = _
    rw [graphData_nextDart_eq_fList hd', fList, hff]
  have hpr_eq : st.ctx.gdata.prevDart d = prevEl [(a, b), (b, c), (c, e), (e, a)] d := by
    have hd' : d ∈ listOfDarts st.ctx.L := hdL
    change ({ faces := st.ctx.L } : GraphData).prevDart d = _
    rw [graphData_prevDart_eq_prevEl hd', hff]
  -- Let `d_ex := st.ctx.gdata.nextDart d` be the exceptional edge (`edgeClass = 1`)!
  set d_ex := st.ctx.gdata.nextDart d
  have hd_ex_in_list : d_ex ∈ [(a, b), (b, c), (c, e), (e, a)] := by
    rw [hnx_eq]; exact nextEl_mem_of_mem (by simpa [listPairs_4, listPairs_5] using hd_in)
  have hd_ex_L : d_ex ∈ listOfDarts st.ctx.L := hmem_L d_ex hd_ex_in_list
  have hface_eq : (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d_ex) =
      (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d) := by
    have hmem_ex : st.ctx.g d_ex ∈ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d)
      := by
      rw [himg]; exact ⟨d_ex, by simpa [listPairs_4, listPairs_5] using hd_ex_in_list, rfl⟩
    exact (Hypermap.face_eq_of_mem _ hmem_ex).symm
  have hd_ex_dk4 : st.ctx.g d_ex ∈ dartsK 4 (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan) := by
    have hd4 := st.ctx.g_dk_mem_dartsK (k := 4) hi
    have hmem_ex : st.ctx.g d_ex ∈ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d)
      := by
      rw [himg]; exact ⟨d_ex, by simpa [listPairs_4, listPairs_5] using hd_ex_in_list, rfl⟩
    exact ⟨mem_dartsTl (st.ctx.g_mem_dart1 hd_ex_L), by rw [hface_eq]; exact hd4.2⟩
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have hex : 2 * h0 ≤ y6Fan (st.ctx.g d_ex) ∧ y6Fan (st.ctx.g d_ex) ≤ Real.sqrt 8 := by
    rw [h2h0]; unfold y6Fan; rw [st.ctx.hgdec]
    exact hpv.edgeClass_bounds hd_ex_L |>.2.1 hc_next
  -- For the 3 non-exceptional edges in `[(a,b),(b,c),(c,e),(e,a)]`, prove their `edgeClass = 0`!
  have h3std : ∀ x ∈ [(a, b), (b, c), (c, e), (e, a)], x ≠ d_ex → edgeClass ps x = 0 := by
    have hnd4' := hnd4
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4'
    rcases hnd4' with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩
    have hi0 : [(a, b), (b, c), (c, e), (e, a)].idxOf (a, b) = 0 := List.idxOf_cons_self
    have hi1 : [(a, b), (b, c), (c, e), (e, a)].idxOf (b, c) = 1 := by
      rw [List.idxOf_cons_ne _ h12, List.idxOf_cons_self]
    have hi2 : [(a, b), (b, c), (c, e), (e, a)].idxOf (c, e) = 2 := by
      rw [List.idxOf_cons_ne _ h13, List.idxOf_cons_ne _ h23, List.idxOf_cons_self]
    have hi3 : [(a, b), (b, c), (c, e), (e, a)].idxOf (e, a) = 3 := by
      rw [List.idxOf_cons_ne _ h14, List.idxOf_cons_ne _ h24, List.idxOf_cons_ne _ h34,
        List.idxOf_cons_self]
    have h4next : @nextEl (Nat × Nat) instBEqProd [(a, b), (b, c), (c, e), (e, a)] (a, b) = (b, c) ∧
        @nextEl (Nat × Nat) instBEqProd [(a, b), (b, c), (c, e), (e, a)] (b, c) = (c, e) ∧
        @nextEl (Nat × Nat) instBEqProd [(a, b), (b, c), (c, e), (e, a)] (c, e) = (e, a) ∧
        @nextEl (Nat × Nat) instBEqProd [(a, b), (b, c), (c, e), (e, a)] (e, a) = (a, b) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold nextEl; rw [hi0]; rfl
      · unfold nextEl; rw [hi1]; rfl
      · unfold nextEl; rw [hi2]; rfl
      · unfold nextEl; rw [hi3]; rfl
    have hbeq_idx : ∀ y, @List.idxOf (Nat × Nat) instBEqOfDecidableEq y [(a, b), (b, c), (c, e), (e,
      a)] =
        [(a, b), (b, c), (c, e), (e, a)].idxOf y :=
      fun y => congrFun (congrFun (congrArg (@List.idxOf (Nat × Nat)) instBEqProd_eq_dec'.symm) y) _
    have h4prev : prevEl [(a, b), (b, c), (c, e), (e, a)] (a, b) = (e, a) ∧
        prevEl [(a, b), (b, c), (c, e), (e, a)] (b, c) = (a, b) ∧
        prevEl [(a, b), (b, c), (c, e), (e, a)] (c, e) = (b, c) ∧
        prevEl [(a, b), (b, c), (c, e), (e, a)] (e, a) = (c, e) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold prevEl; rw [ite_eq_right (by simp), hbeq_idx, ite_eq_left hi0]; rfl
      · unfold prevEl; rw [ite_eq_right (by simp), hbeq_idx, hi1]; rfl
      · unfold prevEl; rw [ite_eq_right (by simp), hbeq_idx, hi2]; rfl
      · unfold prevEl; rw [ite_eq_right (by simp), hbeq_idx, hi3]; rfl
    intro x hx hne_x
    have hd_cases : d = (a, b) ∨ d = (b, c) ∨ d = (c, e) ∨ d = (e, a) := by
      simpa [listPairs_4] using hd_in
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hd_cases with hdeq | hdeq | hdeq | hdeq
    · have hd_nx : d_ex = (b, c) := hnx_eq.trans (by rw [hdeq]; exact h4next.1)
      have hd_pr : st.ctx.gdata.prevDart d = (e, a) := hpr_eq.trans (by rw [hdeq]; exact h4prev.1)
      rw [hd_nx] at hne_x hc_opp; rw [hd_pr] at hc_prev hc_opp; rw [hdeq] at hc_d
      rcases hx with rfl | rfl | rfl | rfl
      · exact hc_d
      · exact absurd rfl hne_x
      · exact hc_opp
      · exact hc_prev
    · have hd_nx : d_ex = (c, e) := hnx_eq.trans (by rw [hdeq]; exact h4next.2.1)
      have hd_pr : st.ctx.gdata.prevDart d = (a, b) := hpr_eq.trans (by rw [hdeq]; exact h4prev.2.1)
      rw [hd_nx] at hne_x hc_opp; rw [hd_pr] at hc_prev hc_opp; rw [hdeq] at hc_d
      rcases hx with rfl | rfl | rfl | rfl
      · exact hc_prev
      · exact hc_d
      · exact absurd rfl hne_x
      · exact hc_opp
    · have hd_nx : d_ex = (e, a) := hnx_eq.trans (by rw [hdeq]; exact h4next.2.2.1)
      have hd_pr : st.ctx.gdata.prevDart d = (b, c) := hpr_eq.trans (by rw [hdeq]; exact
        h4prev.2.2.1)
      rw [hd_nx] at hne_x hc_opp; rw [hd_pr] at hc_prev hc_opp; rw [hdeq] at hc_d
      rcases hx with rfl | rfl | rfl | rfl
      · exact hc_opp
      · exact hc_prev
      · exact hc_d
      · exact absurd rfl hne_x
    · have hd_nx : d_ex = (a, b) := hnx_eq.trans (by rw [hdeq]; exact h4next.2.2.2)
      have hd_pr : st.ctx.gdata.prevDart d = (c, e) := hpr_eq.trans (by rw [hdeq]; exact
        h4prev.2.2.2)
      rw [hd_nx] at hne_x hc_opp; rw [hd_pr] at hc_prev hc_opp; rw [hdeq] at hc_d
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd rfl hne_x
      · exact hc_opp
      · exact hc_prev
      · exact hc_d
  have hstd : ∀ v w : V3,
      ({v, w} : Set V3) ∈ ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face
        (st.ctx.g d_ex)) →
      ({v, w} : Set V3) ≠ ({(st.ctx.g d_ex).1, (st.ctx.g d_ex).2} : Set V3) →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := by
    intro v w he' hne_ex
    rw [hface_eq] at he'
    rcases he' with ⟨u1, u2, hpair, _, hmem⟩
    rw [himg] at hmem
    obtain ⟨x, hx, hgx⟩ := hmem
    have hx' : x ∈ [(a, b), (b, c), (c, e), (e, a)] := by simpa [listPairs_4, listPairs_5] using hx
    have hx_ne : x ≠ d_ex := by
      intro hxeq; subst hxeq; apply hne_ex
      rw [hpair]; rw [← Prod.mk.inj hgx.symm |>.1, ← Prod.mk.inj hgx.symm |>.2]
    have hdist : dist v w = dist (st.ctx.h x.1) (st.ctx.h x.2) := by
      rw [st.ctx.hgdec] at hgx; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgx
      rcases Set.pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact dist_comm _ _
    rw [hdist, h2h0]
    exact (hpv.edgeClass_bounds (hmem_L x hx') |>.1 (h3std x hx' hx_ne)).2
  have hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 st.ctx.V ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d_ex))
        →
      w ∈ vPrime_p2 st.ctx.V ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d_ex))
        →
      {v, w} ∉ ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g
        d_ex)) →
      Real.sqrt 8 ≤ dist v w := by
    intro v w hne hv hw hneE
    rw [hface_eq] at hv hw hneE
    rw [vPrime_eq_fst_image st.ctx.hfan (st.ctx.g_mem_dart1 hdL), himg] at hv hw
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hv
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hw
    have hedge_in : ∀ p ∈ [(a, b), (b, c), (c, e), (e, a)],
        ({st.ctx.h p.1, st.ctx.h p.2} : Set V3) ∈
          ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d)) :=
            by
      intro p hp
      refine ⟨st.ctx.h p.1, st.ctx.h p.2, rfl, ?_, ?_⟩
      · have := st.ctx.g_mem_dart1 (hmem_L p hp); rwa [st.ctx.hgdec] at this
      · rw [himg]; exact ⟨p, by simpa [listPairs_4, listPairs_5] using hp, st.ctx.hgdec p⟩
    have he_ab := hedge_in (a, b) (by simp); have he_bc := hedge_in (b, c) (by simp)
    have he_ce := hedge_in (c, e) (by simp); have he_ea := hedge_in (e, a) (by simp)
    have hac_ge : Real.sqrt 8 ≤ dist (st.ctx.h a) (st.ctx.h c) := geS8_of_inPairs' hpv hac8
    have hbe_ge : Real.sqrt 8 ≤ dist (st.ctx.h b) (st.ctx.h e) := geS8_of_inPairs' hpv hbe8
    simp only [listPairs_4, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [st.ctx.hgdec x, st.ctx.hgdec y] at hne hneE ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd he_ab hneE
    · exact hac_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_ea) hneE
    · exact absurd (by rw [Set.pair_comm]; exact he_ab) hneE
    · exact absurd rfl hne
    · exact absurd he_bc hneE
    · exact hbe_ge
    · rw [dist_comm]; exact hac_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_bc) hneE
    · exact absurd rfl hne
    · exact absurd he_ce hneE
    · exact absurd he_ea hneE
    · rw [dist_comm]; exact hbe_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_ce) hneE
    · exact absurd rfl hne
  have htau := ineq_tau4_pro_tauVEF_gen st.ctx.hlpfan hmain.2.2.2.2.1 hd_ex_dk4 hex hstd hnonedge
  rw [hface_eq] at htau
  have hnn := st.hlptau (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi) (by
    rw [hlp]
    exact ⟨st.ctx.g d, (st.ctx.g_dk_mem_dartsK (k := 4) hi).1, rfl⟩)
  unpack_row
  change -|tauVEF_p2 st.ctx.V st.ctx.E
    (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi)| ≤ _
  rw [hlp, abs_of_nonneg (by rw [← hlp]; exact hnn)]
  norm_num; linarith

theorem mSatRX_tau5h_gen (hmain : lp_main_estimate)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 5)
    (hp0 : isPent0Face ps (st.ctx.gdata.faces.getD (st.ctx.gdata.faceOf (dk st.ctx.gdata 5 i)) []) =
      true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .tau5h i) := by
  set d := dk st.ctx.gdata 5 i
  set fi := st.ctx.gdata.faceOf d
  have hdL : d ∈ listOfDarts st.ctx.L := st.ctx.dk_mem_darts hi
  obtain ⟨hfL_mem, hd_in, himg, hlp⟩ := fan_face_of_faceIdx st hdL rfl
  have hf_eq : st.ctx.gdata.faces.getD fi [] = st.ctx.L.getD fi [] := rfl
  rw [hf_eq] at hp0
  rcases hfl : st.ctx.L.getD fi [] with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨g, _ | _⟩⟩⟩⟩⟩ <;>
    rw [hfl] at hp0 hfL_mem hd_in himg <;> try (dsimp only [isPent0Face] at hp0; cases hp0)
  simp only [isPent0Face, Bool.and_eq_true, Nat.beq_eq] at hp0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab0, hbc0⟩, hce0⟩, heg0⟩, hga0⟩, hac8⟩, hbe8⟩, hcg8⟩, hea8⟩, hgb8⟩ := hp0
  have hmem_L : ∀ x ∈ [(a, b), (b, c), (c, e), (e, g), (g, a)], x ∈ listOfDarts st.ctx.L := fun x hx
    =>
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_mem, by simpa [listPairs_4, listPairs_5] using
      hx⟩
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have hstd : ∀ v w : V3,
      ({v, w} : Set V3) ∈ ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face
        (st.ctx.g d)) →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := by
    intro v w he'
    rcases he' with ⟨u1, u2, hpair, _, hmem⟩
    rw [himg] at hmem
    obtain ⟨x, hx, hgx⟩ := hmem
    simp only [listPairs_5, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hdist : dist v w = dist (st.ctx.h x.1) (st.ctx.h x.2) := by
      rw [st.ctx.hgdec] at hgx; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgx
      rcases Set.pair_eq_pair_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact dist_comm _ _
    rw [hdist, h2h0]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hab0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hbc0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hce0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 heg0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hga0).2
  have hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 st.ctx.V ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d)) →
      w ∈ vPrime_p2 st.ctx.V ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d)) →
      {v, w} ∉ ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g
        d)) →
      Real.sqrt 8 ≤ dist v w := by
    intro v w hne hv hw hneE
    rw [vPrime_eq_fst_image st.ctx.hfan (st.ctx.g_mem_dart1 hdL), himg] at hv hw
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hv
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hw
    have hedge_in : ∀ p ∈ [(a, b), (b, c), (c, e), (e, g), (g, a)],
        ({st.ctx.h p.1, st.ctx.h p.2} : Set V3) ∈
          ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g d)) :=
            by
      intro p hp
      refine ⟨st.ctx.h p.1, st.ctx.h p.2, rfl, ?_, ?_⟩
      · have := st.ctx.g_mem_dart1 (hmem_L p hp); rwa [st.ctx.hgdec] at this
      · rw [himg]; exact ⟨p, by simpa [listPairs_4, listPairs_5] using hp, st.ctx.hgdec p⟩
    have he_ab := hedge_in (a, b) (by simp); have he_bc := hedge_in (b, c) (by simp)
    have he_ce := hedge_in (c, e) (by simp); have he_eg := hedge_in (e, g) (by simp)
    have he_ga := hedge_in (g, a) (by simp)
    have hac_ge : Real.sqrt 8 ≤ dist (st.ctx.h a) (st.ctx.h c) := geS8_of_inPairs' hpv hac8
    have hbe_ge : Real.sqrt 8 ≤ dist (st.ctx.h b) (st.ctx.h e) := geS8_of_inPairs' hpv hbe8
    have hcg_ge : Real.sqrt 8 ≤ dist (st.ctx.h c) (st.ctx.h g) := geS8_of_inPairs' hpv hcg8
    have hea_ge : Real.sqrt 8 ≤ dist (st.ctx.h e) (st.ctx.h a) := geS8_of_inPairs' hpv hea8
    have hgb_ge : Real.sqrt 8 ≤ dist (st.ctx.h g) (st.ctx.h b) := geS8_of_inPairs' hpv hgb8
    simp only [listPairs_5, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [st.ctx.hgdec x, st.ctx.hgdec y] at hne hneE ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd he_ab hneE
    · exact hac_ge
    · rw [dist_comm]; exact hea_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_ga) hneE
    · exact absurd (by rw [Set.pair_comm]; exact he_ab) hneE
    · exact absurd rfl hne
    · exact absurd he_bc hneE
    · exact hbe_ge
    · rw [dist_comm]; exact hgb_ge
    · rw [dist_comm]; exact hac_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_bc) hneE
    · exact absurd rfl hne
    · exact absurd he_ce hneE
    · exact hcg_ge
    · exact hea_ge
    · rw [dist_comm]; exact hbe_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_ce) hneE
    · exact absurd rfl hne
    · exact absurd he_eg hneE
    · exact absurd he_ga hneE
    · exact hgb_ge
    · rw [dist_comm]; exact hcg_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_eg) hneE
    · exact absurd rfl hne
  have htau := ineq_tau5_diags_tauVEF_gen st.ctx.hlpfan hmain.2.2.1
    (st.ctx.g_dk_mem_dartsK (k := 5) hi) hstd hnonedge
  have hnn := st.hlptau (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi) (by
    rw [hlp]
    exact ⟨st.ctx.g d, (st.ctx.g_dk_mem_dartsK (k := 5) hi).1, rfl⟩)
  unpack_row
  change -|tauVEF_p2 st.ctx.V st.ctx.E
    (lpFanFace st.ctx.V st.ctx.E st.ctx.hfan st.ctx.g st.ctx.gdata fi)| ≤ _
  rw [hlp, abs_of_nonneg (by rw [← hlp]; exact hnn)]
  norm_num; linarith

/-- General-`E` `perimZ`: any 4-face with all 4 edges `≤ 2.52` and both diagonals `≥ 3` satisfies
`8.472 ≤ y5(f⁻¹ d) + y6(f⁻¹ d) + y5(f d) + y6(f d)` via Ptolemy + `perimZ_numeric_core`! -/
theorem mSatRX_perimZ_gen
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 4)
    (hquad : isQuad4Face ps (st.ctx.gdata.faces.getD (st.ctx.gdata.faceOf (dk st.ctx.gdata 4 i)) [])
      = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .perimZ i) := by
  set d0 := dk st.ctx.gdata 4 i
  set fi := st.ctx.gdata.faceOf d0
  have hdL : d0 ∈ listOfDarts st.ctx.L := st.ctx.dk_mem_darts hi
  obtain ⟨hfL_mem, hd_in, himg, _⟩ := fan_face_of_faceIdx st hdL rfl
  have hf_eq : st.ctx.gdata.faces.getD fi [] = st.ctx.L.getD fi [] := rfl
  rw [hf_eq] at hquad
  rcases hfl : st.ctx.L.getD fi [] with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | _⟩⟩⟩⟩ <;>
    rw [hfl] at hquad hfL_mem hd_in himg <;> try (dsimp only [isQuad4Face] at hquad; cases hquad)
  simp only [isQuad4Face, Bool.and_eq_true, Nat.beq_eq] at hquad
  obtain ⟨⟨⟨⟨⟨hab0, hbc0⟩, hce0⟩, hea0⟩, hac3⟩, hbe3⟩ := hquad
  have hmem_L : ∀ x ∈ [(a, b), (b, c), (c, e), (e, a)], x ∈ listOfDarts st.ctx.L := fun x hx =>
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hfL_mem, by simpa [listPairs_4, listPairs_5] using
      hx⟩
  set d : V3 × V3 := st.ctx.g d0 with hd
  have hd3 : d ∈ dartsK 4 (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan) := by
    rw [hd]; exact st.ctx.g_dk_mem_dartsK (k := 4) hi
  have hd1 : d ∈ dart1OfFan st.ctx.V st.ctx.E := dartsTl_mem hd3.1
  have h4 : ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face d).ncard = 4 := hd3.2
  set u : V3 := inverse1SigmaFan 0 st.ctx.V st.ctx.E d.2 d.1 with hu
  set w' : V3 := inverse1SigmaFan 0 st.ctx.V st.ctx.E u d.2 with hw'
  obtain ⟨hFace, hwu1, huw'1, hw'v1, hσvw, hσw'v, hf1, hf2, hf3, hf4⟩ :=
    fan4_cycle (v := d.1) (w := d.2) st.ctx.hfan hd1 h4
  rw [← hu] at hwu1 hf1
  rw [← hw'] at hσvw hw'v1 hf4
  rw [← hw', ← hu] at hFace huw'1 hσw'v hf2 hf3
  have hinv : Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) d = (w', d.1) := by
    rw [yk_invFunFFanPairExt_apply st.ctx.hfan d, ite_eq_left hd1, hσvw]
  have hσwu : sigmaFan 0 st.ctx.V st.ctx.E d.2 u = d.1 := by
    have h := (INVERSE1_SIGMA_FAN st.ctx.hfan).2.1 d.1 (by rw [Set.pair_comm]; exact hd1)
    rwa [← hu] at h
  have hinvfd : Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (d.2, u) = d := by
    rw [yk_invFunFFanPairExt_apply st.ctx.hfan (d.2, u), ite_eq_left hwu1, hσwu]
  -- Every dart of `face d` has edge length in `[2, 2.52]`, and both diagonals `dist d.2 w'`, `dist
  -- u d.1 ≥ 3`!
  have hface_le252 : ∀ z ∈ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face d,
      2 ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ 2.52 := by
    intro z hz; rw [hd, himg] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    simp only [listPairs_4, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [st.ctx.hgdec]
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hab0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hbc0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hce0).2
    · exact (hpv.edgeClass_bounds (hmem_L _ (by simp)) |>.1 hea0).2
  have hface_diag3 : ∀ z1 z2 : V3 × V3,
      z1 ∈ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face d →
      z2 ∈ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face d →
      z1.1 ≠ z2.1 →
      ({z1.1, z2.1} : Set V3) ∉ ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E
        st.ctx.hfan).face d) →
      (3 : ℝ) ≤ dist z1.1 z2.1 := by
    intro z1 z2 hz1 hz2 hne hneE
    rw [hd, himg] at hz1 hz2
    obtain ⟨x, hx, rfl⟩ := hz1
    obtain ⟨y, hy, rfl⟩ := hz2
    have hedge_in : ∀ p ∈ [(a, b), (b, c), (c, e), (e, a)],
        ({st.ctx.h p.1, st.ctx.h p.2} : Set V3) ∈
          ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face d) := by
      intro p hp
      refine ⟨st.ctx.h p.1, st.ctx.h p.2, rfl, ?_, ?_⟩
      · have := st.ctx.g_mem_dart1 (hmem_L p hp); rwa [st.ctx.hgdec] at this
      · rw [hd, himg]; exact ⟨p, by simpa [listPairs_4, listPairs_5] using hp, st.ctx.hgdec p⟩
    have he_ab := hedge_in (a, b) (by simp); have he_bc := hedge_in (b, c) (by simp)
    have he_ce := hedge_in (c, e) (by simp); have he_ea := hedge_in (e, a) (by simp)
    have hac_ge : (3 : ℝ) ≤ dist (st.ctx.h a) (st.ctx.h c) := ge3_of_inPairs' hpv hac3
    have hbe_ge : (3 : ℝ) ≤ dist (st.ctx.h b) (st.ctx.h e) := ge3_of_inPairs' hpv hbe3
    simp only [listPairs_4, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [st.ctx.hgdec x, st.ctx.hgdec y] at hne hneE ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd he_ab hneE
    · exact hac_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_ea) hneE
    · exact absurd (by rw [Set.pair_comm]; exact he_ab) hneE
    · exact absurd rfl hne
    · exact absurd he_bc hneE
    · exact hbe_ge
    · rw [dist_comm]; exact hac_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_bc) hneE
    · exact absurd rfl hne
    · exact absurd he_ce hneE
    · exact absurd he_ea hneE
    · rw [dist_comm]; exact hbe_ge
    · exact absurd (by rw [Set.pair_comm]; exact he_ce) hneE
    · exact absurd rfl hne
  -- Check that `d, (d.2, u), (u, w'), (w', d.1)` are the 4 darts of `face d`!
  have hd_mem : d ∈ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face d := Hypermap.mem_face_self
    _ _
  have hwu_mem : (d.2, u) ∈ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face d := by
    rw [hFace]; simp
  have huw'_mem : (u, w') ∈ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face d := by
    rw [hFace]; simp
  have hw'v_mem : (w', d.1) ∈ (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face d := by
    rw [hFace]; simp
  -- Distinctness of `d.2, w'` and `d.1, u` and non-edge in `ePrime_p2`:
  have h4dist : d.1 ≠ u ∧ d.2 ≠ w' ∧
      ({d.1, u} : Set V3) ∉ ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face
        d) ∧
      ({d.2, w'} : Set V3) ∉ ePrime_p2 st.ctx.E ((hypermapOfFanTl st.ctx.V st.ctx.E
        st.ctx.hfan).face d) := by
    have hinj := fst_injOn_face_gen st.ctx.hfan st.ctx.hlpfan.2.1 hd1
    have h4card : ({d, (d.2, u), (u, w'), (w', d.1)} : Set (V3 × V3)).ncard = 4 := by
      rw [← hFace]; exact h4
    have hne_pair : ∀ x y : V3 × V3, x ∈ ({d, (d.2, u), (u, w'), (w', d.1)} : Set (V3 × V3)) →
        y ∈ ({d, (d.2, u), (u, w'), (w', d.1)} : Set (V3 × V3)) → x ≠ y → x.1 ≠ y.1 :=
      fun x y hx hy hne heq => hne (hinj (hFace.symm ▸ hx) (hFace.symm ▸ hy) heq)
    have hne_du : d ≠ (u, w') := by
      intro heq; rw [← heq] at h4card
      have hle : ({d, (d.2, u), d, (w', d.1)} : Set (V3 × V3)).ncard ≤ 3 := by
        have hsub : ({d, (d.2, u), d, (w', d.1)} : Set (V3 × V3)) ⊆ {d, (d.2, u), (w', d.1)} := by
          intro z hz; simp at hz ⊢; tauto
        exact (Set.ncard_le_ncard hsub (by simp)).trans (by
          calc ({d, (d.2, u), (w', d.1)} : Set (V3 × V3)).ncard
              ≤ ({(d.2, u), (w', d.1)} : Set (V3 × V3)).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ ({(w', d.1)} : Set (V3 × V3)).ncard + 1 + 1 := by
              have hcard := Set.ncard_insert_le (d.2, u) ({(w', d.1)} : Set (V3 × V3))
              omega
            _ = 3 := by simp)
      omega
    have hne_w2 : (d.2, u) ≠ (w', d.1) := by
      intro heq; rw [heq] at h4card
      have hsub : ({d, (w', d.1), (u, w'), (w', d.1)} : Set (V3 × V3)) ⊆ {d, (u, w'), (w', d.1)} :=
        by
        intro z hz; simp at hz ⊢; tauto
      have hle : ({d, (w', d.1), (u, w'), (w', d.1)} : Set (V3 × V3)).ncard ≤ 3 :=
        (Set.ncard_le_ncard hsub (by simp)).trans (by
          calc ({d, (u, w'), (w', d.1)} : Set (V3 × V3)).ncard
              ≤ ({(u, w'), (w', d.1)} : Set (V3 × V3)).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ ({(w', d.1)} : Set (V3 × V3)).ncard + 1 + 1 := by
              have hcard := Set.ncard_insert_le (u, w') ({(w', d.1)} : Set (V3 × V3))
              omega
            _ = 3 := by simp)
      omega
    have hne_v_w : d.1 ≠ d.2 := edge_ne_of_fan st.ctx.hfan hd1
    have hne_w_u : d.2 ≠ u := edge_ne_of_fan st.ctx.hfan hwu1
    have hne_u_w' : u ≠ w' := edge_ne_of_fan st.ctx.hfan huw'1
    have hne_w'_v : w' ≠ d.1 := edge_ne_of_fan st.ctx.hfan hw'v1
    have hne_vu : d.1 ≠ u := hne_pair d (u, w') (by simp) (by simp) hne_du
    have hne_ww' : d.2 ≠ w' := hne_pair (d.2, u) (w', d.1) (by simp) (by simp) hne_w2
    refine ⟨hne_vu, hne_ww', ?_, ?_⟩
    · rintro ⟨x1, x2, hpair, _, hmem⟩
      rw [hFace] at hmem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
        rw [Set.pair_eq_pair_iff] at hpair <;>
        simp only [hne_v_w, hne_w_u.symm, hne_u_w', hne_w'_v.symm,
          hne_vu, hne_vu.symm, and_false, false_and, or_self] at hpair
    · rintro ⟨x1, x2, hpair, _, hmem⟩
      rw [hFace] at hmem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
        rw [Set.pair_eq_pair_iff] at hpair <;>
        simp only [hne_v_w.symm, hne_w_u, hne_u_w'.symm, hne_w'_v,
          hne_ww', hne_ww'.symm, and_false, false_and, or_self] at hpair
  have hy4d_ge : (3 : ℝ) ≤ dist d.2 w' := hface_diag3 (d.2, u) (w', d.1) hwu_mem hw'v_mem h4dist.2.1
    h4dist.2.2.2
  have hy4fd_ge : (3 : ℝ) ≤ dist d.1 u := hface_diag3 d (u, w') hd_mem huw'_mem h4dist.1
    h4dist.2.2.1
  have hb6 := hface_le252 d hd_mem
  have hb9 := hface_le252 (d.2, u) hwu_mem
  have hb8 := hface_le252 (u, w') huw'_mem
  have hb5 := hface_le252 (w', d.1) hw'v_mem
  have hP : (8.472 : ℝ) ≤
      y5Fan st.ctx.V st.ctx.E (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) d)
      + y6Fan (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) d)
      + y5Fan st.ctx.V st.ctx.E (fFanPairExt 0 st.ctx.V st.ctx.E d)
      + y6Fan (fFanPairExt 0 st.ctx.V st.ctx.E d) := by
    have e1 : y5Fan st.ctx.V st.ctx.E (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) d) = dist u
      w' := by
      rw [hinv]; have h := (ys_eq_alt st.ctx.hfan hw'v1).2.2.2.2.1; rw [hσw'v] at h; rw [dist_comm];
        exact h
    have e2 : y6Fan (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) d) = dist w' d.1 := by
      rw [hinv]; rfl
    have e3 : y5Fan st.ctx.V st.ctx.E (fFanPairExt 0 st.ctx.V st.ctx.E d) = dist d.1 d.2 := by
      change dist
        (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (fFanPairExt 0 st.ctx.V st.ctx.E d)).1
        (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (fFanPairExt 0 st.ctx.V st.ctx.E d)).2 =
          dist d.1 d.2
      rw [hf1, hinvfd]
    have e4 : y6Fan (fFanPairExt 0 st.ctx.V st.ctx.E d) = dist d.2 u := by
      change dist (fFanPairExt 0 st.ctx.V st.ctx.E d).1 (fFanPairExt 0 st.ctx.V st.ctx.E d).2 = dist
        d.2 u
      rw [hf1]
    rw [e1, e2, e3, e4]
    by_contra hlt; push Not at hlt
    have hnum := perimZ_numeric_core hb5.1 hb5.2 hb6.1 hb6.2 hb8.1 hb8.2 hb9.1 hb9.2 (by linarith)
    have hpt := @EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist V3 V3 _ _ _ _ d.1 d.2 u w'
    have hguard : (9 : ℝ) ≤ dist d.1 u * dist d.2 w' := by nlinarith
    rw [dist_comm d.1 w'] at hpt
    linarith
  unpack_row
  rw [st.ctx.g_prevDart hdL, st.ctx.g_nextDart hdL]
  norm_num; linarith

/-! ## §5 `crossdiag` and `yapex_sup_flat` from `Quad23Inv` (General `E`) -/

theorem mSatRX_crossdiag_gen (hlpineq : LpIneqs)
    {st0 : LpGeoState} {ps : PathState} {st : LpGeoState} (hpv : PathStateValid st0 ps st)
    {i : Nat} (hi : i ∈ dartKIdx st.ctx.gdata 3)
    (hq : isQuad23Diag ps (dk st.ctx.gdata 3 i) = true) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata .crossdiag i) := by
  unfold isQuad23Diag at hq
  rw [List.any_eq_true] at hq
  obtain ⟨q, hq_mem, hup⟩ := hq
  have hinv := hpv.quad23_spec q hq_mem
  unfold Quad23Inv at hinv
  set v0 := q.1; set v1 := q.2.1; set v2 := q.2.2.1; set v3 := q.2.2.2
  obtain ⟨h8, h3, hle, he01, he12, he23, he30, hd01, hd12, hd20, hd02, hd23, hd30,
    hf20, hf02, hp20, hp12, hp01, hp02, hp30, hp23⟩ := hinv
  set d := dk st.ctx.gdata 3 i
  have hd_eq : d = (v0, v2) ∨ d = (v2, v0) := by
    rcases (upairEq_iff (v0, v2) d).mp hup with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1.symm h2.symm)
    · exact Or.inr (Prod.ext h2.symm h1.symm)
  -- Helper proving `CrossdiagGuard` when `d = (u0, u2)` with symmetric triangle pair `[u0, u1, u2]`
  -- and `[u0, u2, u3]`:
  have mk_guard : ∀ {u0 u1 u2 u3 : Nat},
      d = (u0, u2) →
      sqrt8 ≤ dist (st.ctx.h u0) (st.ctx.h u2) →
      dist (st.ctx.h u0) (st.ctx.h u2) ≤ 3 →
      dist (st.ctx.h u0) (st.ctx.h u2) ≤ dist (st.ctx.h u1) (st.ctx.h u3) →
      ({st.ctx.h u0, st.ctx.h u1} : Set V3) ∈ ESTD st.ctx.V →
      ({st.ctx.h u1, st.ctx.h u2} : Set V3) ∈ ESTD st.ctx.V →
      ({st.ctx.h u2, st.ctx.h u3} : Set V3) ∈ ESTD st.ctx.V →
      ({st.ctx.h u3, st.ctx.h u0} : Set V3) ∈ ESTD st.ctx.V →
      (u0, u2) ∈ listOfDarts st.ctx.L → (u2, u0) ∈ listOfDarts st.ctx.L →
      (u3, u0) ∈ listOfDarts st.ctx.L → (u0, u1) ∈ listOfDarts st.ctx.L →
      (u1, u2) ∈ listOfDarts st.ctx.L → (u2, u3) ∈ listOfDarts st.ctx.L →
      prevEl (findFaceDarts st.ctx.L (u0, u2)) (u0, u2) = (u3, u0) →
      prevEl (findFaceDarts st.ctx.L (u2, u0)) (u2, u0) = (u1, u2) →
      prevEl (findFaceDarts st.ctx.L (u1, u2)) (u1, u2) = (u0, u1) →
      prevEl (findFaceDarts st.ctx.L (u0, u1)) (u0, u1) = (u2, u0) →
      prevEl (findFaceDarts st.ctx.L (u2, u3)) (u2, u3) = (u0, u2) →
      CrossdiagGuard st.ctx i := by
    intro u0 u1 u2 u3 hdeq hu8 hu3 hule he01' he12' he23' he30'
      hu02 hu20 hu30 hu01 hu12 hu23 hpu02 hpu20 hpu12 hpu01 hpu23
    have hd1 : st.ctx.g d ∈ dart1OfFan st.ctx.V st.ctx.E := st.ctx.g_mem_dart1 (hdeq ▸ hu02)
    have hinv_d : Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E) (st.ctx.g d) = st.ctx.g (u3, u0)
      := by
      have hpr := st.ctx.g_prevDart (hdeq ▸ hu02)
      rw [← hpr, hdeq]
      congr 1
      change ({ faces := st.ctx.L } : GraphData).prevDart (u0, u2) = (u3, u0)
      rw [graphData_prevDart_eq_prevEl hu02, hpu02]
    have hfd_inv : fFanPairExt 0 st.ctx.V st.ctx.E (st.ctx.g (u3, u0)) = st.ctx.g (u0, u2) := by
      have hnx := st.ctx.g_nextDart hu30
      rw [← hnx]; congr 1
      have h_in02 : (u0, u2) ∈ findFaceDarts st.ctx.L (u0, u2) := (Kepler.Text.TameLp.dart_in_face
        st.ctx.L _).mpr hu02
      have h_in30 : (u3, u0) ∈ findFaceDarts st.ctx.L (u0, u2) := hpu02 ▸ prevEl_mem_of_mem h_in02
      have hff_eq : findFaceDarts st.ctx.L (u3, u0) = findFaceDarts st.ctx.L (u0, u2) :=
        Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hu02 h_in30
      have hnd_ff := Kepler.Text.TameLp.findFaceDarts_nodup st.ctx.hL.1 (u0, u2)
      change ({ faces := st.ctx.L } : GraphData).nextDart (u3, u0) = (u0, u2)
      rw [graphData_nextDart_eq_fList hu30]
      unfold fList; rw [hff_eq, ← hpu02]
      exact nextEl_prevEl_of_nodup' hnd_ff h_in02
    have hy4_inv : y4Fan st.ctx.V st.ctx.E (Function.invFun (fFanPairExt 0 st.ctx.V st.ctx.E)
      (st.ctx.g d)) =
        dist (st.ctx.h u0) (st.ctx.h u2) := by
      rw [hinv_d]; unfold y4Fan; rw [hfd_inv, st.ctx.hgdec]
    have he_d : eFanPairExt st.ctx.V st.ctx.E (st.ctx.g d) = st.ctx.g (u2, u0) := by
      unfold eFanPairExt eFanPair; rw [ite_eq_left hd1, hdeq, st.ctx.hgdec, st.ctx.hgdec]
    have hfe_d : fFanPairExt 0 st.ctx.V st.ctx.E (eFanPairExt st.ctx.V st.ctx.E (st.ctx.g d)) =
      st.ctx.g (u0, u1) := by
      rw [he_d]
      have hnx := st.ctx.g_nextDart hu20
      rw [← hnx]; congr 1
      have h_in01 : (u0, u1) ∈ findFaceDarts st.ctx.L (u0, u1) := (Kepler.Text.TameLp.dart_in_face
        st.ctx.L _).mpr hu01
      have h_in20 : (u2, u0) ∈ findFaceDarts st.ctx.L (u0, u1) := hpu01 ▸ prevEl_mem_of_mem h_in01
      have hff_eq : findFaceDarts st.ctx.L (u2, u0) = findFaceDarts st.ctx.L (u0, u1) :=
        Kepler.Text.TameLp.findFaceDarts_congr_of_mem st.ctx.hL.1 hu01 h_in20
      have hnd_ff := Kepler.Text.TameLp.findFaceDarts_nodup st.ctx.hL.1 (u0, u1)
      change ({ faces := st.ctx.L } : GraphData).nextDart (u2, u0) = (u0, u1)
      rw [graphData_nextDart_eq_fList hu20]
      unfold fList; rw [hff_eq, ← hpu01]
      exact nextEl_prevEl_of_nodup' hnd_ff h_in01
    -- Now compute `y4pFan E2 (f (e d))` = `dist (h u1) (h u3)` using `sigmaFanDelete1`!
    set E2 := st.ctx.E \ {{(st.ctx.g d).1, (st.ctx.g d).2}}
    have hσ_u0_u2 : sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h u0) (st.ctx.h u2) = st.ctx.h u3 := by
      have h := ctx_h_w1_eq_sigma st.ctx hu02; rw [hpu02, st.ctx.hgdec] at h; exact h.symm
    have hσ_u0_u1 : sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h u0) (st.ctx.h u1) = st.ctx.h u2 := by
      have h := ctx_h_w1_eq_sigma st.ctx hu01; rw [hpu01, st.ctx.hgdec] at h; exact h.symm
    have hcard_u0 : 2 < (setOfEdge (st.ctx.h u0) st.ctx.V st.ctx.E).ncard := by
      -- Three distinct neighbors `h u1`, `h u2`, `h u3` of `h u0`!
      have hu01_1 : (st.ctx.h u0, st.ctx.h u1) ∈ dart1OfFan st.ctx.V st.ctx.E := by
        have := st.ctx.g_mem_dart1 hu01; rwa [st.ctx.hgdec] at this
      have hu02_1 : (st.ctx.h u0, st.ctx.h u2) ∈ dart1OfFan st.ctx.V st.ctx.E := by
        have := st.ctx.g_mem_dart1 hu02; rwa [st.ctx.hgdec] at this
      have hu30_1 : (st.ctx.h u3, st.ctx.h u0) ∈ dart1OfFan st.ctx.V st.ctx.E := by
        have := st.ctx.g_mem_dart1 hu30; rwa [st.ctx.hgdec] at this
      have hu03_1 : (st.ctx.h u0, st.ctx.h u3) ∈ dart1OfFan st.ctx.V st.ctx.E := by
        change ({st.ctx.h u0, st.ctx.h u3} : Set V3) ∈ st.ctx.E
        rw [Set.pair_comm]
        exact hu30_1
      have hm1 : st.ctx.h u1 ∈ setOfEdge (st.ctx.h u0) st.ctx.V st.ctx.E :=
        (properties_of_setOfEdge_fan 0 _ _ _ _ st.ctx.hfan).mp hu01_1
      have hm2 : st.ctx.h u2 ∈ setOfEdge (st.ctx.h u0) st.ctx.V st.ctx.E :=
        (properties_of_setOfEdge_fan 0 _ _ _ _ st.ctx.hfan).mp hu02_1
      have hm3 : st.ctx.h u3 ∈ setOfEdge (st.ctx.h u0) st.ctx.V st.ctx.E :=
        (properties_of_setOfEdge_fan 0 _ _ _ _ st.ctx.hfan).mp hu03_1
      have hne12 : st.ctx.h u1 ≠ st.ctx.h u2 := edge_ne_of_fan st.ctx.hfan (by
        have hdart := st.ctx.g_mem_dart1 hu12
        rwa [st.ctx.hgdec] at hdart)
      have hne23 : st.ctx.h u2 ≠ st.ctx.h u3 := edge_ne_of_fan st.ctx.hfan (by
        have hdart := st.ctx.g_mem_dart1 hu23
        rwa [st.ctx.hgdec] at hdart)
      have hne13 : st.ctx.h u1 ≠ st.ctx.h u3 := by
        intro heq; rw [heq, dist_self] at hule
        have hpos : (0 : ℝ) < sqrt8 := by unfold sqrt8; exact Real.sqrt_pos.mpr (by norm_num)
        linarith
      have hsub3 : ({st.ctx.h u1, st.ctx.h u2, st.ctx.h u3} : Set V3) ⊆ setOfEdge (st.ctx.h u0)
        st.ctx.V st.ctx.E := by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hfin : (setOfEdge (st.ctx.h u0) st.ctx.V st.ctx.E).Finite :=
        st.ctx.hfan.2.2.1.1.subset (fun x hx => ((properties_of_setOfEdge_fan 0 _ _ _ _
          st.ctx.hfan).mpr hx |>
          FAN_in_setOfEdge 0 _ _ _ _ st.ctx.hfan).2.1)
      have h3c : ({st.ctx.h u1, st.ctx.h u2, st.ctx.h u3} : Set V3).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hne12, hne13]),
            Set.ncard_insert_of_notMem (by simp [hne23]), Set.ncard_singleton]
      have hle_c := Set.ncard_le_ncard hsub3 hfin
      omega
    have hE2_eq : E2 = st.ctx.E \
        {{st.ctx.h u0, sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h u0) (st.ctx.h u1)}} := by
      change st.ctx.E \ {{(st.ctx.g d).1, (st.ctx.g d).2}} = _
      rw [hdeq, st.ctx.hgdec, hσ_u0_u1]
    have hfan2 : FAN 0 st.ctx.V E2 := by
      rw [hE2_eq]; exact fanDeleteEdge_pair st.ctx.hfan (st.ctx.h u0) (sigmaFan 0 st.ctx.V st.ctx.E
        (st.ctx.h u0) (st.ctx.h u1))
    have hu01_E2 : st.ctx.g (u0, u1) ∈ dart1OfFan st.ctx.V E2 := by
      rw [st.ctx.hgdec]
      have hu01_1 : ({st.ctx.h u0, st.ctx.h u1} : Set V3) ∈ st.ctx.E := by
        have := st.ctx.g_mem_dart1 hu01; rwa [st.ctx.hgdec] at this
      refine ⟨hu01_1, ?_⟩
      simp only [Set.mem_singleton_iff, hdeq, st.ctx.hgdec]
      intro hp
      have hne12 : st.ctx.h u1 ≠ st.ctx.h u2 := edge_ne_of_fan st.ctx.hfan (by
        have hdart := st.ctx.g_mem_dart1 hu12
        rwa [st.ctx.hgdec] at hdart)
      have hne02 : st.ctx.h u0 ≠ st.ctx.h u2 := edge_ne_of_fan st.ctx.hfan (by
        have hdart := st.ctx.g_mem_dart1 hu02
        rwa [st.ctx.hgdec] at hdart)
      rcases Set.pair_eq_pair_iff.mp hp with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne12 h2
      · exact hne02 h1
    have hσE2 : sigmaFan 0 st.ctx.V E2 (st.ctx.h u0) (st.ctx.h u1) = st.ctx.h u3 := by
      rw [hE2_eq]
      have hu10_1 : (st.ctx.h u1, st.ctx.h u0) ∈ dart1OfFan st.ctx.V st.ctx.E := by
        change ({st.ctx.h u1, st.ctx.h u0} : Set V3) ∈ st.ctx.E
        rw [Set.pair_comm]; have := st.ctx.g_mem_dart1 hu01; rwa [st.ctx.hgdec] at this
      have h1 := (sigmaFanDelete1 st.ctx.hfan (v := st.ctx.h u1) (w := st.ctx.h u0) hu10_1 (by
        omega)).1
      rw [h1, hσ_u0_u1, hσ_u0_u2]
    have hy4p_E2 : y4pFan st.ctx.V E2 (fFanPairExt 0 st.ctx.V st.ctx.E (eFanPairExt st.ctx.V
      st.ctx.E (st.ctx.g d))) =
        dist (st.ctx.h u1) (st.ctx.h u3) := by
      rw [hfe_d]
      have hys := (ys_eq_alt hfan2 hu01_E2).2.2.2.1
      rw [st.ctx.hgdec] at hys ⊢
      rw [hys, hσE2]
    unfold CrossdiagGuard
    refine ⟨by rw [hy4_inv, hy4p_E2]; exact hule,
      by rw [hy4_inv]; exact hu8,
      by rw [hy4_inv]; exact hu3,
      ?_, ?_⟩
    · unfold y5Fan; rw [hinv_d, st.ctx.hgdec]; exact dist_le_252_of_estd' st he30'
    · rw [hfe_d]; unfold y6Fan; rw [st.ctx.hgdec]; exact dist_le_252_of_estd' st he01'
  have hG : CrossdiagGuard st.ctx i := by
    rcases hd_eq with h1 | h2
    · exact mk_guard h1 h8 h3 hle he01 he12 he23 he30 hd02 hd20 hd30 hd01 hd12 hd23 hp02 hp20 hp12
        hp01 hp23
    · exact mk_guard h2 (by rw [dist_comm]; exact h8) (by rw [dist_comm]; exact h3)
        (by rw [dist_comm (st.ctx.h v2), dist_comm (st.ctx.h v3)]; exact hle)
        he23 he30 he01 he12 hd20 hd02 hd12 hd23 hd30 hd01 hp20 hp02 hp30 hp23 hp01
  exact mSatRX_crossdiag_of_lpIneqs_guard st.ctx hlpineq hi hG

end Kepler.Text.LP.M25.Fleet.Sound
