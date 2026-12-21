/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoIneq106

/-!
# Lp Geo Body96Base

Kepler.Text.LP.GeoCore.Body96.LpGeoBody96Base — shared layer for the
  96 conditional body families over 20 `define_dart` shape boxes
  (lane `hlp-geocore-body-w1`, 2026-12-10).

  Contents (pure addition; no edits to landed modules):
  * `lpIneq_of_id` — extract a registered `lp_ineqs` row by id (same shape as
    the landed private helpers in `LpGeoStdNonlin` / `LpGeoIneq106`).
  * `dihY_sym23_local` / `rhazim_sym23_local` — local re-proofs of HOL
    `dih_y_sym` (`(2 3)(5 6)` Klein symmetry) and its `rhazim` twin.
  * `swap_*` bridges — the `sym_data` statement image at
    `(y1,y3,y2,y4,y6,y5)` (HOL `inst_sym_list`).
  * `bodyBoxToFan` — `Dart3BoxSat` → `y*Fan` membership, without the `let`.
  * `dart3_{azim2,azim3,rhazim2,rhazim3}_of_dart` (+ `_at_P`) — the four
    3-dart dictionary gaps (HOL `dart3_azim2_fan_eq_dih2_y`,
    `dart3_azim3_fan_eq_dih3_y`, `dart3_rhazim2_fan_eq_rhazim2`,
    `dart3_rhazim3_fan_eq_rhazim3`) at `ctx.P = lpGeoPoint`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.LP.GeoCore.Body96

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.CondTemplate
open Kepler.Text.LP.GeoCore.HeadSupply

/-! ## §1 Row extraction from `hlpineq` -/

/-- Extract a registered `lp_ineqs` row by id (HOL `add_lp_ineqs_hyp` shape:
the row statement is a hypothesis, no `nli*` name is referenced). -/
theorem lpIneq_of_id (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

/-! ## §2 HOL `dih_y_sym` (local) -/

/-- `dihY` is invariant under `(2 3)(5 6)` — HOL `Nonlinear_lemma.dih_y_sym`.
Local re-proof (the `deltaX`/`deltaX4` kernels are `ring`-symmetric under the
leg swap; same template as the landed `LocalAuto19.dihY_swap23_p19`). -/
theorem dihY_sym23_local (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a c b d g e := by
  have hD2 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ => by
    simp only [deltaX]; ring
  have hD4 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ => by
    simp only [deltaX4]; ring
  change dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)
      = dihXf (a * a) (c * c) (b * b) (d * d) (g * g) (e * e)
  unfold dihXf
  rw [hD2 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
    hD4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]

/-- `rhazim` has the same `(2 3)(5 6)` symmetry (the `rho` factor only sees
the first slot). -/
theorem rhazim_sym23_local (a b c d e g : ℝ) :
    rhazim a b c d e g = rhazim a c b d g e := by
  unfold rhazim
  rw [dihY_sym23_local]

/-! ## §2b Statement/dictionary swap bridges for the 32 `sym_data` families -/

/-- `dih2Y` at `(y1,y3,y2,y4,y6,y5)` is `dih3Y` (definitional). -/
theorem swap_dih2Y_dih3Y (a b c d e g : ℝ) :
    dih2Y a c b d g e = dih3Y a b c d e g := rfl

/-- `dih3Y` at `(y1,y3,y2,y4,y6,y5)` is `dih2Y` (definitional). -/
theorem swap_dih3Y_dih2Y (a b c d e g : ℝ) :
    dih3Y a c b d g e = dih2Y a b c d e g := rfl

/-- `dihY` at `(y1,y3,y2,y4,y6,y5)` is `dihY` (HOL `dih_y_sym`). -/
theorem swap_dihY_sym (a b c d e g : ℝ) :
    dihY a c b d g e = dihY a b c d e g :=
  (dihY_sym23_local a b c d e g).symm

/-- `rhazim` at `(y1,y3,y2,y4,y6,y5)` is `rhazim`. -/
theorem swap_rhazim_sym (a b c d e g : ℝ) :
    rhazim a c b d g e = rhazim a b c d e g :=
  (rhazim_sym23_local a b c d e g).symm

/-- `rhazim2` at `(y1,y3,y2,y4,y6,y5)` is the `rhazim3` form
`rhazim y3 y1 y2 y6 y4 y5` (HOL `inst_sym_list` + `rhazim` symmetry). -/
theorem swap_rhazim2_rhazim3 (a b c d e g : ℝ) :
    rhazim2 a c b d g e = rhazim c a b g d e := by
  unfold rhazim2 node2Y
  exact rhazim_sym23_local c b a g e d

/-! ## §3 `Dart3BoxSat` transport to the fan quantities -/

/-- Transport `Dart3BoxSat` to the six `y*Fan` quantities of
`ctx.g (dk ctx.gdata 3 i)` (no `let`, so it can be `obtain`ed). -/
theorem bodyBoxToFan (ctx : LpGeoCtx) {i : Nat} {b : Dart3Box}
    (hbox : Dart3BoxSat ctx.gdata ctx.P i b) :
    (b.lo1 ≤ y1Fan (ctx.g (dk ctx.gdata 3 i)) ∧
        y1Fan (ctx.g (dk ctx.gdata 3 i)) ≤ b.hi1) ∧
    (b.lo2 ≤ y2Fan (ctx.g (dk ctx.gdata 3 i)) ∧
        y2Fan (ctx.g (dk ctx.gdata 3 i)) ≤ b.hi2) ∧
    (b.lo3 ≤ y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ∧
        y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ≤ b.hi3) ∧
    (b.lo4 ≤ y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ∧
        y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ≤ b.hi4) ∧
    (b.lo5 ≤ y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ∧
        y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ≤ b.hi5) ∧
    (b.lo6 ≤ y6Fan (ctx.g (dk ctx.gdata 3 i)) ∧
        y6Fan (ctx.g (dk ctx.gdata 3 i)) ≤ b.hi6) := by
  simpa only [Dart3BoxSat, LpGeoCtx.P, lpGeoPoint] using hbox

/-! ## §4 The four 3-dart dictionary gaps -/

/-- The 3-face cycle data for a dart `(v,w)`: `faceMap (v,w) = (w,σ_v w)`. -/
theorem dart3_faceMap_eq (ctx : LpGeoCtx) {v w : V3}
    (he : (v, w) ∈ dart1OfFan ctx.V ctx.E)
    (h3 : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (v, w)).ncard = 3) :
    (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap (v, w) =
      (w, sigmaFan 0 ctx.V ctx.E v w) := by
  obtain ⟨hfeq, hσwu, hσuv, hwu, huv⟩ := fan3_cycle ctx.hfan he h3
  rw [faceMapTl_apply he]
  unfold fFanPair
  congr 1
  have hwv : ({w, v} : Set V3) ∈ ctx.E := by rw [Set.pair_comm]; exact he
  have hinv1 : inverse1SigmaFan 0 ctx.V ctx.E w v =
      sigmaFan 0 ctx.V ctx.E v w := by
    have hspec := (INVERSE1_SIGMA_FAN ctx.hfan).2.2
      (sigmaFan 0 ctx.V ctx.E v w) hwu
    rwa [hσwu] at hspec
  rw [← inverse_sigma_fan_eq_inverse1 ctx.hfan hwv, hinv1]

/-- The inverse face step for a 3-face: `faceMap (σ_v w, v) = (v,w)`. -/
theorem dart3_faceMap_inv (ctx : LpGeoCtx) {v w : V3}
    (he : (v, w) ∈ dart1OfFan ctx.V ctx.E)
    (h3 : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (v, w)).ncard = 3) :
    (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap
      (sigmaFan 0 ctx.V ctx.E v w, v) = (v, w) := by
  obtain ⟨hfeq, hσwu, hσuv, hwu, huv⟩ := fan3_cycle ctx.hfan he h3
  rw [faceMapTl_apply huv]
  unfold fFanPair
  congr 1
  have hvu : ({v, sigmaFan 0 ctx.V ctx.E v w} : Set V3) ∈ ctx.E := by
    rw [Set.pair_comm]; exact huv
  have hinv1 : inverse1SigmaFan 0 ctx.V ctx.E v (sigmaFan 0 ctx.V ctx.E v w) = w :=
    (INVERSE1_SIGMA_FAN ctx.hfan).2.2 w he
  rw [← inverse_sigma_fan_eq_inverse1 ctx.hfan hvu, hinv1]

/-- The inverse of the face permutation at a 3-dart: `(faceMap)⁻¹ (v,w) =
(σ_v w, v)`. -/
theorem dart3_invFun_faceMap (ctx : LpGeoCtx) {v w : V3}
    (he : (v, w) ∈ dart1OfFan ctx.V ctx.E)
    (h3 : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (v, w)).ncard = 3) :
    Function.invFun (fFanPairExt 0 ctx.V ctx.E) (v, w) =
      (sigmaFan 0 ctx.V ctx.E v w, v) := by
  have hinj : Function.Injective (fFanPairExt 0 ctx.V ctx.E) := by
    rw [ctx.fFanPairExt_eq_faceMapTl]
    exact (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap.injective
  have hfuv : fFanPairExt 0 ctx.V ctx.E (sigmaFan 0 ctx.V ctx.E v w, v) = (v, w) := by
    rw [ctx.fFanPairExt_eq_faceMapTl, dart3_faceMap_inv ctx he h3]
  have hleft := Function.leftInverse_invFun hinj
  have hval := hleft (sigmaFan 0 ctx.V ctx.E v w, v)
  rwa [hfuv] at hval

/-- `azim2` at a 3-dart is `dih2Y` (HOL `dart3_azim2_fan_eq_dih2_y`). -/
theorem dart3_azim2_of_dart (ctx : LpGeoCtx) {e : V3 × V3}
    (he : e ∈ dart1OfFan ctx.V ctx.E)
    (he3 : e ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan)) :
    azimDart ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E e) =
      dih2Y (y1Fan e) (y2Fan e) (y3Fan ctx.V ctx.E e) (y4Fan ctx.V ctx.E e)
        (y5Fan ctx.V ctx.E e) (y6Fan e) := by
  obtain ⟨v, w⟩ := e
  obtain ⟨hfeq, hσwu, hσuv, hwu, huv⟩ := fan3_cycle ctx.hfan he he3.2
  rw [ctx.fFanPairExt_eq_faceMapTl, dart3_faceMap_eq ctx he he3.2,
    azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 hwu]
  simp only [dih2Y]
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := ys_eq ctx.hfan hwu
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ys_eq ctx.hfan he
  rw [hw1, hw2, hw3, hw4, hw5, hw6, h1, h2, h3, h5, h6,
    ← y4p_eq_y4 ctx.hfan he3, h4, hσwu,
    dihY_sym23_local ‖w‖ ‖sigmaFan 0 ctx.V ctx.E v w‖ ‖v‖
      (dist (sigmaFan 0 ctx.V ctx.E v w) v) (dist w v) (dist w (sigmaFan 0 ctx.V ctx.E v w)),
    dist_comm (sigmaFan 0 ctx.V ctx.E v w) v, dist_comm w v]

/-- `azim3` at a 3-dart is `dih3Y` (HOL `dart3_azim3_fan_eq_dih3_y`). -/
theorem dart3_azim3_of_dart (ctx : LpGeoCtx) {e : V3 × V3}
    (he : e ∈ dart1OfFan ctx.V ctx.E)
    (he3 : e ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan)) :
    azimDart ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) e) =
      dih3Y (y1Fan e) (y2Fan e) (y3Fan ctx.V ctx.E e) (y4Fan ctx.V ctx.E e)
        (y5Fan ctx.V ctx.E e) (y6Fan e) := by
  obtain ⟨v, w⟩ := e
  obtain ⟨hfeq, hσwu, hσuv, hwu, huv⟩ := fan3_cycle ctx.hfan he he3.2
  rw [dart3_invFun_faceMap ctx he he3.2,
    azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 huv]
  simp only [dih3Y]
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := ys_eq ctx.hfan huv
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ys_eq ctx.hfan he
  rw [hu1, hu2, hu3, hu4, hu5, hu6, h1, h2, h3, h5, h6,
    ← y4p_eq_y4 ctx.hfan he3, h4, hσuv,
    dist_comm (sigmaFan 0 ctx.V ctx.E v w) v, dist_comm (sigmaFan 0 ctx.V ctx.E v w) w]

/-- `rhazim2` at a 3-dart is `rhazim2` (HOL `dart3_rhazim2_fan_eq_rhazim2`). -/
theorem dart3_rhazim2_of_dart (ctx : LpGeoCtx) {e : V3 × V3}
    (he : e ∈ dart1OfFan ctx.V ctx.E)
    (he3 : e ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan)) :
    lprhazimFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E e) =
      rhazim2 (y1Fan e) (y2Fan e) (y3Fan ctx.V ctx.E e) (y4Fan ctx.V ctx.E e)
        (y5Fan ctx.V ctx.E e) (y6Fan e) := by
  obtain ⟨v, w⟩ := e
  obtain ⟨hfeq, hσwu, hσuv, hwu, huv⟩ := fan3_cycle ctx.hfan he he3.2
  rw [ctx.fFanPairExt_eq_faceMapTl, dart3_faceMap_eq ctx he he3.2,
    rhazimFan_eq_rhazim_clean ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 hwu]
  unfold rhazim2 node2Y
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := ys_eq ctx.hfan hwu
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ys_eq ctx.hfan he
  rw [hw1, hw2, hw3, hw4, hw5, hw6, h1, h2, h3, h5, h6,
    ← y4p_eq_y4 ctx.hfan he3, h4, hσwu,
    dist_comm (sigmaFan 0 ctx.V ctx.E v w) v, dist_comm w v]

/-- `rhazim3` at a 3-dart is `rhazim y3 y1 y2 y6 y4 y5`
(HOL `dart3_rhazim3_fan_eq_rhazim3`). -/
theorem dart3_rhazim3_of_dart (ctx : LpGeoCtx) {e : V3 × V3}
    (he : e ∈ dart1OfFan ctx.V ctx.E)
    (he3 : e ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan)) :
    lprhazimFan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) e) =
      rhazim (y3Fan ctx.V ctx.E e) (y1Fan e) (y2Fan e) (y6Fan e)
        (y4Fan ctx.V ctx.E e) (y5Fan ctx.V ctx.E e) := by
  obtain ⟨v, w⟩ := e
  obtain ⟨hfeq, hσwu, hσuv, hwu, huv⟩ := fan3_cycle ctx.hfan he he3.2
  rw [dart3_invFun_faceMap ctx he he3.2,
    rhazimFan_eq_rhazim_clean ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 huv]
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := ys_eq ctx.hfan huv
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ys_eq ctx.hfan he
  rw [hu1, hu2, hu3, hu4, hu5, hu6, h1, h2, h3, h5, h6,
    ← y4p_eq_y4 ctx.hfan he3, h4, hσuv,
    dist_comm (sigmaFan 0 ctx.V ctx.E v w) v, dist_comm (sigmaFan 0 ctx.V ctx.E v w) w]

/-! ## §5 `_at_P` wrappers (the form consumed by the body families) -/

theorem dart3_azim2_eq_dih2Y_at_P (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    ctx.P (.azim2 (dk ctx.gdata 3 i)) =
      dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by
  simpa only [LpGeoCtx.P, lpGeoPoint, lpazim2Fan]
    using dart3_azim2_of_dart ctx (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      (ctx.g_dk_mem_dartsK hi)

theorem dart3_azim3_eq_dih3Y_at_P (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    ctx.P (.azim3 (dk ctx.gdata 3 i)) =
      dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by
  simpa only [LpGeoCtx.P, lpGeoPoint, lpazim3Fan]
    using dart3_azim3_of_dart ctx (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      (ctx.g_dk_mem_dartsK hi)

theorem dart3_rhazim2_eq_rhazim2_at_P (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    ctx.P (.rhazim2 (dk ctx.gdata 3 i)) =
      rhazim2 (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by
  simpa only [LpGeoCtx.P, lpGeoPoint, lprhazim2Fan]
    using dart3_rhazim2_of_dart ctx (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      (ctx.g_dk_mem_dartsK hi)

theorem dart3_rhazim3_eq_rhazim3_at_P (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    ctx.P (.rhazim3 (dk ctx.gdata 3 i)) =
      rhazim (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) := by
  simpa only [LpGeoCtx.P, lpGeoPoint, lprhazim3Fan]
    using dart3_rhazim3_of_dart ctx (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      (ctx.g_dk_mem_dartsK hi)

/-! ## §6 Fan-form dictionary lemmas (the post-`unpack_row` shape) -/

/-- `azim` at `lpGeoPoint` in fan form (post-`unpack_row`). -/
theorem dart3_azim_fan_eq_dihY (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) =
      dihY (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by
  have hd1 : ctx.g (dk ctx.gdata 3 i) ∈ dart1OfFan ctx.V ctx.E :=
    ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have hd3 : ctx.g (dk ctx.gdata 3 i) ∈
      dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := ctx.g_dk_mem_dartsK hi
  rw [azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 hd1, y4p_eq_y4 ctx.hfan hd3]

/-- `rhazim` at `lpGeoPoint` in fan form (post-`unpack_row`). -/
theorem dart3_rhazim_fan_eq_rhazim (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    lprhazimFan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) =
      rhazim (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by
  have hd1 : ctx.g (dk ctx.gdata 3 i) ∈ dart1OfFan ctx.V ctx.E :=
    ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have hd3 : ctx.g (dk ctx.gdata 3 i) ∈
      dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := ctx.g_dk_mem_dartsK hi
  rw [rhazimFan_eq_rhazim_clean ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 hd1,
    y4p_eq_y4 ctx.hfan hd3]

theorem dart3_azim2_fan_eq_dih2Y (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    lpazim2Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) =
      dih2Y (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by
  simpa only [lpazim2Fan]
    using dart3_azim2_of_dart ctx (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      (ctx.g_dk_mem_dartsK hi)

theorem dart3_azim3_fan_eq_dih3Y (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    lpazim3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) =
      dih3Y (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by
  simpa only [lpazim3Fan]
    using dart3_azim3_of_dart ctx (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      (ctx.g_dk_mem_dartsK hi)

theorem dart3_rhazim2_fan_eq_rhazim2 (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    lprhazim2Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) =
      rhazim2 (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i))) := by
  simpa only [lprhazim2Fan]
    using dart3_rhazim2_of_dart ctx (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      (ctx.g_dk_mem_dartsK hi)

theorem dart3_rhazim3_fan_eq_rhazim3 (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3) :
    lprhazim3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) =
      rhazim (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))) := by
  simpa only [lprhazim3Fan]
    using dart3_rhazim3_of_dart ctx (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      (ctx.g_dk_mem_dartsK hi)

/-- `lptauFan` at the face of a 3-dart is `taum` (HOL
`dart3_tau_fan_eq_taum`), under the HOL `lp_tau` nonnegativity hypothesis. -/
theorem dart3_tau_fan_eq_taum (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3)
    (htau : 0 ≤ tauVEF_p2 ctx.V ctx.E
      ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    lptauFan ctx.V ctx.E
      ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i))) =
      taum (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (ctx.g (dk ctx.gdata 3 i)))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (ctx.g (dk ctx.gdata 3 i))) :=
  dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1
    (ctx.g_dk_mem_dartsK hi) htau


end Kepler.Text.LP.GeoCore.Body96
