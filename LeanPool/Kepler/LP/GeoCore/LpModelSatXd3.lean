/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpModelSatX
public import LeanPool.Kepler.LP.GeoCore.LpGeoYBridge

/-!
# Lp Model Sat Xd3

Kepler.Text.LP.GeoCore.LpModelSatXd3 — dart3 geometric identities for the
  M2 supply (`azim2/azim3/rhazim2/rhazim3` at the geometric point) plus the
  `y`-vector transport on the two neighbouring darts of a 3-face.
  Lane `hlp-modelsatx-m2-w1`, 2026-12-10 (pure addition).

  HOL anchors (`lp_ineqs_proofs-compiled.hl`):
  * `dart3_yf_eq` / `dart3_y_invf_eq` — the `y`-vector of `f d` / `f⁻¹ d` in
    terms of the `y`-vector of `d` (Dart3 section);
  * `dart3_azim2_fan_eq_dih2_y` (:2397) / `dart3_azim3_fan_eq_dih3_y` (:2406);
  * `dart3_rhazim2_fan_eq_rhazim2` (:2415) /
    `dart3_rhazim3_fan_eq_rhazim3` (:2424), the latter stated in the sym
    family's `rhazim2 (y1,y3,y2,y4,y6,y5)` order.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.LP.GeoCore.ModelX.D3

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX

/-! ## §1 `y`-vector transport on a 3-face -/

/-- On a 3-dart the face successor is the explicit pair `(d.2, sigmaFan d.1 d.2)`
(HOL `f_fan_pair3` / `TRIANGULAR_FACE`; via face membership + first-component
invariance of `fFanPair`). -/
theorem dart3_f_eq (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3)
    {d : V3 × V3} (hd : d = ctx.g (dk ctx.gdata 3 i)) :
    fFanPairExt 0 ctx.V ctx.E d = (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) := by
  have hd3 : d ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
    rw [hd]; exact ctx.g_dk_mem_dartsK hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσwu, hσuv, hwu1, huv1⟩ := fan3_cycle ctx.hfan hd1 hd3.2
  have hmaps : (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap d
      ∈ (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face d :=
    apply_mem_orbitMap _ _
  rw [hfeq] at hmaps
  have hfm : (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap d
      = fFanPair 0 ctx.V ctx.E d := faceMapTl_apply hd1
  have hE : fFanPairExt 0 ctx.V ctx.E d = fFanPair 0 ctx.V ctx.E d := by
    unfold fFanPairExt
    rw [ite_eq_left hd1]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmaps
  rcases hmaps with h | h | h
  · exfalso
    have := congrArg Prod.fst h
    rw [hfm] at this
    exact (edge_ne_of_fan ctx.hfan hd1) this.symm
  · rw [hE, ← hfm, h]
  · exfalso
    have := congrArg Prod.fst h
    rw [hfm] at this
    exact (edge_ne_of_fan ctx.hfan hwu1) this

/-- **`y`-vector at the successor dart** (`f d`, HOL `dart3_yf_eq`) for a
3-dart: `(y1,y2,y3,y4',y5,y6)(f d) = (y2,y3,y1,y5,y6,y4)(d)`. -/
theorem dart3_yf_eq (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3)
    {d : V3 × V3} (hd : d = ctx.g (dk ctx.gdata 3 i)) :
    y1Fan (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y2Fan d ∧
      y2Fan (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y3Fan ctx.V ctx.E d ∧
      y3Fan ctx.V ctx.E (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y1Fan d ∧
      y4pFan ctx.V ctx.E (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y5Fan ctx.V ctx.E d ∧
      y5Fan ctx.V ctx.E (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y6Fan d ∧
      y6Fan (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y4Fan ctx.V ctx.E d := by
  have hd3 : d ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
    rw [hd]; exact ctx.g_dk_mem_dartsK hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσwu, hσuv, hwu1, huv1⟩ := fan3_cycle ctx.hfan hd1 hd3.2
  obtain ⟨h1, h2, h3, h4p, h5, h6⟩ := ys_eq_alt ctx.hfan hd1
  obtain ⟨g1, g2, g3, g4p, g5, g6⟩ := ys_eq_alt ctx.hfan hwu1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show y1Fan (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y2Fan d
    rw [g1, h2]
  · show y2Fan (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y3Fan ctx.V ctx.E d
    rw [g2, h3]
  · show y3Fan ctx.V ctx.E (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y1Fan d
    rw [g3, hσwu, h1]
  · show y4pFan ctx.V ctx.E (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2)
      = y5Fan ctx.V ctx.E d
    simp only [g4p, hσwu, h5, dist_comm]
  · show y5Fan ctx.V ctx.E (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y6Fan d
    simp only [g5, hσwu, h6, dist_comm]
  · show y6Fan (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) = y4Fan ctx.V ctx.E d
    rw [g6, ← h4p, y4p_eq_y4 ctx.hfan hd3]

/-- **`y`-vector at the predecessor dart** (`f⁻¹ d`, HOL `dart3_y_invf_eq`)
for a 3-dart: `(y1,y2,y3,y4',y5,y6)(f⁻¹ d) = (y3,y1,y2,y6,y4,y5)(d)`. -/
theorem dart3_y_invf_eq (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3)
    {d : V3 × V3} (hd : d = ctx.g (dk ctx.gdata 3 i)) :
    y1Fan (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y3Fan ctx.V ctx.E d ∧
      y2Fan (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y1Fan d ∧
      y3Fan ctx.V ctx.E (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y2Fan d ∧
      y4pFan ctx.V ctx.E (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y6Fan d ∧
      y5Fan ctx.V ctx.E (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y4Fan ctx.V ctx.E d ∧
      y6Fan (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y5Fan ctx.V ctx.E d := by
  have hd3 : d ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
    rw [hd]; exact ctx.g_dk_mem_dartsK hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσwu, hσuv, hwu1, huv1⟩ := fan3_cycle ctx.hfan hd1 hd3.2
  obtain ⟨h1, h2, h3, h4p, h5, h6⟩ := ys_eq_alt ctx.hfan hd1
  obtain ⟨g1, g2, g3, g4p, g5, g6⟩ := ys_eq_alt ctx.hfan huv1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show y1Fan (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y3Fan ctx.V ctx.E d
    rw [g1, h3]
  · show y2Fan (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y1Fan d
    rw [g2, h1]
  · show y3Fan ctx.V ctx.E (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y2Fan d
    rw [g3, hσuv, h2]
  · show y4pFan ctx.V ctx.E (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y6Fan d
    simp only [g4p, hσuv, h6]
  · show y5Fan ctx.V ctx.E (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1)
      = y4Fan ctx.V ctx.E d
    rw [g5, hσuv, dist_comm, ← h4p, y4p_eq_y4 ctx.hfan hd3]
  · show y6Fan (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) = y5Fan ctx.V ctx.E d
    simp only [g6, h5, dist_comm]

/-! ## §2 The `azim2` / `azim3` dihedral identities at the geometric point -/

/-- HOL `dart3_azim2_fan_eq_dih2_y` at `ctx.P`. -/
theorem dart3_azim2_eq_dih2Y_at_P (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3)
    {d : V3 × V3} (hd : d = ctx.g (dk ctx.gdata 3 i)) :
    lpazim2Fan ctx.V ctx.E d =
      dih2Y (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hd3 : d ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
    rw [hd]; exact ctx.g_dk_mem_dartsK hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσwu, hσuv, hwu1, huv1⟩ := fan3_cycle ctx.hfan hd1 hd3.2
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hfd : fFanPairExt 0 ctx.V ctx.E d
      = (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) := dart3_f_eq ctx hi hd
  have haz : lpazim2Fan ctx.V ctx.E d
      = azimDart ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d) := rfl
  rw [haz, hfd, azimDart_eq_dihY_clean ctx.hfan hfs hwu1]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dart3_yf_eq ctx hi hd
  simp only [h1, h2, h3, h4, h5, h6]
  change dihY (y2Fan d) (y3Fan ctx.V ctx.E d) (y1Fan d) (y5Fan ctx.V ctx.E d)
      (y6Fan d) (y4Fan ctx.V ctx.E d)
    = dih2Y (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d)
  rw [dihY_swap23_p19]
  rfl

/-- HOL `dart3_azim3_fan_eq_dih3_y` at `ctx.P`. -/
theorem dart3_azim3_eq_dih3Y_at_P (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3)
    {d : V3 × V3} (hd : d = ctx.g (dk ctx.gdata 3 i)) :
    lpazim3Fan ctx.V ctx.E d =
      dih3Y (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hd3 : d ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
    rw [hd]; exact ctx.g_dk_mem_dartsK hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσwu, hσuv, hwu1, huv1⟩ := fan3_cycle ctx.hfan hd1 hd3.2
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hinv : Function.invFun (fFanPairExt 0 ctx.V ctx.E) d
      = (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) := by
    rw [yk_invFunFFanPairExt_apply ctx.hfan d, ite_eq_left hd1]
  have haz : lpazim3Fan ctx.V ctx.E d
      = azimDart ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d) := rfl
  rw [haz, hinv, azimDart_eq_dihY_clean ctx.hfan hfs huv1]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dart3_y_invf_eq ctx hi hd
  simp only [h1, h2, h3, h4, h5, h6]
  rfl

/-! ## §3 The `rhazim2` / `rhazim3` identities at the geometric point -/

/-- HOL `dart3_rhazim2_fan_eq_rhazim2` at `ctx.P`. -/
theorem dart3_rhazim2_eq_rhazim2_at_P (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3)
    {d : V3 × V3} (hd : d = ctx.g (dk ctx.gdata 3 i)) :
    lprhazim2Fan ctx.V ctx.E d =
      rhazim2 (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hd3 : d ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
    rw [hd]; exact ctx.g_dk_mem_dartsK hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσwu, hσuv, hwu1, huv1⟩ := fan3_cycle ctx.hfan hd1 hd3.2
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hfd : fFanPairExt 0 ctx.V ctx.E d
      = (d.2, sigmaFan 0 ctx.V ctx.E d.1 d.2) := dart3_f_eq ctx hi hd
  have haz : lprhazim2Fan ctx.V ctx.E d
      = lprhazimFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d) := rfl
  rw [haz, hfd, rhazimFan_eq_rhazim_clean ctx.hfan hfs hsub hwu1]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dart3_yf_eq ctx hi hd
  simp only [h1, h2, h3, h4, h5, h6]
  rfl

/-- HOL `dart3_rhazim3_fan_eq_rhazim3` in the sym family's `rhazim2` order at
`ctx.P`: `P(rhazim3 d) = rhazim2 (y1,y3,y2,y4,y6,y5)`. -/
theorem dart3_rhazim3_eq_rhazim2_perm_at_P (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ dartKIdx ctx.gdata 3)
    {d : V3 × V3} (hd : d = ctx.g (dk ctx.gdata 3 i)) :
    lprhazim3Fan ctx.V ctx.E d =
      rhazim2 (y1Fan d) (y3Fan ctx.V ctx.E d) (y2Fan d) (y4Fan ctx.V ctx.E d)
        (y6Fan d) (y5Fan ctx.V ctx.E d) := by
  have hd3 : d ∈ dartsK 3 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
    rw [hd]; exact ctx.g_dk_mem_dartsK hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσwu, hσuv, hwu1, huv1⟩ := fan3_cycle ctx.hfan hd1 hd3.2
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hinv : Function.invFun (fFanPairExt 0 ctx.V ctx.E) d
      = (sigmaFan 0 ctx.V ctx.E d.1 d.2, d.1) := by
    rw [yk_invFunFFanPairExt_apply ctx.hfan d, ite_eq_left hd1]
  have haz : lprhazim3Fan ctx.V ctx.E d
      = lprhazimFan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d) := rfl
  rw [haz, hinv, rhazimFan_eq_rhazim_clean ctx.hfan hfs hsub huv1]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dart3_y_invf_eq ctx hi hd
  simp only [h1, h2, h3, h4, h5, h6]
  change rhazim (y3Fan ctx.V ctx.E d) (y1Fan d) (y2Fan d) (y6Fan d)
      (y4Fan ctx.V ctx.E d) (y5Fan ctx.V ctx.E d)
    = rhazim2 (y1Fan d) (y3Fan ctx.V ctx.E d) (y2Fan d) (y4Fan ctx.V ctx.E d)
        (y6Fan d) (y5Fan ctx.V ctx.E d)
  unfold rhazim2 rhazim node2Y
  rw [dihY_swap23_p19]


end Kepler.Text.LP.GeoCore.ModelX.D3
