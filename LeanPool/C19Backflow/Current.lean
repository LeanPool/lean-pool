/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanBackflowDerivation at commit
295f968139b947175e52c32c5e420bd67a734324.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Backflow.Packet

/-! # Signed current and regional conservation in the axial C19 quotient -/

@[expose] public section

namespace Backflow

open C19SpeedLimit C19Core.CoarseGraining LeanDirac Complex
open scoped ComplexConjugate

noncomputable section

/-- The scalar time-link matter charge divided by the native step. -/
def linkCharge (h : ℝ) (a b : ℂ) : ℝ := LeanGauge.Matter.cross a b / h

/-- Flux toward increasing axial position after counting both directed
orientations of the C19 action bonds. -/
def rightFlux (a b : ℂ) : ℝ := -12 * LeanGauge.Matter.cross a b

/-- Native flux through the cut between the selected slice and its next slice. -/
def planeFlux (h : ℝ) (n : ℕ) (x : Axis) : ℝ :=
  rightFlux (line h n x) (line h n (x + 1))

/-- Native charge on a single slice and time link, per unit transverse area. -/
def sliceCharge (h : ℝ) (n : ℕ) (x : Axis) : ℝ := linkCharge h (line h n x) (line h (n + 1) x)

/-- The left slab ends at slice zero and begins after slice four. -/
def slabCharge (h : ℝ) (n : ℕ) : ℝ :=
  sliceCharge h n 5 + sliceCharge h n 6 + sliceCharge h n 7 + sliceCharge h n 0

theorem cross_reverse (a b : ℂ) : LeanGauge.Matter.cross b a = -LeanGauge.Matter.cross a b := by
  simp [LeanGauge.Matter.cross, Complex.mul_im]
  ring

/-- The selected normal has one face and four edge contributions in each direction. -/
theorem directed_plane_weight :
    (∑ d : C19Neighbor, if c19Coord 0 d = 1 then c19Weight d else 0) = 6 := by
  simp_rw [c19_weight_is_integer_weight]
  exact_mod_cast (show (∑ d : C19Neighbor,
    if c19Coord 0 d = 1 then c19IntegerWeight d else 0) = 6 by decide)

/-- Exact planar specialization of the same reciprocal C19 spatial stencil. -/
theorem axial_stencil (u : Axis → ℂ) (x : Site) :
    spectralRulerForce (periodicC19Geometry 8) (fun y : Site => u (y 0)) x =
      12 * (u (x 0 + 1) + u (x 0 - 1) - 2 * u (x 0)) := by
  unfold spectralRulerForce
  change (∑ d : C19Neighbor, (2 * c19Weight d : ℝ) •
    (u (x 0 + (c19Coord 0 d : Axis)) - u (x 0))) = _
  simp [Fin.sum_univ_succ, c19Weight, c19Coord, Complex.real_smul, sub_eq_add_neg]
  ring

/-- Eliminating the transverse coordinates changes no coefficient in the free C19 update. -/
theorem line_recurrence {h : ℝ} (hs : StableBand h) (n : ℕ) (x : Axis) :
    line h (n + 2) x = 2 * line h (n + 1) x - line h n x +
      (h : ℂ) ^ 2 * (-(361 : ℂ) * line h (n + 1) x +
        12 * (line h (n + 1) (x + 1) + line h (n + 1) (x - 1) - 2 * line h (n + 1) x)) := by
  have hstep := packet_recurrence 8 h amplitudes n (stable_packet_modes 8 hs) 0 (axial x)
  unfold scalarCenteredStep transverseForce at hstep
  have hline (t : ℕ) : packet 8 h amplitudes t 0 = fun y : Site => line h t (y 0) :=
    funext (line_packet h t)
  simp only [hline, axial_stencil] at hstep
  exact hstep

/-- This state evaluates the leading quadratic current of the infinitesimal
transverse variation. Its amplitudes are the tangent coordinates. -/
def tangentCoordinates (h : ℝ) (n : ℕ) : LeanDirac.State Site :=
  stateOfLayer (packetLine (packet 8 h amplitudes n) 1)

private theorem cut_bond_flux (h : ℝ) (n : ℕ) (x : Site) (d : C19Neighbor) (hd : c19Coord 0 d = 1) :
    LeanGauge.Matter.flux (tangentCoordinates h n) (c19Bond (periodicC19Geometry 8) (x, d)) =
      -c19Weight d * LeanGauge.Matter.cross (line h n (x 0)) (line h n (x 0 + 1)) := by
  have hy : (periodicC19Neighbor 8 x d) 0 = x 0 + 1 := by
    simp [periodicC19Neighbor, hd]
  unfold LeanGauge.Matter.flux LeanGauge.area LeanGauge.Matter.cross tangentCoordinates
  simp [c19Bond, periodicC19Geometry, stateOfLayer, packetLine, wedge, line_packet,
    second_component_zero, Fin.sum_univ_three, periodicC19Neighbor, hd,
    Complex.mul_im, Complex.mul_re]
  ring

/-- Sum the actual directed action contributions and their reversals at the plane. -/
theorem plane_flux_is_action_flux (h : ℝ) (n : ℕ) (x : Site) :
    planeFlux h n (x 0) =
      2 * ∑ d : C19Neighbor, if c19Coord 0 d = 1 then
        LeanGauge.Matter.flux (tangentCoordinates h n) (c19Bond (periodicC19Geometry 8) (x, d))
        else 0 := by
  have he (d : C19Neighbor) :
      (if c19Coord 0 d = 1 then
        LeanGauge.Matter.flux (tangentCoordinates h n) (c19Bond (periodicC19Geometry 8) (x, d))
        else 0) =
      -(if c19Coord 0 d = 1 then c19Weight d else 0) *
        LeanGauge.Matter.cross (line h n (x 0)) (line h n (x 0 + 1)) := by
    split_ifs with hd
    · exact cut_bond_flux h n x d hd
    · simp
  simp_rw [he]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, directed_plane_weight]
  unfold planeFlux rightFlux
  ring

/-- The centered charge law, with no approximation between committed updates. -/
theorem slice_balance {h : ℝ} (hs : StableBand h) (n : ℕ) (x : Axis) :
    sliceCharge h (n + 1) x - sliceCharge h n x =
      h * (planeFlux h (n + 1) (x - 1) - planeFlux h (n + 1) x) := by
  have hpos := hs.1.ne'
  unfold sliceCharge planeFlux linkCharge rightFlux LeanGauge.Matter.cross
  rw [line_recurrence hs n x]
  rw [sub_add_cancel]
  simp [pow_two, Complex.mul_im, Complex.mul_re]
  field_simp
  ring

/-- The slab balance records both periodic cuts with their own orientations. -/
theorem slab_balance {h : ℝ} (hs : StableBand h) (n : ℕ) :
    slabCharge h (n + 1) - slabCharge h n =
      h * (planeFlux h (n + 1) 4 - planeFlux h (n + 1) 0) := by
  have h5 := slice_balance hs n (5 : Axis)
  have h6 := slice_balance hs n (6 : Axis)
  have h7 := slice_balance hs n (7 : Axis)
  have h0 := slice_balance hs n (0 : Axis)
  rw [show (5 : Axis) - 1 = 4 by decide] at h5
  rw [show (6 : Axis) - 1 = 5 by decide] at h6
  rw [show (7 : Axis) - 1 = 6 by decide] at h7
  rw [show (0 : Axis) - 1 = 7 by decide] at h0
  unfold slabCharge
  linarith

end

end Backflow
