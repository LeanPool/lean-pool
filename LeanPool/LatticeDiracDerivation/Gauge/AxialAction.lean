/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.NativeConnection

/-! # Axial reduction of the reciprocal C19 action -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

namespace Axial

/-- Amount contributed by the eighteen actual directed neighbor weights. -/
theorem weights (f : ℤ → ℝ) (zero : f 0 = 0) :
    ∑ n : C19Neighbor, c19Weight n * f (c19Coord 2 n) = 6 * (f 1 + f (-1)) := by
  norm_num [Fin.sum_univ_succ, c19Weight, c19Coord, zero]
  ring

/-- A real transverse component x, the other transverse component y, axial offset z
and a real axial matter amplitude u. -/
def sampleAt (x y z u : ℝ) : State Unit :=
  ⟨fun _ => ![0,0,u], fun _ => ![x,y,z]⟩

/-- On - site potential on the real axial slice. -/
def site (y z u x : ℝ) :=
  (x^2 + y^2 + z^2 - 361)^6 / (4 * 19^8) +
    (x^2 + y^2 + z^2) * u^2 / 2 + u^4 / 4

theorem site_exact (x y z u : ℝ) :
    substrateSitePotential 19 (sampleAt x y z u) () = site y z u x := by
  simp [substrateSitePotential, substrateRadialWell, sampleAt, density, Fin.sum_univ_succ,
    Complex.normSq_apply, site]
  ring

/-- One transverse coordinate's contribution before weighting. -/
def channel (x u X U : ℝ) := (X - x)^2 + (U * X - u * x)^2 / 361

theorem bond_exact (x y z u X Y Z U w : ℝ) :
    let s : State Bool :=
      ⟨fun i => (if i then sampleAt X Y Z U else sampleAt x y z u).psi (),
       fun i => (if i then sampleAt X Y Z U else sampleAt x y z u).chi ()⟩
    substrateChiSpringBond s (edge w) + exteriorAreaBond 19 s (edge w) =
      w / 2 * (channel x u X U + channel y u Y U + (Z - z)^2) := by
  simp [substrateChiSpringBond, exteriorAreaBond, sampleAt, edge, difference, wedge, density,
    Fin.sum_univ_succ, Complex.normSq_apply, channel]
  ring

/-- Both directions of each incident bond. Neighbors are held fixed under variation. -/
def incident (X U : ℤ → ℝ) (u x : ℝ) :=
  ∑ n : C19Neighbor, c19Weight n * channel x u (X (c19Coord 2 n)) (U (c19Coord 2 n))

/-- An axial slice has neighbors with identical transverse coordinate at offset zero.
Their energy under variation is quadratic about the center. -/
theorem reduce_incident (X U : ℤ → ℝ) (u x : ℝ) :
    incident X U u x =
      6 * (channel x u (X 1) (U 1) + channel x u (X (-1)) (U (-1))) +
      12 * channel x u (X 0) (U 0) := by
  norm_num [incident, Fin.sum_univ_succ, c19Coord, c19Weight]
  ring

/-- Native non - spring force gradient, with no independent gauge variable. -/
def drive (x y z u xm xp um up : ℝ) :=
  (3 * (x^2 + y^2 + z^2 - 361)^5 / 19^8 + u^2) * x +
    12 * u / 361 * (2 * u * x - um * xm - up * xp)

private theorem channel_diff (x u X U : ℝ) :
    HasDerivAt (fun t => channel t u X U)
      (2 * (x - X) + 2 * u * (u * x - U * X) / 361) x := by
  have d := hasDerivAt_id' x
  convert (((d.const_sub X).pow 2).add
    ((((d.const_mul u).const_sub (U * X)).pow 2).div_const 361)) using 1
  · rfl
  · norm_num
    ring

private theorem site_diff (x y z u : ℝ) :
    HasDerivAt (site y z u) ((3 * (x^2 + y^2 + z^2 - 361)^5 / 19^8 + u^2) * x) x := by
  have d := (((hasDerivAt_id' x).pow 2).add_const (y^2)).add_const (z^2)
  convert (((((d.sub_const 361).pow 6).div_const (4 * 19^8)).add
    ((d.mul_const (u^2)).div_const 2)).add_const (u^4 / 4)) using 1
  · rfl
  · norm_num
    ring

/-- The spatial force comes from differentiating the incident potential itself. -/
theorem gradient (X U : ℤ → ℝ) (y z : ℝ) :
    let x := X 0
    let u := U 0
    HasDerivAt (fun t => site y z u t + incident X U u t)
      (drive x y z u (X (-1)) (X 1) (U (-1)) (U 1) -
        12 * (X 1 - 2 * x + X (-1))) x := by
  intro x u
  simp only [reduce_incident]
  have d (i : ℤ) := channel_diff x u (X i) (U i)
  convert (site_diff x y z u).add ((((d 1).add (d (-1))).const_mul 6).add
    ((d 0).const_mul 12)) using 1
  unfold drive x u
  ring

/-- Kinetic term from both adjacent time intervals divided by their common time step. -/
def historyAction (h prev next y z : ℝ) (X U : ℤ → ℝ) (t : ℝ) :=
  ((t - prev)^2 + (next - t)^2) / (2 * h^2) - (site y z (U 0) t + incident X U (U 0) t)

/-- Staggered Ampere component for either transverse direction. -/
theorem ampere (h prev next y z : ℝ) (hh : h ≠ 0) (X U : ℤ → ℝ) :
    HasDerivAt (historyAction h prev next y z X U) 0 (X 0) ↔
      (-(next - X 0) / h - (-(X 0 - prev) / h)) / h =
        -12 * ((X 1 - X 0) - (X 0 - X (-1))) +
          drive (X 0) y z (U 0) (X (-1)) (X 1) (U (-1)) (U 1) := by
  have d := hasDerivAt_id' (X 0)
  have hkin := ((((d.sub_const prev).pow 2).add ((d.const_sub next).pow 2)).div_const (2 * h^2))
  have full := hkin.sub (gradient X U y z)
  constructor
  · intro he
    have e := full.unique he
    norm_num at e
    field_simp [hh] at e ⊢
    linarith
  · intro he
    convert full using 1
    · rfl
    · norm_num
      field_simp [hh] at he ⊢
      linarith

theorem vacuum_drive (x y z xm xp : ℝ) (fixed : x ^ 2 + y ^ 2 + z ^ 2 = 361) :
    drive x y z 0 xm xp 0 0 = 0 := by
  simp [drive, fixed]

end Axial
end
end LeanGauge
