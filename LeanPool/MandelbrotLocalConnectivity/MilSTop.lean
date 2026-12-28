/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MilSE
public import LeanPool.MandelbrotLocalConnectivity.GaussE
public import LeanPool.MandelbrotLocalConnectivity.McLD
public import LeanPool.MandelbrotLocalConnectivity.MilSC
public import LeanPool.MandelbrotLocalConnectivity.MilSD
public import LeanPool.MandelbrotLocalConnectivity.Schoen
public import LeanPool.MandelbrotLocalConnectivity.SchottkyProof
public import LeanPool.MandelbrotLocalConnectivity.UzD

/-! # The top theorem with two statements of [Mil00b] on satellite portraits

Seven of the nine fields of `Orbit.Mil00bL` are proved: `arc`, `period`, `land`, `outside`,
`inside`, `limb`, `boundary`. The structure `MilS.Mil00bS` has the other two.
-/

@[expose] public section

open Set

namespace MLC.MilS
open MLC.ParamFacts MLC.Pseudo MLC.Fib

/--
**Statements of [Mil00b]** (Milnor, *Periodic orbits, externals rays and the Mandelbrot set*,
arXiv math/9905169), for satellite portraits: the two fields of `Orbit.Mil00bL` that are not
proved, word for word as there.
BOTH FIELDS ARE PROVED where used (`MilS.mil00bS`). -/
structure Mil00bS (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  /-- Lemma 2.7, satellite case, and Definition 2.12 with Remark 6.4 -/
  rotation :
    ∀ {c z p q a},
      SatPar c p q z a →
        ∃ s : ℕ → ℝ,
          (∀ j < q, 0 ≤ s j ∧ s j < 1) ∧
            (∀ i j, i < j → j < q → s i < s j) ∧
              (∀ θ, 0 ≤ θ → θ < 1 → (Lands R c θ z ↔ ∃ j < q, θ = s j)) ∧
                ∀ j < q, ∃ m : ℤ, 2 ^ p * s j = s ((j + a) % q) + m
  /-- Remark 9.4; here for the angles that are periodic or preperiodic under doubling -/
  only :
    ∀ {c z p q a t t'},
      SatPar c p q z a →
        CharArc R c z t t' →
          ∀ x : ℝ,
            (∃ l n : ℕ, 0 < n ∧ ∃ m : ℤ, 2 ^ (l + n) * x = 2 ^ l * x + m) →
              PLands Φ x c → ∃ m : ℤ, x = t + m ∨ x = t' + m

/-- the seven proved fields and the two of `Mil00bS` -/
theorem Mil00bS.full {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (N : Mil00bS Φ R)
    (I : Itf Φ Y R) (hL : LandPer R) (hM : IsPreconnected M) (hU : Cusp.Uniformization)
    (hS : Near.Schottky) (hDH : Quad.Charts) : Orbit.Mil00bL Φ R
    where
  arc := I.mil_arc
  period := I.mil_period
  rotation := N.rotation
  land := I.mil_land
  only := N.only
  outside := I.mil_outside
  inside := I.mil_inside hU hS hDH
  limb := I.mil_limb hL hM
  boundary := rootBoundary I.flower hDH

/-- the interface for the actual rays -/
theorem itf : Itf Btt.Phi Btt.Yb Btt.Rb where
  riem := Unif.riemannMapping Uz.planeUnif schoenflies
  jan := RayL.janiszewski
  rays := Btt.rays
  boe := Btt.boe
  eq := Btt.hRY
  land := RayL.raysLand Flw.flower
  flower := Flw.flower
  ext := Btt.extMap
  dh := Btt.dh

theorem mil00bL (hDH : Quad.Charts) (N : Mil00bS Btt.Phi Btt.Rb) :
    Orbit.Mil00bL Btt.Phi Btt.Rb :=
  N.full itf McL.landing_per Btt.conn_M.isPreconnected
    (PlaneRest.cuspUnif Uz.planeUnif (Gauss.area Uz.planeUnif)) (Near.schottky Uz.planeUnif)
    hDH

end MLC.MilS

namespace MLC
open MLC.Fib MLC.StarRot
open MLC.Prim (fill)
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Lit

end MLC
