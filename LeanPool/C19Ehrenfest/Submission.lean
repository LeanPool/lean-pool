/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Ehrenfest.Statements
meta import LeanPoolLinters.Challenge

/-! # C19 packet motion -/

challenge_pair

open Ehrenfest

public theorem problem_lattice_motion :
    ∀ (dt : ℝ) (_hs : StableStep dt) (a : Fin 3) (F : Spectrum)
        (_S : AxisSmooth a F) (n : ℕ),
      center a (packetAt dt F n) =
        center a (packetAt dt F 0) + (n : ℝ) * dt * mean F (velocity dt a) :=
  EhrenfestChallenge.lattice_motion

public theorem problem_lattice_momentum_conserved :
    ∀ (dt : ℝ) (_hs : StableStep dt) (F : Spectrum) (a : Fin 3) (n : ℕ),
      meanMomentum a (packetAt dt F n) = mean F (momentumSymbol a) :=
  EhrenfestChallenge.lattice_momentum_conserved

public theorem problem_continuum_displacement_bound :
    ∀ (dt r : ℝ) (_ht : 0 < dt) (_hd : dt ≤ 1 / 25) (_hr : 0 ≤ r)
        (a : Fin 3) (F : Spectrum) (_S : AxisSmooth a F) (_hF : 0 < weight F)
        (_hb : InBand F r) (n : ℕ),
      |center a (packetAt dt F n) - center a (packetAt dt F 0) -
        (n : ℝ) * dt * (12 / 19 : ℝ) * meanMomentum a (packetAt dt F n)| ≤
        (n : ℝ) * dt * (12 * (r + 3 * r ^ 3) * (r ^ 2 + 15 * dt ^ 2)) :=
  EhrenfestChallenge.continuum_displacement_bound
