/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19RadiationRecoil.Recoil
meta import LeanPoolLinters.Challenge

/-! # First recoil of a live material slab -/

challenge_pair

open RadiationPressure

public theorem problem_first_material_recoil :
    let p := mirror (launch true 1 true)
    let q := mirror (launch true 1 false)
    0 < moment (second true 1) (third true 1) ∧
      moment (next p q) (next q (next p q)) = -moment (second true 1) (third true 1) ∧
      moment (second false 1) (third false 1) = 0 ∧
      moment (second true (-1)) (third true (-1)) < 0 ∧
      99 / 100 < linkCharge (second true 1) (third true 1) 0 :=
  RadiationPressure.recoil_experiment
