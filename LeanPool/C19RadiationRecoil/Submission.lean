/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19RadiationRecoil.ClearanceCheck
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

public theorem problem_first_interval_on_nine :
    Wide.displacement (Wide.history 9 true 1) 1 1 = moment (second true 1) (third true 1) :=
  RadiationPressure.Wide.first_interval_on_nine

public theorem problem_next_interval_controls :
    let forward := Wide.history 9 true 1
    let reverse :=
      Wide.layers (Wide.step dt) (Wide.mirror (Wide.launch 9 true true 1))
        (Wide.mirror (Wide.launch 9 true false 1))
    0 < Wide.displacement forward 2 1 ∧
      Wide.displacement reverse 2 1 = -Wide.displacement forward 2 1 ∧
      Wide.displacement (Wide.history 9 false 1) 2 1 = 0 :=
  RadiationPressure.Wide.next_interval_controls

public theorem problem_followup_not_cleared :
    let I := fun n =>
      let L := Wide.history 9 true 1 n
      Wide.incoming 0 0 L.1 L.2 (Wide.step dt L.1 L.2)
    (I 0 + I 1) / 100 < I 2 :=
  RadiationPressure.Wide.followup_not_cleared_at_one_percent
