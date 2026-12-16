/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.SolovayKitaev.Basic
meta import LeanPoolLinters.Challenge

/-! # Solovay–Kitaev approximation statements -/

challenge_pair

open Matrix
open scoped Matrix.Norms.L2Operator

public theorem problem_solovay_kitaev :
    ∃ K e : ℝ, 0 < K ∧ 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e →
      ∀ U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ w : List (Fin 3),
        ‖U - SolovayKitaev.SU2.ctEval w‖ ≤ ε ∧
          (w.length : ℝ) ≤ K * Real.log ε⁻¹ ^ (Real.log 5 / Real.log (3 / 2)) :=
  SolovayKitaev.solovay_kitaev

public theorem problem_exponent_mem_Ioo :
    Real.log 5 / Real.log (3 / 2) ∈ Set.Ioo (3 : ℝ) 4 :=
  SolovayKitaev.exponent_mem_Ioo
