/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Schoenflies.JordanSchoenflies
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_jordan_schoenflies_of_homeomorph :
    ∀ {C C' : Set Schoenflies.Plane},
      Schoenflies.IsJordanCurve C →
        Schoenflies.IsJordanCurve C' →
          ∀ (e : (↑C : Type) ≃ₜ (↑C' : Type)),
            ∃ (F : Schoenflies.Plane ≃ₜ Schoenflies.Plane),
              ∀ (z : (↑C : Type)),
                Eq (α := Schoenflies.Plane)
                  ((F : Schoenflies.Plane → Schoenflies.Plane) (↑z : Schoenflies.Plane) :
                    Schoenflies.Plane)
                  ((↑((e : (↑C : Type) → (↑C' : Type)) z) : Schoenflies.Plane) :
                    Schoenflies.Plane) :=
  _root_.Schoenflies.jordan_schoenflies_of_homeomorph
