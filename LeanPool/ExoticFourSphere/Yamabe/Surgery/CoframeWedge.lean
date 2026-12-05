/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Alternating.Forms
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Gram.Forms
public import Mathlib.Analysis.Complex.Basic

/-! # Wedge notation on real and complex forms in the AK recipes -/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

namespace Yamabe.Surgery

open Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}

/-- Complex wedge defined by `Alternating.wedge (ContinuousLinearMap.mul ℝ ℂ) a b`. -/
def complexWedge (a : Alternating E ℂ m) (b : Alternating E ℂ n) : Alternating E ℂ (m + n) :=
  Alternating.wedge (ContinuousLinearMap.mul ℝ ℂ) a b

/-- Alternating wedge product of forms with real coefficients. -/
scoped infixl:70 " ⋏ᵣ " => Alternating.scalarWedge
/-- Alternating wedge product of forms with complex coefficients. -/
scoped infixl:70 " ⋏ᵢ " => complexWedge

/-- Re part defined by `Alternating.map Complex.reCLM e`. -/
def rePart (e : Alternating E ℂ n) : Alternating E ℝ n := Alternating.map Complex.reCLM e

/-- Im part defined by `Alternating.map Complex.imCLM e`. -/
def imPart (e : Alternating E ℂ n) : Alternating E ℝ n := Alternating.map Complex.imCLM e

/-- Complex defined by `Alternating.map Complex.ofRealCLM a`. -/
def complex (a : Alternating E ℝ n) : Alternating E ℂ n := Alternating.map Complex.ofRealCLM a

/-- Conj part defined by `Alternating.map (Complex.conjCLE : ℂ →L[ℝ] ℂ) e`. -/
def conjPart (e : Alternating E ℂ n) : Alternating E ℂ n :=
    Alternating.map (Complex.conjCLE : ℂ →L[ℝ] ℂ) e

/-- Complex pair defined by `complex a + Complex.I • complex b`. -/
def complexPair (a b : Alternating E ℝ n) : Alternating E ℂ n :=
  complex a + Complex.I • complex b

/-- Complex gram defined by `Gram.pull e.to1 (Gram.std ℂ)`. -/
def complexGram (e : Alternating E ℂ 1) : Gram E :=
  Gram.pull e.to1 (Gram.std ℂ)

/-- Complex area defined by `rePart e ⋏ᵣ imPart e`. -/
def complexArea (e : Alternating E ℂ 1) : Alternating E ℝ 2 := rePart e ⋏ᵣ imPart e

/-- The phase orbit subset of `(A × B)`. -/
def phaseOrbit {A B : Type*} [SMul ℂ A] [SMul ℂ B] (a : A) (b : B) : Set (A × B) :=
  {p | ∃ c : ℂ, ‖c‖=1 ∧ p=(c • a,c • b)}

end Yamabe.Surgery

end

end

end ExoticFourSphere
