/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Cube.Grade.Scene
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Calibration.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Neutral
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-!
# Seed and lifting tasks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading

open Mix Translation Conservation

open scoped Quaternion

namespace Scene

variable (s : Scene)

/-- A prefix on the seed module, corresponding to a profile. -/
structure Seed (f : Profile s.G) (X : HMat ℕ → s.D.G.Cut) : Prop where
  flat : s.P.FlatCut X
  diag {a w : Fin s.d → ℚ} : (∀ i, s.ta < a i) → (∀ i, s.tw < w i) →
    X (s.m.diag a w) = (s.s.phase (yWidth a)).slotKer s.B s.B.mass f *
      (s.D.η.ob (zObj s.M s.p w)).full

/-- Seed calibration. -/
structure Sown {ε} (u : Tiling s ε)
    (X : ℕ → HMat ℕ → s.D.G.Cut) : Prop where
  seed (k) : s.Seed (u.f k) (X k)
  cal {e L} (safe : Safe s.B s.ta s.tw e L) (τ k) :
    Calibration.Calibrated s.P s.Q'.g s.m s.ta s.tw
      (s.cut τ e L) (X k) (X (k+1)) ε (quat (u.q k))

end Scene

/-- Proposition class: every tiling `u` of a scene `s` is `Sown` with some `X`. -/
class SeedTheory : Prop where
  sow (s : Scene) {ε} (u : Tiling s ε) : ∃ X, s.Sown u X

/-- Proposition class: seeds `X k` for a tiling `u` of a scene yield points `p`, `p'` with `p` from
`X` forming a `Good` datum. -/
class SproutTheory : Prop where
  sprout (s : Scene) {ε} (u : Tiling s ε)
      {X : ℕ → HMat ℕ → s.D.G.Cut} :
    (∀ k, s.Seed (u.f k) (X k)) →
      ∃ p p', (∀ k, s.fromP (p k) (X k)) ∧
        Good s.m s.A s.H s.F s.ta s.tw s.B.nuLo ε ⟨u.n,p,p',u.q⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grading
