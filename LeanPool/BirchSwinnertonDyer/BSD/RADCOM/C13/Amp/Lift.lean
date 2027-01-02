/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C13.Amp.Context
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Cut.Bundle
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Saturation

/-!
# Span and lifting cuts for a fixed row
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open Sheet OAI.NumberTheory.HeckeWeil.AR Pen

variable {T : Tower} {W : Coh} {d : ℕ}
variable {M : Marks d} {B : Pen T W.C} {N : HMat ℕ → W.G.Cut}
variable {ta tw : ℚ} {ν ρ : ℝ}

/-- A pencil for the pen `B`: a step width on its support with two tower elements. -/
structure Row (B : Pen T W.C) where
  /-- The step width of the row on the support of `B`. -/
  y : HMat ℕ
  /-- The first tower element of the row. -/
  s : T.A
  /-- The second tower element of the row. -/
  t : T.A
  on_ : y.On B.supp
  step : y.Step
  pen : T.Pencil y s t

namespace Row

variable (r : Row B) (N : HMat ℕ → W.G.Cut)

/-- The join of the images of the two pencil sections from `v - y` to `v`, restricted to the cuts
`N`. -/
def span (v : HMat ℕ) : W.G.Cut :=
  (B.gen.map (v-r.y) v r.s).map (N (v-r.y)) ⊔
  (B.gen.map (v-r.y) v r.t).map (N (v-r.y))

/-- The part of `N u` whose images under the pencil map `g` lie in the span at `v`. -/
def lift (u v : HMat ℕ) (g : T.A) : W.G.Cut :=
  N u ⊓ (B.gen.map u v g).comap (r.span N v)

/-- The length lost in passing from `N u` to its lift. -/
def miss (u v : HMat ℕ) (g : T.A) : ℝ :=
  len (N u) - len (r.lift N u v g)

end Row

namespace Context

variable (h : Context M B ta tw ν ρ N) (r : Row B)
variable {u v : HMat ℕ}
include h

lemma nextY (hu : u ∈ B.dom) : u+r.y ∈ B.dom := h.add_step hu r.on_ r.step

lemma of_mid (hv : v - r.y ∈ B.dom) : v ∈ B.dom := by simpa using h.nextY r hv

variable [W.Metric]

lemma span_reg (hv : v - r.y ∈ B.dom) : W.Reg (B.obj v) (r.span N v) := by
  have b := h.bun (h.of_mid r hv)
  rw [Row.span, gen_map, gen_map]
  exact ((h.reg hv).map b (B.map_on ..)).sup ((h.reg hv).map b (B.map_on ..))

lemma lift_reg (hu : u ∈ B.dom) (hv : v - r.y ∈ B.dom) (g) :
    W.Reg (B.obj u) (r.lift N u v g) := by
  rw [Row.lift, gen_map]
  exact (h.reg hu).inf ((h.span_reg r hv).comap (h.bun hu) (B.map_on ..))

lemma span_le (hv : v - r.y ∈ B.dom) : r.span N v ≤ N v :=
  sup_le (h.lex.action hv (h.of_mid r hv) (by simpa using r.pen.left))
    (h.lex.action hv (h.of_mid r hv) (by simpa using r.pen.right))

end Context
end OAI.NumberTheory.BSD.RADCOM.C13.Amp
