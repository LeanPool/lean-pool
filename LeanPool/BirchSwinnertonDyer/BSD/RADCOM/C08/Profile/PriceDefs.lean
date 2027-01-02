/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Profile.Defs

/-! # Definitions of profile prices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- Kernel price; intended properties for lower semicontinuous profiles below. -/
structure KernelPrice (G : QGroup) where
  /-- Cost, `-d(kernel)` in multiplier-normalized units. Width convention:
  a negative width gives zero. -/
  cost : ℝ → Profile G → EReal

namespace KernelPrice

variable {G : QGroup}

/-- Regularity *includes* lower semicontinuity. -/
structure Regular (k : KernelPrice G) (P : Profile G) : Prop where
  lsc : P.Lsc
  finite (w : ℝ) : k.cost w P ≠ ⊤

/-- Basics from kernel theorem not requiring fullness hypotheses. -/
class Basic (k : KernelPrice G) : Prop where
  nonneg {P : Profile G} (h : P.Lsc) (w : ℝ) : 0 ≤ k.cost w P
  eq_zero {P : Profile G} (h : P.Lsc) {w : ℝ} (hw : w ≤ P.mass) : k.cost w P = 0
  zero (w : ℝ) : k.cost w 0 = 0
  lower {P : Profile G} (h : P.Lsc) (w : ℝ) :
    ↑((w - P.mass) * P.comass : ℝ) ≤ k.cost w P
  rt {P : Profile G} (h : P.Lsc) (w : ℝ) (z : Z G) :
    k.cost w (P.rt z) = ↑z.R * k.cost w P
  ltv {P : Profile G} (h : P.Lsc) (w : ℝ) (z : Z G) :
    k.cost w (P.ltv z) = ↑z.R * k.cost w P
  scale {P : Profile G} (h : P.Lsc) (w : ℝ) {r : ℝ} (hr : 0 < r) :
    k.cost (r*w) (P.scale r) = ↑(r^2 : ℝ) * k.cost w P
  regular {P : Profile G} (h : P.Lsc) {w : ℝ} (hw : P.mass < w)
      (hc : k.cost w P ≠ ⊤) : k.Regular P
  regular_sup {P Q : Profile G} : k.Regular P → k.Regular Q → k.Regular (P ⊔ Q)
  regular_inf {P Q : Profile G} : k.Regular P → k.Regular Q → k.Regular (P ⊓ Q)
  exists_thin (ε : ℝ) (h : 0 < ε) :
    ∃ P : Profile G, k.Regular P ∧ 0 < P.mass ∧ P.ThinAt 1 ε

end KernelPrice
end OAI.NumberTheory.BSD.RADCOM
