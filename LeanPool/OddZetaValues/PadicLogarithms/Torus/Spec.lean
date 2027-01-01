/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.OddZetaValues.Mobile.Spec
public import LeanPool.OddZetaValues.PadicLogarithms.TorusData

/-!
# Torus worlds: interface

We construct arithmetic moves for the mobile sensor from finitely many
logarithms of algebraic numbers, with a finite-place bridge to trivial
logarithms. The comparison and finite-level actions are taken through an
arbitrary natural representation of the affine group (with a probe).

`Spec` is the assembly input to the deduction of the p-adic logarithm law.
Its dependence on parameters allows varying height data after fixing the
finite level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Matrix Filter

variable {K : IntermediateField ℚ ℂ} {I B : Type} [Fintype B] [DecidableEq B]
  {c : Config} {J : Type}

/--
The compatibility conditions on the `Torus` data given by `period`, `height`, `valid`, `good`,
`localizes`.
-/
structure Ready (A : AffRep I B) (L : LogData K I)
    [Fintype J] [DecidableEq J] (w : World B c J) : Prop where
  period : w.P false = A.period L
  height : w.H ≤ Real.exp ((c.s : ℝ)^40) * c.goodPrec
  valid : w.Valid
  good : w.Good
  localizes : w.Localizes
  remarks (σ : GK K) : w.Remarks σ (A.gal L c.n σ)

/--
The condition `∀ (p : ℕ) [Fact p.Prime] (s : L.Split p c.n) (σ : GK K), MoveBridge w w' (s.tau.comp
(σ : …` in the `Torus` construction.
-/
def Splits (A : AffRep I B) (L : LogData K I)
    [Fintype J] [DecidableEq J] (w w' : World B c J) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : L.Split p c.n) (σ : GK K),
    MoveBridge w w' (s.tau.comp (σ : GQ).toRingEquiv.toRingHom) s.tau
      (fun v => if v then 1 else A.gl 1 (-s.ell))
      (A.gl 1 s.shift * A.gal L c.n σ)

/--
The condition `∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J), (Fintype.card J :
ℝ) ≤ Real.exp c.ℓ …` in the `Torus` construction.
-/
def HasWorlds (A : AffRep I B) (L : LogData K I) (c : Config) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J),
    (Fintype.card J : ℝ) ≤ Real.exp c.ℓ ∧
    ∃ w w' : World B c J,
      Ready A L w ∧ Ready A (LogData.zero K I) w' ∧ Splits A L w w'

/--
The condition `∀ (K : IntermediateField ℚ ℂ) (I B : Type) [Fintype I] [Fintype B] [DecidableEq B]
(A : AffRep I B) (L …` in the `Torus` construction.
-/
def Spec : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (I B : Type) [Fintype I] [Fintype B] [DecidableEq B]
    (A : AffRep I B) (L : LogData K I),
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k n : ℕ,
    Real.log n ≤ Real.exp s → Real.log k ≤ Real.exp s →
    ∀ᶠ ℓ : ℝ in atTop,
      let c : Config := {s, k, n, ℓ}
      c.Valid B → HasWorlds A L c

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
