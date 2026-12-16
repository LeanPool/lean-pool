/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Vanishing.Bounds

/-!
# Restoring the degree (statement)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line
open ABC.Witt ABC.Count ABC.Vanishing

/-- Directional vanishing with losses in all directions. -/
def Loss {s : ℕ} [NeZero s] {R ι : Type} [CommRing R]
    (p : ℕ) [Fact p.Prime] (ε D L : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  ∀ i, WithLoss p ε D L (pull (c i) f)

/-- A nonvanishing auxiliary polynomial is given at some high Frobenius scale;
restore its degree keeping nonvanishing. -/
def Restore : Prop :=
  ∀ {R ι : Type} [Field R] {p s : ℕ} [NeZero s] [Fact p.Prime] [CharP R p] [PerfectRing R p]
    {ε T : ℝ} (_ : 12 * (s : ℝ) ≤ ε * T)
    {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (_ : ∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c i * d = 1)
    {n : ℕ} {f : WP (Fin 2) s R}
    (_ : Deg (wt p) ((p : ℝ) ^ n * (T * (p : ℝ) ^ (s-1))) f)
    (_ : Loss p ε ((p : ℝ) ^ n * (T * (p : ℝ) ^ (s-1)))
      ((p : ℝ) ^ n * (2 * (p : ℝ) ^ (s-1))) c f)
    {x : Fin 2 → W p s R} (_ : waeval x f ≠ 0),
    ∃ g, TargetGood ε (T * (p : ℝ) ^ (s-1)) c g ∧ waeval x g ≠ 0

end OAI.NumberTheory.ABC.Effective.Line
