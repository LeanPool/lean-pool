/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Charge.Card
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Charge.Paid

/-! # Interface for the charge theory -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open CT

namespace CT.Spin

/-- Matrix observation of a comparison. Composes g, adjoining
a coordinate symbol, then transpose of h. -/
abbrev card {K : Type} [Field K] {A B : frame} (g : Spin A K) (h : Spin B K)
    (n : ℕ) (X : Type) [Fintype X] [Nonempty X]
    (e : ∀ t, (A ⟨n, t⟩ × X) ≃ B ⟨n, t⟩) (d : ℕ+)
    (H a r b budget : ℝ) : Charge.Card K where
  X := X
  col t := A ⟨n,t⟩
  row t := B ⟨n,t⟩
  Y t := Matrix.of fun j ix =>
    (d.val : K) * ∑ k, g.mat ⟨n,t⟩ k ix.1 * h.mat ⟨n,t⟩ (e t (k,ix.2)) j
  a t i := a * g.score ⟨n,t⟩ i
  m t j := r * (h.score ⟨n,t⟩ j + b)
  Δ := r * (2 * b)
  H := H
  budget := budget

end CT.Spin

namespace Charge

/-- Interface of comparison statements for spin charges, including that light tests cost zero
budget. -/
class Theory : Prop where
  /-- Light tests cost zero budget. -/
  light {K : Type} [Field K] [NumberField K] {A B : frame}
      (g : Spin A K) (h : Spin B K) : g.Light → h.Light →
    ∃ d : ℕ+, ∀ (n : ℕ) (X : Type) [Fintype X] [Nonempty X]
      (e : ∀ t, (A ⟨n,t⟩ × X) ≃ B ⟨n,t⟩) (H a r b : ℝ),
      0 < H → 0 ≤ r → (∀ y j, |h.score y j| ≤ b) →
      (g.card h n X e d H a r b 0).Good
  /-- General comparisons. The budget has a sub-leading error
  uniform even in the scale `s`. -/
  paid {K : Type} [Field K] [NumberField K] {A B : frame}
      (g : Spin A K) (h : Spin B K) (M : Tape.WeightPlan) (f b : ℝ) :
      g.Paid M f → h.Light → (∀ y j, |h.score y j| ≤ b) →
    ∃ (d : ℕ+) (C : ℝ), 0 ≤ C ∧
      ∀ (n : ℕ) (X : Type) [Fintype X] [Nonempty X]
        (e : ∀ t, (A ⟨n,t⟩ × X) ≃ B ⟨n,t⟩) (s J L : ℝ),
        0 < s → s ≤ 1 → 1 ≤ J → J^2 ≤ L →
        let u := unit M s n
        (g.card h n X e d (u * L * J) (u * L) u b
          (U M n / J * (f + C / Real.sqrt J))).Good

end Charge

end OAI.NumberTheory.BSD.RADCOM
