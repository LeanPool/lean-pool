/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import LeanPool.SolaUnique.Paper.Excess.EnergylemPieces.Exhaustion

import LeanPool.SolaUnique.Paper.Prelim.Qc.WholePrecise

/-!
# Energy pieces of a diffuse measure (`energylem-pieces`)

Lemma `energylem-pieces`: a finite nonnegative Borel measure `ϖ` on
`ℝⁿ` which does not charge polar Borel sets admits increasing Borel sets `E₁ ⊆ E₂ ⊆ ⋯` and
constants `C_m` with `ϖ(ℝⁿ ∖ ⋃ E_m) = 0` and `∫_{E_m} |φ| dϖ ≤ C_m ‖φ‖_{W^{1,p}(ℝⁿ)}` for all
`φ ∈ C_c^∞(ℝⁿ)` and `m ∈ ℕ` (`eq:en-pieces`). The norm of `φ` is the norm of its class in
`W^{1,p}(ℝⁿ)`, `(∫ |Dφ|ᵖ + |φ|ᵖ)^{1/p}`; the bound is asserted for every Sobolev class whose
value is `φ` a.e. (there is exactly one). The integral of `|φ|` is the integral of a bounded
continuous function against a finite measure. No bound uniform in `m` is asserted.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Paper

/-- `energylem-pieces`: `(eq:en-pieces)` with increasing Borel sets
exhausting `ϖ`. -/
theorem energylem_pieces {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ϖ : Measure (Fin n → ℝ)) [IsFiniteMeasure ϖ]
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0) :
    ∃ (E : ℕ → Set (Fin n → ℝ)) (C : ℕ → ℝ),
      (∀ m, MeasurableSet (E m)) ∧ Monotone E ∧
      ϖ (⋃ m, E m)ᶜ = 0 ∧
      ∀ (m : ℕ) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p,
          w.value =ᵐ[volume] φ →
          ∫ x in E m, |φ x| ∂ϖ ≤ C m * ‖w‖ := by
  classical
  let s (i : ℕ) := (1 / 2 : ℝ) ^ i
  have hs (i : ℕ) : 0 < s i := by dsimp [s]; positivity
  have hminimizers (i : ℕ) := (energylem_pieces.minimizer p hp hpn ϖ hϖ (s i) (hs i)).2.2.2.2
  choose v hv hmin hb using hminimizers
  have hreps (i : ℕ) : ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p (v i) f := by
    obtain ⟨f, hf, _⟩ := (lem_qc.whole_precise hp hpn (v i)).1
    exact ⟨f, hf⟩
  choose f hf using hreps
  obtain ⟨g, _, _, _, _, _, hE, hmono, _, hfull, htest⟩ :=
    energylem_pieces.exhaustion p hp hpn ϖ hϖ v (fun i => ⟨hv i, hmin i, hb i⟩) f hf
  let E (m : ℕ) := ⋂ i ∈ Set.Ici m, {x | g i x < 1}
  refine ⟨E, fun m => (s m)⁻¹ * ‖v m‖ ^ (p - 1), hE, hmono, hfull, ?_⟩
  intro m φ hφ hc w hw
  exact (htest m φ hφ hc w hw).2

end PLaplace.Paper

end
