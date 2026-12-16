/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Slab.Defs
public import LeanPool.FPPFluctuations.Record.Defs
public import LeanPool.FPPFluctuations.Exp.Defs
import LeanPool.FPPFluctuations.Slab.Neg
import LeanPool.FPPFluctuations.Slab.Fail
import LeanPool.FPPFluctuations.Negative.Final

/-!
# Corollary `slab` (growth.tex l.212–222) and the failure of (S) (l.444–445), unconditional

Assembly of `slab_of_neg` and the `_of_neg` twins of `Slab/Fail.lean` with Lemma `negative`.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set
open FPPFluctuations.Strip FPPFluctuations.Record FPPFluctuations.Exp
open scoped ENNReal Topology

namespace FPPFluctuations.Slab

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- **Corollary `slab`** (l.212–217): at every large record `s`, an event of probability `≥ p₁`
determined by the noise in `[0,s] × [−B₁w(s), B₁w(s)]`, on which the rectangle cost from `0` to `s
  e₁`
with density `M` on the inner unit boundary layer is at most `s − c₁R(s)`. -/
theorem slab (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ B₁ c₁ p₁ s₀ : ℝ, 0 < B₁ ∧ 0 < c₁ ∧ 0 < p₁ ∧ ∀ s : ℝ, s₀ ≤ s → IsRecord X s →
      ∃ E : Set X.Ω, MeasurableSet[X.info (rectE1 s (B₁ * wScale X s))] E ∧
        ENNReal.ofReal p₁ ≤ X.P E ∧
        ∀ᵐ ω ∂X.P, ω ∈ E →
          X.setTime M (rectE1 s (B₁ * wScale X s)) ω 0 (s • e₁) ≤ s - c₁ * envelope X s :=
  slab_of_neg m M X hnorm hm hX (Negative.neg_of_record m M X hnorm hm hX)

/-- SFAIL-1 (l.444): at every large record, (S) holds (`s₀ = s`, `b₀ = B₁w(s)`, `κ₀ = c₁R(s)/(2s)`).
-/
theorem condS_of_isRecord (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → IsRecord X s → CondS X M :=
  condS_of_isRecord_of_neg m M X hnorm hm hX (Negative.neg_of_record m M X hnorm hm hX)

/-- **SFAIL-1** (l.444–445): if (S) fails, `R(t) ≤ C t^ρ`. -/
theorem envelope_le_rpow_of_not_condS (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : ¬ CondS X M) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → envelope X t ≤ C * t ^ rhoExp :=
  envelope_le_rpow_of_not_condS_of_neg m M X hnorm hm hX (Negative.neg_of_record m M X hnorm hm hX)
  hS

end FPPFluctuations.Slab
