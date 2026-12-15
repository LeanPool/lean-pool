/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Physical.Peak
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Ordered four-site words

Permutation and probability identities for four iid sites under the fixed material law.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace C185Physical

/-- Choose the peak, its neighbor and an ordering of the remaining two vertices
    in a genuine four-coordinate iid product. -/
private theorem rearrange (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : Fin 4) (j : Fin 3)
    (f : (ℝ × ℝ) → (ℝ × ℝ)) (hf : MeasurePreserving f (μ.prod μ) (μ.prod μ)) :
    MeasurePreserving
      (fun x : Fin 4 → ℝ => (x i, x (i.succAbove j),
        f (x (i.succAbove (j.succAbove 0)), x (i.succAbove (j.succAbove 1)))))
      (Measure.pi fun _ : Fin 4 => μ) (quadLaw μ) := by
  let h₄ := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) i
  let h₃ := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) j
  let h₂ := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  exact (((MeasurePreserving.id μ).prod (((MeasurePreserving.id μ).prod
    (hf.comp h₂)).comp h₃)).comp h₄)

/-- A strict positive word: true denotes a left low (the manuscript's >), false a right low. -/
def letter (s : ℝ) (orientation : Bool) (left right : ℝ) : Prop :=
  if orientation then left < s*right else right < s*left

/-- The event that the three successive comparisons on four heights have orientations `a`, `b`,
and `d`. -/
def word3 (s : ℝ) (a b d : Bool) : Set (Fin 4 → ℝ) :=
  {x | letter s a (x 0) (x 1) ∧ letter s b (x 1) (x 2) ∧ letter s d (x 2) (x 3)}

/-- The mass of the specified three-edge word under the four-fold iid material law. -/
def wordMass (μ : Measure ℝ) (s : ℝ) (a b d : Bool) : ℝ :=
  (Measure.pi fun _ : Fin 4 => μ).real (word3 s a b d)

/-- The order-three slack-word coefficient, half the second moment times the squared tail slope. -/
def leading3 (μ : Measure ℝ) (c : ℝ) : ℝ := c^2*(∫ y, y^2 ∂μ)/2
/-- The order-four critical-word coefficient, half the third moment times the cubed tail slope. -/
def leading4 (μ : Measure ℝ) (c : ℝ) : ℝ := c^3*(∫ y, y^3 ∂μ)/2

/-- The actual two reflected exceptional three-edge words and their critical companion
    on four ordered iid heights. No word-level rates are hypotheses. -/
theorem three_word_rates {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {c r s : ℝ} (H : LinearTail μ c r) (hs : 0 < s) (hs1 : s ≤ 1) (hsr : s ≤ r) :
    wordMass μ s false false true = leading3 μ c*s^3 - leading4 μ c*s^4/3 ∧
    wordMass μ s false true true = leading3 μ c*s^3 - leading4 μ c*s^4/3 ∧
    wordMass μ s true true false = leading4 μ c*s^4 := by
  have h := product_cylinders H hs hs1 hsr
  have h₀ := (rearrange μ 0 0 id (MeasurePreserving.id _)).measureReal_preimage
    (measurable_slack s).nullMeasurableSet
  have h₁ := (rearrange μ 3 2 Prod.swap (Measure.measurePreserving_swap)).measureReal_preimage
    (measurable_slack s).nullMeasurableSet
  have h₂ := (rearrange μ 2 1 id (MeasurePreserving.id _)).measureReal_preimage
    (measurable_critical s).nullMeasurableSet
  change wordMass μ s false false true = _ at h₀
  have hswap : (fun x : Fin 4 → ℝ => (x 3, x 2, x 1, x 0)) ⁻¹' slackEvent s =
      word3 s false true true := by
    ext x
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    simp [letter]
    tauto
  change (Measure.pi fun _ : Fin 4 => μ).real
    ((fun x : Fin 4 → ℝ => (x 3, x 2, x 1, x 0)) ⁻¹' slackEvent s) = _ at h₁
  rw [hswap] at h₁
  have hcrit : (fun x : Fin 4 → ℝ => (x 2, x 1, x 0, x 3)) ⁻¹' criticalEvent s =
      word3 s true true false := by
    ext x
    simp [word3, criticalEvent, criticalSection, letter]
    tauto
  change (Measure.pi fun _ : Fin 4 => μ).real
    ((fun x : Fin 4 → ℝ => (x 2, x 1, x 0, x 3)) ⁻¹' criticalEvent s) = _ at h₂
  rw [hcrit] at h₂
  change wordMass μ s false true true = _ at h₁
  change wordMass μ s true true false = _ at h₂
  rw [h₀, h₁, h₂, h.1, h.2]
  unfold leading3 leading4
  constructor
  · ring
  constructor <;> ring

/-- Matching the cost-three coefficient does not suppress the order-four correction.
    It is exactly minus one third of the critical companion's physical mass difference. -/
theorem matched_slack_difference {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {c d r t s : ℝ} (H : LinearTail μ c r)
    (K : LinearTail ν d t) (hs : 0 < s) (hs1 : s ≤ 1) (hr : s ≤ r) (ht : s ≤ t)
    (hmatch : leading3 μ c = leading3 ν d) :
    (wordMass μ s false false true - wordMass ν s false false true) =
      -(wordMass μ s true true false - wordMass ν s true true false)/3 := by
  have h := three_word_rates H hs hs1 hr
  have k := three_word_rates K hs hs1 ht
  rw [h.1, k.1, h.2.2, k.2.2, hmatch]
  ring
end C185Physical
