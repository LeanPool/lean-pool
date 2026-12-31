/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Chunk.Corner
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Reduction

/-!
# The interface between the scale analysis and the exclusion of the corner

The exclusion of the corner uses the scale analysis only through one fixed scale `(s, L)` at which
the
block-event bound and the scale conditions hold. This is `GoodScaleStatement`: for an i.i.d.
atomless law
with shape norm `μ` and a direction `(1, b)`, `|b| ≤ 1`, with a corner `a₋ < a₊`, and for every
`η ∈ (0, (a₊ - a₋)/8]`, every `K` satisfying the choice of constants and every `q₀ > 0`, there are
scales
`s ≥ 2`, `L ≥ 1` satisfying the scale conditions at which every type (i) and every type (ii) block
event
has probability at most `q₀`.

* `aLeft_eq_aRight_of_goodScale`: the good-scale statement excludes the corner;
* `noCornerStatement_of_goodScale`: hence `NoCornerStatement`;
* `differentiableAt_of_goodScale`: hence the conclusion of `differentiableAt_shapeNorm`.

`GoodScaleStatement` follows from the deficient-path lemma, the definition of the
characteristic scale `L_k` and its record minima.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

/-- The constant `K = 100 (1 + |a₋| + |a₊|)`. -/
noncomputable def constK (aL aR : ℝ) : ℝ := 100 * (1 + |aL| + |aR|)

/-- **The good-scale statement** (the block-event bound and the scale conditions at one scale). -/
def GoodScaleStatement : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F],
    IsIIDWeights P F → (∀ x : ℝ≥0, F {x} = 0) → ∀ μ : PlaneNorm, IsShapeNorm P μ →
      ∀ b : ℝ, |b| ≤ 1 → aLeft μ.val b < aRight μ.val b →
        ∀ η : ℝ, 0 < η → η ≤ (aRight μ.val b - aLeft μ.val b) / 8 → η ≤ 1 →
          ∀ q₀ : ℝ≥0∞, 0 < q₀ →
            ∃ L s : ℕ, ChunkHyp (μ.val (dirVec b)) (aLeft μ.val b) (aRight μ.val b) b L s η
                (constK (aLeft μ.val b) (aRight μ.val b)) ∧
              ∀ p : ℤ × ℤ,
                P (pathEvent (famI (μ.val (dirVec b)) (aLeft μ.val b) (aRight μ.val b) b L s η p)) ≤
                    q₀ ∧
                  P (pathEvent (famII (μ.val (dirVec b)) b L s
                    (constK (aLeft μ.val b) (aRight μ.val b)) p)) ≤ q₀

theorem pathEvent_union (A B : Set (Finset Edge × ℝ)) :
    pathEvent (A ∪ B) = pathEvent A ∪ pathEvent B := by
  ext ω
  simp only [pathEvent, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, Or.inl hp, h⟩
    · exact ⟨p, Or.inr hp, h⟩

/-- **A good scale excludes the corner.** -/
theorem aLeft_eq_aRight_of_goodScale (hgood : GoodScaleStatement) {P : Measure Config}
    [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F)
    (hF : ∀ x, F {x} = 0) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {b : ℝ} (hb : |b| ≤ 1) :
    aLeft μ.val b = aRight μ.val b := by
  by_contra hne
  have hlt : aLeft μ.val b < aRight μ.val b := lt_of_le_of_ne (aLeft_le_aRight μ.val b) hne
  set η : ℝ := min 1 ((aRight μ.val b - aLeft μ.val b) / 8) with hη
  have hηpos : 0 < η := lt_min one_pos (by linarith)
  set q₀ : ℝ≥0∞ := (((1 / 392 : ℝ≥0) ^ 16 : ℝ≥0) : ℝ≥0∞) / 2 with hq₀
  have hq₀pos : 0 < q₀ := by
    rw [hq₀]
    exact ENNReal.div_pos (by simp) (by simp)
  obtain ⟨L, s, H, hA⟩ := hgood P F hP hF μ hμ b hb hlt η hηpos (min_le_right _ _)
    (min_le_left _ _) q₀ hq₀pos
  refine false_of_chunkHyp hP hF hμ H (q := 2 * q₀) ?_ fun p => ?_
  · rw [hq₀, ENNReal.mul_div_cancel (by simp) (by simp)]
  · rw [famBlock, pathEvent_union]
    calc P (pathEvent _ ∪ pathEvent _) ≤ P (pathEvent _) + P (pathEvent _) := measure_union_le _ _
      _ ≤ q₀ + q₀ := add_le_add (hA p).1 (hA p).2
      _ = 2 * q₀ := (two_mul q₀).symm

/-- The good-scale statement implies the corner exclusion for all laws. -/
theorem noCornerStatement_of_goodScale (hgood : GoodScaleStatement) : NoCornerStatement :=
  fun _ _ _ _ hP hF _ hμ _ hb => aLeft_eq_aRight_of_goodScale hgood hP hF hμ hb

/-- **Differentiability from a good scale**: the good-scale statement implies the conclusion of
`differentiableAt_shapeNorm`. -/
theorem differentiableAt_of_goodScale (hgood : GoodScaleStatement) (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (x : Plane) (hx : x ≠ 0) : DifferentiableAt ℝ μ.val x :=
  differentiableAt_of_noCornerStatement (noCornerStatement_of_goodScale hgood) P hP μ hμ x hx

end AhlbergHoffman.R413
