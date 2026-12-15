/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Headline.Sequence

/-!
# Paper in whole square
-/

public section

noncomputable section
open C185Square C185Multi C185General C185Fine C185Interior C185Poisson C185CutScan Filter
open scoped NNReal Topology

namespace C185HeadlineReview

theorem fixed_pair_whole_square (P : Pair) (M : submatch P)
    {s : ℕ → ℝ} {B : ℝ≥0}
    (hs : ∀ N, 0 < s N) (h0 : Tendsto s atTop (𝓝 0))
    (hB : Tendsto (fun N : ℕ => (N : ℝ) * (s N)^2) atTop (𝓝 (B : ℝ))) :
    (∀ N (v : Bool),
      fiberPush (collared P) (fullMass N (P v).μ (s N)) = scanLaw P N v (s N)) ∧
    (∀ v : Bool, Tendsto (fun N =>
      tv (scanLaw P N v (s N)) (pois (shapeRate P B v))) atTop (𝓝 0)) ∧
    (∃ R : (N : ℕ) → (Labels P → ℕ) → C185Multi.Field N → ℝ,
      (∀ N, Rows (R N)) ∧
      Tendsto (fun N => max
        (tv (fullMass N (P false).μ (s N)) (runK (pois (shapeRate P B false)) (R N)))
        (tv (fullMass N (P true).μ (s N)) (runK (pois (shapeRate P B true)) (R N))))
        atTop (𝓝 0) ∧
      Tendsto (fun N => max
        (tv (fullMass N (P false).μ (s N)) (runK (scanLaw P N false (s N)) (R N)))
        (tv (fullMass N (P true).μ (s N)) (runK (scanLaw P N true (s N)) (R N))))
        atTop (𝓝 0)) ∧
    Tendsto (fun N => tv (fullMass N (P false).μ (s N)) (fullMass N (P true).μ (s N)))
      atTop (𝓝 (tv (pois (shapeRate P B false)) (pois (shapeRate P B true)))) := by
  exact C185Headline.whole_square_experiment P M hs h0 hB

end C185HeadlineReview
