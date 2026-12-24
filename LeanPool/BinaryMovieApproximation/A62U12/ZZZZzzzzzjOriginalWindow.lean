/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzziActualTiming

/-! Supports the binary-movie formalization, beginning with `original_native_window`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal

open A62U12.Family A62U12.Bridge A62U12.Accuracy
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (C
    : Rival X) (b : X → Bool)
/-- Exact ordinary-window mass for any sufficiently long left and right
rays, without a first-flip or independent timing assumption. -/
theorem original_native_window (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (k : ℕ) {u v z L R l r : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z) (hl : 0 ≤ l) (hr : l ≤ r) (left : reach k v z ≤ L)
    (right : u + r + reach k v z ≤ R) :
    (P.map (readWindow b (-L) (L + R) ∘ Subtype.val)) (windowTest k u v z L R (times l r)) =
      ENNReal.ofReal (nativeBin C b k u v z hu hv hz l r) := by
  have hv0 : 0 ≤ v := hu.trans hv
  have hl0 : 0 ≤ reach k v z := by unfold reach; positivity
  have hr0 : 0 ≤ r := hl.trans hr
  exact
    canonical_window C b P law k u v z L R l r hu hv hz (hl0.trans left) (by linarith) hl hr
      (native_past_timing C b P law k hu hv hz left)
      (native_future_timing C b P law k hu hv hz hl hr right)
/-- The observed W-window lower bound pays the actual log peak. No uniform
upper bound on the peak is deduced here from closeness of movies. -/
theorem original_window_price (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (k c hc u v z s Λ) (hu : 0 < u)
    (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c)
    (hs : 0 < s) (hsw : s < Real.log 2) (hl : 2 * s ≤ hi c) (hΛ : 1 ≤ Λ)
    (peak : ∀ x, exits C x ≤ Λ) (o : X) (ho : b o = false) (i : Inside b) :
    let L := reach k v z;
    let R := outerR k u v z c;
    let m := perGuard k u v z c
    eventTV ((idealFilm k c hc).map (readWindow id (-L) (L + R)))
          (P.map (readWindow b (-L) (L + R) ∘ Subtype.val)) ≤
        ENNReal.ofReal (u * m * s / 16) →
      (hi c) ^ 2 * m / (2 * s) - (2 / u) * (1 + Real.log Λ) - 3 ≤ dissipation C := by
  intro L R m tv
  exact
    canonical_price C b P law k c hc u v z s Λ hu hv hcut hz hshort hs hsw hl hΛ peak o ho i
      tv (native_past_timing C b P law k hu.le hv.le hz.le le_rfl)
      (native_future_timing C b P law k hu.le hv.le hz.le (by linarith) (by linarith)
        (by dsimp [R, outerR]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]))
      (native_future_timing C b P law k hu.le hv.le hz.le (by linarith) (by linarith)
        (by dsimp [R, outerR]; linarith))
/-- Capped inverse law on exactly the original measured W-window. The
cap and the explicit smallness condition are retained. -/
theorem original_window_inverse (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
    (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val)) (k c hc u v z s K) (hu : 0 < u)
    (hv : u < v) (hcut : v ≤ threshold (2 ^ (k + 1)) 1) (hz : 0 < z) (hshort : z ≤ lo c)
    (hs : 0 < s) (hsw : s < Real.log 2) (hl : 2 * s ≤ hi c) (hs1 : s ≤ 1) (hK : 1 ≤ K)
    (peak : ∀ x, exits C x ≤ K / s ^ 2) (o : X) (ho : b o = false) (i : Inside b) :
    let L := reach k v z;
    let R := outerR k u v z c;
    let m := perGuard k u v z c
    eventTV ((idealFilm k c hc).map (readWindow id (-L) (L + R)))
          (P.map (readWindow b (-L) (L + R) ∘ Subtype.val)) ≤
        ENNReal.ofReal (u * m * s / 16) →
      6 * (3 + (2 / u) * (2 + Real.log K)) * Real.sqrt s ≤ (hi c) ^ 2 * m / 2 →
        (hi c) ^ 2 * m / (4 * s) ≤ dissipation C := by
  intro L R m tv small
  exact
    canonical_inverse C b P law k c hc u v z s K hu hv hcut hz hshort hs hsw hl hs1 hK peak o
      ho i tv (native_past_timing C b P law k hu.le hv.le hz.le le_rfl)
      (native_future_timing C b P law k hu.le hv.le hz.le (by linarith) (by linarith)
        (by dsimp [R, outerR]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]))
      (native_future_timing C b P law k hu.le hv.le hz.le (by linarith) (by linarith)
        (by dsimp [R, outerR]; linarith))
      small

end A62U12.Ideal
