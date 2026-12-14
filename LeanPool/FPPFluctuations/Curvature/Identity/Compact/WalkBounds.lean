/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Linear
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine the normalized linear tests to control heights, segment costs and motion. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The linear joined tests give compactness and both lower bounds without the cut-cost tests. -/
theorem compact_walk_bounds_of_tests
    {μ : PtNorm 1} {t r H c u ε T K B : ℝ} {o : Vertex 1} {L : ℕ} {a b : ℤ}
    {ω : Config 1} {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (hL : 1 ≤ L) (hr : 0 < r) (hLr : (L : ℝ) ≤ r) (hH : 1 ≤ H)
    (hc : 0 < c) (hT : 0 ≤ T) (hK : 0 < K) (hB : 0 ≤ B)
    (hwindow : ((b : ℝ) - a) * L ≤ H * r)
    (htest : TestsWithError μ t L a b (H * r) c u ε E ω)
    (hqpos : ∀ l : ℝ, 1 ≤ l → 0 < scaleR μ l t)
    (hqup : ∀ l : ℝ, 1 ≤ l → l ≤ H * r →
      scaleR μ l t ≤ K * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t)
    (hErr : ∀ M l : ℝ, 0 ≤ M → (L : ℝ) ≤ l → l ≤ H * r → ∀ x y : Vertex 1,
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
      E l x y ≤ T * (1 + M) ^ (1 / 2 : ℝ) * (l / r) ^ (1 / 20 : ℝ) * scaleR μ r t) :
    let Q := scaleR μ r t
    let Y := scaledY μ t o r
    let X := scaledU o r
    let C₀ := c / (K * H ^ (1 / 10 : ℝ))
    let D := T * H ^ (1 / 20 : ℝ)
    let M := 1 + 2 * (B + B / C₀) + (2 * D / C₀) ^ 2
    let D' := D * (1 + M) ^ (1 / 2 : ℝ)
    let A := B + 2 * D'
    let V := K * (2 : ℝ) ^ (3 / 20 : ℝ) * (A + D') / c
    let S := T * (1 + B) ^ (1 / 2 : ℝ)
    (∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y), IsLayeredWalk L a b π →
      |Y x| ≤ B → |Y y| ≤ B → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * Q →
        (∀ z ∈ π.support, |Y z| ≤ M) ∧
        (∀ i j : ℕ, i ≤ j → |segmentReduced μ t ω π i j| ≤ A * Q) ∧
        (∀ i j : ℕ, ∀ v : ℝ, v ≤ 1 → |X (π.getVert j) - X (π.getVert i)| ≤ v →
          |Y (π.getVert j) - Y (π.getVert i)| ≤ V * (v + L / r) ^ (1 / 20 : ℝ))) ∧
    (∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y), IsLayeredWalk L a b π →
      |Y x| ≤ B → |Y y| ≤ B →
        -(S * H ^ (1 / 20 : ℝ) * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
        ∀ v : ℝ, |X y - X x| ≤ v →
          -(S * (2 : ℝ) ^ (1 / 20 : ℝ) * (v + L / r) ^ (1 / 20 : ℝ) * Q) ≤
            reducedCost μ t (deriv (slopeCost μ) t) ω π) := by
  dsimp only
  let Q := scaleR μ r t
  let Y := scaledY μ t o r
  let X := scaledU o r
  let C₀ := c / (K * H ^ (1 / 10 : ℝ))
  let D := T * H ^ (1 / 20 : ℝ)
  let M := 1 + 2 * (B + B / C₀) + (2 * D / C₀) ^ 2
  let D' := D * (1 + M) ^ (1 / 2 : ℝ)
  let A := B + 2 * D'
  let V := K * (2 : ℝ) ^ (3 / 20 : ℝ) * (A + D') / c
  let S := T * (1 + B) ^ (1 / 2 : ℝ)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hQr : 0 < Q := hqpos r (hL₁.trans hLr)
  have hH' : 0 < H := by linarith
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hD' : 0 ≤ D' := by dsimp [D', D]; positivity
  have hlin {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b π)
      (m : ℝ) (hm : 0 ≤ m) (hx : |Y x| ≤ m) (hy : |Y y| ≤ m) :=
    compact_walk_linear_at_used_length (o := o) hL hr hH' hc
      (show 0 ≤ T * (1 + m) ^ (1 / 2 : ℝ) by positivity) hK hwindow htest hqpos hQr hqup
      π hp (fun l hl hl' => hErr m l hm hl hl' x y hx hy)
  have hunif {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b π)
      (m : ℝ) (hm : 0 ≤ m) (hx : |Y x| ≤ m) (hy : |Y y| ≤ m) :
      C₀ * |Y y - Y x| - D * (1 + m) ^ (1 / 2 : ℝ) ≤
        reducedCost μ t (deriv (slopeCost μ) t) ω π / Q := by
    obtain ⟨d, hd, hdH, _, hn, hh⟩ := hlin π hp m hm hx hy
    have hu := compact_linear_uniform (by positivity : 0 ≤ T * (1 + m) ^ (1 / 2 : ℝ))
      hK hd hdH hn hh
    dsimp [D]
    convert hu using 1
    ring
  have hlower {x y : Vertex 1} (π : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b π)
      (m : ℝ) (hm : 0 ≤ m) (hx : |Y x| ≤ m) (hy : |Y y| ≤ m) :
      -(D * (1 + m) ^ (1 / 2 : ℝ) * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π := by
    rw [← neg_mul]
    apply (le_div_iff₀ hQr).mp
    linarith only [hunif π hp m hm hx hy, mul_nonneg hC₀.le (abs_nonneg (Y y - Y x))]
  constructor
  · intro x y π hp hx hy hcost
    have hheight : ∀ z ∈ π.support, |Y z| ≤ M :=
      compact_walk_height hQr hC₀ hunif π hp hx hcost
    have hseg (i j : ℕ) (hij : i ≤ j) :
        |segmentReduced μ t ω π i j| ≤ A * Q :=
      compact_segment_bound hQr hB hD'
        (fun p hh hx' hy' => hlower p hh M hM hx' hy') π hp hheight hcost hij
    have hmotion (i j : ℕ) (hij : i ≤ j) (v : ℝ) (hv : v ≤ 1)
        (hgap : |X (π.getVert j) - X (π.getVert i)| ≤ v) :
        |Y (π.getVert j) - Y (π.getVert i)| ≤ V * (v + L / r) ^ (1 / 20 : ℝ) := by
      let p := (π.drop i).take (j - i)
      have hend : (π.drop i).getVert (j - i) = π.getVert j := by
        rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
      have hY₁ := hheight _ (π.getVert_mem_support i)
      have hY₂ : |Y ((π.drop i).getVert (j - i))| ≤ M := hend ▸
        hheight _ (π.getVert_mem_support j)
      obtain ⟨d, hd, hdH, hdgap, hn, hh⟩ :=
        hlin p (compact_layered_take_drop π hp i (j - i)) M hM hY₁ hY₂
      conv at hdgap => rhs; rw [hend]
      conv at hh => lhs; rw [hend]
      have hA : reducedCost μ t (deriv (slopeCost μ) t) ω p / Q ≤ A := by
        apply (div_le_iff₀ hQr).mpr
        rw [← compact_segmentReduced_eq μ t ω π hij]
        exact (le_abs_self _).trans (hseg i j hij)
      have hh' := compact_linear_motion hc hK (show 0 ≤ T * (1 + M) ^ (1 / 2 : ℝ) by positivity)
        hd hdH (div_pos (zero_lt_one.trans_le hL₁) hr) ((abs_nonneg _).trans hgap) hv
        ((div_le_one hr).mpr hLr)
        (hdgap.trans (by rw [mul_div_assoc]; exact add_le_add hgap le_rfl)) hA hn hh
      dsimp [V, D', D]
      convert hh' using 1
      ring
    refine ⟨hheight, hseg, fun i j v hv hgap => ?_⟩
    rcases le_total i j with hij | hji
    · exact hmotion i j hij v hv hgap
    · rw [abs_sub_comm] at hgap ⊢
      exact hmotion j i hji v hv hgap
  · intro x y π hp hx hy
    constructor
    · have hh := hlower π hp B hB hx hy
      convert hh using 1
      dsimp [S, D, Q]
      ring
    · intro v hv
      obtain ⟨d, hd, _, hdgap, hn, _⟩ := hlin π hp B hB hx hy
      have hlength : d ≤ 2 * (v + L / r) := by
        rw [mul_div_assoc] at hdgap
        linarith only [hdgap, hv, (abs_nonneg (X y - X x)).trans hv]
      have hpow := Real.rpow_le_rpow hd.le hlength (show 0 ≤ (1 / 20 : ℝ) by norm_num)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [hd, hlength])] at hpow
      rw [← neg_mul]
      apply (le_div_iff₀ hQr).mp
      linarith only [hn, mul_le_mul_of_nonneg_left hpow (show 0 ≤ S by dsimp [S]; positivity)]

end FPPCurvature
