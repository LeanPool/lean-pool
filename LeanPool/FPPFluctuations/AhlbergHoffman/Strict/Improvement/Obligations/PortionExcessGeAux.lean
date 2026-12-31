/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.MetricGraph.Walks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.IntegerPrimitive
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Positions

/-!
# Auxiliary lemmas for `portionExcess_ge`

The portion of a parametrized walk between two occurrence coordinates `u ≤ t` is a metric-graph
route between the two
walk points whose cost is `fractionalOccurrenceCost` (`exists_portionWalk`). Hence the metric
passage time between
the walk points is at most the portion cost (`passageTime_le_fractionalOccurrenceCost`), and the
negative part of the
forward excess is at most the pointwise deficit `μ(y - x) - T_metric(x, y)`
(`neg_forwardExcess_le`), because
`λ_n h ≤ μ` on every vector (`tilt_mul_le`).
-/

@[expose] public section

open Set
open scoped NNReal

namespace AhlbergHoffman.Strict.Improvement

/-- The primitive in the occurrence index of the edge weights along the walk `p` in the environment
`ω`.
-/
noncomputable def portionPrimitive (ω : Config) (p : ParametrizedWalk) : ℤ → ℝ :=
  Roads.integerPrimitive (fun k => (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ))

theorem portionPrimitive_succ_sub (ω : Config) (p : ParametrizedWalk) (k : ℤ) :
    portionPrimitive ω p (k + 1) - portionPrimitive ω p k =
      (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ) := by
  unfold portionPrimitive
  rw [Roads.integerPrimitive_add_one]
  ring

/-- The portion cost is the difference of the interpolated primitive at its two ends. -/
theorem fractionalOccurrenceCost_eq_primitive (ω : Config) (p : ParametrizedWalk) {a b : ℝ}
    (hab : a ≤ b) :
    fractionalOccurrenceCost ω p a b =
      Roads.interpolateSequence (portionPrimitive ω p) b -
        Roads.interpolateSequence (portionPrimitive ω p) a := by
  simpa only [portionPrimitive_succ_sub, fractionalOccurrenceCost] using
    Roads.sum_occurrenceOverlap_sub (portionPrimitive ω p) hab

/-- Portion costs add at an intermediate occurrence coordinate. -/
theorem fractionalOccurrenceCost_add (ω : Config) (p : ParametrizedWalk) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    fractionalOccurrenceCost ω p a b + fractionalOccurrenceCost ω p b c =
      fractionalOccurrenceCost ω p a c := by
  rw [fractionalOccurrenceCost_eq_primitive ω p hab, fractionalOccurrenceCost_eq_primitive ω p hbc,
    fractionalOccurrenceCost_eq_primitive ω p (hab.trans hbc)]
  ring

/-- Inside one edge occurrence the portion cost is the length of the parameter interval times the
edge weight.
-/
theorem fractionalOccurrenceCost_of_mem_Icc (ω : Config) (p : ParametrizedWalk) (k : ℤ) {u t : ℝ}
    (hu : u ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (hut : u ≤ t) :
    fractionalOccurrenceCost ω p u t =
      (t - u) * (ω ⟨s(p.val.1 k, p.val.1 (k + 1)), p.property.1 k⟩ : ℝ) := by
  rw [fractionalOccurrenceCost_eq_primitive ω p hut, Roads.interpolateSequence_on_interval _ k hu,
    Roads.interpolateSequence_on_interval _ k ht, ← portionPrimitive_succ_sub ω p k]
  ring

/-- Inside one edge occurrence the walk point is the affine interpolation of the two end vertices.
-/
theorem walkPoint_of_mem_Icc (p : ParametrizedWalk) (k : ℤ) {u : ℝ}
    (hu : u ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    walkPoint p u = (1 - (u - (k : ℝ))) • toPlane (p.val.1 k) +
        (u - (k : ℝ)) • toPlane (p.val.1 (k +
      1)) := by
  by_cases he : u = (k : ℝ) + 1
  · have h1 : walkPoint p u = toPlane (p.val.1 (k + 1)) := by
      have h := Roads.walkPoint_int p (k + 1)
      push_cast at h
      rw [he]
      exact h
    rw [h1, he]
    simp
  · have hf : ⌊u⌋ = k := Int.floor_eq_iff.2 ⟨hu.1, lt_of_le_of_ne hu.2 he⟩
    simp only [walkPoint, hf]

/-- Two points of the same edge occurrence are joined by a single step. -/
theorem exists_edgeWalk (ω : Config) (p : ParametrizedWalk) (k : ℤ) {u t : ℝ}
    (hu : u ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (ht : t ∈ Icc (k : ℝ) ((k : ℝ) + 1)) (hut : u ≤ t) :
    ∃ q : MetricGraphWalk (Roads.walkPointGraph p u) (Roads.walkPointGraph p t),
      (metricGraphWalkCost ω q : ℝ) = fractionalOccurrenceCost ω p u t := by
  let step : MetricGraphStep (Roads.walkPointGraph p u) (Roads.walkPointGraph p t) :=
    ⟨p.val.1 k, p.val.1 (k + 1), p.property.1 k, ⟨u - (k : ℝ), by linarith [hu.1],
        by linarith [hu.2]⟩,
      ⟨t - (k : ℝ), by linarith [ht.1], by linarith [ht.2]⟩, walkPoint_of_mem_Icc p k hu,
      walkPoint_of_mem_Icc p k ht⟩
  refine ⟨.cons step (.nil _), ?_⟩
  rw [fractionalOccurrenceCost_of_mem_Icc ω p k hu ht hut]
  simp only [metricGraphWalkCost, add_zero, metricGraphStepCost, step, NNReal.coe_mul, coe_nnNorm,
    Real.norm_eq_abs]
  rw [show t - (k : ℝ) - (u - (k : ℝ)) = t - u by ring, abs_of_nonneg (by linarith)]

theorem exists_portionWalk_aux (ω : Config) (p : ParametrizedWalk) (N : ℕ) :
    ∀ {u t : ℝ}, u ≤ t → t ≤ (⌊u⌋ : ℝ) + 1 + N →
      ∃ q : MetricGraphWalk (Roads.walkPointGraph p u) (Roads.walkPointGraph p t),
        (metricGraphWalkCost ω q : ℝ) = fractionalOccurrenceCost ω p u t := by
  have hu : ∀ u : ℝ, u ∈ Icc ((⌊u⌋ : ℤ) : ℝ) (((⌊u⌋ : ℤ) : ℝ) + 1) := fun u =>
    ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  induction N with
  | zero =>
    intro u t hut htN
    exact exists_edgeWalk ω p ⌊u⌋ (hu u) ⟨hut.trans' (Int.floor_le u), by simpa using htN⟩ hut
  | succ N ih =>
    intro u t hut htN
    by_cases h1 : t ≤ (⌊u⌋ : ℝ) + 1
    · exact exists_edgeWalk ω p ⌊u⌋ (hu u) ⟨hut.trans' (Int.floor_le u), h1⟩ hut
    · push Not at h1
      have hum : u ≤ ((⌊u⌋ + 1 : ℤ) : ℝ) := by
        push_cast
        exact (Int.lt_floor_add_one u).le
      have hmt : ((⌊u⌋ + 1 : ℤ) : ℝ) ≤ t := by
        push_cast
        exact h1.le
      obtain ⟨q₁, hq₁⟩ := exists_edgeWalk ω p ⌊u⌋ (hu u)
        ⟨by push_cast; linarith [Int.floor_le u, Int.lt_floor_add_one u],
          by push_cast; exact le_rfl⟩ hum
      obtain ⟨q₂, hq₂⟩ := ih (u := ((⌊u⌋ + 1 : ℤ) : ℝ)) (t := t) hmt (by
        rw [Int.floor_intCast]
        push_cast at htN ⊢
        linarith)
      refine ⟨MetricGraph.append q₁ q₂, ?_⟩
      rw [MetricGraph.walkCost_append, NNReal.coe_add, hq₁, hq₂,
        fractionalOccurrenceCost_add ω p hum hmt]

/-- The portion of a walk between occurrence coordinates `u ≤ t` is a metric-graph route between the
walk points
whose cost is the fractional occurrence cost. -/
theorem exists_portionWalk (ω : Config) (p : ParametrizedWalk) {u t : ℝ} (hut : u ≤ t) :
    ∃ q : MetricGraphWalk (Roads.walkPointGraph p u) (Roads.walkPointGraph p t),
      (metricGraphWalkCost ω q : ℝ) = fractionalOccurrenceCost ω p u t := by
  obtain ⟨N, hN⟩ := exists_nat_ge (t - (⌊u⌋ : ℝ) - 1)
  exact exists_portionWalk_aux ω p N hut (by linarith)

/-- The metric passage time between the walk points of a forward portion is at most its cost. -/
theorem passageTime_le_fractionalOccurrenceCost (ω : Config) (p : ParametrizedWalk) {u t : ℝ}
    (hut : u ≤ t) :
    (metricGraphPassageTime ω (Roads.walkPointGraph p u) (Roads.walkPointGraph p t) : ℝ) ≤
      fractionalOccurrenceCost ω p u t := by
  obtain ⟨q, hq⟩ := exists_portionWalk ω p hut
  rw [← hq]
  exact_mod_cast MetricGraph.passageTime_le_walkCost ω q

theorem tilt_nonneg (n : ℕ+) : 0 ≤ tilt n := by
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  have h2 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h1
  unfold tilt
  linarith

theorem tilt_le_one (n : ℕ+) : tilt n ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have h : 0 ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
  unfold tilt
  linarith

/-- The tilted supporting form is dominated by the norm: `λ_n h ≤ μ`. -/
theorem tilt_mul_le {μ : PlaneNorm} (f : FlatFace μ) (n : ℕ+) (z : Plane) :
    tilt n * f.h z ≤ μ.val z := by
  have h0 := tilt_nonneg n
  have h1 := tilt_le_one n
  have hz := f.dominated z
  have hμ : 0 ≤ μ.val z := apply_nonneg μ.val z
  by_cases hh : 0 ≤ f.h z
  · nlinarith
  · push Not at hh
    nlinarith

/-- The negative part of the forward excess of a portion is at most the pointwise deficit
`μ(y - x) - T_metric(x, y)` between the walk points of its ends. -/
theorem neg_forwardExcess_le {μ : PlaneNorm} (f : FlatFace μ) (n : ℕ+) (ω : Config)
    (p : ParametrizedWalk) {u u' : ℝ} (huu' : u ≤ u') :
    -forwardExcess f.h n ω p u u' ≤
      μ.val (walkPoint p u' - walkPoint p u) -
        (metricGraphPassageTime ω (Roads.walkPointGraph p u) (Roads.walkPointGraph p u') : ℝ) := by
  have h1 := passageTime_le_fractionalOccurrenceCost ω p huu'
  have h2 := tilt_mul_le f n (walkPoint p u' - walkPoint p u)
  unfold forwardExcess
  linarith

end AhlbergHoffman.Strict.Improvement
