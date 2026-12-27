/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PlanetYWarp.Basic

/-!
# Warp plane geometry and angle bounds

Candidate only. No discovery claim.

A mean plane is carried here by its tilt vector: two rational
components `(x, y)` in degrees, with squared tilt `x*x + y*y`.
This is the small-angle chart of plane orientation; no
trigonometric function is evaluated and no spherical geometry
is claimed beyond the declared separation law stated as a
hypothesis where used. The module proves the chart's bounds
(each component is bounded by the squared tilt, the tilt is
rotation- and sign-invariant in the senses stated, rescaling
is quadratic), the declared reproduction enclosure against the
paper inputs of Siraj, Chyba and Tremaine (2025), the
separation enclosure between the reproduced warp plane and
the invariable plane, bootstrap interval arithmetic, and the
estimator-choice gap between the von Mises estimator and naive
orbit-normal averaging. Declared numbers are inputs from the
2026-12-26 record; the geometry proved is about the chart and
the enclosures, not about the sky.
-/

namespace LeanPool.PlanetYWarp

public section

/-- Squared tilt of a mean plane in the small-angle chart,
degrees squared. -/
@[expose] def tiltSq (x y : Rat) : Rat := x * x + y * y

theorem tiltSq_nonneg (x y : Rat) : 0 ≤ tiltSq x y := by
  unfold tiltSq
  have h1 : 0 ≤ x * x := by
    by_cases hx : 0 ≤ x
    · exact Rat.mul_nonneg hx hx
    · have h := Rat.mul_nonneg (show (0:Rat) ≤ -x by grind)
        (show (0:Rat) ≤ -x by grind)
      grind
  have h2 : 0 ≤ y * y := by
    by_cases hy : 0 ≤ y
    · exact Rat.mul_nonneg hy hy
    · have h := Rat.mul_nonneg (show (0:Rat) ≤ -y by grind)
        (show (0:Rat) ≤ -y by grind)
      grind
  grind

theorem tiltSq_eq_zero_iff {x y : Rat} :
    tiltSq x y = 0 ↔ x = 0 ∧ y = 0 := by
  unfold tiltSq
  have h1 : 0 ≤ x * x := by
    by_cases hx : 0 ≤ x
    · exact Rat.mul_nonneg hx hx
    · have h := Rat.mul_nonneg (show (0:Rat) ≤ -x by grind)
        (show (0:Rat) ≤ -x by grind)
      grind
  have h2 : 0 ≤ y * y := by
    by_cases hy : 0 ≤ y
    · exact Rat.mul_nonneg hy hy
    · have h := Rat.mul_nonneg (show (0:Rat) ≤ -y by grind)
        (show (0:Rat) ≤ -y by grind)
      grind
  constructor
  · intro h
    constructor
    · by_cases hx : x = 0
      · exact hx
      · exfalso
        have hpos : 0 < x * x := by
          by_cases hxp : 0 < x
          · exact Rat.mul_pos hxp hxp
          · have hxn : x < 0 := by grind
            have h3 := Rat.mul_pos (show (0:Rat) < -x by grind)
              (show (0:Rat) < -x by grind)
            grind
        grind
    · by_cases hy : y = 0
      · exact hy
      · exfalso
        have hpos : 0 < y * y := by
          by_cases hyp : 0 < y
          · exact Rat.mul_pos hyp hyp
          · have hyn : y < 0 := by grind
            have h3 := Rat.mul_pos (show (0:Rat) < -y by grind)
              (show (0:Rat) < -y by grind)
            grind
        grind
  · intro h; rw [h.1, h.2]; grind

theorem component_sq_le_tiltSq (x y : Rat) :
    x * x ≤ tiltSq x y ∧ y * y ≤ tiltSq x y := by
  unfold tiltSq
  have h1 : 0 ≤ x * x := by
    by_cases hx : 0 ≤ x
    · exact Rat.mul_nonneg hx hx
    · have h := Rat.mul_nonneg (show (0:Rat) ≤ -x by grind)
        (show (0:Rat) ≤ -x by grind)
      grind
  have h2 : 0 ≤ y * y := by
    by_cases hy : 0 ≤ y
    · exact Rat.mul_nonneg hy hy
    · have h := Rat.mul_nonneg (show (0:Rat) ≤ -y by grind)
        (show (0:Rat) ≤ -y by grind)
      grind
  constructor <;> grind

theorem tiltSq_swap (x y : Rat) : tiltSq x y = tiltSq y x := by
  unfold tiltSq; grind

theorem tiltSq_neg (x y : Rat) :
    tiltSq (-x) (-y) = tiltSq x y := by
  unfold tiltSq; grind

theorem tiltSq_neg_left (x y : Rat) :
    tiltSq (-x) y = tiltSq x y := by
  unfold tiltSq; grind

/-- Quarter-turn invariance of the tilt chart: rotating the
tilt vector by ninety degrees preserves squared tilt. Node
direction is chart data; tilt magnitude is not. -/
theorem tiltSq_quarter_turn (x y : Rat) :
    tiltSq (-y) x = tiltSq x y := by
  unfold tiltSq; grind

theorem tiltSq_scale (s x y : Rat) :
    tiltSq (s * x) (s * y) = (s * s) * tiltSq x y := by
  unfold tiltSq; grind

theorem tiltSq_add_le {x y x' y' : Rat}
    (hx : absRat x ≤ absRat x') (hy : absRat y ≤ absRat y') :
    tiltSq x y ≤ tiltSq x' y' := by
  unfold tiltSq
  have h1 : x * x ≤ x' * x' := by
    have h := sq_mono (absRat_nonneg x) hx
    have e1 : absRat x * absRat x = x * x := by
      unfold absRat; split <;> grind
    have e2 : absRat x' * absRat x' = x' * x' := by
      unfold absRat; split <;> grind
    grind
  have h2 : y * y ≤ y' * y' := by
    have h := sq_mono (absRat_nonneg y) hy
    have e1 : absRat y * absRat y = y * y := by
      unfold absRat; split <;> grind
    have e2 : absRat y' * absRat y' = y' * y' := by
      unfold absRat; split <;> grind
    grind
  grind

/-- Parallelogram identity for tilt vectors: the chart is a
genuine quadratic form, so warp-plus-reference and
warp-minus-reference tilts trade off exactly. -/
theorem tiltSq_parallelogram (x y x' y' : Rat) :
    tiltSq (x + x') (y + y') + tiltSq (x - x') (y - y')
      = 2 * tiltSq x y + 2 * tiltSq x' y' := by
  unfold tiltSq; grind

/-- Difference of squared tilts factors through the sum:
small inclination differences at large tilt move squared tilt
more than the same differences near the reference plane. -/
theorem tiltSq_axis_diff (a b : Rat) :
    tiltSq a 0 - tiltSq b 0 = (a - b) * (a + b) := by
  unfold tiltSq; grind

/-! ## Declared reproduction enclosure

Exact statements about the declared inputs. They say the
reproduction landed where the record says it landed, inside
explicit enclosures around the paper's declared values; they
do not say the warp is real. -/

theorem repro_incl_enclosure :
    InInterval 13 14 reproIncl80400
      ∧ absRat (reproIncl80400 - paperWarpIncl) < 2
      ∧ paperWarpIncl - reproIncl80400 = 172 / 100 := by
  unfold reproIncl80400 paperWarpIncl InInterval absRat
  refine ⟨⟨by grind, by grind⟩, by split <;> grind, by grind⟩

theorem repro_node_enclosure :
    InInterval 117 119 reproNode80400
      ∧ absRat (reproNode80400 - paperWarpNode) < 3
      ∧ paperWarpNode - reproNode80400 = 206 / 100 := by
  unfold reproNode80400 paperWarpNode InInterval absRat
  refine ⟨⟨by grind, by grind⟩, by split <;> grind, by grind⟩

theorem repro_sigma_enclosure :
    InInterval (27 / 10) (28 / 10) reproSigma80400
      ∧ absRat (reproSigma80400 - paperSigma80400) < 1 / 20
      ∧ paperSigma80400 - reproSigma80400 = 26 / 1000 := by
  unfold reproSigma80400 paperSigma80400 InInterval absRat
  refine ⟨⟨by grind, by grind⟩, by split <;> grind, by grind⟩

theorem repro_bins_consistent :
    reproN80200 + reproN200400 = reproN80400
      ∧ absRat (reproIncl80200 - reproIncl200400) < 1
      ∧ absRat (reproNode80200 - reproNode200400) < 11
      ∧ reproSigma200400 < reproSigma80200
      ∧ reproSigma80200 < reproSigma80400 := by
  unfold reproN80200 reproN200400 reproN80400 reproIncl80200
    reproIncl200400 reproNode80200 reproNode200400
    reproSigma200400 reproSigma80200 reproSigma80400 absRat
  refine ⟨by grind, by split <;> grind, by split <;> grind,
    by grind, by grind⟩

theorem repro_above_invariable :
    invariableIncl < reproIncl80400
      ∧ 8 * invariableIncl < reproIncl80400
      ∧ reproIncl80400 - invariableIncl = 1168 / 100
      ∧ nodeDistance reproNode80400 invariableNode < 11 := by
  unfold invariableIncl reproIncl80400 reproNode80400
    invariableNode nodeDistance absRat
  refine ⟨by grind, by grind, by grind, by split <;> split <;> grind⟩

/-- Separation enclosure under the declared spherical
triangle law, stated as a hypothesis: if the angular
separation `sep` between two planes of inclinations `i` and
`j` satisfies the triangle bounds, then for the reproduced
warp against the invariable plane the separation is enclosed
in `[11.68, 14.88]` degrees. The law is the hypothesis; the
enclosure arithmetic is proved. -/
theorem separation_enclosure {sep : Rat}
    (hlo : absRat (reproIncl80400 - invariableIncl) ≤ sep)
    (hhi : sep ≤ reproIncl80400 + invariableIncl) :
    InInterval (1168 / 100) (1488 / 100) sep := by
  unfold reproIncl80400 invariableIncl absRat InInterval at *
  split at hlo
  · constructor <;> grind
  · constructor <;> grind

theorem bootstrap_interval_arithmetic :
    bootstrapInclLo < bootstrapMedianIncl
      ∧ bootstrapMedianIncl < bootstrapInclHi
      ∧ bootstrapInclHi - bootstrapInclLo = 634 / 100
      ∧ InInterval bootstrapInclLo bootstrapInclHi reproIncl80400
      ∧ 10 < bootstrapInclLo := by
  unfold bootstrapInclLo bootstrapMedianIncl bootstrapInclHi
    reproIncl80400 InInterval
  refine ⟨by grind, by grind, by grind, ⟨by grind, by grind⟩,
    by grind⟩

/-- Estimator-choice gap: naive orbit-normal averaging reads
less than fifty-one percent of the von Mises estimator's warp
inclination on the same declared sample, and its node is more
than nineteen degrees away. Estimator choice is load-bearing,
exactly as the source paper warned. -/
theorem estimator_choice_gap :
    naiveIncl80400 < reproIncl80400
      ∧ reproIncl80400 - naiveIncl80400 = 651 / 100
      ∧ 2 * naiveIncl80400 > reproIncl80400
      ∧ naiveIncl80400 / reproIncl80400 < 51 / 100
      ∧ 19 < nodeDistance naiveNode80400 reproNode80400 := by
  unfold naiveIncl80400 reproIncl80400 naiveNode80400
    reproNode80400 nodeDistance absRat
  refine ⟨by grind, by grind, by grind, by grind,
    by split <;> split <;> grind⟩

theorem planet_y_window_arithmetic :
    planetYMassLo < planetYMassHi
      ∧ planetYMassHi / planetYMassLo = 50 / 3
      ∧ planetYDistHi = 2 * planetYDistLo
      ∧ planetYInclFloor < reproIncl80400
      ∧ invariableIncl < planetYInclFloor := by
  unfold planetYMassLo planetYMassHi planetYDistHi
    planetYDistLo planetYInclFloor reproIncl80400 invariableIncl
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- Main: the declared reproduction sits inside explicit
enclosures around the paper's declared warp, above the
invariable plane, with bootstrap interval and estimator gap
quantified. Candidate only: enclosures around declared
inputs, not a detection. -/
theorem warp_reproduction_enclosure :
    InInterval 13 14 reproIncl80400
      ∧ absRat (reproIncl80400 - paperWarpIncl) < 2
      ∧ InInterval 117 119 reproNode80400
      ∧ absRat (reproNode80400 - paperWarpNode) < 3
      ∧ absRat (reproSigma80400 - paperSigma80400) < 1 / 20
      ∧ reproN80200 + reproN200400 = reproN80400
      ∧ invariableIncl < reproIncl80400
      ∧ InInterval bootstrapInclLo bootstrapInclHi reproIncl80400
      ∧ naiveIncl80400 / reproIncl80400 < 51 / 100 := by
  exact ⟨repro_incl_enclosure.1, repro_incl_enclosure.2.1,
    repro_node_enclosure.1, repro_node_enclosure.2.1,
    repro_sigma_enclosure.2.1, repro_bins_consistent.1,
    repro_above_invariable.1,
    bootstrap_interval_arithmetic.2.2.2.1,
    estimator_choice_gap.2.2.2.1⟩

/-- Main: tilt-chart geometry. Squared tilt is non-negative,
vanishes only at the reference plane, bounds each component,
is invariant under quarter-turn and sign flip, scales
quadratically, and satisfies the parallelogram identity; and
the warp-versus-invariable separation is enclosed under the
declared triangle law. -/
theorem warp_geometry_bounds {sep : Rat}
    (hlo : absRat (reproIncl80400 - invariableIncl) ≤ sep)
    (hhi : sep ≤ reproIncl80400 + invariableIncl) :
    (∀ x y : Rat, 0 ≤ tiltSq x y)
      ∧ (∀ x y : Rat, tiltSq x y = 0 ↔ x = 0 ∧ y = 0)
      ∧ (∀ x y : Rat, x * x ≤ tiltSq x y ∧ y * y ≤ tiltSq x y)
      ∧ (∀ x y : Rat, tiltSq (-y) x = tiltSq x y)
      ∧ (∀ s x y : Rat, tiltSq (s * x) (s * y)
          = (s * s) * tiltSq x y)
      ∧ (∀ x y x' y' : Rat,
          tiltSq (x + x') (y + y') + tiltSq (x - x') (y - y')
            = 2 * tiltSq x y + 2 * tiltSq x' y')
      ∧ InInterval (1168 / 100) (1488 / 100) sep := by
  exact ⟨tiltSq_nonneg, fun x y => tiltSq_eq_zero_iff,
    component_sq_le_tiltSq, tiltSq_quarter_turn, tiltSq_scale,
    tiltSq_parallelogram, separation_enclosure hlo hhi⟩

end

end LeanPool.PlanetYWarp
