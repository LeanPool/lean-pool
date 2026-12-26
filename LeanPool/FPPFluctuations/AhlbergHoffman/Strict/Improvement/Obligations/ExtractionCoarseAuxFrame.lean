/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks

/-!
# Helpers for `extraction_coarse`: the two face endpoints are independent and the frame is close to
the identity

* `flat_det`: `f.a, f.b` are linearly independent (their determinant is nonzero).
* `frame_cramer`: Cramer's rule for the frame coordinates in the basis `(frameV g, frameW g)`.
* `frame_close`: if `frameV g, frameW g` are close to `e, e'` (independent), the frame coordinates
of `e, e'` are close to
  `(1, 0)` and `(0, 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The supporting form is `1` at the endpoint `a` of the flat face. -/
theorem flat_h_a (μ : PlaneNorm) (f : FlatFace μ) : f.h f.a = 1 := by
  have : f.a ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
    rw [f.contact_eq]; exact left_mem_segment ℝ _ _
  exact this.2

/-- The supporting form is `1` at the endpoint `b` of the flat face. -/
theorem flat_h_b (μ : PlaneNorm) (f : FlatFace μ) : f.h f.b = 1 := by
  have : f.b ∈ {x : Plane | μ.val x ≤ 1 ∧ f.h x = 1} := by
    rw [f.contact_eq]; exact right_mem_segment ℝ _ _
  exact this.2

/-- The endpoints of a flat face are linearly independent. -/
theorem flat_det (μ : PlaneNorm) (f : FlatFace μ) : f.a 0 * f.b 1 - f.a 1 * f.b 0 ≠ 0 := by
  intro hdet
  have ha := flat_h_a μ f
  have hb := flat_h_b μ f
  have hc : f.h (f.b - f.a) = 0 := by rw [map_sub, ha, hb]; ring
  have key : ∀ t : ℝ, f.b - f.a = t • f.a → False := by
    intro t ht
    have h2 : f.h (f.b - f.a) = t * f.h f.a := by rw [ht, map_smul, smul_eq_mul]
    rw [hc, ha] at h2
    have ht0 : t = 0 := by linarith
    rw [ht0, zero_smul] at ht
    exact f.a_ne_b (sub_eq_zero.mp ht).symm
  by_cases h0 : f.a 0 = 0
  · by_cases h1 : f.a 1 = 0
    · have hz : f.a = 0 := PiLp.ext (fun i => by fin_cases i <;> simp [h0, h1])
      have hn := f.norm_a
      rw [hz, map_zero] at hn
      exact zero_ne_one hn
    · apply key ((f.b 1 - f.a 1) / f.a 1)
      have hb0 : f.b 0 = 0 := by
        rw [h0] at hdet
        have : f.a 1 * f.b 0 = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h h1
        · exact h
      refine PiLp.ext (fun i => ?_)
      fin_cases i
      · simp [h0, hb0]
      · simp
        field_simp
  · apply key ((f.b 0 - f.a 0) / f.a 0)
    refine PiLp.ext (fun i => ?_)
    fin_cases i
    · simp
      field_simp
    · simp
      field_simp
      linarith

/-- Cramer's rule for the frame: the frame coordinates of `x` in the basis `(frameV g, frameW g)`.
-/
theorem frame_cramer (g : RoadGeometry f) (x : Plane) :
    g.frame x 0 * (frameV g 0 * frameW g 1 - frameV g 1 * frameW g 0) =
        x 0 * frameW g 1 - x 1 * frameW g 0 ∧
      g.frame x 1 * (frameV g 0 * frameW g 1 - frameV g 1 * frameW g 0) =
        frameV g 0 * x 1 - frameV g 1 * x 0 := by
  have hsymm : ∀ v : Fin 2 → ℝ, g.frame.symm v = v 0 • frameV g + v 1 • frameW g := by
    intro v
    have hv : v = v 0 • (Pi.single 0 1 : Fin 2 → ℝ) + v 1 • (Pi.single 1 1 : Fin 2 → ℝ) := by
      funext i
      fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    rfl
  have hx : x = g.frame x 0 • frameV g + g.frame x 1 • frameW g := by
    rw [← hsymm, g.frame.symm_apply_apply]
  have h0 : x 0 = g.frame x 0 * frameV g 0 + g.frame x 1 * frameW g 0 := by
    have := congrArg (fun y : Plane => y 0) hx
    simpa using this
  have h1 : x 1 = g.frame x 0 * frameV g 1 + g.frame x 1 * frameW g 1 := by
    have := congrArg (fun y : Plane => y 1) hx
    simpa using this
  constructor
  · rw [h0, h1]; ring
  · rw [h0, h1]; ring

/-- The frame is close to the identity on the face endpoints when `frameV, frameW` are close to
them.
-/
theorem frame_close (e e' : Plane) (hdet : e 0 * e' 1 - e 1 * e' 0 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : RoadGeometry f, ‖frameV g - e‖ ≤ δ → ‖frameW g - e'‖ ≤ δ →
      |g.frame e 0 - 1| ≤ ε ∧ |g.frame e 1| ≤ ε ∧ |g.frame e' 0| ≤ ε ∧ |g.frame e' 1 - 1| ≤ ε := by
  have c1 : ∀ i : Fin 2, Continuous (fun p : Plane × Plane => p.1 i) := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_fst
  have c2 : ∀ i : Fin 2, Continuous (fun p : Plane × Plane => p.2 i) := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  set D : Plane × Plane → ℝ := fun p => p.1 0 * p.2 1 - p.1 1 * p.2 0 with hD
  have hDc : Continuous D := by
    simp only [hD]
    exact ((c1 0).mul (c2 1)).sub ((c1 1).mul (c2 0))
  have hD0 : D (e, e') ≠ 0 := hdet
  have hDev : ∀ᶠ p in 𝓝 (e, e'), D p ≠ 0 := hDc.continuousAt.eventually_ne hD0
  -- the four Cramer quotients
  have q1 : Continuous (fun p : Plane × Plane => e 0 * p.2 1 - e 1 * p.2 0) :=
    (continuous_const.mul (c2 1)).sub (continuous_const.mul (c2 0))
  have q2 : Continuous (fun p : Plane × Plane => p.1 0 * e 1 - p.1 1 * e 0) :=
    ((c1 0).mul continuous_const).sub ((c1 1).mul continuous_const)
  have q3 : Continuous (fun p : Plane × Plane => e' 0 * p.2 1 - e' 1 * p.2 0) :=
    (continuous_const.mul (c2 1)).sub (continuous_const.mul (c2 0))
  have q4 : Continuous (fun p : Plane × Plane => p.1 0 * e' 1 - p.1 1 * e' 0) :=
    ((c1 0).mul continuous_const).sub ((c1 1).mul continuous_const)
  have hφ1 : ContinuousAt (fun p : Plane × Plane => (e 0 * p.2 1 - e 1 * p.2 0) / D p) (e, e') :=
    q1.continuousAt.div hDc.continuousAt hD0
  have hφ2 : ContinuousAt (fun p : Plane × Plane => (p.1 0 * e 1 - p.1 1 * e 0) / D p) (e, e') :=
    q2.continuousAt.div hDc.continuousAt hD0
  have hφ3 : ContinuousAt (fun p : Plane × Plane => (e' 0 * p.2 1 - e' 1 * p.2 0) / D p) (e, e') :=
    q3.continuousAt.div hDc.continuousAt hD0
  have hφ4 : ContinuousAt (fun p : Plane × Plane => (p.1 0 * e' 1 - p.1 1 * e' 0) / D p) (e, e') :=
    q4.continuousAt.div hDc.continuousAt hD0
  have v1 : (e 0 * e' 1 - e 1 * e' 0) / D (e, e') = 1 := div_self hD0
  have v2 : (e 0 * e 1 - e 1 * e 0) / D (e, e') = 0 := by
    have : e 0 * e 1 - e 1 * e 0 = 0 := by ring
    rw [this, zero_div]
  have v3 : (e' 0 * e' 1 - e' 1 * e' 0) / D (e, e') = 0 := by
    have : e' 0 * e' 1 - e' 1 * e' 0 = 0 := by ring
    rw [this, zero_div]
  have v4 : (e 0 * e' 1 - e 1 * e' 0) / D (e, e') = 1 := div_self hD0
  have hev1 := hφ1.eventually_mem (s := Metric.closedBall (1 : ℝ) ε)
    (by simp only []; rw [v1]; exact Metric.closedBall_mem_nhds _ hε)
  have hev2 := hφ2.eventually_mem (s := Metric.closedBall (0 : ℝ) ε)
    (by simp only []; rw [v2]; exact Metric.closedBall_mem_nhds _ hε)
  have hev3 := hφ3.eventually_mem (s := Metric.closedBall (0 : ℝ) ε)
    (by simp only []; rw [v3]; exact Metric.closedBall_mem_nhds _ hε)
  have hev4 := hφ4.eventually_mem (s := Metric.closedBall (1 : ℝ) ε)
    (by simp only []; rw [v4]; exact Metric.closedBall_mem_nhds _ hε)
  have hall := hDev.and (hev1.and (hev2.and (hev3.and hev4)))
  obtain ⟨ε', hε', H⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨ε' / 2, by positivity, fun g hV hW => ?_⟩
  have hdist : dist (frameV g, frameW g) (e, e') < ε' := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (lt_of_le_of_lt hV (by linarith)) (lt_of_le_of_lt hW (by linarith))
  obtain ⟨hDne, h1, h2, h3, h4⟩ := H hdist
  have hDne' : frameV g 0 * frameW g 1 - frameV g 1 * frameW g 0 ≠ 0 := hDne
  obtain ⟨ce0, ce1⟩ := frame_cramer g e
  obtain ⟨ce0', ce1'⟩ := frame_cramer g e'
  have f1 : g.frame e 0 = (e 0 * frameW g 1 - e 1 * frameW g 0) /
      (frameV g 0 * frameW g 1 - frameV g 1 * frameW g 0) := by
    rw [eq_div_iff hDne']; exact ce0
  have f2 : g.frame e 1 = (frameV g 0 * e 1 - frameV g 1 * e 0) /
      (frameV g 0 * frameW g 1 - frameV g 1 * frameW g 0) := by
    rw [eq_div_iff hDne']; exact ce1
  have f3 : g.frame e' 0 = (e' 0 * frameW g 1 - e' 1 * frameW g 0) /
      (frameV g 0 * frameW g 1 - frameV g 1 * frameW g 0) := by
    rw [eq_div_iff hDne']; exact ce0'
  have f4 : g.frame e' 1 = (frameV g 0 * e' 1 - frameV g 1 * e' 0) /
      (frameV g 0 * frameW g 1 - frameV g 1 * frameW g 0) := by
    rw [eq_div_iff hDne']; exact ce1'
  rw [Metric.mem_closedBall, Real.dist_eq] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f1]; exact h1
  · rw [f2]; simpa using h2
  · rw [f3]; simpa using h3
  · rw [f4]; exact h4

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
