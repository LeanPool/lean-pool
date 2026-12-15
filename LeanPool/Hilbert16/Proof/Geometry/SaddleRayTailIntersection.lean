/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import Mathlib.Analysis.ODE.Basic
public import LeanPool.Hilbert16.Proof.Geometry.SaddleBackwardConfinementGraph
public import LeanPool.Hilbert16.Proof.Geometry.PositiveTailCommonValue

/-!
# Intersection of two backward tails on a saddle eigenray

Source: §2.3, lines 232–250; corrected saddle-chart route in
`coord/PROOF_ROUTE.md`, Section 2, items 3–4. This is the local geometric
obligation in G05_SaddleHalfOrbitComparison, with parameters, time reversal,
and finite-time endpoint continuation removed.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Two backward tails tending to a hyperbolic saddle on the same positive
unit eigenray intersect at strictly negative times.

Source: §2.3 lines 232–250 and PROOF_ROUTE Section 2 items 3–4; agent expansion
of the local branch-uniqueness argument. DAG: G05_SaddleRayTailIntersection.

Proof: The unit ray is nonzero. The two eigenvectors with eigenvalues of
opposite signs are linearly independent and form a basis of the plane. Translate
`e` to the origin and identify `Plane` with real pairs using this basis, placing
the negative eigenvalue first. Apply G09A_ParameterSaddleCharts with parameter
space `Fin 0 → ℝ` and constant field and equilibrium. Pull its chart back to
the original plane; it sends zero to `e` and has invertible derivative there.

The two equilibrium limits imply that all sufficiently negative times lie in
the image of the open chart square. Fix a strictly negative time on each of
these tails. Shifting that time to zero produces a backward trajectory wholly
confined in the chart. At all its times ordinary derivatives exist, because
the original times are strictly negative. Backward confinement in G09A implies
that its stable coordinate vanishes. Repeating this for each tail time places
both tails on the local unstable axis.

Their normalized limits exclude the equilibrium eventually: at an equilibrium
point the normalized displacement is zero, whose distance from the unit ray
is one. Write the remaining chart coordinates as `(0,v(t))`. These continuous
scalar functions tend to zero. The chart expansion is
`H(0,v)-e = v * D H(0)(0,1) + o(|v|)`, with nonzero linear coefficient.
Consequently the normalized displacements for positive and negative `v` tend
to the two opposite normalized linear coefficients. Each tail coordinate has
constant nonzero sign on a sufficiently far interval, by continuity and the
intermediate value theorem. The common normalized limit forces their signs
to agree. This reasoning does not assume the chart chose a prescribed axis
orientation.

Choose a finite endpoint on each such tail and a nonzero scalar of the same
sign with absolute value smaller than both endpoint coordinates. On each tail,
convergence to zero supplies a still earlier time with coordinate magnitude
smaller than the selected scalar. The intermediate value theorem on the finite
interval between those times yields the same scalar coordinate on both tails.
Applying the chart gives the desired intersection. All these times were chosen
strictly below zero. No scalar time-of-flight integral, global completeness,
or comparison of the two time-zero endpoints is needed for this local result.
-/
theorem saddleRayTailIntersection
    {D : Set Plane} {V : Plane → Plane} (hD : IsOpen D)
    (hV : ContDiffOn ℝ ∞ V D)
    (e : Plane) (he : e ∈ D) (hVe : V e = 0)
    (ray w : Plane) (lam mu : ℝ) (hray : ‖ray‖ = 1) (hw : w ≠ 0)
    (hlam : 0 < lam) (hmu : mu < 0)
    (hrayEigen : fderiv ℝ V e ray = lam • ray)
    (hwEigen : fderiv ℝ V e w = mu • w)
    (γ η : ℝ → Plane)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ V) (Iic 0))
    (hη : IsIntegralCurveOn η (fun _ ↦ V) (Iic 0))
    (_hγD : ∀ t ≤ 0, γ t ∈ D) (_hηD : ∀ t ≤ 0, η t ∈ D)
    (hγlimit : Tendsto γ atBot (𝓝 e)) (hηlimit : Tendsto η atBot (𝓝 e))
    (hγray : Tendsto (fun t ↦ ‖γ t - e‖⁻¹ • (γ t - e)) atBot (𝓝 ray))
    (hηray : Tendsto (fun t ↦ ‖η t - e‖⁻¹ • (η t - e)) atBot (𝓝 ray)) :
    ∃ a b : ℝ, a < 0 ∧ b < 0 ∧ γ a = η b := by
  -- Use a projection with value one on the common ray. Local injectivity on the
  -- unstable graph turns a common scalar value into an intersection.
  have hray0 : ray ≠ 0 := by
    intro h
    simp [h] at hray
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ray i ≠ 0 := by
    by_contra h
    push Not at h
    exact hray0 (funext h)
  let π : Plane →L[ℝ] ℝ := (ray i)⁻¹ • ContinuousLinearMap.proj i
  have hπ : π ray = 1 := by simp [π, hi]
  obtain ⟨U, hU, heU, _, hgraph⟩ := saddleBackwardConfinementGraph hD hV e he hVe
    ray w lam mu hray0 hw hlam hmu hrayEigen hwEigen π (by rw [hπ]; norm_num)
  have positive (δ : ℝ → Plane)
      (hδray : Tendsto (fun t ↦ ‖δ t - e‖⁻¹ • (δ t - e)) atBot (𝓝 ray)) :
      ∀ᶠ t in atBot, 0 < π (δ t - e) := by
    have hlim : Tendsto (fun t ↦ π (‖δ t - e‖⁻¹ • (δ t - e))) atBot (𝓝 1) := by
      simpa only [Function.comp_def, hπ] using
        π.continuous.continuousAt.tendsto.comp hδray
    filter_upwards [(tendsto_order.mp hlim).1 0 zero_lt_one] with t ht
    rw [map_smul, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (norm_nonneg _))
  have hγevent : ∀ᶠ t in atBot, γ t ∈ U ∧ 0 < π (γ t - e) ∧ t < 0 :=
    (hγlimit.eventually (hU.mem_nhds heU)).and
      ((positive γ hγray).and (eventually_lt_atBot 0))
  have hηevent : ∀ᶠ t in atBot, η t ∈ U ∧ 0 < π (η t - e) ∧ t < 0 :=
    (hηlimit.eventually (hU.mem_nhds heU)).and
      ((positive η hηray).and (eventually_lt_atBot 0))
  obtain ⟨A, hA⟩ := eventually_atBot.mp hγevent
  obtain ⟨B, hB⟩ := eventually_atBot.mp hηevent
  have hA0 : A < 0 := (hA A le_rfl).2.2
  have hB0 : B < 0 := (hB B le_rfl).2.2
  have hγcont : ContinuousOn (fun t ↦ π (γ t - e)) (Iic A) :=
    π.continuous.comp_continuousOn
      ((hγ.continuousOn.mono (Iic_subset_Iic.mpr hA0.le)).sub continuousOn_const)
  have hηcont : ContinuousOn (fun t ↦ π (η t - e)) (Iic B) :=
    π.continuous.comp_continuousOn
      ((hη.continuousOn.mono (Iic_subset_Iic.mpr hB0.le)).sub continuousOn_const)
  have hγproj : Tendsto (fun t ↦ π (γ t - e)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using
      π.continuous.continuousAt.tendsto.comp (hγlimit.sub (tendsto_const_nhds (x := e)))
  have hηproj : Tendsto (fun t ↦ π (η t - e)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using
      π.continuous.continuousAt.tendsto.comp (hηlimit.sub (tendsto_const_nhds (x := e)))
  obtain ⟨a, b, ha, hb, _, hab⟩ := positiveTailCommonValue hγcont hηcont hγproj hηproj
    (hA A le_rfl).2.1 (hB B le_rfl).2.1
  have shift (δ : ℝ → Plane) (hδ : IsIntegralCurveOn δ (fun _ ↦ V) (Iic 0))
      (T : ℝ) (hT : T < 0) (hδU : ∀ t ≤ T, δ t ∈ U) :
      ∀ t ≤ 0, δ (t + T) ∈ U ∧
        HasDerivAt (fun s ↦ δ (s + T)) (V (δ (t + T))) t := by
    intro t ht
    have htT : t + T ≤ T := by linarith
    have hneg : t + T < 0 := lt_of_le_of_lt htT hT
    refine ⟨hδU _ htT, ?_⟩
    have hd := (hδ (t + T) hneg.le).hasDerivAt (Iic_mem_nhds hneg)
    have hshift : HasDerivAt (fun s : ℝ ↦ s + T) 1 t := by
      simpa using (hasDerivAt_id t).add_const T
    simpa only [Function.comp_def, one_smul] using hd.scomp t hshift
  refine ⟨a, b, lt_of_le_of_lt ha hA0, lt_of_le_of_lt hb hB0, ?_⟩
  have hsame := hgraph (fun t ↦ γ (t + a)) (fun t ↦ η (t + b))
    (shift γ hγ a (lt_of_le_of_lt ha hA0) (fun t ht ↦ (hA t (ht.trans ha)).1))
    (shift η hη b (lt_of_le_of_lt hb hB0) (fun t ht ↦ (hB t (ht.trans hb)).1))
    (by simpa only [zero_add] using hab)
  simpa only [zero_add] using hsame

end Hilbert16.SeparatrixGap
