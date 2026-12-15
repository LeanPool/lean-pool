/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.RegularArcReparametrization
public import LeanPool.Hilbert16.Proof.Analysis.ArcDensityReparametrization
public import LeanPool.Hilbert16.Proof.Geometry.SourceMomentGeometry
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles

/-!
# Moving a physical edge measure to the fixed source edge coordinate

Source: §2.3, lines 243–249. This is a change of regular arc coordinate, independent
of perturbed trajectories, section choices, gap differentiability and concentration.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set MeasureTheory HostSourceFamily HostSectionGaps
open scoped ContDiff

/-- Transfer a finite physical measure with a positive smooth interior density to the
existing source edge coordinate, retaining every block sampler integral.

Source: §2.3, lines 243–249; DAG `G08_SourceMomentMeasureTransport`.

Proof: restrict both regular injective arc parametrizations to `[0,1]`. Continuity
and compactness make them homeomorphisms onto their closed images. The equality of
the open images implies equality of their closures, hence of the closed images.
Their transition map is thus a homeomorphism of `[0,1]` preserving its interior;
orientation reversal is allowed. Near each interior point choose one nonzero
component of the tangent. The scalar inverse function theorem supplies a smooth
inverse of that projected parametrization. Composing with the other curve identifies
the transition map locally. Differentiating the curve identity and using regularity
of both curves proves that its derivative is nonzero.

Write the identity as `edgePoint r = D.curve (phi r)`. Pull back the interval measure
with density `rho` along this homeomorphism, and extend by zero outside `(0,1)`.
Its density on the interior is `rho (phi r) * abs (deriv phi r)`, which is continuous
and strictly positive. The one-dimensional change-of-variables theorem on the local
inverse charts gives the asserted restriction identity on each open subset. These
identities agree on chart overlaps since they define the same pulled-back measure.
Its total mass equals the original measure's mass: both parametrizations are injective
on the interval, and the original representation has no endpoint or exterior mass.
Thus the new measure is finite and likewise has no endpoint mass.

For each fixed nonnegative T, the denominator is at least one on the compact arc:
`SamplingData.Z` is a product of sums of squares. The polynomial sampler is continuous
and bounded there, so the quotient is integrable for the finite measure. Applying
the pushforward integral identity gives equality of the sampler integrals in the
matching-component case, using hZ to identify the time factor. In another component,
sourceMomentSampler is identically zero, so both sides of the displayed equality
are zero. The measure was chosen before T and b; no uniform-in-T integrability or
endpoint bound on its density is asserted.
-/
theorem source_moment_measure_transport {s : ℕ} (d : HostSourceFamily.Data s)
    (e : Edge s) (D : Melnikov.ConnectionData (Edge s))
    (harc : D.openArc = InvariantSaddles.coordinates '' edgeSet d.labeling.geometry e)
    (hZ : D.Z = fun z ↦ MvPolynomial.eval z (SamplingData.Z s))
    (ν : Measure Hilbert16Target.Plane) (hfinite : IsFiniteMeasure ν)
    (hdensity : ∃ ρ : ℝ → ℝ,
      ContDiffOn ℝ ∞ ρ (Ioo 0 1) ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < ρ r) ∧
      ν = Measure.map D.curve
        ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal (ρ r)))) :
    ∃ μ : Measure ℝ,
      IsFiniteMeasure μ ∧
      (∃ ρ : ℝ → ℝ,
        ContinuousOn ρ (Ioo 0 1) ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < ρ r) ∧
        ∀ U : Set ℝ, IsOpen U → U ⊆ Ioo 0 1 →
          μ.restrict U = (volume.restrict U).withDensity (fun r ↦ ENNReal.ofReal (ρ r))) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ b : Edge s,
        (∫ r in Icc (0 : ℝ) 1,
          sourceMomentSampler d e b r / (1 + T * sourceMomentZ d e r) ∂μ) =
        if (perturbationData d).component b = (perturbationData d).component e then
          ∫ z, MvPolynomial.eval z ((perturbationData d).P b) / D.timeFactor T z ∂ν
        else 0 := by
  classical
  let C := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hsource (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (edgePoint d e) r :=
    C.contDiff.contDiffAt.comp r (d.labeling.geometry.edge_smooth e r hr)
  have hsource_regular (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      deriv (edgePoint d e) r ≠ 0 := by
    have hd := (d.labeling.geometry.edge_smooth e r hr).differentiableAt (by simp)
    have hc := C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt
    change deriv (C.toContinuousLinearMap ∘ d.labeling.geometry.edge e) r ≠ 0
    rw [hc.deriv]
    intro hz
    apply d.labeling.geometry.edge_regular e r hr
    apply C.injective
    simpa using hz
  have htarget (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ D.curve r :=
    (D.curve_smooth r (D.interval_subset_arcDomain hr)).contDiffAt
      (D.arcDomain_open.mem_nhds (D.interval_subset_arcDomain hr))
  have himage : edgePoint d e '' Ioo (0 : ℝ) 1 = D.curve '' Ioo (0 : ℝ) 1 := by
    change edgePoint d e '' Ioo (0 : ℝ) 1 = D.openArc
    rw [harc]
    change edgePoint d e '' Ioo (0 : ℝ) 1 =
      InvariantSaddles.coordinates '' (d.labeling.geometry.edge e '' Ioo (0 : ℝ) 1)
    rw [image_image]
    congr 1
  obtain ⟨φ, hφ, hbij, hregular, hcurve⟩ := regular_arc_reparametrization
    hsource htarget
    (fun r hr t ht h ↦ d.labeling.geometry.edge_injective e hr ht
      ((finTwoArrowEquiv ℝ).symm.injective h))
    D.curve_injective hsource_regular D.curve_regular himage
  obtain ⟨ρ, hρ, hρpos, hν⟩ := hdensity
  let w : ℝ → ℝ := fun r ↦ ρ (φ r) * |deriv φ r|
  have hw : ContinuousOn w (Ioo 0 1) :=
    (hρ.continuousOn.comp hφ.continuousOn hbij.mapsTo).mul
      (hφ.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).abs
  have hwpos (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < w r :=
    mul_pos (hρpos _ (hbij.mapsTo hr)) (abs_pos.mpr (hregular r hr))
  let μ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun r ↦ ENNReal.ofReal (w r))
  have hscont : ContinuousOn (edgePoint d e) (Ioo 0 1) :=
    fun r hr ↦ (hsource r (Ioo_subset_Icc_self hr)).continuousAt.continuousWithinAt
  have htcont : ContinuousOn D.curve (Ioo 0 1) :=
    fun r hr ↦ (htarget r (Ioo_subset_Icc_self hr)).continuousAt.continuousWithinAt
  have hφder (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : HasDerivAt φ (deriv φ r) r :=
    ((hφ r hr).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp) |>.hasDerivAt
  have hmap : Measure.map (edgePoint d e) μ = ν := by
    rw [hν]
    exact map_arc_density_reparametrization hscont htcont hρ.continuousOn
      hφder hbij hw hcurve
  have hm : AEMeasurable (edgePoint d e) μ :=
    (hscont.aemeasurable (μ := volume) measurableSet_Ioo).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have : IsFiniteMeasure (Measure.map (edgePoint d e) μ) := hmap.symm ▸ hfinite
  have hμfinite : IsFiniteMeasure μ := Measure.isFiniteMeasure_of_map hm
  have hrestrict : μ.restrict (Icc (0 : ℝ) 1) = μ := by
    dsimp [μ]
    rw [restrict_withDensity measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_right.mpr Ioo_subset_Icc_self]
  refine ⟨μ, hμfinite, ⟨w, hw, hwpos, ?_⟩, ?_⟩
  · intro U hU hsub
    dsimp [μ]
    rw [restrict_withDensity hU.measurableSet, Measure.restrict_restrict_of_subset hsub]
  · intro T _ b
    by_cases hc : (perturbationData d).component b = (perturbationData d).component e
    · rw [ite_eq_left hc]
      have hmeas : Measurable (fun z ↦
          MvPolynomial.eval z ((perturbationData d).P b) / D.timeFactor T z) := by
        simp only [Melnikov.ConnectionData.timeFactor, hZ]
        have heval (P : MvPolynomial (Fin 2) ℝ) :
            Measurable (fun z : Hilbert16Target.Plane ↦ MvPolynomial.eval z P) :=
          (continuousOn_univ.mp
            (AnalyticOnNhd.eval_mvPolynomial P).continuousOn).measurable
        exact (heval _).div (measurable_const.add (measurable_const.mul (heval _)))
      rw [← hmap, integral_map hm hmeas.aestronglyMeasurable]
      unfold sourceMomentSampler
      change component d.labeling.geometry b = component d.labeling.geometry e at hc
      simp only [hc, ite_true]
      rw [hrestrict]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r ↦ by
        simp only [Melnikov.ConnectionData.timeFactor, hZ]
        rfl
    · change component d.labeling.geometry b ≠ component d.labeling.geometry e at hc
      simp [sourceMomentSampler, perturbationData, hc]

end Hilbert16
