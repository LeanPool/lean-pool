/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceMomentGeometry
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionAdmissibility
public import LeanPool.Hilbert16.Proof.Geometry.SourceGapGermDerivative
public import LeanPool.Hilbert16.Proof.Geometry.SourceMomentMeasureTransport
public import LeanPool.Hilbert16.Proof.Geometry.MelnikovVariation
public import LeanPool.Hilbert16.Proof.Geometry.SourceGapGermComparison

/-!
# Integral representation of every matching source gap

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 239–249;
`coord/PROOF_ROUTE.md`, Section 2, item 3. This is the ODE and coordinate-change bridge.
No concentration estimate or rank assertion occurs in its conclusion.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set MeasureTheory HostSourceFamily HostSectionGaps

/-- Fixed coordinate measures represent the Jacobians of all matching source gap witnesses.

Source: §2.3, lines 239–249; DAG `G08_SourceGapIntegralModel`.
The measures and signed factors precede `T` and the supplied witnesses. Densities are
only required in the open edge; finite measures control the endpoints. No sign is
imposed on the section factor, and no common section radius is assumed.

Proof:
1. Choose the witness in `hvalid`. Its origins lie on the prescribed open edges.
   At zero parameters its field is `(1+T Z) X0`. G04's global nonnegativity of Z
   and `T >= 1` imply positivity of this time factor. Divide its nonzero section
   determinant by that factor to obtain X0 transversality. The equality of section
   parametrizations transfers derivatives, and the origins agree as well.
2. Apply G06_MelnikovVariation to those fixed sections. It gives finite positive
   measures on the physical edges, with smooth positive interior densities and
   integrable endpoint powers, and nonzero signed factors independent of T.
   Transfer each measure to the existing `edgePoint d e` coordinate: two regular
   injective closed-arc parametrizations with the same oriented image are related
   by a smooth change of coordinate with nonzero derivative. Use their local
   inverses along the compact arc to form the global interval homeomorphism.
   Pull back the G06 density with the absolute coordinate Jacobian. Extend the
   resulting measure by zero outside `(0,1)`. Its finiteness follows from that of
   the G06 measure; on every open subinterval or open subset of `(0,1)` its
   restriction is the asserted withDensity measure. Polynomial evaluation and
   change of variables identify the displayed integrals in this fixed coordinate.
3. For fixed `T >= 0`, G06 gives smooth local hit selectors and the Melnikov
   derivative. Compare these with any supplied `H`. Restrict `(q,tau)` to `(q,0)`
   and intersect parameter neighborhoods. Their labeled endpoint equilibria agree.
   The positive outgoing and incoming unit rays select the same half-branches:
   both are the positively oriented tangent eigenray, with the incoming sign
   reversed. G05_SaddleHalfOrbitComparison orders any two such ODE half-orbits.
   Smooth local crossings converge to the common zero-parameter origin, so lie
   in the overlap of the two section intervals after shrinking parameters.
   Each supplied first-hit witness avoids its own whole section beforehand and
   therefore avoids this overlap. G05_FirstHitEndpoint forces the two endpoints
   to coincide. ODE uniqueness also identifies their continuations through any
   differing local balls, corridors or time windows. Repeat for both branches
   and intersect the finitely many neighborhoods over all edges.
4. The vector gap germs consequently agree at zero. G06's smoothness gives
   HasFDerivAt for the supplied gap with its actual total fderiv `qDerivative`.
   Germ equality identifies each Jacobian entry. Same-component entries are
   precisely the integral of the actual source sampler divided by `1+T Z`.
   In other components the perturbation contains the active factor squared, so
   its normal forcing and derivative vanish, matching `sourceMomentSampler=0`.
   The denominator is at least one on the closed arc, so the signed sampler
   integrals are absolutely integrable for the finite measures. Equality of
   section parametrizations and coordinates preserves the signed factors.
   The measures and factors do not depend on H; only comparison neighborhoods do.
-/
theorem source_gap_integral_model {s : ℕ} (d : HostSourceFamily.Data s)
    (sections : Edge s → SeparatrixGap.SignedSection)
    (hvalid : ∃ T : ℝ, 1 ≤ T ∧ ∃ D : HostSectionGaps.Data d T,
      ∀ e : Edge s,
        (D.localData e).crossSection.parametrization = (sections e).parametrization ∧
        (D.localData e).crossSection.coordinate = (sections e).coordinate) :
    ∃ (μ : Edge s → Measure ℝ) (a : Edge s → ℝ),
      (∀ e, IsFiniteMeasure (μ e)) ∧
      (∀ e, a e ≠ 0) ∧
      (∀ e, ∃ ρ : ℝ → ℝ,
        ContinuousOn ρ (Ioo 0 1) ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < ρ r) ∧
        ∀ U : Set ℝ, IsOpen U → U ⊆ Ioo 0 1 →
          (μ e).restrict U = (volume.restrict U).withDensity (fun r ↦ ENNReal.ofReal (ρ r))) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ H : HostSectionGaps.Data d T,
        (∀ e : Edge s,
          (H.localData e).crossSection.parametrization = (sections e).parametrization ∧
          (H.localData e).crossSection.coordinate = (sections e).coordinate) →
        HasFDerivAt (fun q : Edge s → ℝ ↦ gap H (q, 0)) (qDerivative H) 0 ∧
        ∀ e b, jacobian H e b = a e *
          ∫ r in Icc (0 : ℝ) 1,
            sourceMomentSampler d e b r / (1 + T * sourceMomentZ d e r) ∂μ e := by
  classical
  obtain ⟨T₀, _, H₀, hmatch₀⟩ := hvalid
  obtain ⟨hcenter, htransverse⟩ :=
    source_section_admissibility d H₀ sections (fun e ↦ (hmatch₀ e).1)
  obtain ⟨D, hD, hfactor, hmeasure, hvariation⟩ :=
    Melnikov.melnikovVariation d sections hcenter htransverse
  have htransport (e : Edge s) := source_moment_measure_transport d e (D e)
    (hD e).2.2.2.2.2.1
    (show (D e).Z = fun z ↦ MvPolynomial.eval z (SamplingData.Z s) from
      (hD e).2.2.2.1)
    _ (hmeasure e).1 (by
      obtain ⟨ρ, hρ, hpos, _, heq, _⟩ := (hmeasure e).2
      exact ⟨ρ, hρ, hpos, heq⟩)
  choose μ hfinite hdensity hintegral using htransport
  let a (e : Edge s) := (deriv ((D e).F ∘ (sections e).parametrization) 0)⁻¹
  refine ⟨μ, a, hfinite, fun e ↦ (hfactor e).2, hdensity, ?_⟩
  intro T hT H hmatch
  obtain ⟨C, U, hU, hU0, _, hrows⟩ := hvariation T hT
  have hdiff (e : Edge s) : DifferentiableAt ℝ (C e).gap 0 := by
    obtain ⟨_, _, _, _, hg, _⟩ := hrows e
    exact (hg.contDiffAt (hU.mem_nhds hU0)).differentiableAt (by simp)
  have hentries (e b : Edge s) :
      fderiv ℝ (C e).gap 0 (Pi.single b 1) = a e *
        ∫ r in Icc (0 : ℝ) 1,
          sourceMomentSampler d e b r / (1 + T * sourceMomentZ d e r) ∂μ e := by
    obtain ⟨_, _, _, _, _, _, _, _, hb, _⟩ := hrows e
    have hj := (hb b).2.2.2.2
    rw [hintegral e T hT b]
    split_ifs with hc
    · simpa [hc] using hj
    · simpa [hc] using hj
  -- The comparison theorem handles arbitrary H, including the separate geometric
  -- obligation that its hits remain near the section origin.
  suffices heq : ∀ e,
      (fun q : Edge s → ℝ ↦ gap H (q, 0) e) =ᶠ[nhds 0] (C e).gap by
    obtain ⟨hd, hj⟩ := qDerivative_of_row_germs H (fun e ↦ (C e).gap) hdiff heq
    exact ⟨hd, fun e b ↦ (hj e b).trans (hentries e b)⟩
  intro e
  obtain ⟨_, _, _, _, hfield, harc, hminus, hplus, _, hsection, _⟩ := hD e
  obtain ⟨_, hhits, hu, hs, _, hu0, hs0, _⟩ := hrows e
  refine source_gap_germ_comparison d T hT H e (D e) (C e)
    (fun q ↦ hfield T q) ?_ hminus hplus
    (hsection.trans (hmatch e).1.symm)
    (hu.continuousOn.continuousAt (hU.mem_nhds hU0))
    (hs.continuousOn.continuousAt (hU.mem_nhds hU0)) hu0 hs0 ?_
  · rw [harc]
    change InvariantSaddles.coordinates ''
      (d.labeling.geometry.edge e '' Ioo (0 : ℝ) 1) = _
    rw [image_image]
    rfl
  · filter_upwards [hU.mem_nhds hU0] with q hq
    obtain ⟨huniqueU, huniqueS⟩ := hhits q hq
    constructor
    · simpa only [Melnikov.ConnectionData.GapChoices.unstableCoordinate,
        Melnikov.ConnectionData.uniqueHitCoordinate, dite_eq_left huniqueU] using
        huniqueU.exists.choose_spec
    · simpa only [Melnikov.ConnectionData.GapChoices.stableCoordinate,
        Melnikov.ConnectionData.uniqueHitCoordinate, dite_eq_left huniqueS] using
        huniqueS.exists.choose_spec

end Hilbert16
