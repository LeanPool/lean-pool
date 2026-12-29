/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.Perturbations
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.MelnikovMeasure
public import LeanPool.Hilbert16.Proof.Geometry.HostConnectionBridge
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixFirstVariation
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionMelnikovBounds
public import LeanPool.Hilbert16.Proof.Analysis.IntegratingFactorJump

/-!
# Melnikov variation for the specified polynomial host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 239–250,
with the explicit fields and samplers of lines 205–237; `coord/PROOF_ROUTE.md`, Section 2,
item 3. DAG node: `G06_MelnikovVariation`.

The connection data are constructed for the existing source family, rather than assumed
as additional analytic hypotheses. The measure is the existing pushforward in original
`X0` time. It and the nonzero signed coordinate factor are fixed before `T` is chosen.
The gap is the existing selector of actual physical ODE hits, not a defined integral.
We expose its unique-hit witnesses near zero, so its fallback value is unused there.

The interval density representation and endpoint bounds allow the concentration theorem
to be applied in a regular edge coordinate. The final half-orbit witnesses explain the
vanishing weighted boundary terms using derivatives of actual divided-time solutions.
No smoothness neighborhood uniform in unbounded `T` is asserted.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Hilbert16.Melnikov

open Hilbert16Target (Plane fieldValue)
open HostSourceFamily

private theorem hasDerivAt_along_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : DifferentiableAt ℝ g 0) (w : E) :
    HasDerivAt (fun u : ℝ ↦ g (u • w)) (fderiv ℝ g 0 w) 0 := by
  have hf : HasFDerivAt g (fderiv ℝ g 0) ((0 : ℝ) • w) := by
    simpa only [zero_smul] using hg.hasFDerivAt
  simpa only [Function.comp_def, one_smul] using! hf.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).smul_const w)

/-- The source separatrix-gap derivative is the signed Melnikov integral, with a finite
positive edge measure and the source endpoint powers, for every fixed finite `T ≥ 0`.

Source: §2.3, `lem:melnikov`, lines 239–250; DAG node `G06_MelnikovVariation`.
The standing `s ≥ 2`, exact source labeling and arbitrary positive saddle ratios are
fields of `d`. No product-one or uniform lower bound on the ratios is required.
The given sections may be shortened, retaining their parametrizations and coordinates.
`Q e` is the product of the two inactive source factors. The ambient plane uses the
sup norm, so the Euclidean gradient square remains the coordinate sum in the existing
definition `melnikovMeasure`. The signed factor `a e` need not be positive.

Proof (to be formalized in stage 3):

1. Apply G06H_HostConnectionBridge to the source field at the fixed nominal ratios.
   G01/G03 give its regular invariant arcs, transverse corners, cofactor identity,
   nonvanishing oriented tangent velocity and endpoint hyperbolicity. Restricting the
   velocity to an oriented regular parameter gives positive speed inside and simple
   zeros at the ends. Integrating its reciprocal diverges logarithmically at both ends;
   invert this time coordinate and normalize at the prescribed section. This gives a
   complete actual X0 orbit with precisely the required open-edge image and endpoints.
   Extend the regular parametrization near the endpoints and shorten each section.
   G04/G05 give the actual Z and Y, Z ≥ 0 and the zero first jets of every Y at both
   endpoints. Consequently all structural fields of ConnectionData hold for these
   polynomials. Direct evaluation identifies D.field with HostSourceFamily.field.

2. On each edge the product Q is nonzero, and has a simple zero at each endpoint:
   precisely one inactive factor vanishes there, transversely to the active factor,
   while the third factor is nonzero. Apply G06B_EndpointWeights to these Q. In the
   regular coordinate r, E is comparable to r^(muMinus/lambdaMinus) at the source and
   to (1-r)^(lambdaPlus/muPlus) at the target; the absolute time Jacobian is comparable
   to 1/r or 1/(1-r). Multiplying by Q² and the strictly positive Euclidean gradient
   square gives the two asserted density bounds. Both powers exceed one, hence the
   density is integrable. On the open interval all factors are smooth and positive.
   Changing variables in the defining time pushforward gives the stated measure
   equality, with no endpoint atoms. The finite measure and density are independent
   of T because the entire reference data and normalization E(0)=1 precede T.

3. At the section origin, dF is nonzero and annihilates the nonzero tangent X0.
   Its one-dimensional kernel is the tangent line. Transversality of the section
   therefore gives d_e = (F o sigma)'(0) ≠ 0 and its inverse a_e ≠ 0. This is a
   coordinate conversion factor, common to all entries of the row and fixed in T.

4. Fix T ≥ 0. Positive division by h_T preserves orbits, oriented half-branches and
   central hits. G06A_SeparatrixFirstVariation constructs compatible physical route
   choices with open crossing windows and compact regular corridors. Parameter saddle
   charts and regular flow transport yield smooth unique unstable and stable hits.
   Their unique selectors therefore equal these smooth coordinates near zero; both
   are zero at q=0. Take the finite intersection of their parameter neighborhoods
   over all edges to obtain U. Anchoring the divided-field half-orbits at these hits
   gives etaU and etaS, with their actual endpoint limits and parameter derivatives
   at each fixed finite time. At q=0 these are gamma by ODE uniqueness.

5. Differentiate F along these divided-time orbits on finite time intervals. At q=0,
   F(gamma)=0 and dF(X0)=K F give z' = (K o gamma) z + B, with
   B = dF(Y_b)(gamma)/(1+T Z(gamma)). No improper integral is differentiated.
   G06A gives z=O(r²) at the corresponding endpoint: in a fixed eigenframe the
   parameterized branch graph and its first spatial derivative vanish at the origin,
   and its parameter derivative is O(r²). The tangential chain-rule term vanishes
   since F is identically zero along the reference branch. G06B's bounds then imply
   E z tends to zero at both infinities. Also Y_b has zero first jet, so dF(Y_b)=O(r²);
   multiplying by E and the time Jacobian proves absolute integrability. Division by
   h_T ≥ 1 preserves this majorant. This works for every fixed positive saddle ratio.

6. Apply G06C_IntegratingFactorJump: (E z)'=E B, E(0)=1, and the two vanishing boundary
   terms give zU(0)=integral_{-infinity}^0 E B and
   zS(0)=-integral_0^{infinity} E B. Thus their difference is the full-line integral.
   The section chain rule identifies that difference with d_e times the partial
   derivative of the actual unstable-minus-stable gap. Division by d_e proves the
   time-integral formula, both as a directional derivative and as an fderiv entry.

7. In the active component G05/G06H give
   dF(Y_b)=Q² P_b sum_i(partial_i F)². The map/withDensity integral identities for the
   already defined measure turn the time integral into the displayed edge integral.
   In another component Y_b contains F², so the forcing and derivative vanish.
   Every P_b/(1+TZ) is bounded on the compact closed edge and is measurable there;
   finiteness of the measure gives absolute integrability, including signed samplers.
   The polynomial sampler need only equal one at its own samples, not along its whole
   edge. No concentration estimate or full-rank conclusion is assumed here.
-/
theorem melnikovVariation {s : ℕ} (d : HostSourceFamily.Data s)
    (S : Edge s → SeparatrixGap.SignedSection)
    (hcenter : ∀ e, (S e).parametrization 0 ∈
      InvariantSaddles.coordinates '' edgeSet d.labeling.geometry e)
    (htransverse : ∀ e,
      fieldValue (unperturbedField d 0) ((S e).parametrization 0) 0 *
          (deriv (S e).parametrization 0) 1 -
        fieldValue (unperturbedField d 0) ((S e).parametrization 0) 1 *
          (deriv (S e).parametrization 0) 0 ≠ 0) :
    let p := perturbationData d
    let Q : Edge s → Plane → ℝ := fun e z ↦
      MvPolynomial.eval z (PerturbationFamily.complementProduct p (p.component e))
    ∃ D : Edge s → ConnectionData (Edge s),
      (∀ e,
        (D e).X0 = fieldValue (unperturbedField d 0) ∧
        (D e).Y = (fun b ↦ fieldValue (PerturbationFamily.direction p b)) ∧
        (D e).F = (fun z ↦
          MvPolynomial.eval z (PerturbationFamily.componentPolynomial p (p.component e))) ∧
        (D e).Z = (fun z ↦ MvPolynomial.eval z
          (PerturbationFamily.concentrationPolynomial
            p.A p.B p.C p.heightProductA p.heightProductB)) ∧
        (∀ T q, (D e).field T q = HostSourceFamily.field d T q 0) ∧
        (D e).openArc = InvariantSaddles.coordinates '' edgeSet d.labeling.geometry e ∧
        (D e).pointMinus = InvariantSaddles.coordinates (d.labeling.geometry.vertex e) ∧
        (D e).pointPlus = InvariantSaddles.coordinates
          (d.labeling.geometry.vertex (ChebyshevGeometry.next e)) ∧
        (D e).crossSection.radius ≤ (S e).radius ∧
        (D e).crossSection.parametrization = (S e).parametrization ∧
        (D e).crossSection.coordinate = (S e).coordinate) ∧
      let μ := fun e ↦ (D e).melnikovMeasure (Q e)
      let sectionDerivative := fun e ↦ deriv ((D e).F ∘ (S e).parametrization) 0
      let a := fun e ↦ (sectionDerivative e)⁻¹
      (∀ e, sectionDerivative e ≠ 0 ∧ a e ≠ 0) ∧
      (∀ e, IsFiniteMeasure (μ e) ∧
        ∃ ρ : ℝ → ℝ,
          ContDiffOn ℝ ∞ ρ (Ioo 0 1) ∧
          (∀ r ∈ Ioo (0 : ℝ) 1, 0 < ρ r) ∧
          IntegrableOn ρ (Ioo 0 1) ∧
          μ e = Measure.map (D e).curve
            ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
              (fun r ↦ ENNReal.ofReal (ρ r))) ∧
          ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧
            ∀ r ∈ Ioo 0 δ,
              c * r ^ ((D e).muMinus / (D e).lambdaMinus + 1) ≤ ρ r ∧
              ρ r ≤ C * r ^ ((D e).muMinus / (D e).lambdaMinus + 1) ∧
              c * r ^ ((D e).lambdaPlus / (D e).muPlus + 1) ≤ ρ (1 - r) ∧
              ρ (1 - r) ≤ C * r ^ ((D e).lambdaPlus / (D e).muPlus + 1)) ∧
      ∀ T : ℝ, 0 ≤ T →
        ∃ C : (e : Edge s) → (D e).GapChoices T,
          ∃ U : Set (Edge s → ℝ), IsOpen U ∧ 0 ∈ U ∧
            ContDiffOn ℝ ∞ (fun q e ↦ (C e).gap q) U ∧
            ∀ e,
              U ⊆ (C e).parameters ∧
              (∀ q ∈ U,
                (∃! x, SeparatrixGap.IsUnstableHit (C e).outgoing q x) ∧
                (∃! x, SeparatrixGap.IsStableHit (C e).incoming q x)) ∧
              ContDiffOn ℝ ∞ (C e).unstableCoordinate U ∧
              ContDiffOn ℝ ∞ (C e).stableCoordinate U ∧
              ContDiffOn ℝ ∞ (C e).gap U ∧
              (C e).unstableCoordinate 0 = 0 ∧ (C e).stableCoordinate 0 = 0 ∧
              (C e).gap 0 = 0 ∧
              let B := fun b t ↦
                fderiv ℝ (D e).F ((D e).gamma t) ((D e).Y b ((D e).gamma t)) /
                  (D e).timeFactor T ((D e).gamma t)
              (∀ b,
                Integrable (fun t ↦ (D e).integratingFactor t * B b t) ∧
                Integrable (fun z ↦ MvPolynomial.eval z (p.P b) /
                  (D e).timeFactor T z) (μ e) ∧
                HasDerivAt (fun u : ℝ ↦ (C e).gap (u • Pi.single b (1 : ℝ)))
                  (a e * ∫ t, (D e).integratingFactor t * B b t) 0 ∧
                fderiv ℝ (C e).gap 0 (Pi.single b 1) =
                  a e * ∫ t, (D e).integratingFactor t * B b t ∧
                fderiv ℝ (C e).gap 0 (Pi.single b 1) =
                  if p.component b = p.component e then
                    a e * ∫ z, MvPolynomial.eval z (p.P b) /
                      (D e).timeFactor T z ∂μ e
                  else 0) ∧
              ∃ ηU ηS : (Edge s → ℝ) → ℝ → Plane,
                (∀ q ∈ U,
                  IsIntegralCurveOn (ηU q) (fun _ ↦ (D e).dividedField T q) (Iic 0) ∧
                  IsIntegralCurveOn (ηS q) (fun _ ↦ (D e).dividedField T q) (Ici 0) ∧
                  ηU q 0 = (C e).crossSection.parametrization ((C e).unstableCoordinate q) ∧
                  ηS q 0 = (C e).crossSection.parametrization ((C e).stableCoordinate q) ∧
                  Tendsto (ηU q) atBot (𝓝 (D e).pointMinus) ∧
                  Tendsto (ηS q) atTop (𝓝 (D e).pointPlus)) ∧
                (∀ t ≤ 0, ηU 0 t = (D e).gamma t ∧
                  DifferentiableAt ℝ (fun q ↦ ηU q t) 0) ∧
                (∀ t ≥ 0, ηS 0 t = (D e).gamma t ∧
                  DifferentiableAt ℝ (fun q ↦ ηS q t) 0) ∧
                ∀ b,
                  let zU := fun t ↦ fderiv ℝ (fun q ↦ (D e).F (ηU q t)) 0 (Pi.single b 1)
                  let zS := fun t ↦ fderiv ℝ (fun q ↦ (D e).F (ηS q t)) 0 (Pi.single b 1)
                  (∀ t < 0, HasDerivAt zU ((D e).cofactorAlong t * zU t + B b t) t) ∧
                  (∀ t > 0, HasDerivAt zS ((D e).cofactorAlong t * zS t + B b t) t) ∧
                  Tendsto (fun t ↦ (D e).integratingFactor t * zU t) atBot (𝓝 0) ∧
                  Tendsto (fun t ↦ (D e).integratingFactor t * zS t) atTop (𝓝 0) ∧
                  sectionDerivative e * fderiv ℝ (C e).gap 0 (Pi.single b 1) =
                    zU 0 - zS 0 := by
  classical
  dsimp only
  let p := perturbationData d
  let Q : Edge s → Plane → ℝ := fun e z ↦
    MvPolynomial.eval z (PerturbationFamily.complementProduct p (p.component e))
  obtain ⟨D, hD, hextra, hQ, hsection, hnormal, _⟩ :=
    hostConnectionBridge d S hcenter htransverse
  have hbounds (e : Edge s) := connectionMelnikovBounds (D e) (Q e) p.P
    (fun b ↦ p.component b = p.component e)
    (hQ e).1 (hQ e).2.1 (hQ e).2.2.1 (hQ e).2.2.2.1
    (hQ e).2.2.2.2.1 (hQ e).2.2.2.2.2 (by
      intro b z hz
      split_ifs with h
      · exact (hnormal e b z hz).1 h
      · exact (hnormal e b z hz).2 h)
  refine ⟨D, hD, hsection, fun e ↦ ⟨(hbounds e).1, (hbounds e).2.1⟩, ?_⟩
  intro T hT
  choose C ηU ηS hdata using fun e ↦ separatrixFirstVariation (D e) T hT
  let U : Set (Edge s → ℝ) := ⋂ e, (C e).parameters
  have hU : IsOpen U := isOpen_iInter_of_finite fun e ↦ (C e).parameters_open
  have hU0 : (0 : Edge s → ℝ) ∈ U := mem_iInter.mpr fun e ↦ (C e).zero_mem
  have hsub (e : Edge s) : U ⊆ (C e).parameters := fun _ hq ↦ mem_iInter.mp hq e
  refine ⟨C, U, hU, hU0, ?_, ?_⟩
  · apply contDiffOn_pi.mpr
    intro e
    obtain ⟨_, _, _, _, hg, _⟩ := hdata e
    exact hg.mono (hsub e)
  · intro e
    obtain ⟨hui, hsi, hu, hs, hg, hu0, hs0, hg0, hou, hos, hru, hrs,
      hsu, hss, hd, hvar, _⟩ := hdata e
    obtain ⟨_, _, _, _, _, hsec, _⟩ := hextra e
    obtain ⟨_, _, hk, hlimu, hlims, hforcing⟩ := hbounds e
    rw [hsec] at hd hvar
    change deriv ((D e).F ∘ (S e).parametrization) 0 ≠ 0 at hd
    let a : ℝ := (deriv ((D e).F ∘ (S e).parametrization) 0)⁻¹
    let B (b : Edge s) (t : ℝ) :=
      fderiv ℝ (D e).F ((D e).gamma t) ((D e).Y b ((D e).gamma t)) /
        (D e).timeFactor T ((D e).gamma t)
    let zU (b : Edge s) (t : ℝ) :=
      fderiv ℝ (fun q ↦ (D e).F (ηU e q t)) 0 (Pi.single b 1)
    let zS (b : Edge s) (t : ℝ) :=
      fderiv ℝ (fun q ↦ (D e).F (ηS e q t)) 0 (Pi.single b 1)
    have hv (b : Edge s) :
        ContinuousOn (zU b) (Iic 0) ∧ ContinuousOn (zS b) (Ici 0) ∧
        (∀ t < 0, HasDerivAt (zU b) ((D e).cofactorAlong t * zU b t + B b t) t) ∧
        (∀ t > 0, HasDerivAt (zS b) ((D e).cofactorAlong t * zS b t + B b t) t) ∧
        Tendsto (fun t ↦ (D e).integratingFactor t * zU b t) atBot (𝓝 0) ∧
        Tendsto (fun t ↦ (D e).integratingFactor t * zS b t) atTop (𝓝 0) ∧
        deriv ((D e).F ∘ (S e).parametrization) 0 *
          fderiv ℝ (C e).gap 0 (Pi.single b 1) = zU b 0 - zS b 0 := by
      have hv := hvar (Pi.single b 1)
      simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, one_smul] at hv
      obtain ⟨hcu, hcs, hdu, hds, hbu, hbs, hc⟩ := hv
      exact ⟨hcu, hcs,
        fun t ht ↦ (hdu t ht.le).hasDerivAt (Iic_mem_nhds ht),
        fun t ht ↦ (hds t ht.le).hasDerivAt (Ici_mem_nhds ht),
        hlimu _ hbu, hlims _ hbs, hc⟩
    have hderiv (b : Edge s) : fderiv ℝ (C e).gap 0 (Pi.single b 1) =
        a * ∫ t, (D e).integratingFactor t * B b t := by
      obtain ⟨hBc, hBi, _, _⟩ := hforcing T hT b
      obtain ⟨hcu, hcs, hdu, hds, hlu, hls, hc⟩ := hv b
      have hj := integratingFactorJump (D e).cofactorAlong (B b) (zU b) (zS b)
        hk hBc hcu hcs (fun t ht ↦ hdu t ht) (fun t ht ↦ hds t ht) hBi hlu hls
      calc
        _ = a * (deriv ((D e).F ∘ (S e).parametrization) 0 *
            fderiv ℝ (C e).gap 0 (Pi.single b 1)) := by
          dsimp [a]
          rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
        _ = _ := by rw [hc, hj]; rfl
    refine ⟨hsub e, ?_, hu.mono (hsub e), hs.mono (hsub e), hg.mono (hsub e),
      hu0, hs0, hg0, ?_, ηU e, ηS e, ?_, ?_, ?_, ?_⟩
    · intro q hq
      exact ⟨⟨(C e).unstableCoordinate q, (hui q (hsub e hq) _).mpr rfl,
        fun x hx ↦ (hui q (hsub e hq) x).mp hx⟩,
        ⟨(C e).stableCoordinate q, (hsi q (hsub e hq) _).mpr rfl,
        fun x hx ↦ (hsi q (hsub e hq) x).mp hx⟩⟩
    · intro b
      obtain ⟨_, hBi, hPi, hI⟩ := hforcing T hT b
      have hdiff := (hg.contDiffAt ((C e).parameters_open.mem_nhds
        (C e).zero_mem)).differentiableAt (by simp)
      have hdir : HasDerivAt (fun u : ℝ ↦ (C e).gap (u • Pi.single b (1 : ℝ)))
          (fderiv ℝ (C e).gap 0 (Pi.single b 1)) 0 := hasDerivAt_along_line hdiff _
      refine ⟨hBi, hPi, ?_, hderiv b, ?_⟩
      · simpa only [hderiv b] using hdir
      · rw [hderiv b]
        simpa only [mul_ite, mul_zero] using congrArg (fun r : ℝ ↦ a * r) hI
    · intro q hq
      obtain ⟨hcurveU, hzeroU, _, hlimitU⟩ := hou q (hsub e hq)
      obtain ⟨hcurveS, hzeroS, _, hlimitS⟩ := hos q (hsub e hq)
      exact ⟨hcurveU, hcurveS, hzeroU, hzeroS, hlimitU, hlimitS⟩
    · intro t ht
      refine ⟨hru t ht, ?_⟩
      exact ((hsu 0 (C e).zero_mem t ht).comp 0
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    · intro t ht
      refine ⟨hrs t ht, ?_⟩
      exact ((hss 0 (C e).zero_mem t ht).comp 0
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    · intro b
      exact (hv b).2.2

end Hilbert16.Melnikov
