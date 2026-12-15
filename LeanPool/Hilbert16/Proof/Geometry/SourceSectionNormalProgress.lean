/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionTransversality
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.HostNormalPrefactor
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import LeanPool.Hilbert16.Proof.Geometry.SourceRegularEdgeFrame
public import LeanPool.Hilbert16.Proof.Analysis.PlanarTransverseNormalEstimate
public import LeanPool.Hilbert16.Analysis.Calculus.RegularFactorSignedDistance

/-!
# Quantitative normal progress of the original source section

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 166–250, and the regular transition discussion at lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4.
DAG node: `G08_SourceSectionNormalProgress`.

This is a stage 2 statement of the quantitative regular-edge estimate needed to
exclude accumulation of the original section on other regular boundary points.
The active factor is exactly the source polynomial transported to the frozen target
plane. The section is not shortened, and its coordinate need not extend to either
endpoint. The caller supplies one orientation sign for the whole section.

The three auxiliary nodes `G08_SourceRegularEdgeFrame`,
`G08_PlanarTransverseNormalEstimate` and `G08_RegularFactorSignedDistance` are
separate proof obligations. The proof below records their full parent reduction.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open Set HostSourceFamily
open Hilbert16Target (Plane)

/-- Near any open source edge point, the signed derivative of its actual active factor
dominates the speed of every part of the original section visiting that neighborhood.
The same factor has the same three signs as the signed distance to the source domain.

Source: §§2.1–2.3, lines 166–250, and lines 269–274 of the source TeX;
DAG `G08_SourceSectionNormalProgress`. This expands an omitted quantitative detail of
the original section argument, without changing the polynomial host or its factors.

Proof relative to the named DAG dependencies:
1. Fix the arbitrary open-edge point p = edgePoint d j t0. Put
   f_i(z) = factor s i (C z), let F be the active f_i, and let g be the vector of
   evaluations of the two formal partials of its source polynomial. Apply
   `G08_SourceRegularEdgeFrame`. It gives F(p) = 0, strict negativity of the two
   inactive factors, g(p) nonzero, a positive scalar kappa, and an actual source
   perturbation Y with det(X(p),Y(p)) nonzero and X(p) = kappa*J(g(p)), where
   X = parameterField d T (0,0) and J(g) = (-g(1),g(0)). The auxiliary sampling
   specification is obtained from d.two_le; neither sampling existence nor
   independence of the fields is a new hypothesis.
2. Apply `uniform_perturbation_det_bound H` from `G08_SourceSectionTransversality`
   to get delta > 0 valid for every original section coordinate and perturbation.
   For the Y from step 1, it gives delta*abs(det(v,Y(z))) <= abs(det(v,X(z)))
   whenever z = sigma(r), v = deriv sigma r, and r belongs to the original I.
   `G05_HostSourceSmoothness` restricted to parameter zero makes X continuous;
   `G14D_PolynomialJacobian` makes the polynomial fields Y and g continuous.
3. Apply `G08_PlanarTransverseNormalEstimate` to these fields and delta,kappa.
   Concretely, Cramer's identity and the perturbation determinant bound imply
   delta*abs(det(X,Y))*norm(v) <= (norm(X)+delta*norm(Y))*abs(det(v,X)).
   Let D = abs(det(X(p),Y(p))) > 0 and
   M = norm(X(p))+1+delta*(norm(Y(p))+1) > 0. Continuity gives a neighborhood
   with abs(det(X,Y)) >= D/2 and norm(X)+delta*norm(Y) <= M, hence
   c0*norm(v) <= abs(det(v,X)) with c0 = delta*D/(2*M) > 0. The supplied
   orientation identifies this absolute value with epsilon*det(v,X).
   Put W(z) = kappa*J(g(z)); W(p) = X(p). In Plane's sup norm,
   abs(det(v,w)) <= 2*norm(v)*norm(w). Shrink the neighborhood so that
   norm(X-W) <= c0/4. Subtract the determinant error to obtain
   (c0/2)*norm(v) <= epsilon*det(v,W). Expand the determinant and divide by
   kappa to get k*norm(v) <= epsilon*(g(z)(0)*v(0)+g(z)(1)*v(1)),
   where k = c0/(2*kappa) > 0. Choose Rn > 0 whose closed ball lies in this
   neighborhood. The constants are uniform over all original section coordinates.
4. For each source factor, `eval_factor` from `G05_HostNormalPrefactor` identifies
   f_i with evaluation of the specified scalar polynomial. Apply
   `G14D_PolynomialJacobian` to the field with both output polynomials equal to
   that factor and project one output. It gives C1 regularity and
   dF(z)(v) = g(z)(0)*v(0)+g(z)(1)*v(1). Evaluation on the two coordinate
   basis vectors shows dF(p) is nonzero, since g(p) is nonzero. The simultaneous
   strict sublevel set of the three f_i is exactly the displayed Omega.
5. Apply `G08_RegularFactorSignedDistance`. A fixed direction w with dF(p)(w)<0
   exists because dF(p) is nonzero. On a small neighborhood the same directional
   derivative is negative and the inactive factors remain negative. At every
   zero of F in that neighborhood, the derivative along z+h*w shows F(z+h*w)<0
   for small h>0. These interior points converge to z. Thus the active zero
   points lie in closure Omega but outside Omega; positive active values lie
   outside closure Omega, and negative ones lie in Omega. The argument at p
   also proves Omega is nonempty, while p witnesses its nonempty complement.
   The independent `G08_SignedDistanceSides` identifies these three cases with
   the three signs of b. Choose Rs > 0 whose closed ball lies in this neighborhood.
   No derivative of b is used.
6. Take R = min(Rn,Rs) > 0. Its closed ball lies in both preceding closed balls.
   On the original open I, section smoothness gives its ordinary derivative.
   `M_C11_CurveChainRule` identifies deriv(F composed with sigma)(r) with
   dF(sigma(r))(deriv sigma r). Substitute the formula from step 4 into step 3
   for every r whose image lies in this closed ball. Step 5 gives all three
   sign equivalences on the ball, and step 1 gives F(p) = 0. Collect these
   conclusions with the same supplied epsilon.

Edge cases: T = 0 is allowed, since the source time factor is then one. Either
epsilon = 1 or epsilon = -1 is allowed. The edge j need not equal the section's
label e; all three source components, including the bottom C edge, are included.
The endpoints t0 = 0,1 are excluded because the source field vanishes at saddles.
The closed ball includes its sphere, and every return of the section to that ball
is controlled without bounding the section derivative or extending its endpoints.
-/
theorem source_section_normal_progress {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (H : Data d T) (e : Edge s)
    (ε : ℝ) (hε : |ε| = 1)
    (horient : ∀ r ∈ Ioo (-(H.localData e).crossSection.radius)
        (H.localData e).crossSection.radius,
      let v := deriv (H.localData e).crossSection.parametrization r
      let X := parameterField d T (0, 0) ((H.localData e).crossSection.parametrization r)
      0 < ε * (v 0 * X 1 - v 1 * X 0))
    (j : Edge s) (t0 : ℝ) (ht0 : t0 ∈ Ioo (0 : ℝ) 1) :
    let S := (H.localData e).crossSection
    let σ := S.parametrization
    let C : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    let Ω : Set Plane := C ⁻¹' ChebyshevData.domain s
    let b : Plane → ℝ := fun z ↦ Metric.infDist z (closure Ω) - Metric.infDist z Ωᶜ
    let p := edgePoint d j t0
    let F : Plane → ℝ := fun z ↦
      ChebyshevGeometry.factor s (d.labeling.geometry.active j) (C z)
    ∃ k : ℝ, 0 < k ∧ ∃ R : ℝ, 0 < R ∧ F p = 0 ∧
      (∀ z ∈ Metric.closedBall p R,
        (F z < 0 ↔ b z < 0) ∧ (F z = 0 ↔ b z = 0) ∧ (0 < F z ↔ 0 < b z)) ∧
      ∀ r ∈ Ioo (-S.radius) S.radius, σ r ∈ Metric.closedBall p R →
        k * ‖deriv σ r‖ ≤ ε * deriv (F ∘ σ) r := by
  classical
  let S := (H.localData e).crossSection
  let σ := S.parametrization
  let C : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Ω : Set Plane := C ⁻¹' ChebyshevData.domain s
  let b : Plane → ℝ := fun z ↦ Metric.infDist z (closure Ω) - Metric.infDist z Ωᶜ
  let p := edgePoint d j t0
  let a := d.labeling.geometry.active j
  let f : Fin 3 → Plane → ℝ := fun i z ↦ ChebyshevGeometry.factor s i (C z)
  let F := f a
  let c := (perturbationData d).component j
  let P := PerturbationFamily.componentPolynomial (perturbationData d) c
  let g : Plane → Plane := fun z i ↦ MvPolynomial.eval z (MvPolynomial.pderiv i P)
  let X : Plane → Plane := parameterField d T (0, 0)
  let κ := MvPolynomial.eval p (PerturbationFamily.timeFactor (perturbationData d) T) *
    MvPolynomial.eval p (weight d c 0) *
      MvPolynomial.eval p (PerturbationFamily.complementProduct (perturbationData d) c)
  change ∃ k : ℝ, 0 < k ∧ ∃ R : ℝ, 0 < R ∧ F p = 0 ∧
    (∀ z ∈ Metric.closedBall p R,
      (F z < 0 ↔ b z < 0) ∧ (F z = 0 ↔ b z = 0) ∧ (0 < F z ↔ 0 < b z)) ∧
    ∀ r ∈ Ioo (-S.radius) S.radius, σ r ∈ Metric.closedBall p R →
      k * ‖deriv σ r‖ ≤ ε * deriv (F ∘ σ) r
  obtain ⟨hzero, hinactive, _, hgzero, hκ, hrot, β, _, _, _, _, hXY⟩ :=
    source_regular_edge_frame d T hT j t0 ht0
  let Y := Hilbert16Target.fieldValue (PerturbationFamily.direction (perturbationData d) β)
  change g p ≠ 0 at hgzero
  change 0 < κ at hκ
  change X p = κ • ![-g p 1, g p 0] at hrot
  change X p 0 * Y p 1 - X p 1 * Y p 0 ≠ 0 at hXY
  obtain ⟨δ, hδ, hbound⟩ := uniform_perturbation_det_bound H
  have hX : ContinuousAt X p :=
    ((parameterField_contDiff d T).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt
  have hY : ContinuousAt Y p := (polynomialJacobian _).1.continuous.continuousAt
  have hg : ContinuousAt g p :=
    (polynomialJacobian (fun i ↦ MvPolynomial.pderiv i P)).1.continuous.continuousAt
  obtain ⟨hk, Rn, hRn, hnormal⟩ :=
    planar_transverse_normal_estimate hX hY hg hδ hκ hXY hrot
  -- Identify each actual source factor with its scalar polynomial evaluation.
  have hcoord (z : Plane) : InvariantSaddles.coordinates (C z) = z := by
    ext i
    fin_cases i <;> rfl
  have heval (i : Fin 3) (z : Plane) : f i z =
      MvPolynomial.eval z
        (PerturbationFamily.componentPolynomial (perturbationData d) (factorLabel i)) := by
    simpa only [hcoord] using (eval_factor d i (C z)).symm
  have hf (i : Fin 3) : ContDiff ℝ 1 (f i) := by
    have heq := funext (heval i)
    rw [heq]
    exact (AnalyticOnNhd.eval_mvPolynomial _).contDiff
  have hF : F = fun z ↦ MvPolynomial.eval z P := by
    funext z
    simpa only [P, c, component_factorLabel] using heval a z
  have hderiv (z v : Plane) :
      fderiv ℝ F z v = g z 0 * v 0 + g z 1 * v 1 := by
    rw [hF]
    simpa only [g, Fin.sum_univ_two] using (evalPDeriv P z).2 v
  have hregular : fderiv ℝ (f a) p ≠ 0 := by
    intro hz
    apply hgzero
    funext i
    have hv := hderiv p (Pi.single i 1)
    change fderiv ℝ (f a) p _ = _ at hv
    rw [hz] at hv
    fin_cases i <;> simpa using hv.symm
  have hΩ : {z | ∀ i, f i z < 0} = Ω := by
    ext z
    simp [Ω, f, ChebyshevData.domain, ChebyshevGeometry.factor, Fin.forall_fin_succ]
  obtain ⟨Rs, hRs, hsign⟩ := regularFactorSignedDistance f hf a p hzero hinactive hregular
  simp only [hΩ] at hsign
  refine ⟨_, hk, min Rn Rs, lt_min hRn hRs, hzero, ?_, ?_⟩
  · intro z hz
    exact hsign z (Metric.closedBall_subset_closedBall (min_le_right _ _) hz)
  · intro r hr hz
    have hσ : HasDerivAt σ (deriv σ r) r :=
      ((S.parametrization_smooth.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
        (by simp)).hasDerivAt
    have hchain := ((hf a).differentiable (by norm_num)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt r hσ
    have heq : deriv (F ∘ σ) r =
        g (σ r) 0 * deriv σ r 0 + g (σ r) 1 * deriv σ r 1 := by
      rw [hchain.deriv]
      exact hderiv (σ r) (deriv σ r)
    rw [heq]
    exact hnormal (σ r) (Metric.closedBall_subset_closedBall (min_le_left _ _) hz)
      (deriv σ r) ε hε (hbound e β r hr) (le_of_lt (horient r hr))

end Hilbert16.HostSectionGaps
