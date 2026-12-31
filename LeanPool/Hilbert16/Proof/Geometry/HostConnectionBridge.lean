/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Algebra.MvPolynomial.ThreeFactorCofactors
public import LeanPool.Hilbert16.Analysis.Calculus.ClosedIntervalSmoothExtension
public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSaddleData
public import LeanPool.Hilbert16.Proof.Geometry.HostSaddleConnections
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.HostReferenceCoordinates
public import LeanPool.Hilbert16.Proof.Analysis.InjectiveOrbitRegular
public import LeanPool.Hilbert16.Proof.Geometry.PerturbationAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.HostLocalSections
public import Mathlib.Analysis.Analytic.Polynomial
public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSpeedJet
public import LeanPool.Hilbert16.Proof.Geometry.HostComplementSimpleZeros
public import LeanPool.Hilbert16.Analysis.Calculus.MvPolynomialEvalPDeriv

/-!
# The specified source host supplies the Melnikov connection data

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 170–249; `coord/PROOF_ROUTE.md`, Section 2, item 3.
DAG node: `G06H_HostConnectionBridge`.

The witnesses use the existing source weights and polynomial family at the nominal
ratio slice `τ = 0`. Their reference trajectories use the original `X0` time.
The square in the normal forcing is the Euclidean coordinate sum of squares.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov

open Hilbert16Target (Plane fieldValue)
open HostSourceFamily

private theorem perturbationAtNominalRatio {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (q : Edge s → ℝ) (z : Plane) :
    let p := perturbationData d
    HostSourceFamily.field d T q 0 z =
      MvPolynomial.eval z (PerturbationFamily.timeFactor p T) •
        fieldValue (unperturbedField d 0) z +
      ∑ b, q b • fieldValue (PerturbationFamily.direction p b) z := by
  ext j
  simp [HostSourceFamily.field, polynomialField, PerturbationFamily.field,
    fieldValue, Finset.sum_apply]

private theorem nominalCofactor {s : ℕ} (d : HostSourceFamily.Data s) (e : Edge s) :
    let p := perturbationData d
    let F := fun z : Plane ↦ MvPolynomial.eval z
      (PerturbationFamily.componentPolynomial p (p.component e))
    ∃ K : MvPolynomial (Fin 2) ℝ, ∀ z,
      fderiv ℝ F z (fieldValue (unperturbedField d 0) z) = MvPolynomial.eval z K * F z := by
  let p := perturbationData d
  let F (z : Plane) := MvPolynomial.eval z
    (PerturbationFamily.componentPolynomial p (p.component e))
  change ∃ K : MvPolynomial (Fin 2) ℝ, ∀ z,
    fderiv ℝ F z (fieldValue (unperturbedField d 0) z) = MvPolynomial.eval z K * F z
  obtain ⟨K, hK⟩ := threeFactorCofactors p.A p.B p.C
    ![weight d .A 0, weight d .B 0, weight d .C 0]
  have h (i : Fin 3) (z : Plane) := congrArg (MvPolynomial.eval z) (hK i)
  cases he : p.component e
  · refine ⟨K 0, fun z ↦ ?_⟩
    rw [(evalPDeriv _ z).2]
    simpa [F, he, unperturbedField, rotatedGradient, PerturbationFamily.gradient,
      PerturbationFamily.componentPolynomial, PerturbationFamily.complementProduct,
      fieldValue, p, mul_assoc] using h 0 z
  · refine ⟨K 1, fun z ↦ ?_⟩
    rw [(evalPDeriv _ z).2]
    simpa [F, he, unperturbedField, rotatedGradient, PerturbationFamily.gradient,
      PerturbationFamily.componentPolynomial, PerturbationFamily.complementProduct,
      fieldValue, p, mul_assoc] using h 1 z
  · refine ⟨K 2, fun z ↦ ?_⟩
    rw [(evalPDeriv _ z).2]
    simpa [F, he, unperturbedField, rotatedGradient, PerturbationFamily.gradient,
      PerturbationFamily.componentPolynomial, PerturbationFamily.complementProduct,
      fieldValue, p, mul_assoc] using h 2 z

private theorem extendEdgeSmoothly (c : ℝ → Plane)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ c r) :
    ∃ cb : ℝ → Plane, ContDiff ℝ ∞ cb ∧ EqOn cb c (Icc 0 1) ∧
      EqOn (deriv cb) (deriv c) (Icc 0 1) := by
  have hex (i : Fin 2) :=
    closedIntervalSmoothExtension (fun r ↦ c r i) 0 1 zero_lt_one
      (fun r hr ↦ contDiffAt_pi.mp (hc r hr) i)
  choose g hg hge using hex
  let cb : ℝ → Plane := fun r i ↦ g i r
  have hcb : ContDiff ℝ ∞ cb := contDiff_pi.mpr hg
  have hceq : EqOn cb c (Icc 0 1) := fun r hr ↦ funext (fun i ↦ hge i hr)
  refine ⟨cb, hcb, hceq, ?_⟩
  intro r hr
  have hu := uniqueDiffOn_Icc zero_lt_one r hr
  rw [← (hcb.differentiable (by simp) r).derivWithin hu,
    ← ((hc r hr).differentiableAt (by simp)).derivWithin hu]
  exact derivWithin_congr hceq (hceq hr)

private theorem fieldValue_eq_zero_at_coordinates
    (P : Hilbert16Target.PolynomialVectorField) (a : ℝ × ℝ)
    (ha : InvariantSaddles.pairValue P a = 0) :
    fieldValue P (InvariantSaddles.coordinatesEquiv a) = 0 := by
  ext i
  fin_cases i
  · exact congrArg Prod.fst ha
  · exact congrArg Prod.snd ha

private theorem centeredCompleteConnection (P : Hilbert16Target.PolynomialVectorField)
    (E : Set (ℝ × ℝ)) (a b : ℝ × ℝ)
    (h : InvariantSaddles.IsCompleteConnection (InvariantSaddles.pairValue P) E a b)
    (z : Plane) (hz : z ∈ InvariantSaddles.coordinates '' E) :
    let X := fieldValue P
    let C := InvariantSaddles.coordinatesEquiv
    ∃ γ : ℝ → Plane, IsIntegralCurve γ (fun _ ↦ X) ∧ Function.Injective γ ∧
      range γ = InvariantSaddles.coordinates '' E ∧ (∀ t, X (γ t) ≠ 0) ∧
      Tendsto γ atBot (𝓝 (C a)) ∧ Tendsto γ atTop (𝓝 (C b)) ∧ γ 0 = z := by
  let X := fieldValue P
  let C := InvariantSaddles.coordinatesEquiv
  have hC (x : ℝ × ℝ) : C x = InvariantSaddles.coordinates x := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨_, _, _, η, hinj, hrange, hη, hback, hforward⟩ := h
  obtain ⟨x, hx, hxS⟩ := hz
  obtain ⟨t₀, ht₀⟩ := hrange.symm ▸ hx
  let γ : ℝ → Plane := fun t ↦ C (η (t + t₀))
  have hγ : IsIntegralCurve γ (fun _ ↦ X) := by
    intro t
    have ht := C.hasFDerivAt.comp_hasDerivAt t
      ((hη (t + t₀)).scomp t ((hasDerivAt_id t).add_const t₀))
    change HasDerivAt γ (C (1 • C.symm (X (γ t)))) t at ht
    simpa only [one_smul, C.apply_symm_apply] using ht
  have hγinj : Function.Injective γ := fun t u heq ↦
    add_right_cancel (hinj (C.injective heq))
  refine ⟨γ, hγ, hγinj, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨η (t + t₀), hrange ▸ mem_range_self _, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, rfl⟩ := hrange.symm ▸ hy
      exact ⟨t - t₀, by simp [γ, hC]⟩
  · exact Hilbert16.injectiveOrbit_regular X
      ((InvariantSaddles.fieldValue_smooth _).of_le (by simp)) γ hγ hγinj
  · exact C.continuous.continuousAt.tendsto.comp
      (hback.comp (tendsto_atBot_add_const_right _ t₀ tendsto_id))
  · exact C.continuous.continuousAt.tendsto.comp
      (hforward.comp (tendsto_atTop_add_const_right _ t₀ tendsto_id))
  · simpa [γ, ht₀, hC] using hxS

/- The auxiliary field at T = 1 changes only the positive scale of the endpoint jets. -/
private theorem nominalEndpointSpectrum {s : ℕ} (d : HostSourceFamily.Data s)
    (e : Edge s) (cb : ℝ → Plane)
    (hceq : EqOn cb (HostSectionGaps.edgePoint d e) (Icc 0 1))
    (hdeq : EqOn (deriv cb) (deriv (HostSectionGaps.edgePoint d e)) (Icc 0 1))
    (hb0 : cb 0 = InvariantSaddles.coordinatesEquiv (d.labeling.geometry.vertex e))
    (hb1 : cb 1 = InvariantSaddles.coordinatesEquiv
      (d.labeling.geometry.vertex (ChebyshevGeometry.next e)))
    (hτ : |(0 : ℝ)| < ratioRadius d) :
    let X := fieldValue (unperturbedField d 0)
    ∃ lm mm lp mp : ℝ, 0 < lm ∧ 0 < mm ∧ 0 < lp ∧ 0 < mp ∧
      fderiv ℝ X (cb 0) (deriv cb 0) = lm • deriv cb 0 ∧
      Module.End.HasEigenvalue (fderiv ℝ X (cb 0)).toLinearMap (-mm) ∧
      fderiv ℝ X (cb 1) (deriv cb 1) = (-mp) • deriv cb 1 ∧
      Module.End.HasEigenvalue (fderiv ℝ X (cb 1)).toLinearMap lp := by
  let X := fieldValue (unperturbedField d 0)
  let p := perturbationData d
  obtain ⟨O, A, _, _, _, _, _, _, _, _, _, hspec⟩ :=
    sourceEdgeSpeedJet d 1 zero_lt_one e
  obtain ⟨ha, hb, ht0, ht1, ⟨a, v, ha', hv, hev⟩, ⟨b, w, hb', hw, hew⟩⟩ :=
    hspec 0 0 hτ
  let H (z : Plane) := MvPolynomial.eval z (PerturbationFamily.timeFactor p 1)
  have hH (z : Plane) : 0 < H z :=
    lt_of_lt_of_le zero_lt_one (PerturbationFamily.timeFactor_one_le p 1 (by norm_num) z)
  have he0 : HostSectionGaps.edgePoint d e 0 = cb 0 :=
    (hceq (by norm_num)).symm
  have he1 : HostSectionGaps.edgePoint d e 1 = cb 1 :=
    (hceq (by norm_num)).symm
  have hd0 : deriv (HostSectionGaps.edgePoint d e) 0 = deriv cb 0 :=
    (hdeq (by norm_num)).symm
  have hd1 : deriv (HostSectionGaps.edgePoint d e) 1 = deriv cb 1 :=
    (hdeq (by norm_num)).symm
  have hj0 : fderiv ℝ (parameterField d 1 (0, 0)) (cb 0) =
      H (cb 0) • fderiv ℝ X (cb 0) := by
    rw [hb0]
    exact (vertex_jet d 1 0 0 e).2
  have hj1 : fderiv ℝ (parameterField d 1 (0, 0)) (cb 1) =
      H (cb 1) • fderiv ℝ X (cb 1) := by
    rw [hb1]
    exact (vertex_jet d 1 0 0 _).2
  have hdiv (z : Plane) (v : Plane) (a : ℝ)
      (h : (H z • fderiv ℝ X z) v = a • v) :
      fderiv ℝ X z v = (a / H z) • v := by
    have h' := congrArg (fun u : Plane ↦ (H z)⁻¹ • u) h
    simpa only [smul_apply, smul_smul,
      inv_mul_cancel₀ (hH z).ne', one_smul, div_eq_mul_inv, mul_comm] using h'
  rw [he0, hd0, hj0] at ht0
  rw [he1, hd1, hj1] at ht1
  rw [he0, hj0] at hev
  rw [he1, hj1] at hew
  refine ⟨deriv (A 0) 0 / H (cb 0), -a / H (cb 0),
    b / H (cb 1), -deriv (A 0) 1 / H (cb 1),
    div_pos ha (hH _), div_pos (neg_pos.mpr ha') (hH _),
    div_pos hb' (hH _), div_pos (neg_pos.mpr hb) (hH _), hdiv _ _ _ ht0, ?_, ?_, ?_⟩
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    change fderiv ℝ X (cb 0) v = _
    simpa only [neg_div, neg_neg] using hdiv _ _ _ hev
  · simpa only [neg_div, neg_neg] using hdiv _ _ _ ht1
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
    exact ⟨Module.End.mem_eigenspace_iff.mpr (hdiv _ _ _ hew), hw⟩

private theorem sectionNormalization
    (P : MvPolynomial (Fin 2) ℝ) (X : Plane → Plane) (S : SeparatrixGap.SignedSection)
    (hregular : fderiv ℝ (fun z : Plane ↦ MvPolynomial.eval z P) (S.parametrization 0) ≠ 0)
    (htangent : fderiv ℝ (fun z : Plane ↦ MvPolynomial.eval z P) (S.parametrization 0)
      (X (S.parametrization 0)) = 0)
    (htransverse : X (S.parametrization 0) 0 * (deriv S.parametrization 0) 1 -
      X (S.parametrization 0) 1 * (deriv S.parametrization 0) 0 ≠ 0) :
    deriv ((fun z : Plane ↦ MvPolynomial.eval z P) ∘ S.parametrization) 0 ≠ 0 := by
  let F : Plane → ℝ := fun z ↦ MvPolynomial.eval z P
  have hpoly : ContDiff ℝ ∞ F := (AnalyticOnNhd.eval_mvPolynomial P).contDiff
  have hS : DifferentiableAt ℝ S.parametrization 0 :=
    (S.parametrization_smooth.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩)).differentiableAt
      (by simp)
  have hchain : deriv (F ∘ S.parametrization) 0 =
      fderiv ℝ F (S.parametrization 0) (deriv S.parametrization 0) :=
    ((hpoly.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      hS.hasDerivAt).deriv
  change deriv (F ∘ S.parametrization) 0 ≠ 0
  intro hzero
  rw [hchain] at hzero
  let z := S.parametrization 0
  let v := X z
  let w := deriv S.parametrization 0
  let a (j : Fin 2) := MvPolynomial.eval z (MvPolynomial.pderiv j P)
  have hv : a 0 * v 0 + a 1 * v 1 = 0 := by
    rw [(evalPDeriv P z).2] at htangent
    simpa [a, v, Fin.sum_univ_two] using htangent
  have hw : a 0 * w 0 + a 1 * w 1 = 0 := by
    rw [(evalPDeriv P z).2] at hzero
    simpa [a, w, Fin.sum_univ_two] using hzero
  have hdet : v 0 * w 1 - v 1 * w 0 ≠ 0 := htransverse
  have ha0 : a 0 = 0 := by
    apply (mul_eq_zero.mp (show a 0 * (v 0 * w 1 - v 1 * w 0) = 0 by
      linear_combination w 1 * hv - v 1 * hw)).resolve_right hdet
  have ha1 : a 1 = 0 := by
    apply (mul_eq_zero.mp (show a 1 * (v 0 * w 1 - v 1 * w 0) = 0 by
      linear_combination v 0 * hw - w 0 * hv)).resolve_right hdet
  apply hregular
  ext u
  rw [(evalPDeriv _ z).2]
  change ∑ j : Fin 2, a j * u j = 0
  simp [Fin.sum_univ_two, ha0, ha1]

private theorem nominalLocalSections {s : ℕ} (d : HostSourceFamily.Data s)
    (S : Edge s → SeparatrixGap.SignedSection)
    (hcenter : ∀ e, (S e).parametrization 0 ∈
      InvariantSaddles.coordinates '' edgeSet d.labeling.geometry e)
    (htransverse : ∀ e,
      fieldValue (unperturbedField d 0) ((S e).parametrization 0) 0 *
          (deriv (S e).parametrization 0) 1 -
        fieldValue (unperturbedField d 0) ((S e).parametrization 0) 1 *
          (deriv (S e).parametrization 0) 0 ≠ 0)
    (hτ : |(0 : ℝ)| < ratioRadius d) (T : ℝ) (hT : 0 ≤ T) :
    ∃ U : Set (Edge s → ℝ), IsOpen U ∧ 0 ∈ U ∧
      ∃ L : (e : Edge s) → SeparatrixGap.LocalData U (fun q ↦ HostSourceFamily.field d T q 0),
        ∀ e,
          (L e).crossSection.radius ≤ (S e).radius ∧
          (L e).crossSection.parametrization = (S e).parametrization ∧
          (L e).crossSection.coordinate = (S e).coordinate ∧
          (∀ q ∈ U,
            (L e).outgoing.equilibrium q = HostSectionGaps.vertexPoint d e ∧
            (L e).incoming.equilibrium q =
              HostSectionGaps.vertexPoint d (ChebyshevGeometry.next e)) ∧
          ContDiffOn ℝ ∞ (L e).unstableCoordinate U ∧
          ContDiffOn ℝ ∞ (L e).stableCoordinate U ∧
          ContDiffOn ℝ ∞ (L e).gap U := by
  let p := perturbationData d
  let X := fieldValue (unperturbedField d 0)
  obtain ⟨hsad, hcon⟩ := hostSaddleConnections d T hT 0 hτ
  have htr (e : Edge s) :
      deriv (S e).parametrization 0 0 *
          HostSourceFamily.field d T 0 0 ((S e).parametrization 0) 1 -
        deriv (S e).parametrization 0 1 *
          HostSourceFamily.field d T 0 0 ((S e).parametrization 0) 0 ≠ 0 := by
    rw [perturbationAtNominalRatio]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Pi.smul_apply,
      smul_eq_mul]
    have ht : 0 < MvPolynomial.eval ((S e).parametrization 0)
        (PerturbationFamily.timeFactor p T) :=
      lt_of_lt_of_le zero_lt_one (PerturbationFamily.timeFactor_one_le p T hT _)
    have he := mul_ne_zero ht.ne' (htransverse e)
    intro hz
    apply he
    change _ * (X _ 0 * _ - X _ 1 * _) = 0
    linear_combination -hz
  obtain ⟨U, hU, hU0, L, hL⟩ :=
    hostLocalSections d T 0 (hsad 0) hcon S hcenter htr
  refine ⟨U, hU, hU0, L, fun e ↦ ?_⟩
  obtain ⟨hr, hp, hc, he, hu, hs, hg, _⟩ := hL e
  exact ⟨hr, hp, hc, he, hu, hs, hg⟩

private theorem edgeExtension {s : ℕ} (d : HostSourceFamily.Data s) (e : Edge s) :
    let C := InvariantSaddles.coordinatesEquiv
    let c := fun r ↦ C (d.labeling.geometry.edge e r)
    ∃ cb : ℝ → Plane, ContDiff ℝ ∞ cb ∧ EqOn cb c (Icc 0 1) ∧
      EqOn (deriv cb) (deriv c) (Icc 0 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, deriv c r = C (deriv (d.labeling.geometry.edge e) r)) ∧
      cb 0 = C (d.labeling.geometry.vertex e) ∧
      cb 1 = C (d.labeling.geometry.vertex (ChebyshevGeometry.next e)) ∧
      cb '' Ioo (0 : ℝ) 1 =
        InvariantSaddles.coordinates '' edgeSet d.labeling.geometry e := by
  intro C c
  have hC (x : ℝ × ℝ) : C x = InvariantSaddles.coordinates x := by
    ext i
    fin_cases i <;> rfl
  have hc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ c r :=
    C.contDiff.contDiffAt.comp r (d.labeling.geometry.edge_smooth e r hr)
  obtain ⟨cb, hcb, hceq, hdeq⟩ := extendEdgeSmoothly c hc
  refine ⟨cb, hcb, hceq, hdeq, fun r hr ↦ ?_, ?_, ?_, ?_⟩
  · exact (C.hasFDerivAt.comp_hasDerivAt r
      ((d.labeling.geometry.edge_smooth e r hr).differentiableAt (by simp)).hasDerivAt).deriv
  · rw [hceq (by norm_num)]
    exact congrArg C (d.labeling.geometry.edge_start e)
  · rw [hceq (by norm_num)]
    exact congrArg C (d.labeling.geometry.edge_finish e)
  · rw [Set.image_congr (fun r hr ↦ hceq (Ioo_subset_Icc_self hr))]
    simp only [c, hC, edgeSet, Set.image_image]

private theorem componentForcing {s : ℕ} (d : HostSourceFamily.Data s) (e b : Edge s) (z : Plane)
    (hz : MvPolynomial.eval z (PerturbationFamily.componentPolynomial (perturbationData d)
      ((perturbationData d).component e)) = 0) :
    let p := perturbationData d
    let F := fun z : Plane ↦ MvPolynomial.eval z
      (PerturbationFamily.componentPolynomial p (p.component e))
    (p.component b = p.component e →
      fderiv ℝ F z (fieldValue (PerturbationFamily.direction p b) z) =
        MvPolynomial.eval z (PerturbationFamily.complementProduct p (p.component e)) ^ 2 *
          MvPolynomial.eval z (p.P b) * ∑ j : Fin 2, (fderiv ℝ F z (Pi.single j 1)) ^ 2) ∧
    (p.component b ≠ p.component e →
      fderiv ℝ F z (fieldValue (PerturbationFamily.direction p b) z) = 0) := by
  intro p F
  constructor
  · intro hb
    rw [(evalPDeriv _ z).2]
    have hpartial (j : Fin 2) : fderiv ℝ F z (Pi.single j 1) =
        MvPolynomial.eval z (MvPolynomial.pderiv j
          (PerturbationFamily.componentPolynomial p (p.component e))) := by
      rw [(evalPDeriv _ z).2]
      fin_cases j <;> simp
    simp only [hpartial]
    simpa only [hb] using PerturbationFamily.direction_normal p b z
  · intro hb
    rw [(PerturbationFamily.offComponent_zero_jet p (p.component e) b z hz hb).1, map_zero]

private theorem connectionSectionFactor {I : Type*} [Fintype I] (C : ConnectionData I)
    (P : MvPolynomial (Fin 2) ℝ) (hP : C.F = fun z ↦ MvPolynomial.eval z P)
    (hdomain : C.domain = univ)
    (htransverse : C.X0 (C.crossSection.parametrization 0) 0 *
        (deriv C.crossSection.parametrization 0) 1 -
      C.X0 (C.crossSection.parametrization 0) 1 *
        (deriv C.crossSection.parametrization 0) 0 ≠ 0) :
    deriv (C.F ∘ C.crossSection.parametrization) 0 ≠ 0 ∧
      (deriv (C.F ∘ C.crossSection.parametrization) 0)⁻¹ ≠ 0 := by
  obtain ⟨r, hr, heq⟩ := C.gamma_range ▸ mem_range_self (0 : ℝ)
  rw [← C.section_zero] at heq
  have hr' := Ioo_subset_Icc_self hr
  have hFz : C.F (C.crossSection.parametrization 0) = 0 := heq ▸ C.F_zero r hr'
  have hFreg : fderiv ℝ C.F (C.crossSection.parametrization 0) ≠ 0 := heq ▸ C.F_regular r hr'
  have htangent := C.cofactor_identity (C.crossSection.parametrization 0)
    (hdomain ▸ mem_univ _)
  rw [hFz, mul_zero] at htangent
  rw [hP] at hFreg htangent ⊢
  have hn := sectionNormalization P C.X0 C.crossSection hFreg htangent htransverse
  exact ⟨hn, inv_ne_zero hn⟩

/-- The exact source host admits structural connection data, simple endpoint zeros of
the complementary factor, and local branches of the same perturbed field.

Source: §§2.1–2.3, lines 170–249; DAG node `G06H_HostConnectionBridge`.

Proof:

1. For the given d take tau=0. ratioRadius=d.ratio(last s)/2 is strictly positive, hence
   |0|<ratioRadius. Use the exact p=perturbationData d and unperturbedField d 0; do not choose an
   existential weight family from invariantSaddles. The input signed sections have their origins
   on the specified open edges and are transverse to this X0.

2. Apply G03_ThreeFactorCofactors to (p.A,p.B,p.C) and the specified three weights at tau=0. Its
   polynomial vector field is exactly unperturbedField d 0 after expanding the definitions. Retain
   its polynomial cofactor witness Kpoly_i. G14D_EvalPDeriv expresses the actual derivative of
   eval F_i applied to X0 as the evaluation of sum_k (pderiv_k F_i)*X0_k; evaluate the supplied
   polynomial identity to obtain dF(X0)=eval(Kpoly_i)*F throughout univ. No identification with an
   existential family of other weights is used. Analytic polynomial evaluation supplies C∞ for
   X0,F,K,Z and all Y_b. G05_PerturbationAlgebra.concentration_nonneg gives Z≥0 on univ. The
   cofactor theorem proof computes K_A=w_B*C*(A_y*B_x-A_x*B_y)+w_C*B*(A_y*C_x-A_x*C_y), and cyclic
   analogues; only its exported identity is needed here.

3. For c0(r)=coordinates(g.edge e r), geometry gives ContDiffAt infinity at every closed-interval
   point. Apply G11D_ClosedIntervalSmoothExtension separately to its two scalar coordinates. The
   resulting c is globally smooth and equals c0 on [0,1]. At each endpoint its derivative equals
   c0_prime by uniqueness of one-sided derivatives; interior derivatives agree by local equality.
   Take arcDomain=univ (or any open neighborhood of [0,1]). Its image lies in the field domain
   univ. Closed-interval injectivity, regularity, endpoints, F=0 and F regular transfer without
   changing any geometric edge. Pointwise ContDiffAt infinity alone is not used to assert a common
   smooth neighborhood of c0.

4. Reuse G11D_SourceEdgeSaddleData at the allowed positive auxiliary value T=1 and tau=0. Its Data
   supplies positive outgoing and negative incoming tangent eigenvalues, and an opposite-sign
   eigenvector at each endpoint, for the exact field V1=(1+Z)X0. G05_HostSourceAlgebra.vertex_jet
   identifies DV1(p)=(1+Z(p))*DX0(p); G05_PerturbationAlgebra gives 1+Z(p)≥1. Divide all
   eigenvalues by this positive scalar. Cancel the nonzero normalizing scalar in each stored unit
   ray; reversing the incoming tangent does not change its eigenvalue. The resulting equations are
   DX0(c_prime(0))=lambdaMinus*c_prime(0), DX0(c_prime(1))=-muPlus*c_prime(1), with positive
   lambdaMinus,muPlus. The divided opposite eigenvalues give positive muMinus,lambdaPlus and the
   two required HasEigenvalue witnesses. Using T=1 only transfers finite-dimensional eigenpairs;
   it neither changes the chosen X0-time orbit nor assumes the T=0 case of a strictly-positive-T
   theorem.

5. Apply hostSaddleConnections with T=0,q=0,tau=0. Simplification identifies its field with
   unperturbedField d 0, and its complete-connection witness gives an injective pair-coordinate
   orbit eta whose range is edgeSet g e and whose limits are the two cyclic vertices. The chosen
   S_e(0) lies on this image; choose t0 with coordinates(eta(t0))=S_e(0). Set
   gamma(t)=coordinates(eta(t+t0)). The linear chain rule gives the X0 integral-curve identity,
   translation preserves injectivity and both infinite-time limits, and bijectivity of t↦t+t0
   gives range gamma=coordinates image edgeSet g e=D_e.openArc. The endpoint zero clauses come
   from the same complete connection. This is the construction in HostReferenceCoordinates; retain
   its original witness to preserve the exact range and injectivity, which the exported
   completeConnection_plane theorem does not itself include in its conclusion. Polynomial
   smoothness and injectiveOrbit_regular give X0(gamma(t))≠0.

6. At each cyclic endpoint the CornerChart identifies two distinct component factors with zero
   values. Translate these identities using eval_component. Apply intersection_zero_jet for every
   b: Y_b=0 and fderiv Y_b=0 at both endpoints. These statements hold for all directions,
   including the direction with the third label, because at least one zero factor occurs in every
   complementary square.

7. Use the original SignedSection S_e. Its entire section image lies in univ; section_zero follows
   from the chosen time shift, and section_transverse is exactly the supplied determinant
   assumption. The previous steps supply all other ConnectionData fields. Since there are finitely
   many edges, choose these witnesses edgewise. No perturbed-hit or parameter-variation hypothesis
   is inserted into the structural record.

8. Unfold ConnectionData.field, timeFactor and the source PerturbationFamily.field. Evaluation
   preserves constants, sums, products and scalar multiples, so D_e.field T
   q=HostSourceFamily.field d T q 0 for every real T and q. This algebraic equality does not
   require T≥0. The open arc, endpoints and section-coordinate equalities follow from steps 3, 5
   and 7.

9. Apply G06H_HostComplementSimpleZeros to the same e and the smooth extension c. It gives Q
   positive in the interior, Q=0 at both endpoints and the two nonzero ordinary endpoint
   derivatives. Polynomial composition gives a C∞ pullback near [0,1]. These are exactly the
   unproved-input hypotheses later consumed by EndpointWeights, now supplied for the host.

10. By G14D_EvalPDeriv, dF_z(v)=sum_j eval z (pderiv_j Fpoly)*v_j and dF_z(Pi.single j 1)=eval z
   (pderiv_j Fpoly). For active b apply direction_normal and substitute these equalities,
   obtaining the exact Q^2 P_b times coordinate-square sum. For other b the active factor F
   vanishes on the arc, so offComponent_zero_jet gives Y_b=0 and the forcing vanishes. At an
   interior point X0 is a nonzero multiple of Jgrad F, and dF≠0; therefore transversality of S_e
   is equivalent to (F∘S_e)_prime(0)≠0 by two-dimensional linear algebra and the chain rule. This
   also supplies the upper caller nonzero section normalization.

11. Fix any finite T≥0. hostSaddleConnections d T gives the exact reference saddles and cyclic
   connections; h_T>0 transfers the supplied section transversality from X0 to h_T X0. Apply
   hostLocalSections with these facts and S. It supplies actual LocalData for
   HostSourceFamily.field d T q 0 on one common open q-neighborhood, with outgoing/incoming
   equilibria the same cyclic vertices and with unchanged section parametrizations and
   coordinates. This reuses the existing saddle-chart and finite-time continuation construction,
   including its branch selection, rather than inferring asymptotic branch identification from
   finite-time ODE uniqueness alone. Restriction to smaller sections is allowed and does not
   change the origin or coordinate germ. The later G06A construction is responsible for its
   particular product-domain GapChoices and variation equations.

The curve may be extended differently outside `[0,1]`; its values and derivatives on
that interval are retained. The original signed sections may have either orientation.
The structural data and original-time orbits are chosen before `T`; only the local
branch neighborhoods may depend on each fixed finite `T ≥ 0`. No weighted endpoint
estimate, Melnikov identity, measure finiteness or matrix-rank conclusion is assumed.
The local data here use their existing domain convention; they are not identified
with the later `ConnectionData.GapChoices` records.
-/
theorem hostConnectionBridge {s : ℕ} (d : HostSourceFamily.Data s)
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
      (∀ e,
        (D e).domain = univ ∧ (D e).arcDomain = univ ∧
        EqOn (D e).curve
          (fun r ↦ InvariantSaddles.coordinates (d.labeling.geometry.edge e r)) (Icc 0 1) ∧
        EqOn (deriv (D e).curve)
          (deriv (fun r ↦ InvariantSaddles.coordinates (d.labeling.geometry.edge e r)))
          (Icc 0 1) ∧
        (∃ K : MvPolynomial (Fin 2) ℝ, (D e).K = fun z ↦ MvPolynomial.eval z K) ∧
        (D e).crossSection = S e ∧ (D e).gamma 0 = (S e).parametrization 0) ∧
      (∀ e,
        ContDiffOn ℝ ∞ (Q e ∘ (D e).curve) (D e).arcDomain ∧
        Q e ((D e).curve 0) = 0 ∧ deriv (Q e ∘ (D e).curve) 0 ≠ 0 ∧
        Q e ((D e).curve 1) = 0 ∧ deriv (Q e ∘ (D e).curve) 1 ≠ 0 ∧
        (∀ r ∈ Ioo (0 : ℝ) 1, 0 < Q e ((D e).curve r))) ∧
      (∀ e,
        deriv ((D e).F ∘ (S e).parametrization) 0 ≠ 0 ∧
        (deriv ((D e).F ∘ (S e).parametrization) 0)⁻¹ ≠ 0) ∧
      (∀ e b z, z ∈ (D e).closedArc →
        (p.component b = p.component e →
          fderiv ℝ (D e).F z ((D e).Y b z) =
            Q e z ^ 2 * MvPolynomial.eval z (p.P b) *
              ∑ j : Fin 2, (fderiv ℝ (D e).F z (Pi.single j 1)) ^ 2) ∧
        (p.component b ≠ p.component e → fderiv ℝ (D e).F z ((D e).Y b z) = 0)) ∧
      (∀ T : ℝ, 0 ≤ T →
        ∃ U : Set (Edge s → ℝ), IsOpen U ∧ 0 ∈ U ∧
          ∃ L : (e : Edge s) →
              SeparatrixGap.LocalData U (fun q ↦ HostSourceFamily.field d T q 0),
            ∀ e,
              (L e).crossSection.radius ≤ (D e).crossSection.radius ∧
              (L e).crossSection.parametrization = (D e).crossSection.parametrization ∧
              (L e).crossSection.coordinate = (D e).crossSection.coordinate ∧
              (∀ q ∈ U,
                (L e).outgoing.equilibrium q = (D e).pointMinus ∧
                (L e).incoming.equilibrium q = (D e).pointPlus) ∧
              ContDiffOn ℝ ∞ (L e).unstableCoordinate U ∧
              ContDiffOn ℝ ∞ (L e).stableCoordinate U ∧
              ContDiffOn ℝ ∞ (L e).gap U) := by
  classical
  dsimp only
  let p := perturbationData d
  let X := fieldValue (unperturbedField d 0)
  let F (e : Edge s) (z : Plane) :=
    MvPolynomial.eval z (PerturbationFamily.componentPolynomial p (p.component e))
  let Q (e : Edge s) (z : Plane) :=
    MvPolynomial.eval z (PerturbationFamily.complementProduct p (p.component e))
  let C := InvariantSaddles.coordinatesEquiv
  have hτ : |(0 : ℝ)| < ratioRadius d := by
    simpa only [abs_zero, ratioRadius] using half_pos (d.ratio_pos (last s))
  have hpoly (P : MvPolynomial (Fin 2) ℝ) :
      ContDiff ℝ ∞ (fun z : Plane ↦ MvPolynomial.eval z P) :=
    (AnalyticOnNhd.eval_mvPolynomial P).contDiff
  have hzeroField : polynomialField d 0 0 0 = unperturbedField d 0 := by
    ext j
    simp [polynomialField, PerturbationFamily.field, PerturbationFamily.timeFactor]
  choose K hK using nominalCofactor d
  choose cb hcb hceq hdeq hcd hb0 hb1 harc using edgeExtension d
  have hcomp (e : Edge s) := (hostComplementSimpleZeros d e).2.1 (cb e)
    (fun r _ ↦ (hcb e).differentiable (by simp) r) (hceq e)
  have hconn := (hostSaddleConnections d 0 le_rfl 0 hτ).2
  rw [hzeroField] at hconn
  have horbit (e : Edge s) : ∃ γ : ℝ → Plane,
      IsIntegralCurve γ (fun _ ↦ X) ∧ Function.Injective γ ∧
      range γ = cb e '' Ioo 0 1 ∧ (∀ t, X (γ t) ≠ 0) ∧
      Tendsto γ atBot (𝓝 (cb e 0)) ∧ Tendsto γ atTop (𝓝 (cb e 1)) ∧
      γ 0 = (S e).parametrization 0 := by
    rw [harc e, hb0, hb1]
    exact centeredCompleteConnection _ _ _ _ (hconn e) _ (hcenter e)
  choose γ hγ hγinj hγrange hγreg hγbot hγtop hγcenter using horbit
  choose lm mm lp mp hlm hmm hlp hmp htm hnm htp hnp using
    (fun e : Edge s ↦ nominalEndpointSpectrum d e (cb e)
      (hceq e) (hdeq e) (hb0 e) (hb1 e) hτ)
  have hjet (k : Edge s) (b : Edge s) :
      fieldValue (PerturbationFamily.direction p b) (C (d.labeling.geometry.vertex k)) = 0 ∧
      fderiv ℝ (fieldValue (PerturbationFamily.direction p b))
        (C (d.labeling.geometry.vertex k)) = 0 := by
    obtain ⟨i, j, hij, hi, hj⟩ := vertex_components d k
    exact PerturbationFamily.intersection_zero_jet p _ i j hij hi hj b
  let D (e : Edge s) : ConnectionData (Edge s) := {
    domain := univ
    domain_open := isOpen_univ
    X0 := X
    Y := fun b ↦ fieldValue (PerturbationFamily.direction p b)
    F := F e
    K := fun z ↦ MvPolynomial.eval z (K e)
    Z := fun z ↦ MvPolynomial.eval z
      (PerturbationFamily.concentrationPolynomial p.A p.B p.C p.heightProductA p.heightProductB)
    X0_smooth := (InvariantSaddles.fieldValue_smooth _).contDiffOn
    Y_smooth := fun b ↦ (InvariantSaddles.fieldValue_smooth _).contDiffOn
    F_smooth := (hpoly _).contDiffOn
    K_smooth := (hpoly _).contDiffOn
    Z_smooth := (hpoly _).contDiffOn
    cofactor_identity := fun z _ ↦ hK e z
    Z_nonneg := fun z _ ↦ PerturbationFamily.concentration_nonneg p z
    curve := cb e
    arcDomain := univ
    arcDomain_open := isOpen_univ
    interval_subset_arcDomain := subset_univ _
    curve_smooth := (hcb e).contDiffOn
    curve_mem_domain := fun _ _ ↦ mem_univ _
    curve_injective := by
      intro r hr t ht h
      rw [hceq e hr, hceq e ht] at h
      exact d.labeling.geometry.edge_injective e hr ht (C.injective h)
    curve_regular := by
      intro r hr h
      rw [hdeq e hr, hcd e r hr] at h
      exact d.labeling.geometry.edge_regular e r hr (C.injective (h.trans (map_zero C).symm))
    F_zero := fun r hr ↦ (hcomp e).1 r hr |>.1
    F_regular := fun r hr ↦ (hcomp e).1 r hr |>.2
    gamma := γ e
    gamma_integralCurve := hγ e
    gamma_injective := hγinj e
    gamma_range := hγrange e
    gamma_regular := hγreg e
    gamma_atBot := hγbot e
    gamma_atTop := hγtop e
    X0_minus := by
      rw [hb0]
      exact fieldValue_eq_zero_at_coordinates _ _ (hconn e).2.1
    X0_plus := by
      rw [hb1]
      exact fieldValue_eq_zero_at_coordinates _ _ (hconn e).2.2.1
    lambdaMinus := lm e
    muMinus := mm e
    lambdaPlus := lp e
    muPlus := mp e
    lambdaMinus_pos := hlm e
    muMinus_pos := hmm e
    lambdaPlus_pos := hlp e
    muPlus_pos := hmp e
    tangent_minus := htm e
    normal_minus := hnm e
    tangent_plus := htp e
    normal_plus := hnp e
    Y_minus := by intro b; rw [hb0]; exact (hjet e b).1
    Y_plus := by intro b; rw [hb1]; exact (hjet _ b).1
    Y_deriv_minus := by intro b; rw [hb0]; exact (hjet e b).2
    Y_deriv_plus := by intro b; rw [hb1]; exact (hjet _ b).2
    crossSection := S e
    section_in_domain := subset_univ _
    section_zero := (hγcenter e).symm
    section_transverse := by rw [hγcenter e]; exact htransverse e }
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    refine ⟨rfl, rfl, rfl, rfl, ?_, harc e, hb0 e, hb1 e, le_rfl, rfl, rfl⟩
    intro T q
    funext z
    rw [perturbationAtNominalRatio]
    simp only [ConnectionData.field, ConnectionData.timeFactor, D,
      PerturbationFamily.timeFactor, map_add, map_one, map_mul, MvPolynomial.eval_C, X, p]
  · intro e
    exact ⟨rfl, rfl, hceq e, hdeq e, ⟨K e, rfl⟩, rfl, hγcenter e⟩
  · intro e
    exact ⟨(hostComplementSimpleZeros d e).2.2 (cb e) univ isOpen_univ (subset_univ _)
      (hcb e).contDiffOn, (hcomp e).2.2.1, (hcomp e).2.2.2.1,
      (hcomp e).2.2.2.2.1, (hcomp e).2.2.2.2.2, (hcomp e).2.1⟩
  · intro e
    exact connectionSectionFactor (D e) _ rfl rfl (htransverse e)
  · intro e b z hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact componentForcing d e b _ ((hcomp e).1 r hr).1
  · intro T hT
    obtain ⟨U, hU, hU0, L, hL⟩ := nominalLocalSections d S hcenter htransverse hτ T hT
    refine ⟨U, hU, hU0, L, fun e ↦ ?_⟩
    obtain ⟨hr, hp, hc, he, hu, hs, hg⟩ := hL e
    refine ⟨hr, hp, hc, ?_, hu, hs, hg⟩
    intro q hq
    change _ = cb e 0 ∧ _ = cb e 1
    rw [hb0, hb1]
    exact he q hq

end Hilbert16.Melnikov
