/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.HostSaddleConnections
public import LeanPool.Hilbert16.Proof.Geometry.HostReferenceCoordinates

/-! Endpoint derivative and eigenvalue bridge for the source edges.
Source: §2.2 lines 205–213 and §2.3 lines 232–250.
DAG node: `G11D_SourceEdgeSpeedEndpointJet`. -/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)
open scoped ContDiff

/-- The endpoint derivatives of a smooth positive source speed are its signed saddle rates.

Source: §2.2 lines 205–213 and §2.3 lines 232–250; agent expansion of the source
endpoint linearization argument. DAG node: `G11D_SourceEdgeSpeedEndpointJet`.

Proof: Smoothness of A on the open product domain gives a smooth partial derivative
in r. Composing that partial derivative with τ↦(τ,0) and τ↦(τ,1) proves the two
rate regularity statements. The geometry gives nonzero endpoint tangents and C2
germs of the edge. Differentiate the tangent identity within [0,1] at each endpoint;
uniqueness of the one-sided derivative identifies it with the ordinary derivative
of the two smooth germs. Since A vanishes at that endpoint, the A*c_second term
vanishes. The chain rule leaves D_zV(c(i))*c_prime(i)=A_r(τ,i)*c_prime(i).
The speed is positive inside and zero at the endpoint, so its right difference
quotients at zero are nonnegative and its left difference quotients at one are
nonpositive. Their limits give A_r(τ,0)≥0 and A_r(τ,1)≤0. Neither can be zero:
`hostSaddleConnections` diagonalizes the source pair Jacobian with entries -μ and λ,
where μ,λ>0. Transport this identity through the pair/Plane linear equivalence.
Thus that Jacobian has trivial kernel, whereas the tangent is nonzero. This proves
the strict signs. `vertex_jet` identifies the corner Jacobians for arbitrary q and
q=0, hence transfers the tangent eigenvector equalities. Finally
`saddle_plane_eigenvalues` at each endpoint supplies the negative eigenvector at
zero and the positive one at one. Endpoint identities identify these corners with
the exact edge endpoints. Every assertion uses the same τ and the original source
field; no full Jacobian is asserted to be independent of τ. -/
theorem sourceEdgeSpeedEndpointJet {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 < T) (e : Edge s) (O : Set ℝ) (A : ℝ → ℝ → ℝ)
    (hO : IsOpen O) (hOc : Icc (0 : ℝ) 1 ⊆ O)
    (hA : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ A x.1 x.2) (univ ×ˢ O))
    (hA0 : ∀ τ, |τ| < ratioRadius d → A τ 0 = 0)
    (hA1 : ∀ τ, |τ| < ratioRadius d → A τ 1 = 0)
    (hpos : ∀ τ, |τ| < ratioRadius d → ∀ r ∈ Ioo (0 : ℝ) 1, 0 < A τ r)
    (htan : ∀ τ, |τ| < ratioRadius d → ∀ r ∈ Icc (0 : ℝ) 1,
      parameterField d T (0, τ) (edgePoint d e r) = A τ r • deriv (edgePoint d e) r) :
    ContDiffOn ℝ ∞ (fun τ ↦ deriv (A τ) 0) (Ioo (-ratioRadius d) (ratioRadius d)) ∧
    ContDiffOn ℝ ∞ (fun τ ↦ deriv (A τ) 1) (Ioo (-ratioRadius d) (ratioRadius d)) ∧
      (∀ (q : Edge s → ℝ) τ, |τ| < ratioRadius d →
        0 < deriv (A τ) 0 ∧ deriv (A τ) 1 < 0 ∧
        fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 0)
          (deriv (edgePoint d e) 0) = deriv (A τ) 0 • deriv (edgePoint d e) 0 ∧
        fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 1)
          (deriv (edgePoint d e) 1) = deriv (A τ) 1 • deriv (edgePoint d e) 1 ∧
        (∃ (κ : ℝ) (v : Plane), κ < 0 ∧ v ≠ 0 ∧
          fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 0) v = κ • v) ∧
        (∃ (rate : ℝ) (v : Plane), 0 < rate ∧ v ≠ 0 ∧
          fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 1) v = rate • v)) := by
  let C : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let c : ℝ → Plane := edgePoint d e
  have hprod : IsOpen (univ ×ˢ O : Set (ℝ × ℝ)) := isOpen_univ.prod hO
  have hAs (τ r : ℝ) (hr : r ∈ O) :
      ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ A x.1 x.2) (τ, r) :=
    hA.contDiffAt (hprod.mem_nhds ⟨mem_univ _, hr⟩)
  have hAr (τ r : ℝ) (hr : r ∈ O) : ContDiffAt ℝ ∞ (A τ) r :=
    (hAs τ r hr).comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hpartial (τ r : ℝ) (hr : r ∈ O) : deriv (A τ) r =
      fderiv ℝ (fun x : ℝ × ℝ ↦ A x.1 x.2) (τ, r) (0, 1) := by
    exact (((hAs τ r hr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r τ).prodMk (hasDerivAt_id r))).deriv
  have hrates (r : ℝ) (hr : r ∈ O) : ContDiffOn ℝ ∞ (fun τ ↦ deriv (A τ) r)
      (Ioo (-ratioRadius d) (ratioRadius d)) := by
    have hd := (hA.fderiv_of_isOpen hprod (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := (0, 1)))
    have hcomp := hd.comp (contDiffOn_id.prodMk contDiffOn_const)
      (show MapsTo (fun τ : ℝ ↦ (τ, r))
        (Ioo (-ratioRadius d) (ratioRadius d)) (univ ×ˢ O) from
        fun _ _ ↦ ⟨mem_univ _, hr⟩)
    exact hcomp.congr (fun τ _ ↦ hpartial τ r hr)
  have hc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ c r :=
    C.contDiff.contDiffAt.comp r (d.labeling.geometry.edge_smooth e r hr)
  have hcd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      deriv c r = C (deriv (d.labeling.geometry.edge e) r) :=
    (C.hasFDerivAt.comp_hasDerivAt r
      ((d.labeling.geometry.edge_smooth e r hr).differentiableAt (by simp)).hasDerivAt).deriv
  have hreg (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : deriv c r ≠ 0 := by
    rw [hcd r hr]
    intro h
    exact d.labeling.geometry.edge_regular e r hr
      (C.injective (h.trans (map_zero C).symm))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨hrates 0 (hOc h0), hrates 1 (hOc h1), ?_⟩
  intro q τ hτ
  have heig (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (hz : A τ r = 0) :
      fderiv ℝ (parameterField d T (0, τ)) (c r) (deriv c r) =
        deriv (A τ) r • deriv c r := by
    have hV : DifferentiableAt ℝ (parameterField d T (0, τ)) (c r) :=
      ((parameterField_contDiff d T).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have hl := hV.hasFDerivAt.comp_hasDerivAt r
      ((hc r hr).differentiableAt (by simp)).hasDerivAt
    have hrhs := ((hAr τ r (hOc hr)).differentiableAt (by simp)).hasDerivAt.smul
      (((hc r hr).derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
    have heq := hl.hasDerivWithinAt.congr (fun x hx ↦ (htan τ hτ x hx).symm)
      (htan τ hτ r hr).symm
    have hu := uniqueDiffOn_Icc zero_lt_one r hr
    have hh := (HasDerivWithinAt.derivWithin heq hu).symm.trans
      (hrhs.hasDerivWithinAt.derivWithin hu)
    simpa only [hz, zero_smul, zero_add] using hh
  have hj (k : Edge s) :
      fderiv ℝ (parameterField d T (q, τ))
        (InvariantSaddles.coordinates (d.labeling.geometry.vertex k)) =
      fderiv ℝ (parameterField d T (0, τ))
        (InvariantSaddles.coordinates (d.labeling.geometry.vertex k)) :=
    (vertex_jet d T τ q k).2.trans (vertex_jet d T τ 0 k).2.symm
  have hc0 : c 0 = InvariantSaddles.coordinates (d.labeling.geometry.vertex e) := by
    change C (d.labeling.geometry.edge e 0) = _
    rw [d.labeling.geometry.edge_start]
    rfl
  have hc1 : c 1 = InvariantSaddles.coordinates
      (d.labeling.geometry.vertex (ChebyshevGeometry.next e)) := by
    change C (d.labeling.geometry.edge e 1) = _
    rw [d.labeling.geometry.edge_finish]
    rfl
  have he0 : fderiv ℝ (parameterField d T (q, τ)) (c 0) (deriv c 0) =
      deriv (A τ) 0 • deriv c 0 := by
    rw [hc0, hj, ← hc0]
    exact heig 0 h0 (hA0 τ hτ)
  have he1 : fderiv ℝ (parameterField d T (q, τ)) (c 1) (deriv c 1) =
      deriv (A τ) 1 • deriv c 1 := by
    rw [hc1, hj, ← hc1]
    exact heig 1 h1 (hA1 τ hτ)
  have hker (k : Edge s) (v : Plane)
      (hv : fderiv ℝ (parameterField d T (q, τ))
        (InvariantSaddles.coordinates (d.labeling.geometry.vertex k)) v = 0) : v = 0 := by
    obtain ⟨_, μ, rate, P, hμ, hrate, _, hdiag⟩ :=
      (hostSaddleConnections d T hT.le τ hτ).1 q k
    have hz : fderiv ℝ (InvariantSaddles.pairValue (polynomialField d T q τ))
        (d.labeling.geometry.vertex k) (C.symm v) = 0 := by
      rw [InvariantSaddles.pairValue_fderiv]
      change C.symm (fderiv ℝ (parameterField d T (q, τ))
        (InvariantSaddles.coordinates (d.labeling.geometry.vertex k)) (C (C.symm v))) = 0
      rw [C.apply_symm_apply, hv, map_zero]
    have hd := hdiag (C.symm v)
    rw [hz, map_zero] at hd
    have hz1 : (P (C.symm v)).1 = 0 := by
      have := congrArg Prod.fst hd
      simp only [Prod.fst_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (neg_ne_zero.mpr hμ.ne')
    have hz2 : (P (C.symm v)).2 = 0 := by
      have := congrArg Prod.snd hd
      simp only [Prod.snd_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hrate.ne'
    have hzP : P (C.symm v) = 0 := Prod.ext hz1 hz2
    have hzC : C.symm v = 0 := P.injective (hzP.trans (map_zero P).symm)
    exact C.symm.injective (hzC.trans (map_zero C.symm).symm)
  have hn0 : deriv (A τ) 0 ≠ 0 := by
    intro hz
    apply hreg 0 h0
    apply hker e
    simp only [← hc0, he0, hz, zero_smul]
  have hn1 : deriv (A τ) 1 ≠ 0 := by
    intro hz
    apply hreg 1 h1
    apply hker (ChebyshevGeometry.next e)
    simp only [← hc1, he1, hz, zero_smul]
  have hs0 : 0 ≤ deriv (A τ) 0 := by
    have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp
      ((hAr τ 0 (hOc h0)).differentiableAt (by simp)).hasDerivAt).2
    apply ge_of_tendsto hd
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr1
    rw [slope_def_field, hA0 τ hτ]
    exact div_nonneg (by simpa using (hpos τ hτ r ⟨hr, hr1⟩).le) (by simpa using hr.le)
  have hs1 : deriv (A τ) 1 ≤ 0 := by
    have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp
      ((hAr τ 1 (hOc h1)).differentiableAt (by simp)).hasDerivAt).1
    apply le_of_tendsto hd
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr0
    rw [slope_def_field, hA1 τ hτ]
    exact div_nonpos_of_nonneg_of_nonpos
      (by simpa using (hpos τ hτ r ⟨hr0, hr⟩).le) (sub_nonpos.mpr hr.le)
  have hspec (k : Edge s) := InvariantSaddles.saddle_plane_eigenvalues
    (polynomialField d T q τ) (d.labeling.geometry.vertex k) (perturbedRatio d τ k)
    ((hostSaddleConnections d T hT.le τ hτ).1 q k)
  obtain ⟨μ, _, hμ, _, heμ, _⟩ := hspec e
  obtain ⟨_, rate, _, hrate, _, herate⟩ := hspec (ChebyshevGeometry.next e)
  obtain ⟨v, hv⟩ := heμ.exists_hasEigenvector
  obtain ⟨w, hw⟩ := herate.exists_hasEigenvector
  refine ⟨lt_of_le_of_ne hs0 hn0.symm, lt_of_le_of_ne hs1 hn1, he0, he1,
    ⟨μ, v, hμ, hv.2, ?_⟩, ⟨rate, w, hrate, hw.2, ?_⟩⟩
  · change fderiv ℝ (parameterField d T (q, τ)) (c 0) v = μ • v
    rw [hc0]
    exact hv.apply_eq_smul
  · change fderiv ℝ (parameterField d T (q, τ)) (c 1) w = rate • w
    rw [hc1]
    exact hw.apply_eq_smul

end Hilbert16
