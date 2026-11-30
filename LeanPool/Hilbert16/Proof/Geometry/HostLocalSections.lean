/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionDecoupling
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixRestriction
public import LeanPool.Hilbert16.Proof.Geometry.HostReferenceCoordinates

/-!
# Simultaneous local sections of the specified host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 232–250.
DAG node: `G05_HostLocalSections`.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostSourceFamily
open Hilbert16Target (Plane)

/-- Construct the actual smooth local gaps on one common parameter neighborhood.

Source: §2.3, lines 232–250. DAG node: `G05_HostLocalSections`.
Proof: For each edge, its complete reference connection supplies an injective orbit
with distinct cyclic endpoints. Its image contains the given section origin; shift
its time so the origin occurs at zero. Its velocity never vanishes: local uniqueness
for the polynomial ODE would otherwise identify it with a constant equilibrium curve,
contradicting injectivity. Composing with the fixed continuous linear equivalence
between real pairs and `Fin 2 → ℝ` gives the Plane orbit and its two endpoint limits.
The two columns of the inverse diagonalizing equivalence in `HasForwardSaddleRatio`
are nonzero eigenvectors with the indicated opposite-sign eigenvalues. Transfer these
eigenvectors through the same coordinate equivalence. `vertex_jet` gives the two fixed
equilibria and parameter-independent linearizations for all q. Joint smoothness on the
whole parameter/state space follows by composing `parameterField_contDiff d T` with
`(q,z) ↦ ((q,τ),z)`.

Let L_e be the linear subspace of q for which q(e')=0 whenever the active labels of e'
and e agree. Addition and scalar multiplication preserve this condition. Apply
`connectionDecoupling` with both input domains equal to univ. All orbit points lie on
the edge, and `field_eq_on_edge` gives exactly its field-preservation hypothesis on L_e.
The conclusion supplies each open neighborhood W_e and its actual LocalData D_e,
including unchanged section parametrization and coordinate, cyclic endpoints, smooth
coordinate functions and gap, and annihilation of L_e by both directional and Frechet
derivatives. No rank, Melnikov integral or nonlinear independence claim is used.

Take U to be the finite intersection of all W_e. It is open and contains zero.
Restrict every BranchRoute and LocalData record to U: retain its domain, section,
equilibrium, ray, rate, corridor, times and total coordinate functions; discharge all
restricted parameter hypotheses using U⊆W_e. The hit predicates use precisely these
unchanged objects, so their witnesses restrict as well. Smoothness and continuity
restrict by monotonicity, and the value of each gap and its derivative is unchanged.
The zero coordinate and zero gap conclusions apply to every q in L_e∩U. Finally if e'
has a different label, Pi.single e' 1 lies in L_e: at an active e'' equality e''=e'
would contradict the label inequality, and otherwise its coordinate is zero. Apply
the directional and Frechet annihilation clauses to this vector. This proves every
conclusion simultaneously on U, while preserving the exact section functions.
-/
theorem hostLocalSections {s : ℕ} (d : Data s) (T τ : ℝ)
    (hsaddles : ∀ k : Edge s,
      InvariantSaddles.HasForwardSaddleRatio
        (InvariantSaddles.pairValue (polynomialField d T 0 τ))
        (d.labeling.geometry.vertex k) (perturbedRatio d τ k))
    (hconnections : ∀ e : Edge s, InvariantSaddles.IsCompleteConnection
      (InvariantSaddles.pairValue (polynomialField d T 0 τ))
      (edgeSet d.labeling.geometry e) (d.labeling.geometry.vertex e)
      (d.labeling.geometry.vertex (ChebyshevGeometry.next e))) :
    let p := perturbationData d
    let g := d.labeling.geometry
    let V := HostSourceFamily.field d
      ∀ S : Edge s → SeparatrixGap.SignedSection,
        (∀ e, (S e).parametrization 0 ∈ InvariantSaddles.coordinates '' edgeSet g e) →
        (∀ e, (deriv (S e).parametrization 0) 0 * V T 0 τ ((S e).parametrization 0) 1 -
          (deriv (S e).parametrization 0) 1 * V T 0 τ ((S e).parametrization 0) 0 ≠ 0) →
        ∃ U : Set (Edge s → ℝ), IsOpen U ∧ 0 ∈ U ∧
          ∃ D : (e : Edge s) → SeparatrixGap.LocalData U (fun q ↦ V T q τ),
            ∀ e : Edge s,
              (D e).crossSection.radius ≤ (S e).radius ∧
              (D e).crossSection.parametrization = (S e).parametrization ∧
              (D e).crossSection.coordinate = (S e).coordinate ∧
              (∀ q ∈ U,
                (D e).outgoing.equilibrium q = InvariantSaddles.coordinates (g.vertex e) ∧
                (D e).incoming.equilibrium q =
                  InvariantSaddles.coordinates (g.vertex (ChebyshevGeometry.next e))) ∧
              ContDiffOn ℝ ∞ (D e).unstableCoordinate U ∧
              ContDiffOn ℝ ∞ (D e).stableCoordinate U ∧
              ContDiffOn ℝ ∞ (D e).gap U ∧
              (∀ q ∈ U, (∀ e' : Edge s, p.component e' = p.component e → q e' = 0) →
                (D e).unstableCoordinate q = 0 ∧ (D e).stableCoordinate q = 0 ∧
                  (D e).gap q = 0) ∧
              (∀ v : Edge s → ℝ,
                (∀ e' : Edge s, p.component e' = p.component e → v e' = 0) →
                fderiv ℝ (D e).gap 0 v = 0) ∧
              (∀ e' : Edge s, p.component e' ≠ p.component e →
                HasDerivAt (fun t : ℝ ↦
                  (D e).gap (t • (Pi.single e' (1 : ℝ) : Edge s → ℝ))) 0 0 ∧
                fderiv ℝ (D e).gap 0 (Pi.single e' (1 : ℝ)) = 0) := by
  classical
  dsimp only
  intro S hS htransverse
  let g := d.labeling.geometry
  let V := fun q ↦ field d T q τ
  let L (e : Edge s) : Submodule ℝ (Edge s → ℝ) :=
    { carrier := {q | ∀ j, (perturbationData d).component j =
          (perturbationData d).component e → q j = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb j hj
        simp [ha j hj, hb j hj]
      smul_mem' := by
        intro a b hb j hj
        simp [hb j hj] }
  have hV : ContDiff ℝ ∞ (fun p : (Edge s → ℝ) × Plane ↦ V p.1 p.2) := by
    have hmap : ContDiff ℝ ∞
        (fun p : (Edge s → ℝ) × Plane ↦ ((p.1, τ), p.2)) :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    simpa only [Function.comp_def, parameterField] using
      (parameterField_contDiff d T).comp hmap
  have hlocal (e : Edge s) :
      ∃ (W : Set (Edge s → ℝ)) (D : SeparatrixGap.LocalData W V),
        D.crossSection.radius ≤ (S e).radius ∧
        D.crossSection.parametrization = (S e).parametrization ∧
        D.crossSection.coordinate = (S e).coordinate ∧
        (∀ q ∈ W, D.outgoing.equilibrium q = InvariantSaddles.coordinates (g.vertex e) ∧
          D.incoming.equilibrium q =
            InvariantSaddles.coordinates (g.vertex (ChebyshevGeometry.next e))) ∧
        ContDiffOn ℝ ∞ D.unstableCoordinate W ∧
        ContDiffOn ℝ ∞ D.stableCoordinate W ∧
        ContDiffOn ℝ ∞ D.gap W ∧
        (∀ q ∈ W, q ∈ L e →
          D.unstableCoordinate q = 0 ∧ D.stableCoordinate q = 0 ∧ D.gap q = 0) ∧
        (∀ v ∈ L e, HasDerivAt (fun t : ℝ ↦ D.gap (t • v)) 0 0) ∧
        (∀ v ∈ L e, fderiv ℝ D.gap 0 v = 0) := by
    obtain ⟨γ, hγ, hγedge, hregular, hback, hforward, hcenter⟩ :=
      InvariantSaddles.completeConnection_plane (polynomialField d T 0 τ)
        (edgeSet g e) (g.vertex e) (g.vertex (ChebyshevGeometry.next e))
        (hconnections e) ((S e).parametrization 0) (hS e)
    have hab : InvariantSaddles.coordinates (g.vertex e) ≠
        InvariantSaddles.coordinates (g.vertex (ChebyshevGeometry.next e)) := by
      exact fun h ↦ (hconnections e).1 (InvariantSaddles.coordinatesEquiv.injective h)
    have heq (q : Edge s → ℝ) :
        V q (InvariantSaddles.coordinates (g.vertex e)) = 0 ∧
        V q (InvariantSaddles.coordinates (g.vertex (ChebyshevGeometry.next e))) = 0 :=
      ⟨(vertex_jet d T τ q e).1, (vertex_jet d T τ q _).1⟩
    have hlin (q : Edge s → ℝ) :
        fderiv ℝ (V q) (InvariantSaddles.coordinates (g.vertex e)) =
          fderiv ℝ (V 0) (InvariantSaddles.coordinates (g.vertex e)) ∧
        fderiv ℝ (V q) (InvariantSaddles.coordinates (g.vertex (ChebyshevGeometry.next e))) =
          fderiv ℝ (V 0)
            (InvariantSaddles.coordinates (g.vertex (ChebyshevGeometry.next e))) :=
      ⟨(vertex_jet d T τ q e).2.trans (vertex_jet d T τ 0 e).2.symm,
        (vertex_jet d T τ q _).2.trans (vertex_jet d T τ 0 _).2.symm⟩
    have hsaddle : ∀ p ∈ ({InvariantSaddles.coordinates (g.vertex e),
        InvariantSaddles.coordinates (g.vertex (ChebyshevGeometry.next e))} : Set Plane),
        ∃ mu lam : ℝ, mu < 0 ∧ 0 < lam ∧
          Module.End.HasEigenvalue (fderiv ℝ (V 0) p).toLinearMap mu ∧
          Module.End.HasEigenvalue (fderiv ℝ (V 0) p).toLinearMap lam := by
      intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact InvariantSaddles.saddle_plane_eigenvalues _ _ _ (hsaddles e)
      · exact InvariantSaddles.saddle_plane_eigenvalues _ _ _ (hsaddles _)
    obtain ⟨W, D, _, _, hr, hp, hc, he, _, _, _, _, _, hu, hs, hg, hz, hgz,
      hd, hf⟩ := SeparatrixGap.connectionDecoupling
        univ isOpen_univ (mem_univ _) univ isOpen_univ V hV.contDiffOn
        _ _ hab (by simp) (fun q _ ↦ heq q) (fun q _ ↦ hlin q) hsaddle
        γ hγ (by simp) hregular hback hforward (S e) hcenter.symm
        (by simpa only [hcenter] using htransverse e) (L e)
        (fun q _ hq t ↦ field_eq_on_edge d T τ q e (γ t) (hγedge t) hq)
    exact ⟨W, D, hr, hp, hc, he, hu, hs, hg,
      fun q hq hqL ↦ ⟨(hz q hq hqL).1, (hz q hq hqL).2, hgz q hq hqL⟩, hd, hf⟩
  choose W D hr hp hc he hu hs hg hz hd hf using hlocal
  let U := ⋂ e, W e
  have hU : IsOpen U := isOpen_iInter_of_finite (fun e ↦ (D e).parameters_open)
  have hzero : (0 : Edge s → ℝ) ∈ U := mem_iInter.mpr (fun e ↦ (D e).zero_mem)
  have hsub (e : Edge s) : U ⊆ W e := iInter_subset W e
  refine ⟨U, hU, hzero, fun e ↦ (D e).restrict (hsub e) hU hzero, ?_⟩
  intro e
  refine ⟨hr e, hp e, hc e, fun q hq ↦ he e q (hsub e hq),
    (hu e).mono (hsub e), (hs e).mono (hsub e), (hg e).mono (hsub e),
    fun q hq hqL ↦ hz e q (hsub e hq) hqL, hf e, ?_⟩
  intro j hj
  have hsingle : (Pi.single j (1 : ℝ) : Edge s → ℝ) ∈ L e := by
    intro k hk
    have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
    simp [hkj]
  exact ⟨hd e _ hsingle, hf e _ hsingle⟩

end Hilbert16.HostSourceFamily
