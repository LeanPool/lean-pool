/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ParametricInvariantGraphs

/-!
# Stable graphs in a prescribed constant frame

Source: §2.3, lines 232–249, and §2.4, lines 265–267. This is the affine
coordinate preparation for applying the parameter invariant-graph theorem.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A local stable graph for the pullback of a field in a fixed affine frame.
All trajectories in this record use the pulled-back field's forward time. The
record includes actual half-orbits, confinement and local invariance, not merely
a tangent graph. Source: the stable-manifold step in §2.3–§2.4. -/
structure FixedFrameStableGraphData
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (X : Q → E → E) (p : E) (L : (ℝ × ℝ) ≃L[ℝ] E)
    (W : Set Q) (a r : ℝ) (g : Q → ℝ → ℝ) : Prop where
  parameter_open : IsOpen W
  parameter_zero : (0 : Q) ∈ W
  radius_pos : 0 < a
  ball_pos : 0 < r
  domain : ∀ q ∈ W, ∀ z ∈ Metric.ball (0 : ℝ × ℝ) r, p + L z ∈ Ω
  smooth : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ g z.1 z.2) (W ×ˢ Ioo (-a) a)
  zero : ∀ q ∈ W, g q 0 = 0
  deriv_zero : ∀ q ∈ W, deriv (g q) 0 = 0
  graph_ball : ∀ q ∈ W, ∀ b ∈ Ioo (-a) a, (b, g q b) ∈ Metric.ball (0 : ℝ × ℝ) r
  orbit : ∀ q ∈ W, ∀ b ∈ Ioo (-a) a, ∃ (δ : ℝ) (γ : ℝ → ℝ × ℝ),
    0 < δ ∧ γ 0 = (b, g q b) ∧
    (∀ t ∈ Ioi (-δ), γ t ∈ Metric.ball (0 : ℝ × ℝ) r ∧
      HasDerivAt γ (L.symm (X q (p + L (γ t)))) t) ∧ Tendsto γ atTop (𝓝 0)
  confined : ∀ q ∈ W, ∀ γ : ℝ → ℝ × ℝ,
    IsIntegralCurveOn γ (fun _ z ↦ L.symm (X q (p + L z))) (Ici 0) →
    (∀ t, 0 ≤ t → γ t ∈ Metric.ball (0 : ℝ × ℝ) r) →
    (γ 0).1 ∈ Ioo (-a) a → (γ 0).2 = g q (γ 0).1
  invariant : ∀ q ∈ W, ∀ b ∈ Ioo (-a) a, ∀ γ : ℝ → ℝ × ℝ,
    γ 0 = (b, g q b) →
    IsIntegralCurveAt γ (fun _ z ↦ L.symm (X q (p + L z))) 0 →
    ∀ᶠ t in 𝓝 0, γ t ∈ Metric.ball (0 : ℝ × ℝ) r ∧
      (γ t).1 ∈ Ioo (-a) a ∧ (γ t).2 = g q (γ t).1

/-- Pull back by the constant frame, subtract its diagonal derivative and apply
`parametricInvariantGraphs`. Source: §2.3, lines 232–249; §2.4, lines 265–267.
The chain rule makes the remainder's complete state jet zero at every parameter.
The resulting stable graph keeps the prescribed frame and its parameter-independent
radial projection. No parameter-dependent linearization is introduced. -/
theorem fixedFrameStableGraph
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (hΩ : IsOpen Ω) (X : Q → E → E)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × E ↦ X z.1 z.2) (univ ×ˢ Ω))
    (p : E) (hp : p ∈ Ω) (hzero : ∀ q, X q p = 0)
    (mu lam : ℝ) (hmu : 0 < mu) (hlam : 0 < lam)
    (L : (ℝ × ℝ) ≃L[ℝ] E)
    (hdiag : ∀ (q : Q) (z : ℝ × ℝ),
      fderiv ℝ (X q) p (L z) = L (-mu * z.1, lam * z.2)) :
    ∃ (W : Set Q) (a r : ℝ) (g : Q → ℝ → ℝ),
      FixedFrameStableGraphData Ω X p L W a r g := by
  let O : Set (Q × (ℝ × ℝ)) := {z | p + L z.2 ∈ Ω}
  let Y : Q → (ℝ × ℝ) → ℝ × ℝ := fun q z ↦ L.symm (X q (p + L z))
  let A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    ((-mu) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (lam • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let N : Q → (ℝ × ℝ) → ℝ × ℝ := fun q z ↦ Y q z - A z
  have hO : IsOpen O := hΩ.preimage (continuous_const.add (L.continuous.comp continuous_snd))
  have hY : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ Y z.1 z.2) O :=
    L.symm.contDiff.comp_contDiffOn (hX.comp
      (contDiff_fst.prodMk (contDiff_const.add (L.contDiff.comp contDiff_snd))).contDiffOn
      (fun z hz ↦ ⟨mem_univ _, hz⟩))
  have hN : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ N z.1 z.2) O :=
    hY.sub (A.contDiff.comp contDiff_snd).contDiffOn
  have hNzero (q : Q) : N q 0 = 0 := by simp [N, Y, hzero]
  have hNd (q : Q) : fderiv ℝ (N q) 0 = 0 := by
    have hdX : HasFDerivAt (X q) (fderiv ℝ (X q) p) p :=
      (((hX.contDiffAt ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, hp⟩)).comp p
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    have hdY : HasFDerivAt (Y q)
        (L.symm.toContinuousLinearMap.comp ((fderiv ℝ (X q) p).comp L.toContinuousLinearMap))
          0 := by
      exact L.symm.hasFDerivAt.comp 0
        ((show HasFDerivAt (X q) (fderiv ℝ (X q) p) (p + L 0) by simpa using hdX).comp 0
          (L.hasFDerivAt.const_add p))
    have heq : L.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (X q) p).comp L.toContinuousLinearMap) = A := by
      apply ContinuousLinearMap.ext
      intro z
      change L.symm (fderiv ℝ (X q) p (L z)) = (-mu * z.1, lam * z.2)
      rw [hdiag, L.symm_apply_apply]
    rw [heq] at hdY
    change fderiv ℝ (fun z ↦ Y q z - A z) 0 = 0
    rw [fderiv_fun_sub hdY.differentiableAt A.differentiableAt,
      hdY.fderiv, A.hasFDerivAt.fderiv, sub_self]
  obtain ⟨W, a, r, beta, C, g, gu, hW, h0, _, ha, hr, _, _, _, _, hdom,
    hg, _, hjet, hball, _, horbit, _, hconf, _, hinv, _⟩ :=
    parametricInvariantGraphs univ isOpen_univ (0 : Q) (mem_univ _) O hO
      (fun q _ ↦ by simpa [O] using hp) (fun _ ↦ mu) (fun _ ↦ lam)
      contDiffOn_const contDiffOn_const (fun _ _ ↦ ⟨hmu, hlam⟩)
      N hN (fun q _ ↦ hNzero q) (fun q _ ↦ hNd q)
  have hfield : (fun q z ↦ (-mu * z.1, lam * z.2) + N q z) = Y := by
    funext q z
    change A z + (Y q z - A z) = Y q z
    abel
  rw [hfield] at horbit hconf hinv
  refine ⟨W, a, r, g, hW, h0, ha, hr, ?_, hg, ?_, ?_, ?_, ?_, hconf, hinv⟩
  · intro q hq z hz
    exact hdom q hq z hz
  · exact fun q hq ↦ (hjet q hq).1
  · exact fun q hq ↦ (hjet q hq).2.2.1
  · exact fun q hq b hb ↦ (hball q hq b hb).1
  · intro q hq b hb
    obtain ⟨δ, γ, hδ, hγ, hode, _, hlim⟩ := horbit q hq b hb
    exact ⟨δ, γ, hδ, hγ, hode, hlim⟩

end Hilbert16
