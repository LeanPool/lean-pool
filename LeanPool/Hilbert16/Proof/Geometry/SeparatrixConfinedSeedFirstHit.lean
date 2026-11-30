/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameStableGraph
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameConfinedSeedRay
public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixConfinedRayFirstHit

/-!
# First-hit identification for a continued confined graph seed

Source: §2.3, lines 232–249, and §2.4, lines 265–267. This is the geometric
identification step after the small graph seeds have already been constructed.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- A smooth nonzero graph seed with a confined tail continues back to the actual
selected section hit, with a continuous divided flight time.

Source: §2.3, lines 232–249; §2.4, lines 265–267; PROOF_ROUTE Section 2 items 3–4.
DAG: G06A_SeparatrixConfinedSeedFirstHit. The seed, its complete confined orbits,
the section-avoiding ball, and its reference crossing time are inputs here.

Proof: use G.smooth to continue q ↦ p + L(b,g(q,b)) smoothly. Smooth finite-time
ODE dependence continues it backwards along the reference segment of length R.
Transversality of the central section and regular section transport give a smooth
nearby crossing and a positive continuous flight time with value R at zero.
Uniqueness glues the finite passage to the supplied forward tail.

The tail cannot reach the equilibrium at finite time, by local ODE uniqueness.
At every sufficiently late time confinement identifies it with g. Its radial
coordinate cannot cross zero: at a zero radial coordinate confinement would
also make the second coordinate g(q,0)=0. Its sign is therefore the sign of b.
The zero graph jet gives the normalized endpoint ray of this tail. The reference
seed and reference tail determine this sign, identifying the normalized ray with
the fixed route ray. The diagonal saddle jet supplies the inward stable direction.

Obtain the actual physical hit witness from B.stable_unique or B.unstable_unique.
The supplied tail together with its limit has compact closure inside D.domain;
the finite passage is compact as well. The positive factor 1+T*Z has finite upper
and positive lower bounds there. Positive time change produces physical curves
with the same rays, spatial hits and ordering. Same-ray saddle half-orbit comparison
orders the constructed and selected crossings. The actual no-other-hit condition
excludes a constructed crossing strictly within the actual saddleward half-orbit.

For the other order, choose a small closed section patch about the reference hit.
The tail avoids the entire section by the supplied ball condition. Delete a short
terminal crossing interval from the compact reference passage; its remainder
avoids this patch by the reference first-hit condition. Compact first-hit stability
preserves this avoidance for nearby passages. The selected coordinate is continuous
and zero at q=0, so its crossing lies in the patch. Comparison places it within
the short crossing interval, where transverse uniqueness identifies it with the
constructed crossing. Divided ODE uniqueness then identifies the anchored actual
orbit at the continued flight time with the seed. Intersect neighborhoods with V
and C.parameters. Neither uniform infinite-time convergence nor a time selector
for the supplied infinite tails is assumed. -/
theorem separatrixConfinedSeedFirstHit {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (mu lam : ℝ) (_hmu : 0 < mu) (_hlam : 0 < lam)
    (L : (ℝ × ℝ) ≃L[ℝ] Plane)
    (W : Set (I → ℝ)) (a r : ℝ) (g : (I → ℝ) → ℝ → ℝ)
    (Ω : Set Plane) (hΩ : Ω ⊆ D.domain)
    (hdiag : ∀ (q : I → ℝ) (z : ℝ × ℝ),
      fderiv ℝ (fun x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
        (if stable then D.pointPlus else D.pointMinus) (L z) =
          L (-mu * z.1, lam * z.2))
    (G : FixedFrameStableGraphData Ω
      (fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
      (if stable then D.pointPlus else D.pointMinus) L W a r g)
    (V : Set (I → ℝ)) (hV : IsOpen V) (h0V : (0 : I → ℝ) ∈ V) (hVW : V ⊆ W)
    (b R ρ : ℝ) (hb : b ∈ Ioo (-a) a) (hbn : b ≠ 0) (hR : 0 < R) (hρ : 0 < ρ)
    (havoid : Disjoint (Metric.ball (if stable then D.pointPlus else D.pointMinus) ρ)
      C.crossSection.image)
    (href : (if stable then etaS 0 R else etaU 0 (-R)) =
      (if stable then D.pointPlus else D.pointMinus) + L (b, g 0 b))
    (hseed : ∀ q ∈ V, ∃ (δ : ℝ) (γ : ℝ → ℝ × ℝ),
      0 < δ ∧ γ 0 = (b, g q b) ∧
      (∀ t ∈ Ioi (-δ),
        (if stable then D.pointPlus else D.pointMinus) + L (γ t) ∈
          Metric.ball (if stable then D.pointPlus else D.pointMinus) ρ ∧
        γ t ∈ Metric.ball 0 r ∧ HasDerivAt γ
          (L.symm ((if stable then (1 : ℝ) else -1) • D.dividedField T q
            ((if stable then D.pointPlus else D.pointMinus) + L (γ t)))) t) ∧
      Tendsto γ atTop (𝓝 0)) :
    ∃ τ : (I → ℝ) → ℝ, ContinuousAt τ 0 ∧ τ 0 = R ∧
      ∀ᶠ q in 𝓝 (0 : I → ℝ), q ∈ W ∧
        (if stable then etaS q (τ q) else etaU q (-τ q)) =
          (if stable then D.pointPlus else D.pointMinus) + L (b, g q b) := by
  let p := if stable then D.pointPlus else D.pointMinus
  let X : (I → ℝ) → Plane → Plane :=
    fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x
  let u : (I → ℝ) → Plane := fun q ↦ p + L (b, g q b)
  have hu : ContDiffOn ℝ ∞ u V := by
    apply contDiffOn_const.add
    apply L.contDiff.comp_contDiffOn
    exact contDiffOn_const.prodMk (G.smooth.comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun q hq ↦ ⟨hVW hq, hb⟩))
  have hsmooth (q : I → ℝ) : ContDiffOn ℝ 1 (X q) D.domain := by
    have h := (D.dividedField_joint_smooth T C.time_nonneg univ).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x (hx : x ∈ D.domain) ↦ ⟨mem_univ q, hx⟩)
    exact (h.const_smul (if stable then (1 : ℝ) else -1)).of_le (by simp)
  have hzero (q : I → ℝ) : X q p = 0 := by
    cases stable
    · simp only [X, p, Bool.false_eq_true, ↓reduceIte,
        (D.dividedField_endpoint_jets T C.time_nonneg q).1.1, smul_zero]
    · simp only [X, p, ↓reduceIte,
        (D.dividedField_endpoint_jets T C.time_nonneg q).2.1, smul_zero]
  let v : Plane := ‖L (b, 0)‖⁻¹ • L (b, 0)
  have htail : ∀ q ∈ V, ∃ (δ : ℝ) (ζ : ℝ → Plane),
      0 < δ ∧ ζ 0 = u q ∧
      (∀ t ∈ Ioi (-δ), ζ t ∈ Metric.ball p ρ ∧ ζ t ∈ D.domain ∧
        HasDerivAt ζ (X q (ζ t)) t) ∧ Tendsto ζ atTop (𝓝 p) ∧
      Tendsto (fun t ↦ ‖ζ t - p‖⁻¹ • (ζ t - p)) atTop (𝓝 v) := by
    intro q hq
    obtain ⟨δ, γ, hδ, hinit, hγ, hlim⟩ := hseed q hq
    let ζ : ℝ → Plane := fun t ↦ p + L (γ t)
    have hray := (G.confined_seed_ray D.domain D.domain_open hΩ q (hVW hq)
      (hsmooth q) (hzero q) b hbn γ hinit (fun t ht ↦
        (hγ t (show -δ < t by linarith)).2) hlim).2
    refine ⟨δ, ζ, hδ, ?_, ?_, ?_, ?_⟩
    · change p + L (γ 0) = p + L (b, g q b)
      rw [hinit]
    · intro t ht
      refine ⟨(hγ t ht).1, hΩ (G.domain q (hVW hq) _ (hγ t ht).2.1), ?_⟩
      have hd := (L.hasFDerivAt.comp_hasDerivAt t (hγ t ht).2.2).const_add p
      simpa only [ζ, X, p, Function.comp_def, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using hd
    · have hh := (tendsto_const_nhds (x := p)).add (L.continuousAt.tendsto.comp hlim)
      simpa only [ζ, Function.comp_def, map_zero, add_zero] using hh
    · simpa only [ζ, add_sub_cancel_left] using hray
  obtain ⟨τ, hτ, hτ0, hhit⟩ := separatrixConfinedRayFirstHit D T C etaU etaS B stable
    V hV h0V u hu R ρ hR hρ havoid href v htail
  refine ⟨τ, hτ, hτ0, ?_⟩
  filter_upwards [G.parameter_open.mem_nhds G.parameter_zero, hhit] with q hq hh
  exact ⟨hq, hh⟩

end Hilbert16.Melnikov
