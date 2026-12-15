/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameReferenceSeed
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousRadialHit

/-!
# Continuous radial crossings for the actual endpoint branches

Source: §2.3, lines 232–249; §2.4, lines 265–267, of
`Hilbert16_PowerLowerBound_Proof.tex`.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Choose a nonzero reference graph seed and continue its radial level along
the actual branch with a smooth positive flight time. Source: §2.3–§2.4, the
reference-tail and finite-time implicit intersection steps.

Proof: reverse the outgoing time, so both reference endpoints are approached at
positive infinity. The zero-parameter divided field is the reference field.
Apply `reference_seed` to get a late graph point with nonzero radial velocity.
Joint smoothness of the actual branches and the scalar implicit function theorem
then preserve its radial coordinate near parameter zero. Continuity preserves
positivity of the flight time. This result asserts only a radial crossing for
nonzero parameters; identification of its second coordinate is a separate step. -/
theorem separatrixEndpointRadialSeed {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) (stable : Bool)
    (L : (ℝ × ℝ) ≃L[ℝ] Plane)
    (W : Set (I → ℝ)) (a r : ℝ) (g : (I → ℝ) → ℝ → ℝ)
    (Ω : Set Plane)
    (G : FixedFrameStableGraphData Ω
      (fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x)
      (if stable then D.pointPlus else D.pointMinus) L W a r g) :
    let p := if stable then D.pointPlus else D.pointMinus
    let eta := fun q t ↦ if stable then etaS q t else etaU q (-t)
    ∃ (b R : ℝ) (τ : (I → ℝ) → ℝ), b ∈ Ioo (-a) a ∧ b ≠ 0 ∧ 0 < R ∧
      eta 0 R = p + L (b, g 0 b) ∧
      deriv (fun t ↦ (L.symm (eta 0 t - p)).1) R ≠ 0 ∧
      τ 0 = R ∧ ContDiffAt ℝ ∞ τ 0 ∧
      ∀ᶠ q in 𝓝 (0 : I → ℝ), q ∈ W ∧ 0 < τ q ∧
        (L.symm (eta q (τ q) - p)).1 = b := by
  let p := if stable then D.pointPlus else D.pointMinus
  let X : (I → ℝ) → Plane → Plane :=
    fun q x ↦ (if stable then (1 : ℝ) else -1) • D.dividedField T q x
  let γ : ℝ → Plane := fun t ↦ if stable then D.gamma t else D.gamma (-t)
  let eta : (I → ℝ) → ℝ → Plane :=
    fun q t ↦ if stable then etaS q t else etaU q (-t)
  have hγ : IsIntegralCurve γ (fun _ ↦ X 0) := by
    intro t
    cases stable
    · simpa only [γ, X, Bool.false_eq_true, ↓reduceIte, Function.comp_def] using
        (D.gamma_divided_integralCurve T C.time_nonneg (-t)).scomp t (hasDerivAt_neg t)
    · simpa only [γ, X, ↓reduceIte, one_smul] using
        D.gamma_divided_integralCurve T C.time_nonneg t
  have hlim : Tendsto γ atTop (𝓝 p) := by
    cases stable
    · exact D.gamma_atBot.comp tendsto_neg_atTop_atBot
    · exact D.gamma_atTop
  have hne : ∀ t, γ t ≠ p := by
    intro t
    cases stable
    · intro heq
      apply D.gamma_regular (-t)
      change D.gamma (-t) = D.curve 0 at heq
      rw [heq, D.X0_minus]
    · intro heq
      apply D.gamma_regular t
      change D.gamma t = D.curve 1 at heq
      rw [heq, D.X0_plus]
  have hreg : ∀ t, X 0 (γ t) ≠ 0 := by
    intro t
    cases stable
    · simpa only [X, γ, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul,
        neg_ne_zero, D.dividedField_zero T C.time_nonneg (D.gamma_mem_domain _)] using
        D.gamma_regular (-t)
    · simpa only [X, γ, ↓reduceIte, one_smul,
        D.dividedField_zero T C.time_nonneg (D.gamma_mem_domain _)] using
        D.gamma_regular t
  obtain ⟨R, b, hR, hb, hbn, hseed, hd⟩ := G.reference_seed γ hγ hlim hne hreg 0
  have href : ∀ t, 0 ≤ t → eta 0 t = γ t := by
    intro t ht
    cases stable
    · exact B.unstable_reference (-t) (by linarith)
    · exact B.stable_reference t ht
  have hevent : (fun t ↦ (L.symm (eta 0 t - p)).1) =ᶠ[𝓝 R]
      (fun t ↦ (L.symm (γ t - p)).1) := by
    filter_upwards [Ioi_mem_nhds hR] with t ht
    rw [href t ht.le]
  have hdeta : deriv (fun t ↦ (L.symm (eta 0 t - p)).1) R ≠ 0 := by
    rw [hevent.deriv_eq]
    exact hd
  have heta : ContDiffAt ℝ ∞ (fun z : (I → ℝ) × ℝ ↦ eta z.1 z.2) (0, R) := by
    cases stable
    · exact (B.unstable_joint 0 C.zero_mem (-R) (by linarith)).comp (0, R)
        (contDiffAt_fst.prodMk contDiffAt_snd.neg)
    · exact B.stable_joint 0 C.zero_mem R hR.le
  let f : (I → ℝ) × ℝ → ℝ := fun z ↦ (L.symm (eta z.1 z.2 - p)).1
  have hf : ContDiffAt ℝ ∞ f (0, R) :=
    (L.symm.contDiff.contDiffAt.comp (0, R) (heta.sub contDiffAt_const)).fst
  obtain ⟨τ, hτ0, hτ, hlevel⟩ := continuousRadialHit f 0 R hf hdeta
  have hbase : f (0, R) = b := by
    dsimp [f]
    rw [href R hR.le, hseed]
    simp [p]
  refine ⟨b, R, τ, hb, hbn, hR, (href R hR.le).trans hseed, hdeta, hτ0, hτ, ?_⟩
  have hpos : ∀ᶠ q in 𝓝 (0 : I → ℝ), 0 < τ q :=
    hτ.continuousAt.eventually (Ioi_mem_nhds (by simpa only [hτ0] using hR))
  filter_upwards [G.parameter_open.mem_nhds G.parameter_zero, hpos, hlevel] with q hq hp hl
  exact ⟨hq, hp, hl.trans hbase⟩

end Hilbert16.Melnikov
