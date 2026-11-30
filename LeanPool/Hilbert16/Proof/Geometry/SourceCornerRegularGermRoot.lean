/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGerms
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # A smooth local incoming root before geometric branch identification

Source: manuscript §2.4, lines 269–274; the implicit function step in the
branch-identification argument of PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- The incoming regular germ has a continuous local zero, with its finite-path
input in the original open domain. This does not yet identify it as the stable hit.

Source: manuscript §2.4, lines 269–274. DAG: G11_SourceCornerRegularGermRoot.
Proof: the scalar partial derivative at zero is nonzero, so multiplication by it
is a continuous linear equivalence. Apply the parameter implicit function theorem.
Continuity of the root and openness of A retain its graph in A near parameter zero;
intersect with W and the neighborhood where the implicit root equation holds. -/
theorem sourceCornerRegularGermRoot {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    {C : HostNominalSaddleChartData D₀ k} {u v : ℝ}
    (P : SourceCornerRegularGerms D₀ k C u v) :
    ∃ b : Parameters s → ℝ, b 0 = 0 ∧ ContinuousAt b 0 ∧
      ∀ᶠ p in 𝓝 (0 : Parameters s),
        p ∈ P.W ∧ (p, b p) ∈ P.A ∧ P.incoming p (b p) = 0 := by
  let F : Parameters s × ℝ → ℝ := fun z ↦ P.incoming z.1 z.2
  have hF : ContDiffAt ℝ ∞ F (0, 0) :=
    P.incoming_smooth.contDiffAt (P.open_A.mem_nhds P.zero_A)
  have hc : fderiv ℝ F (0, 0) (0, 1) ≠ 0 := by
    have hd := ((hF.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right (0 : Parameters s) (0 : ℝ))).hasDerivAt
    have he : fderiv ℝ F (0, 0) (0, 1) = deriv (P.incoming 0) 0 := hd.deriv.symm
    rw [he]
    exact P.incoming_regular
  have hi : (fderiv ℝ F (0, 0) ∘L
      ContinuousLinearMap.inr ℝ (Parameters s) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hc), ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change x * fderiv ℝ F (0, 0) (0, 1) = fderiv ℝ F (0, 0) (0, x)
    have hx : ((0 : Parameters s), x) = x • ((0 : Parameters s), (1 : ℝ)) := by simp
    rw [hx, map_smul]
    rfl
  let b := hF.implicitFunction (by simp) hi
  have hb0 : b 0 = 0 := hF.implicitFunction_apply_self (by simp) hi
  have hbcont : ContinuousAt b 0 := (hF.contDiffAt_implicitFunction (by simp) hi).continuousAt
  have hbroot : ∀ᶠ p in 𝓝 (0 : Parameters s), P.incoming p (b p) = 0 := by
    simpa only [F, P.incoming_zero] using hF.eventually_apply_implicitFunction (by simp) hi
  have hAzero : ∀ᶠ z in 𝓝 ((0 : Parameters s), (0 : ℝ)), z ∈ P.A :=
    P.open_A.mem_nhds P.zero_A
  have hbmem : ∀ᶠ p in 𝓝 (0 : Parameters s), (p, b p) ∈ P.A :=
    (continuousAt_id.prodMk hbcont).eventually
      (by simpa only [hb0, id_eq] using hAzero)
  have hW : ∀ᶠ p in 𝓝 (0 : Parameters s), p ∈ P.W := P.open_W.mem_nhds P.zero_W
  exact ⟨b, hb0, hbcont, hW.and (hbmem.and hbroot)⟩

end Hilbert16
