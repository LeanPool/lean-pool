/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.QuadraticZeroBound
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Ring

/-! # Parameter derivative of a graph with fixed first jet
Source: Hilbert16 manuscript §2.3, lines 232 and 244–250.
DAG node G06A_FixedJetParameterBound.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Hilbert16
/-- The parameter derivative of a smooth scalar graph with fixed zero first jet
has a quadratic operator-norm bound in the radial coordinate.
Source: G06A_FixedJetBranchBound, proof steps 2–5.
Proof: let A(r)=DG(0,r) composed with the parameter inclusion. It is C² because
G is C³. Differentiating G(q,0)=0 gives A(0)=0. Differentiating the zero radial
derivative in q and using symmetry of D²G gives A'(0)=0. Apply
quadraticZeroBound and then the continuous-linear-map operator norm bound.
-/
theorem fixedJetParameterBound {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (W : Set Q) (a : ℝ) (g : Q → ℝ → ℝ)
    (hW : IsOpen W) (h0 : (0 : Q) ∈ W) (ha : 0 < a)
    (hg : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ g z.1 z.2) (W ×ˢ Ioo (-a) a))
    (hg0 : ∀ q ∈ W, g q 0 = 0) (hgr0 : ∀ q ∈ W, deriv (g q) 0 = 0) :
    ∃ δ M : ℝ, 0 < δ ∧ δ < a ∧ 0 ≤ M ∧
      ∀ r : ℝ, |r| ≤ δ → DifferentiableAt ℝ (fun q ↦ g q r) 0 ∧
        ∀ v : Q, |fderiv ℝ (fun q ↦ g q r) 0 v| ≤ M * ‖v‖ * r ^ 2 := by
  let G : Q × ℝ → ℝ := fun z ↦ g z.1 z.2
  let S := W ×ˢ Ioo (-a) a
  have hS : IsOpen S := hW.prod isOpen_Ioo
  have hz : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith, ha⟩
  let D := fderiv ℝ G
  let I : Q →L[ℝ] Q × ℝ := ContinuousLinearMap.inl ℝ Q ℝ
  let A : ℝ → Q →L[ℝ] ℝ := fun r ↦ (D (0, r)).comp I
  have hD : ContDiffOn ℝ ∞ D S := hg.fderiv_of_isOpen hS (by simp)
  have hd (q r) (hq : q ∈ W) (hr : r ∈ Ioo (-a) a) :
      HasFDerivAt G (D (q,r)) (q,r) :=
    (hg.contDiffAt (hS.mem_nhds ⟨hq,hr⟩)).differentiableAt (by simp) |>.hasFDerivAt
  have hdq (r) (hr : r ∈ Ioo (-a) a) :
      HasFDerivAt (fun q ↦ g q r) (A r) 0 := by
    simpa only [G, A, I, Function.comp_def] using
      (hd (0 : Q) r h0 hr).comp (0 : Q)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : Q) r)
  have hA : ContDiffOn ℝ 2 A (Ioo (-a) a) :=
    ((hD.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun r hr ↦ ⟨h0,hr⟩)).clm_comp contDiffOn_const).of_le (by simp)
  have hAz : A 0 = 0 := by
    have heq : (fun q ↦ g q 0) =ᶠ[𝓝 (0 : Q)] (fun _ ↦ 0) :=
      eventually_of_mem (hW.mem_nhds h0) fun q hq ↦ hg0 q hq
    exact (hdq 0 hz).unique ((hasFDerivAt_const (0 : ℝ) (0 : Q)).congr_of_eventuallyEq heq)
  let D₂ := fderiv ℝ D (0,0)
  have hDd : HasFDerivAt D D₂ (0,0) :=
    (hD.contDiffAt (hS.mem_nhds ⟨h0,hz⟩)).differentiableAt (by simp) |>.hasFDerivAt
  have hrad (q) (hq : q ∈ W) : D (q,0) (0,1) = 0 := by
    have hr := (hd q 0 hq hz).comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) q).prodMk (hasDerivAt_id (0 : ℝ)))
    have he : deriv (g q) 0 = D (q,0) (0,1) := hr.deriv
    rw [← he, hgr0 q hq]
  have hmix (v : Q) : D₂ (v,0) (0,1) = 0 := by
    have hb := (hDd.clm_apply (hasFDerivAt_const ((0 : Q),(1 : ℝ)) ((0 : Q),(0 : ℝ)))).comp
      (0 : Q) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : Q) (0 : ℝ))
    have heq : (fun q : Q ↦ D (q,0) (0,1)) =ᶠ[𝓝 0] (fun _ ↦ 0) :=
      eventually_of_mem (hW.mem_nhds h0) fun q hq ↦ hrad q hq
    have hh := hb.unique ((hasFDerivAt_const (0 : ℝ) (0 : Q)).congr_of_eventuallyEq heq)
    have hv := congrArg (fun T : Q →L[ℝ] ℝ ↦ T v) hh
    simpa using hv
  have hsym := (hg.contDiffAt (hS.mem_nhds (show ((0 : Q),(0 : ℝ)) ∈ S from
    ⟨h0,hz⟩))).isSymmSndFDerivAt (by simp)
  have hAd : HasDerivAt A ((D₂ (0,1)).comp I) 0 := by
    have hh := (hDd.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (0 : Q)).prodMk (hasDerivAt_id (0 : ℝ)))).hasFDerivAt.clm_comp
        (hasFDerivAt_const I (0 : ℝ))
    simpa [A] using hh.hasDerivAt
  have hAd0 : deriv A 0 = 0 := by
    rw [hAd.deriv]
    ext v
    change D₂ (0,1) (v,0) = 0
    rw [hsym.eq (0,1) (v,0)]
    exact hmix v
  obtain ⟨δ,M,hδ,hδa,hM,hb⟩ := quadraticZeroBound A a ha hA hAz hAd0
  refine ⟨δ,M,hδ,hδa,hM,?_⟩
  intro r hr
  have hra : r ∈ Ioo (-a) a := by
    have hh := abs_le.mp hr
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  refine ⟨(hdq r hra).differentiableAt, ?_⟩
  intro v
  rw [(hdq r hra).fderiv]
  calc
    |A r v| = ‖A r v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖A r‖ * ‖v‖ := (A r).le_opNorm v
    _ ≤ (M * r^2) * ‖v‖ := mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg v)
    _ = M * ‖v‖ * r^2 := by ring
end Hilbert16
