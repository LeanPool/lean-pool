/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileScaledSpringAnchor
public import LeanPool.C173.C173NativeProfileIFTChart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Exact mixed scalar-coordinate jets of the matched native root -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The anchor jets are the actual spring derivative and its first two
quartic directional derivatives. The harmonic axis and constant first
matched quartic tangent force both lower spring jets to vanish. Here
(F) is the original reflected B6 root after the actual chart map. -/
theorem nativeProfile_matched_root_spring_jets
    (root : ℝ × ℝ → F) {κ : ℝ} (A₀ U₀ : F)
    (hF : ContDiffAt ℝ 5 root (0, κ))
    (hAxis : ∀ᶠ k in 𝓝 κ, root (0, k) = A₀)
    (hFirst : ∀ᶠ k in 𝓝 κ, HasDerivAt (fun g ↦ root (g, k)) U₀ 0) :
    let P (z : ℝ × ℝ) := fderiv ℝ root z (0,1)
    let P₁ (z : ℝ × ℝ) := fderiv ℝ P z (1,0)
    let P₂ (z : ℝ × ℝ) := fderiv ℝ P₁ z (1,0)
    ContinuousAt P₂ (0,κ) ∧
      (∀ᶠ k in 𝓝 κ, P (0,k) = 0 ∧ P₁ (0,k) = 0) ∧
      (∀ᶠ p in 𝓝 ((0,κ):ℝ × ℝ),
        HasDerivAt (fun g ↦ P (g,p.2)) (P₁ p) p.1 ∧
        HasDerivAt (fun g ↦ P₁ (g,p.2)) (P₂ p) p.1) ∧
      (∀ᶠ p in 𝓝 ((0,κ):ℝ × ℝ), HasDerivAt (fun k ↦ root (p.1,k)) (P p) p.2) := by
  let B := ℝ × ℝ
  let E : B := (1,0)
  let V : B := (0,1)
  let ev (v : B) := ContinuousLinearMap.apply ℝ F v
  let D := fderiv ℝ root
  let P (z : B) := ev V (D z)
  let Q (z : B) := ev E (D z)
  let P₁ (z : B) := ev E (fderiv ℝ P z)
  let P₂ (z : B) := ev E (fderiv ℝ P₁ z)
  change ContinuousAt P₂ (0,κ) ∧ _ ∧ _ ∧ _
  have hLineG (g k : ℝ) : HasDerivAt (fun s : ℝ ↦ (s,k)) E g :=
    (hasDerivAt_id g).prodMk (hasDerivAt_const g k)
  have hLineK (g k : ℝ) : HasDerivAt (fun s : ℝ ↦ (g,s)) V k :=
    (hasDerivAt_const k g).prodMk (hasDerivAt_id k)
  have cd (p : B) (h : ContDiffAt ℝ 5 root p) :
      ContDiffAt ℝ 4 D p ∧ ContDiffAt ℝ 4 P p ∧ ContDiffAt ℝ 3 P₁ p ∧ ContDiffAt ℝ 2 P₂ p := by
    have hD : ContDiffAt ℝ 4 D p := h.fderiv_right (by decide)
    have hP : ContDiffAt ℝ 4 P p := (ev V).contDiff.contDiffAt.comp p hD
    have h₁ : ContDiffAt ℝ 3 P₁ p := (ev E).contDiff.contDiffAt.comp p (hP.fderiv_right (by decide))
    have h₂ : ContDiffAt ℝ 2 P₂ p := (ev E).contDiff.contDiffAt.comp p (h₁.fderiv_right (by decide))
    exact ⟨hD,hP,h₁,h₂⟩
  have localF : ∀ᶠ p in 𝓝 ((0,κ):B), ContDiffAt ℝ 5 root p := hF.eventually (by decide)
  have dK : ∀ᶠ p in 𝓝 ((0,κ):B), HasDerivAt (fun k ↦ root (p.1,k)) (P p) p.2 := by
    filter_upwards [localF] with p h
    change ContDiffAt ℝ 5 root p at h
    have hd : HasFDerivAt root (D p) (p.1,p.2) := (h.differentiableAt (by decide)).hasFDerivAt
    exact hd.comp_hasDerivAt p.2 (hLineK p.1 p.2)
  have d₂ : ∀ᶠ p in 𝓝 ((0,κ):B), HasDerivAt (fun g ↦ P (g,p.2)) (P₁ p) p.1 ∧
      HasDerivAt (fun g ↦ P₁ (g,p.2)) (P₂ p) p.1 := by
    filter_upwards [localF] with p h
    have a : HasFDerivAt P (fderiv ℝ P p) (p.1,p.2) :=
      ((cd p h).2.1.differentiableAt (by decide)).hasFDerivAt
    have b : HasFDerivAt P₁ (fderiv ℝ P₁ p) (p.1,p.2) :=
      ((cd p h).2.2.1.differentiableAt (by decide)).hasFDerivAt
    have aa := a.comp_hasDerivAt p.1 (hLineG p.1 p.2)
    have bb := b.comp_hasDerivAt p.1 (hLineG p.1 p.2)
    exact ⟨aa,bb⟩
  have line : Tendsto (fun k : ℝ ↦ (0,k)) (𝓝 κ) (𝓝 ((0,κ):B)) := by
    exact (((continuous_const : Continuous (fun _ : ℝ ↦ (0:ℝ))).prodMk continuous_id).tendsto κ)
  have Qconst : ∀ᶠ k in 𝓝 κ, Q (0,k) = U₀ := by
    filter_upwards [hFirst,line.eventually localF] with k h h'
    exact (((h'.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 (hLineG 0 k))).unique h
  have hSym : ∀ᶠ k in 𝓝 κ, fderiv ℝ D (0,k) E V = fderiv ℝ D (0,k) V E := by
    filter_upwards [line.eventually localF] with k h
    have hr : ContDiffAt ℝ 5 root (0,k) := h
    exact (hr.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)).eq E V
  have h0 : ∀ᶠ k in 𝓝 κ, P (0,k) = 0 ∧ P₁ (0,k) = 0 := by
    filter_upwards [hAxis.eventually_nhds,Qconst.eventually_nhds,line.eventually dK,
      line.eventually d₂,line.eventually localF,hSym] with k hA hQ hK h₂ h hS
    have hZ := hK.unique ((hasDerivAt_const k A₀).congr_of_eventuallyEq hA)
    have hD := ((cd (0,k) h).1.differentiableAt (by decide)).hasFDerivAt
    have dg := (ev V).hasFDerivAt.comp_hasDerivAt 0
      (hD.comp_hasDerivAt 0 (hLineG 0 k))
    have dk := (ev E).hasFDerivAt.comp_hasDerivAt k
      (hD.comp_hasDerivAt k (hLineK 0 k))
    change HasDerivAt (fun g ↦ P (g,k)) (fderiv ℝ D (0,k) E V) 0 at dg
    change HasDerivAt (fun t ↦ Q (0,t)) (fderiv ℝ D (0,k) V E) k at dk
    have hq := dk.unique ((hasDerivAt_const k U₀).congr_of_eventuallyEq hQ)
    exact ⟨hZ,(h₂.1.unique dg).trans (hS.trans hq)⟩
  exact ⟨(cd (0,κ) hF).2.2.2.continuousAt,h0,d₂,dK⟩

end C173.Call47
