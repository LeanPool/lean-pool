/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.C173.C173NativeProfileRightSecondColumn
public import LeanPool.C173.C173NativeProfileGradedLinearization
public import LeanPool.C173.C173NativeOffDiagonalRootFrechet
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Native B6 word-readback and fourth-order linear shift -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem u_axis (α κ u : ℝ) :
    ((α, κ, 0) : NativeGraphParams) + u • nativeGraphBasis 2 = (α, κ, u) := by
  change (α + u * 0, κ + u * 0, 0 + u * 1) = _
  simp

private theorem inside_rectangle (lo hi p : NativeGraphParams)
    (hA : lo.1 < p.1 ∧ p.1 < hi.1)
    (hK : lo.2.1 < p.2.1 ∧ p.2.1 < hi.2.1)
    (hU : lo.2.2 < p.2.2 ∧ p.2.2 < hi.2.2) :
    nativeGraphRectangle lo hi ∈ 𝓝 p := by
  have hs : IsOpen (Ioo lo.1 hi.1 ×ˢ (Ioo lo.2.1 hi.2.1 ×ˢ Ioo lo.2.2 hi.2.2)) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hm : p ∈ Ioo lo.1 hi.1 ×ˢ (Ioo lo.2.1 hi.2.1 ×ˢ Ioo lo.2.2 hi.2.2) :=
    ⟨hA, hK, hU⟩
  exact Filter.mem_of_superset (hs.mem_nhds hm)
    (fun _ hx ↦ ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.1.le, hx.2.1.2.le⟩, ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩)

private theorem read_column {f : NativeGraphParams → F}
    {s : Set NativeGraphParams} {p : NativeGraphParams}
    {B : List NativeGraphParams → NativeGraphParams → F}
    (hp : s ∈ 𝓝 p) (hf : DifferentiableAt ℝ f p)
    (hRep : ∀ θ ∈ s, f θ = B [] θ)
    (hD : ∀ (w : List NativeGraphParams) (a v : NativeGraphParams) (q : Set ℝ), Convex ℝ q →
      (∀ t ∈ q, a + t • v ∈ s) → ∀ t ∈ q,
      HasDerivWithinAt (fun z : ℝ ↦ B w (a + z • v)) (B (v::w) (a + t • v)) q t)
    (v : NativeGraphParams) : fderiv ℝ f p v = B [v] p := by
  let l (t : ℝ) := p + t • v
  have hC : Continuous l := by unfold l; fun_prop
  have h0 : l 0 = p := by simp [l]
  have hl : l ⁻¹' s ∈ 𝓝 (0 : ℝ) := hC.continuousAt (h0.symm ▸ hp)
  obtain ⟨d, hd, hds⟩ := Metric.mem_nhds_iff.mp hl
  let ε := d/2
  have he : 0 < ε := by positivity
  have hLine (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ε) : p + t • v ∈ s := by
    apply hds
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by unfold ε; linarith)
  have hder := hD [] p v (Icc (0 : ℝ) ε) (convex_Icc 0 ε) hLine 0 ⟨le_rfl, he.le⟩
  have d1 : HasDerivWithinAt (fun t : ℝ ↦ B [] (p + t • v)) (B [v] p) (Icc 0 ε) 0 := by
    simpa only [zero_smul, add_zero] using hder
  have dd : HasFDerivAt f (fderiv ℝ f p) (l 0) := h0.symm ▸ hf.hasFDerivAt
  have hh : HasDerivAt l v 0 := by
    simpa only [l, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ε) : B [] (p + t • v) = f (l t) :=
    (hRep _ (hLine t ht)).symm
  have hEq0 : B [] (p + (0 : ℝ) • v) = f (l 0) := heq 0 ⟨le_rfl, he.le⟩
  have d2 : HasDerivWithinAt (fun t : ℝ ↦ f (l t)) (B [v] p) (Icc 0 ε) 0 :=
    d1.congr (fun t ht ↦ (heq t ht).symm) hEq0.symm
  exact ((dd.comp_hasDerivAt 0 hh).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc he 0 ⟨le_rfl, he.le⟩)).symm.trans
      (d2.derivWithin (uniqueDiffOn_Icc he 0 ⟨le_rfl, he.le⟩))

/-- The one native word kernel supplies all one-dimensional column limits
and the uniform linear part of the graded alternative shift. The input
(B) is the actual B6 posterior word family; the two mixed baseline
relations are the already checked native k/u theorem, and the reflected
physical root is (B []) on the entire signed box. No separate Gaussian
or stand-in law enters this deterministic calculus join. -/
theorem nativeProfile_B6_word_linear_shift {f : NativeGraphParams → F}
    (B : List NativeGraphParams → NativeGraphParams → F) {α κ T alo ahi klo khi U : ℝ}
    (hal : alo < α) (hah : α < ahi) (hkl : klo < κ) (hkh : κ < khi) (hU : 0 < U)
    (hF : ContDiffAt ℝ 5 f (α, κ, 0))
    (hRep : ∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U), f θ = B [] θ)
    (hD : ∀ (w : List NativeGraphParams) (a v : NativeGraphParams) (q : Set ℝ), Convex ℝ q →
      (∀ t ∈ q, a + t • v ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)) → ∀ t ∈ q,
      HasDerivWithinAt (fun z : ℝ ↦ B w (a + z • v)) (B (v::w) (a + t • v)) q t)
    (hK : B [nativeGraphBasis 1] (α, κ, 0) = 0)
    (hKU : B [nativeGraphBasis 2, nativeGraphBasis 1] (α, κ, 0) =
      (3 * nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 0] (α, κ, 0)) :
    let A := B [nativeGraphBasis 0] (α, κ, 0)
    let U₀ := B [nativeGraphBasis 2] (α, κ, 0)
    let K := (1/2 : ℝ) • B [nativeGraphBasis 2, nativeGraphBasis 2, nativeGraphBasis 1] (α, κ, 0) -
      (3 * nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2, nativeGraphBasis 0]
        (α, κ, 0)
    ∀ M ε : ℝ, 0 < ε → ∀ᶠ g in 𝓝[Ioi (0 : ℝ)] 0, ∀ z : ℝ × ℝ × ℝ,
      ‖z‖ ≤ M →
      ‖(g ^ 4)⁻¹ • fderiv ℝ f (α, κ, g) (nativeProfileGradedPath α κ T g z-(α, κ, g)) -
        nativeProfileNuisance A U₀ K z‖ ≤ ε := by
  let b : NativeGraphParams := (α, κ, 0)
  let va := nativeGraphBasis 0
  let vk := nativeGraphBasis 1
  let vu := nativeGraphBasis 2
  let s := nativeGraphRectangle (alo, klo, 0) (ahi, khi, U)
  let D (g : ℝ) := fderiv ℝ f (α, κ, g)
  let A := B [va] b
  let W := B [vu] b
  let A₁ := B [vu, va] b
  let V := (1/2 : ℝ) • B [vu, vu, vk] b
  have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) U) : b + t • vu ∈ s := by
    rw [show b + t • vu = (α, κ, t) from u_axis α κ t]
    exact ⟨⟨hal.le, hah.le⟩, ⟨hkl.le, hkh.le⟩, ht⟩
  have hb0 : (0 : ℝ) ∈ Icc (0 : ℝ) U := ⟨le_rfl, hU.le⟩
  let q (w : List NativeGraphParams) (t : ℝ) := B w (b + t • vu)
  have hDer (w : List NativeGraphParams) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) U) :
      HasDerivWithinAt (q w) (q (vu::w) t) (Icc 0 U) t :=
    hD w b vu (Icc 0 U) (convex_Icc _ _) hl t ht
  have hAxis : Tendsto (fun t : ℝ ↦ ((α, κ, t) : NativeGraphParams))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (α, κ, 0)) := by
    have h : Continuous (fun t : ℝ ↦ ((α, κ, t) : NativeGraphParams)) := by fun_prop
    exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hfDiff : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, DifferentiableAt ℝ f (α, κ, t) :=
    (hAxis.eventually (hF.eventually (by decide))).mono (fun _ hh ↦ hh.differentiableAt (by decide))
  have hRead (v : NativeGraphParams) :
      (fun t : ℝ ↦ D t v) =ᶠ[𝓝[Ioi (0 : ℝ)] 0] q [v] := by
    filter_upwards [hfDiff, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hU)]
      with t hFd ht htu
    have hs : s ∈ 𝓝 ((α, κ, t) : NativeGraphParams) :=
      inside_rectangle (alo, klo, 0) (ahi, khi, U) (α, κ, t) ⟨hal, hah⟩ ⟨hkl, hkh⟩ ⟨ht, htu⟩
    change D t v = B [v] (b + t • vu)
    rw [show b + t • vu = (α, κ, t) from u_axis α κ t]
    exact read_column hs hFd hRep hD v
  have hCT (w : List NativeGraphParams) : Tendsto (q w) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (B w b)) := by
    have ht := (hDer w 0 hb0).continuousWithinAt
    have hWin : Icc (0 : ℝ) U ∈ 𝓝[Ioi (0 : ℝ)] 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hU)]
        with t hp htu
      exact ⟨hp.le, htu.le⟩
    have hsub : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝[Icc (0 : ℝ) U] 0 := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr hWin)
    simpa only [q, zero_smul, add_zero] using ht.mono_left hsub
  have hA := (hCT [va]).congr' (hRead va).symm
  have hU₀ := (hCT [vu]).congr' (hRead vu).symm
  have hdA : HasDerivWithinAt (q [va]) A₁ (Icc (0 : ℝ) U) 0 := by
    simpa only [q, A₁, zero_smul, add_zero] using hDer [va] 0 hb0
  have hAs := nativeProfile_right_first_column hU hdA
  have hA₁ : Tendsto (fun g : ℝ ↦ g⁻¹ • (D g va-A)) (𝓝[Ioi 0] 0) (𝓝 A₁) := by
    refine hAs.congr' ?_
    filter_upwards [hRead va] with g hg
    rw [← hg]
    simp [q, A]
  have hdK : HasDerivWithinAt (q [vu, vk]) (B [vu, vu, vk] b) (Icc (0 : ℝ) U) 0 := by
    simpa only [q, zero_smul, add_zero] using hDer [vu, vk] 0 hb0
  have hKs := nativeProfile_right_second_column hU (hDer [vk]) hdK
  have hK₂ : Tendsto (fun g : ℝ ↦ (g ^ 2)⁻¹ • (D g vk-
      (3 * nativeProfileDarkSpringSlope α κ T * g) • A)) (𝓝[Ioi 0] 0) (𝓝 V) := by
    refine hKs.congr' ?_
    filter_upwards [hRead vk] with g hg
    rw [← hg]
    have hh : q [vk] 0 = 0 := by simpa only [q, zero_smul, add_zero] using hK
    have hh' : q [vu, vk] 0 = (3 * nativeProfileDarkSpringSlope α κ T) • A := by
      simpa only [q, zero_smul, add_zero, A] using hKU
    rw [hh, hh', sub_zero, smul_smul, mul_comm g]
  exact nativeProfile_uniform_graded_linear_part D A W A₁ V hA hU₀ hA₁ hK₂

end C173.Call47
