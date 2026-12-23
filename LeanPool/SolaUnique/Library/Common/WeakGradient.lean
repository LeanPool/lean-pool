/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import LeanPool.SolaUnique.Frozen.Sobolev.HasWeakGradient
public import LeanPool.SolaUnique.Library.Common.Potential.SmoothCutoff
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph

/-!
# Weak gradients of smooth functions, congruence, and algebra
-/

public section

namespace PLaplace

section

open MeasureTheory
open scoped NNReal Matrix
open Filter Topology Set Metric
open scoped ENNReal ContDiff
variable {n : ℕ}

/-- Weak gradients are insensitive to modification on null subsets of `Ω`. -/
theorem hasWeakGradient_congr_components {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u u' : (Fin n → ℝ) → ℝ} {G G' : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u')
    (hG : ∀ i, (fun x => G x i) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => G' x i)
    (h : HasWeakGradient Ω u G) : HasWeakGradient Ω u' G' := by
  intro i φ hφ hφc hφΩ
  obtain ⟨h1, h2, h3⟩ := h i φ hφ hφc hφΩ
  have e1 : (fun x => u x * fderiv ℝ φ x (Pi.single i 1))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => u' x * fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hu] with x hx
    exact congrArg (· * fderiv ℝ φ x (Pi.single i 1)) hx
  have e2 : (fun x => G x i * φ x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => G' x i * φ x := by
    filter_upwards [hG i] with x hx
    exact congrArg (· * φ x) hx
  exact ⟨h1.congr e1, h2.congr e2, by rw [← integral_congr_ae e1, ← integral_congr_ae e2]; exact h3⟩

end

section

open MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

/-- Replacing a function and its gradient by almost-everywhere equal representatives preserves the
weak gradient. -/
theorem hasWeakGradient_congr_ae {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u w : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : HasWeakGradient Ω u G) (huw : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w)
    (hGH : G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H) : HasWeakGradient Ω w H :=
  hasWeakGradient_congr_components huw (fun i => hGH.mono fun _ hx => congrFun hx i) h

/-- A weak gradient on an open set restricts to any smaller open set. -/
theorem hasWeakGradient_mono {n : ℕ} {Ω U : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient Ω u G)
    (hUΩ : (U : Set (Fin n → ℝ)) ⊆ Ω) : HasWeakGradient U u G := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := h i φ hφ hc (hs.trans hUΩ)
  have z1 : ∀ x ∈ (Ω : Set (Fin n → ℝ)) \ U, u x * fderiv ℝ φ x (Pi.single i 1) = 0 :=
    fun x hx => by
      rw [PLaplace.fderiv_eq_zero_of_notMem hs hx.2]
      simp
  have z2 : ∀ x ∈ (Ω : Set (Fin n → ℝ)) \ U, G x i * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hx.2 (hs h')), mul_zero]
  refine ⟨IntegrableOn.mono_set h1 hUΩ, IntegrableOn.mono_set h2 hUΩ, ?_⟩
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hUΩ z1,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hUΩ z2]
  exact h3

/-- Adding two functions adds their weak gradients. -/
theorem hasWeakGradient_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u u' : (Fin n → ℝ) → ℝ} {G G' : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient Ω u G)
    (h' : HasWeakGradient Ω u' G') :
    HasWeakGradient Ω (fun x => u x + u' x) (fun x => G x + G' x) := by
  intro i φ hφ hc hs
  obtain ⟨a1, a2, a3⟩ := h i φ hφ hc hs
  obtain ⟨b1, b2, b3⟩ := h' i φ hφ hc hs
  have e1 : (fun x => (u x + u' x) * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => u x * fderiv ℝ φ x (Pi.single i 1) + u' x * fderiv ℝ φ x (Pi.single i 1) := by
    funext x
    ring
  have e2 : (fun x => (G x + G' x) i * φ x) = fun x => G x i * φ x + G' x i * φ x := by
    funext x
    simp only [Pi.add_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact a1.add b1
  · rw [e2]
    exact a2.add b2
  · rw [e1, e2, integral_add a1 b1, integral_add a2 b2, a3, b3]
    ring

/-- Subtracting two functions subtracts their weak gradients. -/
theorem hasWeakGradient_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u u' : (Fin n → ℝ) → ℝ} {G G' : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient Ω u G)
    (h' : HasWeakGradient Ω u' G') :
    HasWeakGradient Ω (fun x => u x - u' x) (fun x => G x - G' x) := by
  intro i φ hφ hc hs
  obtain ⟨a1, a2, a3⟩ := h i φ hφ hc hs
  obtain ⟨b1, b2, b3⟩ := h' i φ hφ hc hs
  have e1 : (fun x => (u x - u' x) * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => u x * fderiv ℝ φ x (Pi.single i 1) - u' x * fderiv ℝ φ x (Pi.single i 1) := by
    funext x
    ring
  have e2 : (fun x => (G x - G' x) i * φ x) = fun x => G x i * φ x - G' x i * φ x := by
    funext x
    simp only [Pi.sub_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact a1.sub b1
  · rw [e2]
    exact a2.sub b2
  · rw [e1, e2, integral_sub a1 b1, integral_sub a2 b2, a3, b3]
    ring

/-- A continuously differentiable function has its coordinate derivatives as weak gradient. -/
theorem hasWeakGradient_of_contDiff {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    HasWeakGradient Ω φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) := by
  intro i χ hχ hχc hχΩ
  have hdφ : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχ : Continuous fun x => fderiv ℝ χ x (Pi.single i 1) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable (fun x => φ x * fderiv ℝ χ x (Pi.single i 1)) :=
    (hφ.continuous.mul hdχ).integrable_of_hasCompactSupport
      (hχc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have i2 : Integrable (fun x => fderiv ℝ φ x (Pi.single i 1) * χ x) :=
    (hdφ.mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left
  have i3 : Integrable (fun x => φ x * χ x) :=
    (hφ.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left
  refine ⟨i1.restrict, i2.restrict, ?_⟩
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2 i1 i3
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hχ.differentiable (by simp) x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Fin n → ℝ)))
      (fun x hx => by rw [PLaplace.fderiv_eq_zero_of_notMem hχΩ hx]; simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Fin n → ℝ)))
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hχΩ h)), mul_zero])]
  exact hIBP

/-- A Lipschitz function has its coordinate line derivatives as weak gradient. -/
theorem hasWeakGradient_of_lipschitz {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ) :
    HasWeakGradient Ω ψ (fun x i => lineDeriv ℝ ψ x (Pi.single i 1)) := by
  intro i χ hχ hχc hχΩ
  obtain ⟨C, hχL⟩ := hχ.lipschitzWith_of_hasCompactSupport hχc (n := ∞) (by simp)
  have hdχ : Continuous fun x => fderiv ℝ χ x (Pi.single i 1) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hbd : ∀ x, ‖lineDeriv ℝ ψ x (Pi.single i (1 : ℝ))‖ ≤ K * 1 := fun x => by
    have := norm_lineDeriv_le_of_lipschitz ℝ (x₀ := x) (v := Pi.single i (1 : ℝ)) hψ
    have h1 : ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    exact this.trans (mul_le_mul_of_nonneg_left h1 K.coe_nonneg)
  have hm : AEStronglyMeasurable (fun x => lineDeriv ℝ ψ x (Pi.single i (1 : ℝ))) volume :=
    aestronglyMeasurable_lineDeriv hψ.continuous volume
  have i1 : Integrable (fun x => ψ x * fderiv ℝ χ x (Pi.single i 1)) :=
    (hψ.continuous.mul hdχ).integrable_of_hasCompactSupport
      (hχc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have i2 : Integrable (fun x => lineDeriv ℝ ψ x (Pi.single i (1 : ℝ)) * χ x) := by
    have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
    refine (hχi.norm.const_mul (K * 1)).mono' (hm.mul hχ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
  refine ⟨i1.restrict, i2.restrict, ?_⟩
  have hIBP := hψ.integral_lineDeriv_mul_eq (μ := volume) hχL hχc (Pi.single i (1 : ℝ))
  have e : ∀ x, lineDeriv ℝ χ x (-(Pi.single i (1 : ℝ))) * ψ x =
      -(ψ x * fderiv ℝ χ x (Pi.single i 1)) := fun x => by
    rw [(hχ.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
    ring
  simp only [e, integral_neg] at hIBP
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Fin n → ℝ)))
      (fun x hx => by rw [PLaplace.fderiv_eq_zero_of_notMem hχΩ hx]; simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Fin n → ℝ)))
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hχΩ h)), mul_zero]),
    hIBP, neg_neg]

/-- Weak gradients of the same function on overlapping open sets agree almost everywhere on the
overlap. -/
theorem ae_eq_of_hasWeakGradient {n : ℕ} {U V : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : HasWeakGradient U u G) (hH : HasWeakGradient V u H)
    (hGl : LocallyIntegrableOn G (U : Set (Fin n → ℝ)) volume)
    (hHl : LocallyIntegrableOn H (V : Set (Fin n → ℝ)) volume) :
    G =ᵐ[volume.restrict ((U ⊓ V : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))] H := by
  have hWU : ((U ⊓ V : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) ⊆ U :=
    fun x hx => hx.1
  have hWV : ((U ⊓ V : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) ⊆ V :=
    fun x hx => hx.2
  refine weakGradient_ae_eq (fun i => ?_) (fun i => ?_) fun i φ hφ hφc hφW => ?_
  · intro x hx
    obtain ⟨s, hs, hint⟩ := hGl x (hWU hx)
    exact ⟨s, nhdsWithin_mono x hWU hs,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hint⟩
  · intro x hx
    obtain ⟨s, hs, hint⟩ := hHl x (hWV hx)
    exact ⟨s, nhdsWithin_mono x hWV hs,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hint⟩
  · obtain ⟨-, -, h1⟩ := hG i φ hφ hφc (hφW.trans hWU)
    obtain ⟨-, -, h2⟩ := hH i φ hφ hφc (hφW.trans hWV)
    have hφ0 : ∀ x, x ∉ ((U ⊓ V : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) →
        φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφW h)
    have hdφ0 : ∀ x, x ∉ ((U ⊓ V : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) →
        fderiv ℝ φ x (Pi.single i 1) = 0 := fun x hx => by
      have : x ∉ tsupport (fderiv ℝ φ) := fun h => hx (hφW (tsupport_fderiv_subset ℝ h))
      simp [image_eq_zero_of_notMem_tsupport this]
    have e1 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x => G x i * φ x) U.isOpen.measurableSet hWU
      fun x hx => by simp only [hφ0 x hx.2, mul_zero]
    have e2 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x => H x i * φ x) V.isOpen.measurableSet hWV
      fun x hx => by simp only [hφ0 x hx.2, mul_zero]
    have e3 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x => u x * fderiv ℝ φ x (Pi.single i 1)) U.isOpen.measurableSet hWU
      fun x hx => by simp only [hdφ0 x hx.2, mul_zero]
    have e4 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x => u x * fderiv ℝ φ x (Pi.single i 1)) V.isOpen.measurableSet hWV
      fun x hx => by simp only [hdφ0 x hx.2, mul_zero]
    linarith

/-- Each coordinate of a locally Lᵖ vector field is locally integrable for p at least one. -/
theorem locallyIntegrable_gradient {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr
    : 1 ≤ r}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemLpLoc Q r hr G) (i : Fin n) :
    LocallyIntegrableOn (fun x => G x i) (Q : Set (Fin n → ℝ)) volume := by
  intro x hx
  obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.1 Q.isOpen x hx
  let V : TopologicalSpace.Opens (Fin n → ℝ) := ⟨ball x (ε / 2), isOpen_ball⟩
  have hVc : IsCompact (closure (V : Set (Fin n → ℝ))) :=
    (isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hVQ : closure (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hεQ)
  have hm := hG V hVc hVQ
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : Integrable G (volume.restrict (V : Set (Fin n → ℝ))) :=
    hm.integrable (by simpa using ENNReal.ofReal_le_ofReal hr)
  exact ⟨V, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hε)),
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp hint⟩

/-- The difference of two local Sobolev jets is a local Sobolev jet. -/
theorem memSobolevLoc_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {f g : (Fin n → ℝ) → ℝ} {F G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : MemSobolevLoc Ω r hr f F) (hg : MemSobolevLoc Ω r hr g G) :
    MemSobolevLoc Ω r hr (fun x => f x - g x) (fun x => F x - G x) := by
  obtain ⟨hfL, hFL, hfW⟩ := hf
  obtain ⟨hgL, hGL, hgW⟩ := hg
  refine ⟨fun V hV hVΩ => (hfL V hV hVΩ).sub (hgL V hV hVΩ),
    fun V hV hVΩ => (hFL V hV hVΩ).sub (hGL V hV hVΩ), ?_⟩
  intro i φ hφ hφc hφΩ
  obtain ⟨h1, h2, h3⟩ := hfW i φ hφ hφc hφΩ
  obtain ⟨h1', h2', h3'⟩ := hgW i φ hφ hφc hφΩ
  have e1 : (fun x => (f x - g x) * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => f x * fderiv ℝ φ x (Pi.single i 1) - g x * fderiv ℝ φ x (Pi.single i 1) := by
    funext x
    ring
  have e2 : (fun x => (F x - G x) i * φ x) = fun x => F x i * φ x - G x i * φ x := by
    funext x
    simp only [Pi.sub_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact h1.sub h1'
  · rw [e2]
    exact h2.sub h2'
  · rw [e1, e2, integral_sub h1 h1', integral_sub h2 h2', h3, h3']
    ring

/-- Negating a local Sobolev jet negates its gradient. -/
theorem memSobolevLoc_neg {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Ω r hr u G) : MemSobolevLoc Ω r hr (fun x => -u x) (fun x => -G x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun V hV hVΩ => (h1 V hV hVΩ).neg, fun V hV hVΩ => (h2 V hV hVΩ).neg, ?_⟩
  intro i φ hφ hc hs
  obtain ⟨i1, i2, i3⟩ := h3 i φ hφ hc hs
  refine ⟨?_, ?_, ?_⟩
  · simpa [neg_mul] using i1.neg
  · simpa [neg_mul] using i2.neg
  · simp only [Pi.neg_apply, neg_mul, integral_neg, i3]

/-- The directional Fréchet derivative of a compactly supported smooth function is integrable. -/
theorem integrable_fderiv {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : Fin n → ℝ) :
    Integrable (fun x => fderiv ℝ φ x v) := by
  have hc : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hc.integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) v)

/-- Pointwise equality on an open set preserves its weak gradient identity. -/
theorem hasWeakGradient_congrOn {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u u' : (Fin n → ℝ) → ℝ} {G G' : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient Ω u G)
    (hu : ∀ x ∈ (Ω : Set (Fin n → ℝ)), u x = u' x)
    (hG : ∀ x ∈ (Ω : Set (Fin n → ℝ)), G x = G' x) :
    HasWeakGradient Ω u' G' :=
  hasWeakGradient_congr_ae h ((ae_restrict_mem Ω.isOpen.measurableSet).mono hu)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono hG)

/-- An almost-everywhere replacement may specify gradient agreement coordinate by coordinate. -/
theorem hasWeakGradient_congr_ae_coord {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u u' : (Fin n → ℝ) → ℝ} {G G' : (Fin n → ℝ) → (Fin n → ℝ)} (h : HasWeakGradient Ω u G)
    (hu : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u')
    (hG : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ i, G x i = G' x i) :
    HasWeakGradient Ω u' G' :=
  hasWeakGradient_congr_ae h hu (hG.mono fun _ hx => funext hx)

/-- Replacing a Sobolev jet with almost-everywhere equal value and gradient preserves membership. -/
theorem memSobolevLoc_congr {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {f f' : (Fin n → ℝ) → ℝ} {H H' : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr f H) (hf : ∀ x ∈ (Q : Set (Fin n → ℝ)), f x = f' x)
    (hH : H =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] H') : MemSobolevLoc Q r hr f' H' := by
  have hfae : f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] f' := by
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx using hf x hx
  refine ⟨fun V hV hVQ => ?_, fun V hV hVQ => ?_, hasWeakGradient_congr_ae h.2.2 hfae hH⟩
  · exact (h.1 V hV hVQ).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) hfae)
  · exact (h.2.1 V hV hVQ).ae_eq
      (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVQ) hH)

/-- Two locally Lᵖ weak gradients of the same function coincide almost everywhere. -/
theorem weakGradient_ae_eq_of_memLpLoc {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r r' : ℝ}
    {hr : 1 ≤ r} {hr' : 1 ≤ r'} {f : (Fin n → ℝ) → ℝ} {H1 H2 : (Fin n → ℝ) → (Fin n → ℝ)}
    (h1 : MemSobolevLoc Q r hr f H1) (h2 : MemSobolevLoc Q r' hr' f H2) :
    H1 =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] H2 :=
  weakGradient_ae_eq (fun i => locallyIntegrable_gradient h1.2.1 i) (fun i =>
      locallyIntegrable_gradient h2.2.1 i)
    fun i φ hφ hc hs => by
      have e1 := (h1.2.2 i φ hφ hc hs).2.2
      have e2 := (h2.2.2 i φ hφ hc hs).2.2
      linarith

/-- The integral of a directional derivative of a compactly supported smooth function is zero. -/
theorem integral_fderiv_eq_zero {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : Fin n → ℝ) :
    ∫ x, fderiv ℝ φ x v = 0 := by
  have hd := integrable_fderiv hφ hφc v
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Fin n → ℝ => (1 : ℝ)) (g := φ) (v := v) (by simp) (by simpa using hd)
    (by simpa using hφi) (fun x _ => differentiableAt_const _)
    (fun x _ => (hφ.differentiable (by simp)).differentiableAt)
  simpa using this

/-- The integral of a coordinate derivative of a compactly supported smooth function is zero. -/
theorem integral_fderiv_single_eq_zero {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (i : Fin n) :
    ∫ x, fderiv ℝ φ x (Pi.single i 1) = 0 :=
  integral_fderiv_eq_zero hφ hc (Pi.single i 1)

end

section


section

open MeasureTheory Filter Topology
open Set
open scoped ContDiff Interval
variable {n : ℕ}

/-- A weak gradient identity survives a.e. changes of the function and of the gradient on `Ω`. -/
theorem hasWeakGradient_congr_of_aeEq {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : HasWeakGradient Ω u G) (huv : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v)
    (hGH : G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] H) : HasWeakGradient Ω v H :=
  hasWeakGradient_congr_ae h huv hGH

end

section

open MeasureTheory Filter Topology
open scoped ContDiff
open Set Metric ContinuousLinearMap
open scoped ENNReal
variable {n : ℕ}

/-- The `x`-support of `∂ᵢφ` lies in the support of `φ`. -/
theorem tsupport_directionalDerivative_subset (φ : (Fin n → ℝ) → ℝ) (e : Fin n → ℝ) :
    tsupport (fun x => fderiv ℝ φ x e) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ e

/-- A function smooth on `Ω` has its classical gradient as weak gradient on `Ω`. -/
theorem hasWeakGradient_of_contDiffOn {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (Ω : Set (Fin n → ℝ))) :
    HasWeakGradient Ω f (fun x i => fderiv ℝ f x (Pi.single i 1)) := by
  intro i φ hφ hφc hφΩ
  set e : Fin n → ℝ := Pi.single i 1 with he
  have hΩ : IsOpen (Ω : Set (Fin n → ℝ)) := Ω.isOpen
  have hfd : ∀ x ∈ (Ω : Set (Fin n → ℝ)), DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by simp) x hx).differentiableAt (hΩ.mem_nhds hx)
  have hfc : ContinuousOn f Ω := hf.continuousOn
  have hf'c : ContinuousOn (fun x => fderiv ℝ f x e) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  have hdφ : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have key : ∀ g : (Fin n → ℝ) → ℝ, ContinuousOn g Ω → ∀ h : (Fin n → ℝ) → ℝ, Continuous h →
      tsupport h ⊆ tsupport φ → Integrable (fun x => g x * h x) volume := by
    intro g hg h hh hhs
    have hc : Continuous (fun x => g x * h x) := by
      refine (hg.mul hh.continuousOn).continuous_of_tsupport_subset hΩ ?_
      exact tsupport_mul_subset_right.trans (hhs.trans hφΩ)
    refine hc.integrable_of_hasCompactSupport (hφc.mono' fun x hx => ?_)
    exact hhs (subset_tsupport _ (Function.support_mul_subset_right _ _ hx))
  have I1 := key f hfc _ hdφ (tsupport_directionalDerivative_subset φ e)
  have I2 := key _ hf'c φ hφ.continuous subset_rfl
  have I3 := key f hfc φ hφ.continuous subset_rfl
  have hφ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφΩ h)
  have hdφ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → fderiv ℝ φ x e = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x e)
      fun h => hx (hφΩ (tsupport_directionalDerivative_subset φ e h))
  refine ⟨I1.integrableOn, I2.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hdφ0 x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφ0 x hx])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable I2 I1 I3
    (fun x hx => hfd x (hφΩ hx)) (fun x _ => hφ.differentiable (by simp) x)

end

end

/-- A test integral over a set containing the support of the test is the integral over the whole
space. -/
theorem setIntegral_mul_eq_of_tsupport_subset {n : ℕ} {U : Set (Fin n → ℝ)} {g φ : (Fin n → ℝ) → ℝ}
    (hs : tsupport φ ⊆ U) : ∫ x in U, g x * φ x = ∫ x, g x * φ x :=
  MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]

end PLaplace
