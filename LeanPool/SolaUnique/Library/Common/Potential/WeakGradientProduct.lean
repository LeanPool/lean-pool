/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
public import LeanPool.SolaUnique.Library.Common.ScalarComposition
public import LeanPool.SolaUnique.Library.Common.WeakGradient
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.ZeroCritical
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz

/-!
# Smooth multiplier rules for weak gradients and Sobolev jets
-/

public section

open MeasureTheory Filter Topology Metric
open scoped ContDiff Convolution ENNReal NNReal

namespace PLaplace

/-- Multiplication by a smooth function obeys the weak-gradient product rule. -/
theorem hasWeakGradient_smooth_mul {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {w : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)} (hwH : HasWeakGradient Q w H)
    (hwloc : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) → IntegrableOn w L)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) :
    HasWeakGradient Q (fun x => η x * w x)
      (fun x => η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)) := by
  intro i φ hφ hφc hφQ
  have hψ : ContDiff ℝ ∞ fun x => η x * φ x := hη.mul hφ
  have hψc : HasCompactSupport fun x => η x * φ x := hφc.mul_left
  have hψQ : tsupport (fun x => η x * φ x) ⊆ (Q : Set (Fin n → ℝ)) :=
    (tsupport_mul_subset_right).trans hφQ
  obtain ⟨h1, h2, h3⟩ := hwH i _ hψ hψc hψQ
  have hdψ : ∀ x, fderiv ℝ (fun x => η x * φ x) x (Pi.single i 1) =
      η x * fderiv ℝ φ x (Pi.single i 1) + φ x * fderiv ℝ η x (Pi.single i 1) := by
    intro x
    have h := fderiv_mul (𝕜 := ℝ) (c := η) (d := φ) (x := x)
      ((hη.differentiable (by simp)) x) ((hφ.differentiable (by simp)) x)
    have h' : fderiv ℝ (fun x => η x * φ x) x = fderiv ℝ (η * φ) x := rfl
    rw [h', h]
    simp
  have hcont : Continuous fun x => φ x * fderiv ℝ η x (Pi.single i 1) :=
    hφ.continuous.mul ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hB : Integrable (fun x => w x * (φ x * fderiv ℝ η x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
    have hK := hφc.isCompact
    have h0 : IntegrableOn (fun x => w x * (φ x * fderiv ℝ η x (Pi.single i 1))) (tsupport φ) :=
      (hwloc _ hK hφQ).mul_continuousOn hcont.continuousOn hK
    exact h0.of_forall_sdiff_eq_zero Q.isOpen.measurableSet fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx.2]
      simp
  have e1 : (fun x => η x * w x * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => w x * fderiv ℝ (fun x => η x * φ x) x (Pi.single i 1) -
        w x * (φ x * fderiv ℝ η x (Pi.single i 1)) := by
    funext x
    rw [hdψ]
    ring
  have e2 : (fun x => (η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)) i * φ x) =
      fun x => H x i * (η x * φ x) + w x * (φ x * fderiv ℝ η x (Pi.single i 1)) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact h1.sub hB
  · rw [e2]
    exact h2.add hB
  · rw [e1, e2, integral_sub h1 hB, integral_add h2 hB, h3]
    ring

/-- The weak integration-by-parts identity extends to compactly supported C¹ tests. -/
theorem integral_mul_fderiv_of_contDiff_one {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) → IntegrableOn u L)
    (hG : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) → IntegrableOn G L)
    (hw : HasWeakGradient Q u G) (i : Fin n) {ζ : (Fin n → ℝ) → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hζQ : tsupport ζ ⊆ (Q : Set (Fin n → ℝ))) :
    ∫ x in (Q : Set (Fin n → ℝ)), u x * fderiv ℝ ζ x (Pi.single i 1) =
      -∫ x in (Q : Set (Fin n → ℝ)), G x i * ζ x := by
  have hK : IsCompact (tsupport ζ) := hζc.isCompact
  obtain ⟨δ, hδ, hδQ⟩ := hK.exists_thickening_subset_open Q.isOpen hζQ
  have hLc : IsCompact (cthickening (δ / 2) (tsupport ζ)) := hK.cthickening
  have hLQ : cthickening (δ / 2) (tsupport ζ) ⊆ (Q : Set (Fin n → ℝ)) :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hδQ
  obtain ⟨ρ, hρ, hρδ, -⟩ := PLaplace.exists_bumps (n := n) (half_pos hδ)
  have hζK : ∀ s, s ∉ tsupport ζ → ζ s = 0 := fun s hs => image_eq_zero_of_notMem_tsupport hs
  have hdζc : Continuous fun x => fderiv ℝ ζ x (Pi.single i 1) :=
    (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdζs : HasCompactSupport fun x => fderiv ℝ ζ x (Pi.single i 1) :=
    hζc.fderiv_apply (𝕜 := ℝ) _
  have hdζK : ∀ s, s ∉ tsupport ζ → fderiv ℝ ζ s (Pi.single i 1) = 0 := fun s hs => by
    have : s ∉ tsupport (fderiv ℝ ζ) := fun h => hs (tsupport_fderiv_subset ℝ h)
    simp [image_eq_zero_of_notMem_tsupport this]
  have hsm : ∀ j, ContDiff ℝ ∞
      ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ) := fun j =>
    (ρ j).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) ((ρ j).contDiff_normed (n := ⊤))
      hζ.continuous.locallyIntegrable
  have hts : ∀ j, tsupport ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ) ⊆
      cthickening (δ / 2) (tsupport ζ) := fun j =>
    (tsupport_mollify_subset (ρ j) hζK).trans (cthickening_mono (hρδ j).le _)
  have hcs : ∀ j, HasCompactSupport
      ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ) := fun j =>
    hLc.of_isClosed_subset (isClosed_tsupport _) (hts j)
  have hd : ∀ j x, fderiv ℝ ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ) x
      (Pi.single i 1) = ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y => fderiv ℝ ζ y (Pi.single i 1)) x := by
    intro j x
    have hρl : LocallyIntegrable ((ρ j).normed volume) volume :=
      ((ρ j).continuous_normed (μ := volume)).locallyIntegrable
    have h1 := hζc.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := volume) hρl hζ x
    rw [h1.fderiv]
    exact convolution_precompR_apply (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hρl (hζc.fderiv ℝ) (hζ.continuous_fderiv (by simp)) x _
  have hid : ∀ j, ∫ x in (Q : Set (Fin n → ℝ)), u x *
      ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y => fderiv ℝ ζ y (Pi.single i 1)) x =
      -∫ x in (Q : Set (Fin n → ℝ)), G x i *
        ((ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ) x := by
    intro j
    have h := (hw i _ (hsm j) (hcs j) ((hts j).trans hLQ)).2.2
    rw [← h]
    congr 1
    funext x
    rw [hd j x]
  have hGi : IntegrableOn (fun x => G x i) (cthickening (δ / 2) (tsupport ζ)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp
      (hG _ hLc hLQ)
  have hlim1 := tendsto_setIntegral_mul_mollify (S := (Q : Set (Fin n → ℝ))) hdζc hdζs hρ
    hLc.measurableSet (hu _ hLc hLQ)
    (fun j x hx => mollify_eq_zero_of_notMem_cthickening (ρ j) hdζK (hρδ j).le hx)
    (fun x hx => hdζK x fun h => hx (self_subset_cthickening _ h))
  have hlim2 := tendsto_setIntegral_mul_mollify (S := (Q : Set (Fin n → ℝ))) hζ.continuous
    hζc hρ hLc.measurableSet hGi
    (fun j x hx => mollify_eq_zero_of_notMem_cthickening (ρ j) hζK (hρδ j).le hx)
    (fun x hx => hζK x fun h => hx (self_subset_cthickening _ h))
  exact tendsto_nhds_unique (hlim1.congr hid) hlim2.neg

/-- Adding a constant to the value of a local Sobolev jet preserves its gradient. -/
theorem add_const_locJet {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr u G) (c : ℝ) :
    MemSobolevLoc Q r hr (fun x => u x + c) G := by
  obtain ⟨hu, hG, hW⟩ := h
  refine ⟨fun V hVc hVQ => ?_, hG, fun i φ hφ hφc hφQ => ?_⟩
  · have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
      isFiniteMeasure_restrict.2 (measure_ne_top_of_subset subset_closure hVc.measure_lt_top.ne)
    exact (hu V hVc hVQ).add (memLp_const c)
  obtain ⟨h1, h2, h3⟩ := hW i φ hφ hφc hφQ
  have hd : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
      (by simp)
  have hdi : Integrable (fun x => c * fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    ((hd.integrable_of_hasCompactSupport hdc).const_mul c).restrict
  have e : (fun x => (u x + c) * fderiv ℝ φ x (Pi.single i 1)) =
      fun x => u x * fderiv ℝ φ x (Pi.single i 1) + c * fderiv ℝ φ x (Pi.single i 1) := by
    funext x
    ring
  have hz : ∫ x in (Q : Set (Fin n → ℝ)), c * fderiv ℝ φ x (Pi.single i 1) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_), integral_const_mul,
      PLaplace.integral_fderiv_single_eq_zero hφ hφc i, mul_zero]
    have : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx (hφQ (tsupport_fderiv_subset ℝ h'))
    simp [image_eq_zero_of_notMem_tsupport this]
  refine ⟨?_, h2, ?_⟩
  · rw [e]
    exact h1.add hdi
  · rw [e, integral_add h1 hdi, hz, add_zero]
    exact h3

/-- The positive part above a level has gradient equal to the original gradient on the strict
superlevel set. -/
theorem posPart_locJet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Ω r hr u G) (k : ℝ) :
    MemSobolevLoc Ω r hr (fun x => max (u x - k) 0) (fun x => if k < u x then G x else 0) := by
  have h1 := lipschitz_comp_locJet hr h (PLaplace.lipschitzWith_shifted_posPart k)
  have e : (fun x => deriv (fun s : ℝ => max (s - k) 0) (u x) • G x) =
      fun x => if k < u x then G x else 0 := by
    funext x
    rw [PLaplace.deriv_shifted_posPart]
    split_ifs <;> simp
  rw [e] at h1
  exact h1

/-- A positive local Sobolev jet has the usual weak chain-rule gradient for the indicated real
power. -/
theorem rpow_locJet {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} (hp : 1 ≤ p)
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    MemSobolevLoc Q p hp (fun x => η x ^ p)
      (fun x => (p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1)) := by
  have hd : ∀ x, HasFDerivAt (fun x => η x ^ p) ((p * η x ^ (p - 1)) • fderiv ℝ η x) x :=
    fun x => ((hη.differentiable (by simp) x).hasFDerivAt).rpow_const (Or.inr hp)
  have hdiff : Differentiable ℝ (fun x => η x ^ p) := fun x => (hd x).differentiableAt
  have hcont : Continuous fun x => η x ^ p :=
    hη.continuous.rpow_const fun _ => Or.inr (by linarith)
  have hsupp : HasCompactSupport fun x => η x ^ p :=
    hηc.comp_left (g := fun t : ℝ => t ^ p) (Real.zero_rpow (by linarith))
  have hDη : Continuous fun x => fderiv ℝ η x := hη.continuous_fderiv (by simp)
  have hgc : Continuous fun x => (p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1) :=
    (continuous_const.mul (hη.continuous.rpow_const fun _ => Or.inr (by linarith))).smul
      (continuous_pi fun i => hDη.clm_apply continuous_const)
  have hgs : HasCompactSupport fun x =>
      (p * η x ^ (p - 1)) • fun i => fderiv ℝ η x (Pi.single i 1) := by
    refine (hηc.fderiv ℝ).mono fun x hx => ?_
    intro h0
    apply hx
    ext i
    simp [h0]
  refine ⟨fun V _ _ => (hcont.memLp_of_hasCompactSupport hsupp).restrict _,
    fun V _ _ => (hgc.memLp_of_hasCompactSupport hgs).restrict _, ?_⟩
  intro i ψ hψ hψc hψQ
  beta_reduce
  simp only [Pi.smul_apply, smul_eq_mul]
  have hdψ : Continuous fun x => fderiv ℝ ψ x (Pi.single i 1) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgi : Continuous fun x => p * η x ^ (p - 1) * fderiv ℝ η x (Pi.single i 1) :=
    (continuous_const.mul (hη.continuous.rpow_const fun _ => Or.inr (by linarith))).mul
      (hDη.clm_apply continuous_const)
  have hfd : ∀ x, fderiv ℝ (fun x => η x ^ p) x (Pi.single i 1) =
      p * η x ^ (p - 1) * fderiv ℝ η x (Pi.single i 1) := by
    intro x
    rw [(hd x).fderiv]
    simp only [smul_apply, smul_eq_mul]
  have i1 : Integrable (fun x => η x ^ p * fderiv ℝ ψ x (Pi.single i 1)) :=
    (hcont.mul hdψ).integrable_of_hasCompactSupport (hψc.fderiv_apply ℝ _).mul_left
  have i2' : Integrable (fun x => p * η x ^ (p - 1) * fderiv ℝ η x (Pi.single i 1) * ψ x) :=
    (hgi.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have i2 : Integrable (fun x => fderiv ℝ (fun x => η x ^ p) x (Pi.single i 1) * ψ x) := by
    simp_rw [hfd]
    exact i2'
  have i3 : Integrable (fun x => η x ^ p * ψ x) :=
    (hcont.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have z1 : ∀ x, x ∉ (Q : Set (Fin n → ℝ)) → η x ^ p * fderiv ℝ ψ x (Pi.single i 1) = 0 :=
    fun x hx => by
      have : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx (hψQ (tsupport_fderiv_subset ℝ h))
      simp [image_eq_zero_of_notMem_tsupport this]
  have z2 : ∀ x, x ∉ (Q : Set (Fin n → ℝ)) →
      p * η x ^ (p - 1) * fderiv ℝ η x (Pi.single i 1) * ψ x = 0 :=
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hψQ h))]
  refine ⟨i1.integrableOn, i2'.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2,
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i2 i1 i3 (fun x _ => hdiff x)
      (fun x _ => hψ.differentiable (by simp) x)]
  simp_rw [hfd]

/-- Multiplying by a smooth cutoff gives a Sobolev element of zero trace with the product gradient.
-/
theorem sobolev_mul {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ)
      (H : (Fin n → ℝ) → (Fin n → ℝ)), MemSobolevLoc Q p hp1 w H →
      ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) →
        eLpNorm (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
            (volume.restrict (Q : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal C * eLpNorm
            (fun x => len (η x • H x + w x • fun i => fderiv ℝ η x (Pi.single i 1)))
            (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨C, hC, hS⟩ := sobolev_zero hn p hpn
  refine ⟨C, hC, fun Q w H hwH η hη hηc hηQ => ?_⟩
  obtain ⟨hwL, hHL, hW⟩ := hwH
  have hK : IsCompact (tsupport η) := hηc.isCompact
  have hKm : MeasurableSet (tsupport η) := hK.measurableSet
  set Dη : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ η x (Pi.single i 1) with hDη
  set F : (Fin n → ℝ) → (Fin n → ℝ) := fun x => η x • H x + w x • Dη x with hF
  have hDηc : Continuous Dη :=
    continuous_pi fun i => (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDηK : ∀ x, x ∉ tsupport η → Dη x = 0 := fun x hx => by
    have : x ∉ tsupport (fderiv ℝ η) := fun h => hx (tsupport_fderiv_subset ℝ h)
    funext i
    simp [hDη, image_eq_zero_of_notMem_tsupport this]
  obtain ⟨Mη, hMη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨MD, hMD⟩ := hDηc.bounded_above_of_compact_support (HasCompactSupport.intro hK hDηK)
  have hwK : MemLp w (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hwL hK hηQ
  have hHK : MemLp H (ENNReal.ofReal p) (volume.restrict (tsupport η)) :=
    PLaplace.memLp_of_isCompact hHL hK hηQ
  have hf : MemLp (fun x => η x * w x) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine PLaplace.memLp_of_vanish _ hKm ?_ fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    refine (hwK.norm.const_mul Mη).mono'
      (hη.continuous.aestronglyMeasurable.mul hwK.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMη x) (norm_nonneg _)
  have hFm : MemLp F (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine PLaplace.memLp_of_vanish _ hKm ?_ fun x hx => by
      simp only [hF]
      rw [image_eq_zero_of_notMem_tsupport hx, hDηK x hx]
      simp
    refine ((hHK.norm.const_mul Mη).add (hwK.norm.const_mul MD)).mono'
      ((hη.continuous.aestronglyMeasurable.smul hHK.aestronglyMeasurable).add
        (hwK.aestronglyMeasurable.smul hDηc.aestronglyMeasurable))
      (Eventually.of_forall fun x => ?_)
    calc ‖F x‖ ≤ ‖η x • H x‖ + ‖w x • Dη x‖ := norm_add_le _ _
      _ = ‖η x‖ * ‖H x‖ + ‖w x‖ * ‖Dη x‖ := by rw [norm_smul, norm_smul]
      _ ≤ Mη * ‖H x‖ + ‖w x‖ * MD := by
          gcongr
          · exact hMη x
          · exact hMD x
      _ = Mη * ‖H x‖ + MD * ‖w x‖ := by ring
  set e := EuclideanSpace.equiv (Fin n) ℝ with he
  have hFE : MemLp (fun x => e.symm (F x)) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    e.symm.toContinuousLinearMap.comp_memLp' hFm
  have hjet := hasWeakGradient_smooth_mul hW
    (fun L hL hLQ => PLaplace.integrableOn_of_isCompact hwL hL hLQ) hη
  have hmem : HasWeakGradient Q (⇑(hf.toLp _)) (fun x i => (hFE.toLp _) x i) := by
    refine PLaplace.hasWeakGradient_congr_ae hjet hf.coeFn_toLp.symm ?_
    filter_upwards [hFE.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  let z : SobolevSpace Q p := ⟨WithLp.toLp _ (hf.toLp _, hFE.toLp _), hmem⟩
  have hzv : z.value = hf.toLp _ := rfl
  have hzg : z.grad = hFE.toLp _ := rfl
  have hz0 : z ∈ zeroTraceSubspace Q p := by
    refine mem_zeroTraceSubspace_of_isCompact z hK hηQ ?_
    filter_upwards [hf.coeFn_toLp] with x hx hxK
    rw [hzv, hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  obtain ⟨-, hb⟩ := hS Q ⟨z, hz0⟩
  change eLpNorm (⇑z.value) _ _ ≤ _ * eLpNorm (⇑z.grad) _ _ at hb
  have e1 : eLpNorm (⇑z.value) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
      (volume.restrict (Q : Set (Fin n → ℝ))) =
      eLpNorm (fun x => η x * w x) (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p)))
        (volume.restrict (Q : Set (Fin n → ℝ))) := by
    rw [hzv]
    exact eLpNorm_congr_ae hf.coeFn_toLp
  have e2 : eLpNorm (⇑z.grad) (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) =
      eLpNorm (fun x => len (F x)) (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ))) := by
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (PLaplace.continuous_len.comp_aestronglyMeasurable hFm.aestronglyMeasurable) ?_
    rw [hzg]
    filter_upwards [hFE.coeFn_toLp] with x hx
    rw [hx, Real.norm_of_nonneg (PLaplace.len_nonneg _)]
    exact PLaplace.norm_symm_eq_len _
  rw [e1, e2] at hb
  exact hb

/-- Multiplying a local Sobolev jet by a smooth multiplier gives the product jet. -/
theorem smooth_mul_locJet {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    {hr : 1 ≤ r} {w : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Q r hr w H) {ζ : (Fin n → ℝ) → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) :
    MemSobolevLoc Q r hr (fun x => ζ x * w x)
      (fun x => ζ x • H x + w x • fun i => fderiv ℝ ζ x (Pi.single i 1)) := by
  obtain ⟨C, hC⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  have hDc : Continuous fun x => (fun i => fderiv ℝ ζ x (Pi.single i 1) : Fin n → ℝ) :=
    continuous_pi fun i => (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDs : HasCompactSupport fun x => (fun i => fderiv ℝ ζ x (Pi.single i 1) : Fin n → ℝ) := by
    refine (hζc.fderiv ℝ).mono fun x hx => ?_
    intro h0
    apply hx
    ext i
    simp [h0]
  obtain ⟨C', hC'⟩ := hDc.bounded_above_of_compact_support hDs
  refine ⟨fun V hV hVQ => ?_, fun V hV hVQ => ?_,
    hasWeakGradient_smooth_mul h.2.2 (fun L hL hLQ => PLaplace.integrableOn_of_isCompact h.1 hL
        hLQ) hζ⟩
  · have hw := h.1 V hV hVQ
    refine (hw.const_mul C).of_le (hζ.continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (Real.le_norm_self C)) (norm_nonneg _)
  · have hw := h.1 V hV hVQ
    have hH := h.2.1 V hV hVQ
    refine MemLp.add ?_ ?_
    · refine (hH.const_smul C).of_le
        (hζ.continuous.aestronglyMeasurable.smul hH.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [norm_smul, Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_right ((hC x).trans (Real.le_norm_self C)) (norm_nonneg _)
    · refine (hw.const_mul C').of_le (hw.aestronglyMeasurable.smul hDc.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [norm_smul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC' x).trans (Real.le_norm_self C')) (norm_nonneg _)

/-- Multiplication by an interior compactly supported C¹ function obeys the weak-gradient product
rule. -/
theorem hasWeakGradient_contDiffOne_mul {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) → IntegrableOn u L)
    (hG : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) → IntegrableOn G L)
    (hw : HasWeakGradient Q u G) {θ : (Fin n → ℝ) → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hθc : HasCompactSupport θ) (hθQ : tsupport θ ⊆ (Q : Set (Fin n → ℝ))) :
    HasWeakGradient Q (fun x => θ x * u x)
      (fun x i => θ x * G x i + u x * fderiv ℝ θ x (Pi.single i 1)) := by
  intro i χ hχ hχc hχQ
  have hGi : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) →
      IntegrableOn (fun x => G x i) L := fun L hL hLQ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp
      (hG L hL hLQ)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hdθ : Continuous fun x => fderiv ℝ θ x (Pi.single i 1) :=
    (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχ : Continuous fun x => fderiv ℝ χ x (Pi.single i 1) :=
    (hχ1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hζ : ContDiff ℝ 1 (fun x => θ x * χ x) := hθ.mul hχ1
  have hζc : HasCompactSupport (fun x => θ x * χ x) := hθc.mul_right
  have hζQ : tsupport (fun x => θ x * χ x) ⊆ (Q : Set (Fin n → ℝ)) :=
    (tsupport_mul_subset_left).trans hθQ
  have hfd : ∀ x, fderiv ℝ (fun x => θ x * χ x) x (Pi.single i 1) =
      θ x * fderiv ℝ χ x (Pi.single i 1) + χ x * fderiv ℝ θ x (Pi.single i 1) := by
    intro x
    rw [fderiv_fun_mul (hθ.differentiable (by simp) x) (hχ1.differentiable (by simp) x)]
    simp
  have hC := integral_mul_fderiv_of_contDiff_one hu hG hw i hζ hζc hζQ
  simp only [hfd] at hC
  have i1 : Integrable (fun x => u x * (θ x * fderiv ℝ χ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    PLaplace.integrable_mul_of_tsupport hu (hθ.continuous.mul hdχ) hθc.mul_right
      ((tsupport_mul_subset_left).trans hθQ)
  have i2 : Integrable (fun x => u x * (χ x * fderiv ℝ θ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    PLaplace.integrable_mul_of_tsupport hu (hχ.continuous.mul hdθ)
      ((hθc.fderiv_apply (𝕜 := ℝ) _).mul_left)
      ((tsupport_mul_subset_right).trans ((tsupport_fderiv_apply_subset ℝ _).trans hθQ))
  have i3 : Integrable (fun x => G x i * (θ x * χ x)) (volume.restrict (Q : Set (Fin n → ℝ))) :=
    PLaplace.integrable_mul_of_tsupport hGi (hθ.continuous.mul hχ.continuous) hζc hζQ
  refine ⟨i1.congr (Eventually.of_forall fun x => by beta_reduce; ring),
    (i3.add i2).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring), ?_⟩
  have i12 : Integrable (fun x => u x * (θ x * fderiv ℝ χ x (Pi.single i 1) +
      χ x * fderiv ℝ θ x (Pi.single i 1))) (volume.restrict (Q : Set (Fin n → ℝ))) :=
    (i1.add i2).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have e1 : ∫ x in (Q : Set (Fin n → ℝ)), θ x * u x * fderiv ℝ χ x (Pi.single i 1) =
      (∫ x in (Q : Set (Fin n → ℝ)), u x * (θ x * fderiv ℝ χ x (Pi.single i 1) +
        χ x * fderiv ℝ θ x (Pi.single i 1))) -
      ∫ x in (Q : Set (Fin n → ℝ)), u x * (χ x * fderiv ℝ θ x (Pi.single i 1)) := by
    rw [← integral_sub i12 i2]
    congr 1
    funext x
    ring
  have e2 : ∫ x in (Q : Set (Fin n → ℝ)),
      (θ x * G x i + u x * fderiv ℝ θ x (Pi.single i 1)) * χ x =
      (∫ x in (Q : Set (Fin n → ℝ)), G x i * (θ x * χ x)) +
      ∫ x in (Q : Set (Fin n → ℝ)), u x * (χ x * fderiv ℝ θ x (Pi.single i 1)) := by
    rw [← integral_add i3 i2]
    congr 1
    funext x
    ring
  change ∫ x in (Q : Set (Fin n → ℝ)), θ x * u x * fderiv ℝ χ x (Pi.single i 1) =
    -∫ x in (Q : Set (Fin n → ℝ)), (θ x * G x i + u x * fderiv ℝ θ x (Pi.single i 1)) * χ x
  rw [e1, e2, hC]
  ring

/-- The weak-gradient product rule holds for the test multipliers used in obstacle variations. -/
theorem hasWeakGradient_mul_test {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) → IntegrableOn u L)
    (hG : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) → IntegrableOn G L)
    (hw : HasWeakGradient Q u G) {θ : (Fin n → ℝ) → ℝ} (hθ : ContDiff ℝ 1 θ) :
    HasWeakGradient Q (fun x => θ x * u x)
      (fun x i => θ x * G x i + u x * fderiv ℝ θ x (Pi.single i 1)) := by
  intro i χ hχ hχc hχQ
  have hGi : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (Q : Set (Fin n → ℝ)) →
      IntegrableOn (fun x => G x i) L := fun L hL hLQ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp
      (hG L hL hLQ)
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hdθ : Continuous fun x => fderiv ℝ θ x (Pi.single i 1) :=
    (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχ : Continuous fun x => fderiv ℝ χ x (Pi.single i 1) :=
    (hχ1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hζ : ContDiff ℝ 1 (fun x => θ x * χ x) := hθ.mul hχ1
  have hζc : HasCompactSupport (fun x => θ x * χ x) := hχc.mul_left
  have hζQ : tsupport (fun x => θ x * χ x) ⊆ (Q : Set (Fin n → ℝ)) :=
    (tsupport_mul_subset_right).trans hχQ
  have hfd : ∀ x, fderiv ℝ (fun x => θ x * χ x) x (Pi.single i 1) =
      θ x * fderiv ℝ χ x (Pi.single i 1) + χ x * fderiv ℝ θ x (Pi.single i 1) := by
    intro x
    rw [fderiv_fun_mul (hθ.differentiable (by simp) x) (hχ1.differentiable (by simp) x)]
    simp
  have hC := integral_mul_fderiv_of_contDiff_one hu hG hw i hζ hζc hζQ
  simp only [hfd] at hC
  have i1 : Integrable (fun x => u x * (θ x * fderiv ℝ χ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    PLaplace.integrable_mul_of_tsupport hu (hθ.continuous.mul hdχ)
      ((hχc.fderiv_apply (𝕜 := ℝ) _).mul_left)
      ((tsupport_mul_subset_right).trans ((tsupport_fderiv_apply_subset ℝ _).trans hχQ))
  have i2 : Integrable (fun x => u x * (χ x * fderiv ℝ θ x (Pi.single i 1)))
      (volume.restrict (Q : Set (Fin n → ℝ))) :=
    PLaplace.integrable_mul_of_tsupport hu (hχ.continuous.mul hdθ) hχc.mul_right
      ((tsupport_mul_subset_left).trans hχQ)
  have i3 : Integrable (fun x => G x i * (θ x * χ x)) (volume.restrict (Q : Set (Fin n → ℝ))) :=
    PLaplace.integrable_mul_of_tsupport hGi (hθ.continuous.mul hχ.continuous) hζc hζQ
  refine ⟨i1.congr (Eventually.of_forall fun x => by beta_reduce; ring),
    (i3.add i2).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring), ?_⟩
  have i12 : Integrable (fun x => u x * (θ x * fderiv ℝ χ x (Pi.single i 1) +
      χ x * fderiv ℝ θ x (Pi.single i 1))) (volume.restrict (Q : Set (Fin n → ℝ))) :=
    (i1.add i2).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have e1 : ∫ x in (Q : Set (Fin n → ℝ)), θ x * u x * fderiv ℝ χ x (Pi.single i 1) =
      (∫ x in (Q : Set (Fin n → ℝ)), u x * (θ x * fderiv ℝ χ x (Pi.single i 1) +
        χ x * fderiv ℝ θ x (Pi.single i 1))) -
      ∫ x in (Q : Set (Fin n → ℝ)), u x * (χ x * fderiv ℝ θ x (Pi.single i 1)) := by
    rw [← integral_sub i12 i2]
    congr 1
    funext x
    ring
  have e2 : ∫ x in (Q : Set (Fin n → ℝ)),
      (θ x * G x i + u x * fderiv ℝ θ x (Pi.single i 1)) * χ x =
      (∫ x in (Q : Set (Fin n → ℝ)), G x i * (θ x * χ x)) +
      ∫ x in (Q : Set (Fin n → ℝ)), u x * (χ x * fderiv ℝ θ x (Pi.single i 1)) := by
    rw [← integral_add i3 i2]
    congr 1
    funext x
    ring
  change ∫ x in (Q : Set (Fin n → ℝ)), θ x * u x * fderiv ℝ χ x (Pi.single i 1) =
    -∫ x in (Q : Set (Fin n → ℝ)), (θ x * G x i + u x * fderiv ℝ θ x (Pi.single i 1)) * χ x
  rw [e1, e2, hC]
  ring

end PLaplace
