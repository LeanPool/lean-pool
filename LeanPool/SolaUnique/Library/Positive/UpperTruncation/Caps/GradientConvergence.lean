/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps.WeakLimits
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs

/-!
# Gradient convergence and the supersolution limit

A monotonicity test gives almost-everywhere gradient convergence along
a subsequence. Uniform integrability then passes the supersolution
inequality to the limit, first on balls and then on the open set.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

private theorem UT2_gradient_convergence_of_energy {n : ℕ} {p : ℝ}
    {D W V : TopologicalSpace.Opens (Fin n → ℝ)}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hmb : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {h : ℕ → (Fin n → ℝ) → ℝ} {H : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    {v : (Fin n → ℝ) → ℝ} {m M : ℝ}
    (hbd : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ h j x ∧ h j x ≤ M)
    (hvbd : ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ v x ∧ v x ≤ M)
    (hhv : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), h j x ≤ v x)
    (hlim : ∀ x ∈ (D : Set (Fin n → ℝ)), Tendsto (fun j => h j x) atTop (𝓝 (v x)))
    (hWD : (W : Set (Fin n → ℝ)) ⊆ D) (hVW : (V : Set (Fin n → ℝ)) ⊆ W)
    [IsFiniteMeasure (volume.restrict (W : Set (Fin n → ℝ)))]
    (hHW : ∀ j, MemLp (H j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hGW : MemLp G (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    {k : ℕ → ℕ} (hk : StrictMono k)
    (hwk : ∀ (i : Fin n) (g : (Fin n → ℝ) → ℝ),
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (W : Set (Fin n → ℝ))) →
      Tendsto (fun j => ∫ x in (W : Set (Fin n → ℝ)), H (k j) x i * g x) atTop
        (𝓝 (∫ x in (W : Set (Fin n → ℝ)), G x i * g x)))
    (hp0 : 0 < p) (hpq : ENNReal.ofReal p ≠ 0)
    (hWm : MeasurableSet (W : Set (Fin n → ℝ))) (hVm : MeasurableSet (V : Set (Fin n → ℝ)))
    (hbc : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), Continuous (b x))
    [ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1]
    {Cb : ENNReal} (hCbt : Cb ≠ ⊤)
    (hfluxW : ∀ j, eLpNorm (fun x => b x (H j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (W : Set (Fin n → ℝ))) ≤ Cb)
    (hfluxWm : ∀ j, MemLp (fun x => b x (H j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (W : Set (Fin n → ℝ))))
    (hfluxG : MemLp (fun x => b x (G x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (W : Set (Fin n → ℝ))))
    {x0 : Fin n → ℝ} (θ : ContDiffBump x0)
    (hθ1 : ∀ x ∈ (V : Set (Fin n → ℝ)), θ x = 1)
    (hθ0 : ∀ x, 0 ≤ θ x) (hθn : ∀ x, ‖θ x‖ ≤ 1)
    {Dθ : (Fin n → ℝ) → (Fin n → ℝ)} {CD : ℝ} (hCD : ∀ x, ‖Dθ x‖ ≤ CD)
    (huDθ : ∀ j, MemLp (fun x => (v x - h j x) • Dθ x) (ENNReal.ofReal p)
      (volume.restrict (W : Set (Fin n → ℝ))))
    (hkey : ∀ j, ∫ x in (W : Set (Fin n → ℝ)), θ x * dot (b x (H j x)) (H j x - G x) ≤
      ∫ x in (W : Set (Fin n → ℝ)), dot (b x (H j x)) ((v x - h j x) • Dθ x)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))),
      Tendsto (fun i => H (k (ns i)) x) atTop (𝓝 (G x)) := by
  have hU : Tendsto (fun j => eLpNorm (fun x => (v x - h j x) • Dθ x) (ENNReal.ofReal p)
      (volume.restrict (W : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
    have hI : Tendsto (fun j => ∫ x in (W : Set (Fin n → ℝ)), ‖(v x - h j x) • Dθ x‖ ^ p)
        atTop (𝓝 0) := by
      have h0 := tendsto_integral_of_dominated_convergence
        (μ := volume.restrict (W : Set (Fin n → ℝ)))
        (F := fun j x => ‖(v x - h j x) • Dθ x‖ ^ p) (f := fun _ => (0 : ℝ))
        (fun _ => ((M - m) * CD) ^ p)
        (fun j => (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
          (huDθ j).aestronglyMeasurable.norm)
        (integrable_const _) (fun j => ?_) ?_
      · simpa using h0
      · filter_upwards [ae_restrict_mem hWm] with x hx
        have hx' := hWD hx
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hhv j x hx'))]
        exact mul_le_mul (by linarith [(hvbd x hx').2, (hbd j x hx').1]) (hCD x) (norm_nonneg _)
          (by linarith [(hvbd x hx').2, (hbd j x hx').1, sub_nonneg.2 (hhv j x hx')])
      · filter_upwards [ae_restrict_mem hWm] with x hx
        have h1 : Tendsto (fun j => v x - h j x) atTop (𝓝 0) := by
          have := (tendsto_const_nhds (x := v x)).sub (hlim x (hWD hx))
          rwa [sub_self] at this
        have h2 : Tendsto (fun j => ‖(v x - h j x) • Dθ x‖) atTop (𝓝 0) := by
          have := (h1.smul_const (Dθ x)).norm
          rwa [zero_smul, norm_zero] at this
        have h3 := ((Real.continuous_rpow_const hp0.le).tendsto 0).comp h2
        rwa [Real.zero_rpow hp0.ne'] at h3
    have e : ∀ j, eLpNorm (fun x => (v x - h j x) • Dθ x) (ENNReal.ofReal p)
        (volume.restrict (W : Set (Fin n → ℝ))) =
        ENNReal.ofReal ((∫ x in (W : Set (Fin n → ℝ)), ‖(v x - h j x) • Dθ x‖ ^ p) ^ p⁻¹) :=
      fun j => by
        rw [(huDθ j).eLpNorm_eq_integral_rpow_norm hpq ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp0.le]
    simp only [e]
    have h0 := ((Real.continuousAt_rpow_const 0 p⁻¹ (Or.inr (inv_pos.2 hp0).le)).tendsto).comp hI
    rw [Real.zero_rpow (inv_ne_zero hp0.ne')] at h0
    simpa using ENNReal.tendsto_ofReal h0
  have hR : Tendsto (fun j => ∫ x in (W : Set (Fin n → ℝ)),
      dot (b x (H j x)) ((v x - h j x) • Dθ x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => (UT2_norm_integral_dot_le (hfluxWm j) (huDθ j)).trans
      (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hCbt)
        (huDθ j).eLpNorm_ne_top) (mul_le_mul' (mul_le_mul' le_rfl (hfluxW j)) le_rfl))) ?_
    have h1 := ENNReal.Tendsto.const_mul hU
      (Or.inr (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := (n : NNReal))) hCbt))
    rw [mul_zero] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    rw [ENNReal.toReal_zero] at h2
    exact h2
  -- the term with the fixed flux `b(x, G)` tends to zero along the subsequence (weak limit)
  have hprodint : ∀ f g : (Fin n → ℝ) → ℝ,
      MemLp f (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) →
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (W : Set (Fin n → ℝ))) →
      Integrable (fun x => f x * g x) (volume.restrict (W : Set (Fin n → ℝ))) := fun f g hf hg =>
    memLp_one_iff_integrable.1 (MemLp.of_bilin (fun a c : ℝ => a * c) 1 hf hg continuous_mul
      (ae_of_all _ fun x => by rw [nnNorm_mul, one_mul]))
  have hgi : ∀ i : Fin n, MemLp (fun x => θ x * b x (G x) i) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (W : Set (Fin n → ℝ))) := fun i =>
    hfluxG.norm.mono' (θ.continuous.aestronglyMeasurable.mul
      ((continuous_apply i).comp_aestronglyMeasurable hfluxG.aestronglyMeasurable))
      (ae_of_all _ fun x => by
        rw [norm_mul]
        exact (mul_le_mul (hθn x) (norm_le_pi_norm (b x (G x)) i) (norm_nonneg _)
          zero_le_one).trans (by rw [one_mul]))
  have hcH : ∀ j (i : Fin n), MemLp (fun x => H j x i) (ENNReal.ofReal p)
      (volume.restrict (W : Set (Fin n → ℝ))) := fun j i =>
    (hHW j).norm.mono' ((continuous_apply i).comp_aestronglyMeasurable (hHW j).aestronglyMeasurable)
      (ae_of_all _ fun x => norm_le_pi_norm (H j x) i)
  have hcG : ∀ i : Fin n, MemLp (fun x => G x i) (ENNReal.ofReal p)
      (volume.restrict (W : Set (Fin n → ℝ))) := fun i =>
    hGW.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable hGW.aestronglyMeasurable)
      (ae_of_all _ fun x => norm_le_pi_norm (G x) i)
  have hT1 : Tendsto (fun j => ∑ i, ∫ x in (W : Set (Fin n → ℝ)),
      H (k j) x i * (θ x * b x (G x) i)) atTop
      (𝓝 (∑ i, ∫ x in (W : Set (Fin n → ℝ)), G x i * (θ x * b x (G x) i))) := by
    exact tendsto_finsetSum _ fun i _ => hwk i _ (hgi i)
  have hTeq : ∀ j, ∫ x in (W : Set (Fin n → ℝ)), θ x * dot (b x (G x)) (H j x - G x) =
      (∑ i, ∫ x in (W : Set (Fin n → ℝ)), H j x i * (θ x * b x (G x) i)) -
        ∑ i, ∫ x in (W : Set (Fin n → ℝ)), G x i * (θ x * b x (G x) i) := by
    intro j
    rw [← integral_finsetSum _ (fun i _ => hprodint _ _ (hcH j i) (hgi i)),
      ← integral_finsetSum _ (fun i _ => hprodint _ _ (hcG i) (hgi i)),
      ← integral_sub (integrable_finsetSum _ (fun i _ => hprodint _ _ (hcH j i) (hgi i)))
        (integrable_finsetSum _ (fun i _ => hprodint _ _ (hcG i) (hgi i)))]
    congr 1
    funext x
    simp only [dot, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT : Tendsto (fun j => ∫ x in (W : Set (Fin n → ℝ)),
      θ x * dot (b x (G x)) (H (k j) x - G x)) atTop (𝓝 0) := by
    simp only [hTeq]
    have := hT1.sub_const (∑ i, ∫ x in (W : Set (Fin n → ℝ)), G x i * (θ x * b x (G x) i))
    rwa [sub_self] at this
  -- the monotone defect tends to zero in `L¹(W)` along the subsequence
  have hHG : ∀ j, MemLp (fun x => θ x • (H j x - G x)) (ENNReal.ofReal p)
      (volume.restrict (W : Set (Fin n → ℝ))) := fun j => by
    have h1 := (hHW j).sub hGW
    refine h1.norm.mono' (θ.continuous.aestronglyMeasurable.smul h1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hθn x) (norm_nonneg _)).trans (by rw [one_mul]; rfl)
  have hI1 : ∀ j, Integrable (fun x => θ x * dot (b x (H j x)) (H j x - G x))
      (volume.restrict (W : Set (Fin n → ℝ))) := fun j =>
    (PLaplace.integrable_dot (hfluxWm j) (hHG j)).congr (ae_of_all _ fun x => by
      simp only [PLaplace.dot_smul])
  have hI3 : ∀ j, Integrable (fun x => θ x * dot (b x (G x)) (H j x - G x))
      (volume.restrict (W : Set (Fin n → ℝ))) := fun j =>
    (PLaplace.integrable_dot hfluxG (hHG j)).congr (ae_of_all _ fun x => by
      simp only [PLaplace.dot_smul])
  set Fj : ℕ → (Fin n → ℝ) → ℝ :=
    fun j x => θ x * dot (b x (H j x) - b x (G x)) (H j x - G x) with hFj
  have hFeq : ∀ j x, Fj j x = θ x * dot (b x (H j x)) (H j x - G x) -
      θ x * dot (b x (G x)) (H j x - G x) := fun j x => by
    simp only [hFj, PLaplace.dot_sub_left]
    ring
  have hFint : ∀ j, Integrable (Fj j) (volume.restrict (W : Set (Fin n → ℝ))) := fun j =>
    ((hI1 j).sub (hI3 j)).congr (ae_of_all _ fun x => (hFeq j x).symm)
  have hFnn : ∀ j, 0 ≤ᵐ[volume.restrict (W : Set (Fin n → ℝ))] Fj j := fun j => by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWD hmb] with x hx
    by_cases hHGx : H j x = G x
    · simp [hFj, hHGx, PLaplace.dot_zero]
    · exact mul_nonneg (hθ0 x) (hx _ _ hHGx).le
  have hRk : Tendsto (fun j => ∫ x in (W : Set (Fin n → ℝ)),
      dot (b x (H (k j) x)) ((v x - h (k j) x) • Dθ x)) atTop (𝓝 0) :=
    hR.comp hk.tendsto_atTop
  have hFlim : Tendsto (fun j => ∫ x in (W : Set (Fin n → ℝ)), Fj (k j) x) atTop (𝓝 0) := by
    have hup := hRk.sub hT
    rw [sub_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun j => integral_nonneg_of_ae (hFnn (k j))) (fun j => ?_)
    change ∫ x in (W : Set (Fin n → ℝ)), Fj (k j) x ≤ _
    rw [integral_congr_ae (ae_of_all _ (hFeq (k j))), integral_sub (hI1 (k j)) (hI3 (k j))]
    linarith [hkey (k j)]
  have hFL1 : Tendsto (fun j => eLpNorm (Fj (k j)) 1 (volume.restrict (W : Set (Fin n → ℝ))))
      atTop (𝓝 0) := by
    have e : ∀ j, eLpNorm (Fj (k j)) 1 (volume.restrict (W : Set (Fin n → ℝ))) =
        ENNReal.ofReal (∫ x in (W : Set (Fin n → ℝ)), Fj (k j) x) := fun j => by
      rw [eLpNorm_one_eq_lintegral_eNorm (hFint (k j)).aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal (hFint (k j)) (hFnn (k j))]
      exact lintegral_congr_ae ((hFnn (k j)).mono fun x hx => Real.eNorm_of_nonneg hx)
    simp only [e]
    simpa using ENNReal.tendsto_ofReal hFlim
  -- a further subsequence converges a.e., hence the gradients converge a.e. on `V`
  have hmeasF : TendstoInMeasure (volume.restrict (W : Set (Fin n → ℝ))) (fun j => Fj (k j))
      atTop 0 := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (by simpa using hFL1)
  obtain ⟨ns, hns, hae⟩ := hmeasF.exists_seq_tendsto_ae
  have hGconv : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))),
      Tendsto (fun i => H (k (ns i)) x) atTop (𝓝 (G x)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVW hae,
      ae_restrict_of_ae_restrict_of_subset (hVW.trans hWD) hmb,
      ae_restrict_of_ae_restrict_of_subset (hVW.trans hWD) hbc, ae_restrict_mem hVm]
      with x hx hmx hcx hxV
    simp only [hFj, hθ1 x hxV, one_mul, Pi.zero_apply] at hx
    exact UT2_tendsto_of_monotone hcx hmx hx
  exact ⟨ns, hns, hGconv⟩

/-- **Almost-everywhere convergence of the gradients.** In the setting of `UT2_ball_weakLimit`,
testing the supersolution inequality of `h_j` with `θ (v - h_j)` (`θ` a cutoff equal to `1` on
`V = B(x0, r)`) shows that the monotone defect `θ (b(x, H_j) - b(x, G)) · (H_j - G)` tends to
zero in `L¹(W)` along the weakly convergent subsequence; a further subsequence converges a.e.,
and strict monotonicity (`UT2_tendsto_of_monotone`) gives `H_j → G` a.e. on `V`. -/
theorem UT2_ball_aeConv (n : ℕ) (p κ : ℝ) (hp1 : 1 < p) (D : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ) (hS : StructureOn D p ν (κ * ν) b)
    (hΛ : 0 ≤ κ * ν) (hmb : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠
    η → 0 < dot (b x ξ - b x η) (ξ - η)) (h : ℕ → (Fin n → ℝ) → ℝ)
    (H : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (hsup : ∀ j, IsSupersolution D p b (h j) (H j))
    (v : (Fin n → ℝ) → ℝ) (m M : ℝ)
    (hbd : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ h j x ∧ h j x ≤ M)
    (hvbd : ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ v x ∧ v x ≤ M)
    (hhv : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), h j x ≤ v x)
    (hlim : ∀ x ∈ (D : Set (Fin n → ℝ)), Tendsto (fun j => h j x) atTop (𝓝 (v x)))
    (x0 : Fin n → ℝ) (r : ℝ) (hr : 0 < r) (W V : TopologicalSpace.Opens (Fin n → ℝ))
    (hWdef : (W : Set (Fin n → ℝ)) = Metric.ball x0 (2 * r))
    (hVdef : (V : Set (Fin n → ℝ)) = Metric.ball x0 r) (hWD : (W : Set (Fin n → ℝ)) ⊆ D)
    (hVW : (V : Set (Fin n → ℝ)) ⊆ W) [IsFiniteMeasure (volume.restrict (W : Set (Fin n → ℝ)))]
    (hhW : ∀ j, MemLp (h j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    (hHW : ∀ j, MemLp (H j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    (hwW : ∀ j, HasWeakGradient W (h j) (H j)) (C0 : ℝ) (hHWn : ∀ j, eLpNorm (H j)
    (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (C0 ^ (1 / p)))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hvW : MemLp v (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    (hGW : MemLp G (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    (hgradW : HasWeakGradient W v G) (k : ℕ → ℕ) (hk : StrictMono k) (hwk : ∀ (i : Fin n)
    (g : (Fin n → ℝ) → ℝ), MemLp g (ENNReal.ofReal (p / (p - 1)))
    (volume.restrict (W : Set (Fin n → ℝ))) → Tendsto
    (fun j => ∫ x in (W : Set (Fin n → ℝ)), H (k j) x i * g x) atTop
    (𝓝 (∫ x in (W : Set (Fin n → ℝ)), G x i * g x))) : ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x
    ∂(volume.restrict (V : Set (Fin n → ℝ))), Tendsto (fun i => H (k (ns i)) x) atTop (𝓝 (G x)) :=
    by
  have hp0 : 0 < p := by linarith
  have hpq : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp1.le
  have hWm : MeasurableSet (W : Set (Fin n → ℝ)) := W.isOpen.measurableSet
  have hVm : MeasurableSet (V : Set (Fin n → ℝ)) := V.isOpen.measurableSet
  -- Step D: the fluxes
  obtain ⟨-, ⟨hbm, hbc⟩, -⟩ := id hS
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hq'1 : 1 < ENNReal.ofReal (p / (p - 1)) :=
    ENNReal.one_lt_ofReal.2 (by rw [one_lt_div (by linarith)]; linarith)
  have hμWD : volume.restrict (W : Set (Fin n → ℝ)) ≤ volume.restrict (D : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hWD le_rfl
  have hfluxm : ∀ F : (Fin n → ℝ) → (Fin n → ℝ), AEStronglyMeasurable F
    (volume.restrict (W : Set (Fin n → ℝ))) → AEStronglyMeasurable (fun x => b x (F x))
    (volume.restrict (W : Set (Fin n → ℝ))) := fun F hF =>
    PLaplace.aestronglyMeasurable_flux_of_aeContinuous (fun z => (hbm z).mono_measure hμWD)
    (ae_mono hμWD hbc) hF
  set Cb : ENNReal := ENNReal.ofReal (κ * ν * Real.sqrt n ^ (p - 1)) *
    ENNReal.ofReal (C0 ^ (1 / p)) ^ (p - 1) with hCb
  have hCbt : Cb ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  have hfluxW : ∀ j, eLpNorm (fun x => b x (H j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (W : Set (Fin n → ℝ))) ≤ Cb := fun j =>
    (PLaplace.eLpNorm_flux_le hS hΛ hWD (hHW j).aestronglyMeasurable).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hHWn j) (by linarith)))
  have hfluxWm : ∀ j, MemLp (fun x => b x (H j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (W : Set (Fin n → ℝ))) := fun j =>
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (div_pos (by linarith) (by linarith)))).2
      ((hfluxW j).trans_lt hCbt.lt_top)
  have hfluxG : MemLp (fun x => b x (G x)) (ENNReal.ofReal (p / (p - 1)))
    (volume.restrict (W : Set (Fin n → ℝ))) :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (div_pos (by linarith) (by linarith)))).2 <|
      (PLaplace.eLpNorm_flux_le hS hΛ hWD hGW.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) hGW.eLpNorm_ne_top))
  -- the cutoff `θ`
  let θ : ContDiffBump x0 := ⟨r, 3 * r / 2, hr, by linarith⟩
  have hθK : IsCompact (tsupport (θ : (Fin n → ℝ) → ℝ)) := θ.hasCompactSupport
  have hθW : tsupport (θ : (Fin n → ℝ) → ℝ) ⊆ W := by
    rw [θ.tsupport_eq, hWdef]
    exact Metric.closedBall_subset_ball (by change 3 * r / 2 < 2 * r; linarith)
  have hθ1 : ∀ x ∈ (V : Set (Fin n → ℝ)), θ x = 1 := fun x hx =>
    θ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hVdef ▸ hx))
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => θ.nonneg
  have hθle : ∀ x, θ x ≤ 1 := fun x => θ.le_one
  have hθn : ∀ x, ‖θ x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (hθ0 x)]
    exact hθle x
  set Dθ : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => fderiv ℝ θ x (Pi.single i 1) with hDθ
  have hDθc : Continuous Dθ := continuous_pi fun i =>
    ((θ.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDθ0 : ∀ x, x ∉ tsupport (θ : (Fin n → ℝ) → ℝ) → Dθ x = 0 := fun x hx => by
    have hx' : x ∉ tsupport (fderiv ℝ (θ : (Fin n → ℝ) → ℝ)) := fun h' =>
      hx (tsupport_fderiv_subset ℝ h')
    funext i
    simp [hDθ, image_eq_zero_of_notMem_tsupport hx']
  obtain ⟨CD, hCD⟩ := hDθc.bounded_above_of_compact_support (HasCompactSupport.intro hθK hDθ0)
  have hKm : MeasurableSet (tsupport (θ : (Fin n → ℝ) → ℝ)) := hθK.measurableSet
  have hμK : volume.restrict (tsupport (θ : (Fin n → ℝ) → ℝ)) ≤
      volume.restrict (W : Set (Fin n → ℝ)) := Measure.restrict_mono hθW le_rfl
  have htestW : ∀ j, ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆
      (W : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) → Integrable
      (fun x => dot (b x (H j x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (W : Set (Fin n → ℝ))) ∧ 0 ≤ ∫ x in (W : Set (Fin n → ℝ)), dot
      (b x (H j x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := fun j => by
    obtain ⟨_, _, ht⟩ := PLaplace.isSupersolution_mono (hsup j) hWD
    exact ht
  have huW : ∀ j, MemLp (fun x => v x - h j x) (ENNReal.ofReal p)
      (volume.restrict (W : Set (Fin n → ℝ))) := fun j => hvW.sub (hhW j)
  have huDθ : ∀ j, MemLp (fun x => (v x - h j x) • Dθ x) (ENNReal.ofReal p)
      (volume.restrict (W : Set (Fin n → ℝ))) := fun j =>
    ((huW j).norm.const_mul CD).mono' ((huW j).aestronglyMeasurable.smul hDθc.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hCD x) (norm_nonneg _))
  -- Step E: the key inequality from testing with `θ (v - h_j)`
  have hkey : ∀ j, ∫ x in (W : Set (Fin n → ℝ)), θ x * dot (b x (H j x)) (H j x - G x) ≤
      ∫ x in (W : Set (Fin n → ℝ)), dot (b x (H j x)) ((v x - h j x) • Dθ x) := by
    intro j
    have hsub : HasWeakGradient W (fun x => v x - h j x) (fun x => G x - H j x) :=
      PLaplace.hasWeakGradient_sub hgradW (hwW j)
    have huL : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (W : Set (Fin n → ℝ)) →
        IntegrableOn (fun x => v x - h j x) L := fun L _ hLW =>
      IntegrableOn.mono_set ((huW j).integrable hp1') hLW
    have hUL : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (W : Set (Fin n → ℝ)) →
        IntegrableOn (fun x => G x - H j x) L := fun L _ hLW =>
      IntegrableOn.mono_set ((hGW.sub (hHW j)).integrable hp1') hLW
    have hprod := PLaplace.hasWeakGradient_contDiffOne_mul huL hUL hsub (θ.contDiff (n := 1))
      θ.hasCompactSupport hθW
    set Ψ : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun x => θ x • (G x - H j x) + (v x - h j x) • Dθ x with hΨ
    have hprod' : HasWeakGradient W (fun x => θ x * (v x - h j x)) Ψ := by
      have e : (fun x i => θ x * (fun x => G x - H j x) x i +
          (v x - h j x) * fderiv ℝ θ x (Pi.single i 1)) = Ψ := by
        funext x i
        simp [hΨ, hDθ]
      rw [← e]
      exact hprod
    have hΨ0 : ∀ x, x ∉ tsupport (θ : (Fin n → ℝ) → ℝ) → Ψ x = 0 := fun x hx => by
      simp only [hΨ]
      rw [image_eq_zero_of_notMem_tsupport hx, hDθ0 x hx]
      simp
    have hψ0 : ∀ x, x ∉ tsupport (θ : (Fin n → ℝ) → ℝ) → θ x * (v x - h j x) = 0 :=
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hψnn : ∀ x, 0 ≤ θ x * (v x - h j x) := fun x => by
      by_cases hx : x ∈ tsupport (θ : (Fin n → ℝ) → ℝ)
      · exact mul_nonneg (hθ0 x) (sub_nonneg.2 (hhv j x (hWD (hθW hx))))
      · rw [hψ0 x hx]
    have hΨK : MemLp Ψ (ENNReal.ofReal p) (volume.restrict (tsupport (θ : (Fin n → ℝ) → ℝ))) := by
      have h1 : MemLp (fun x => G x - H j x) (ENNReal.ofReal p)
        (volume.restrict (tsupport (θ : (Fin n → ℝ) → ℝ))) := (hGW.sub (hHW j)).mono_measure hμK
      have h2 := (huDθ j).mono_measure hμK
      refine (h1.norm.add h2.norm).mono'
        ((θ.continuous.aestronglyMeasurable.smul h1.aestronglyMeasurable).add
          h2.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      calc ‖Ψ x‖ ≤ ‖θ x • (G x - H j x)‖ + ‖(v x - h j x) • Dθ x‖ := norm_add_le _ _
        _ ≤ ‖G x - H j x‖ + ‖(v x - h j x) • Dθ x‖ := by
            rw [norm_smul]
            gcongr
            exact (mul_le_mul_of_nonneg_right (hθn x) (norm_nonneg _)).trans (by rw [one_mul])
    have hΨLp : MemLp Ψ (ENNReal.ofReal p) volume := by
      have e : (tsupport (θ : (Fin n → ℝ) → ℝ)).indicator Ψ = Ψ :=
        Set.indicator_eq_self.2 fun x hx => by
          by_contra h'
          exact hx (hΨ0 x h')
      rw [← e]
      exact (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hΨK
    have hψloc : LocallyIntegrable (fun x => θ x * (v x - h j x)) volume := by
      have hK' : MemLp (fun x => θ x * (v x - h j x)) (ENNReal.ofReal p)
          (volume.restrict (tsupport (θ : (Fin n → ℝ) → ℝ))) := by
        have h2 := (huW j).mono_measure hμK
        refine h2.norm.mono' (θ.continuous.aestronglyMeasurable.mul h2.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hθn x) (norm_nonneg _)).trans (by rw [one_mul])
      have e : (tsupport (θ : (Fin n → ℝ) → ℝ)).indicator (fun x => θ x * (v x - h j x)) =
          fun x => θ x * (v x - h j x) := Set.indicator_eq_self.2 fun x hx => by
        by_contra h'
        exact hx (hψ0 x h')
      rw [← e]
      exact ((memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hK').locallyIntegrable hp1'
    have hBq : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (W : Set (Fin n → ℝ)) →
        MemLp (fun x => b x (H j x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict L) :=
      fun L _ hLW => (hfluxWm j).mono_measure (Measure.restrict_mono hLW le_rfl)
    obtain ⟨-, hpos⟩ := PLaplace.integral_dot_nonneg_of_jet (Q := W) (B := fun x => b x (H j x)) hp1
      (htestW j) hBq hθK hθW hψnn hψ0 hΨ0 hψloc hΨLp hprod'
    have hHG : MemLp (fun x => θ x • (H j x - G x)) (ENNReal.ofReal p)
        (volume.restrict (W : Set (Fin n → ℝ))) := by
      have h1 := (hHW j).sub hGW
      refine h1.norm.mono' (θ.continuous.aestronglyMeasurable.smul h1.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hθn x) (norm_nonneg _)).trans (by rw [one_mul]; rfl)
    have I1 : Integrable (fun x => θ x * dot (b x (H j x)) (H j x - G x))
        (volume.restrict (W : Set (Fin n → ℝ))) :=
      (PLaplace.integrable_dot (hfluxWm j) hHG).congr (ae_of_all _ fun x => by
        simp only [PLaplace.dot_smul])
    have I2 : Integrable (fun x => dot (b x (H j x)) ((v x - h j x) • Dθ x))
        (volume.restrict (W : Set (Fin n → ℝ))) := PLaplace.integrable_dot (hfluxWm j) (huDθ j)
    have hsplit : ∀ x, dot (b x (H j x)) (Ψ x) =
        -(θ x * dot (b x (H j x)) (H j x - G x)) + dot (b x (H j x)) ((v x - h j x) • Dθ x) :=
      fun x => by
        simp only [hΨ]
        rw [PLaplace.dot_add_smul, PLaplace.dot_smul, ← PLaplace.dot_sub_right, ←
            PLaplace.dot_sub_right]
        ring
    have e : ∫ x in (W : Set (Fin n → ℝ)), dot (b x (H j x)) (Ψ x) =
        -(∫ x in (W : Set (Fin n → ℝ)), θ x * dot (b x (H j x)) (H j x - G x)) +
          ∫ x in (W : Set (Fin n → ℝ)), dot (b x (H j x)) ((v x - h j x) • Dθ x) := by
      rw [integral_congr_ae (ae_of_all _ hsplit), integral_add
        (f := fun x => -(θ x * dot (b x (H j x)) (H j x - G x))) I1.neg I2, integral_neg]
    linarith
  -- the right side tends to zero
  exact UT2_gradient_convergence_of_energy hmb hbd hvbd hhv hlim hWD hVW hHW hGW hk hwk
    hp0 hpq hWm hVm hbc hCbt hfluxW hfluxWm hfluxG θ hθ1 hθ0 hθn hCD huDθ hkey


/-- **Passing to the limit.** If the gradients `H_j` of supersolutions converge a.e. on
`V` to `G` along a subsequence, with the uniform `Lᵖ(W)` bound, then `v` is a supersolution in `V`
with gradient `G`: the fluxes `b(x, H_j)` are bounded in `L^{p'}`, hence uniformly integrable,
and converge a.e. (Carathéodory), so Vitali's theorem passes the weak sign to the limit. -/
theorem UT2_ball_limit (n : ℕ) (p κ : ℝ) (hp1 : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ν : ℝ) (hS : StructureOn D p ν (κ * ν) b) (hΛ : 0 ≤ κ * ν)
    (h : ℕ → (Fin n → ℝ) → ℝ) (H : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsup : ∀ j, IsSupersolution D p b (h j) (H j)) (v : (Fin n → ℝ) → ℝ)
    (W V : TopologicalSpace.Opens (Fin n → ℝ))
    (hWD : (W : Set (Fin n → ℝ)) ⊆ D) (hVW : (V : Set (Fin n → ℝ)) ⊆ W)
    [IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ)))]
    (hHW : ∀ j, MemLp (H j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    (C0 : ℝ)
    (hHWn : ∀ j, eLpNorm (H j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (C0 ^ (1 / p)))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hvW : MemLp v (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    (hGW : MemLp G (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))))
    (hgradW : HasWeakGradient W v G) (k ns : ℕ → ℕ)
    (hGconv : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))),
      Tendsto (fun i => H (k (ns i)) x) atTop (𝓝 (G x))) :
    IsSupersolution V p b v G := by
  obtain ⟨-, ⟨hbm, hbc⟩, -⟩ := id hS
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hq'1 : 1 < ENNReal.ofReal (p / (p - 1)) :=
    ENNReal.one_lt_ofReal.2 (by rw [one_lt_div (by linarith)]; linarith)
  have hμWD : volume.restrict (W : Set (Fin n → ℝ)) ≤ volume.restrict (D : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hWD le_rfl
  have hfluxm : ∀ F : (Fin n → ℝ) → (Fin n → ℝ),
      AEStronglyMeasurable F (volume.restrict (W : Set (Fin n → ℝ))) →
      AEStronglyMeasurable (fun x => b x (F x)) (volume.restrict (W : Set (Fin n → ℝ))) :=
    fun F hF => PLaplace.aestronglyMeasurable_flux_of_aeContinuous (fun z => (hbm
        z).mono_measure hμWD)
      (ae_mono hμWD hbc) hF
  set Cb : ENNReal := ENNReal.ofReal (κ * ν * Real.sqrt n ^ (p - 1)) *
    ENNReal.ofReal (C0 ^ (1 / p)) ^ (p - 1) with hCb
  have hCbt : Cb ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  have hfluxW : ∀ j, eLpNorm (fun x => b x (H j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (W : Set (Fin n → ℝ))) ≤ Cb := fun j =>
    (PLaplace.eLpNorm_flux_le hS hΛ hWD (hHW j).aestronglyMeasurable).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hHWn j) (by linarith)))
  have hfluxWm : ∀ j, MemLp (fun x => b x (H j x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (W : Set (Fin n → ℝ))) := fun j =>
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (div_pos (by linarith) (by linarith)))).2
      ((hfluxW j).trans_lt hCbt.lt_top)
  have hfluxG : MemLp (fun x => b x (G x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (W : Set (Fin n → ℝ))) :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 (div_pos (by linarith) (by linarith)))).2 <|
      (PLaplace.eLpNorm_flux_le hS hΛ hWD hGW.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) hGW.eLpNorm_ne_top))
  -- Step F: the supersolution inequality passes to the limit on `V`
  have hμVW : volume.restrict (V : Set (Fin n → ℝ)) ≤ volume.restrict (W : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hVW le_rfl
  refine ⟨hp1.le, ⟨fun V' _ hV'V => hvW.mono_measure (Measure.restrict_mono
    (subset_closure.trans (hV'V.trans hVW)) le_rfl), fun V' _ hV'V => hGW.mono_measure
      (Measure.restrict_mono (subset_closure.trans (hV'V.trans hVW)) le_rfl),
    PLaplace.hasWeakGradient_mono hgradW hVW⟩, ?_⟩
  intro φ hφ hφc hφV hφ0
  set Dφ : (Fin n → ℝ) → (Fin n → ℝ) := fun x l => fderiv ℝ φ x (Pi.single l 1) with hDφ
  have hDφc : Continuous Dφ :=
    continuous_pi fun l => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφs : HasCompactSupport Dφ := by
    refine HasCompactSupport.intro hφc fun x hx => ?_
    have hx' : x ∉ tsupport (fderiv ℝ φ) := fun h' => hx (tsupport_fderiv_subset ℝ h')
    funext l
    simp [hDφ, image_eq_zero_of_notMem_tsupport hx']
  have hDφp : MemLp Dφ (ENNReal.ofReal p) (volume.restrict (V : Set (Fin n → ℝ))) :=
    hDφc.memLp_of_hasCompactSupport hDφs
  have hfV : ∀ i, MemLp (fun x => b x (H (k (ns i)) x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (V : Set (Fin n → ℝ))) := fun i => (hfluxWm (k (ns i))).mono_measure hμVW
  have hgV : MemLp (fun x => b x (G x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (V : Set (Fin n → ℝ))) := hfluxG.mono_measure hμVW
  have hui : UnifIntegrable (fun i x => b x (H (k (ns i)) x)) 1
      (volume.restrict (V : Set (Fin n → ℝ))) :=
    UT2_unifIntegrable_of_eLpNorm_le hq'1 ENNReal.ofReal_ne_top
      (fun i => (hfV i).aestronglyMeasurable) hCbt
      (fun i => (eLpNorm_mono_measure _ hμVW).trans (hfluxW (k (ns i))))
  have hfg : ∀ᵐ x ∂(volume.restrict (V : Set (Fin n → ℝ))),
      Tendsto (fun i => b x (H (k (ns i)) x)) atTop (𝓝 (b x (G x))) := by
    filter_upwards [hGconv, ae_restrict_of_ae_restrict_of_subset (hVW.trans hWD) hbc]
      with x hx hcx
    exact (hcx.tendsto (G x)).comp hx
  have hL1 : Tendsto (fun i => eLpNorm (fun x => b x (H (k (ns i)) x) - b x (G x)) 1
      (volume.restrict (V : Set (Fin n → ℝ)))) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun i => (hfV i).aestronglyMeasurable) (hgV.mono_exponent hq'1.le) hui hfg
  have hDφinf : eLpNorm Dφ ⊤ (volume.restrict (V : Set (Fin n → ℝ))) ≠ ⊤ := by
    simpa only [inhmgELpNorm_eq_eLpNorm (le_top : (1 : ENNReal) ≤ ⊤)]
      using (hDφc.memLp_top_of_hasCompactSupport hDφs
        (volume.restrict (V : Set (Fin n → ℝ)))).ne
  have hlimI : Tendsto (fun i => ∫ x in (V : Set (Fin n → ℝ)), dot (b x (H (k (ns i)) x)) (Dφ x))
      atTop (𝓝 (∫ x in (V : Set (Fin n → ℝ)), dot (b x (G x)) (Dφ x))) := by
    refine tendsto_integral_of_L1 _ (PLaplace.integrable_dot hgV hDφp).aestronglyMeasurable
      (Eventually.of_forall fun i => PLaplace.integrable_dot (hfV i) hDφp) ?_
    have hb : ∀ i, ∫⁻ x in (V : Set (Fin n → ℝ)),
        ‖dot (b x (H (k (ns i)) x)) (Dφ x) - dot (b x (G x)) (Dφ x)‖ₑ ≤
        ((n : NNReal) : ENNReal) * eLpNorm (fun x => b x (H (k (ns i)) x) - b x (G x)) 1
          (volume.restrict (V : Set (Fin n → ℝ))) *
          eLpNorm Dφ ⊤ (volume.restrict (V : Set (Fin n → ℝ))) := fun i => by
      have e : (fun x => dot (b x (H (k (ns i)) x)) (Dφ x) - dot (b x (G x)) (Dφ x)) =
          fun x => dot (b x (H (k (ns i)) x) - b x (G x)) (Dφ x) := by
        funext x
        rw [PLaplace.dot_sub_left]
      have hm : AEStronglyMeasurable (fun x => b x (H (k (ns i)) x) - b x (G x))
          (volume.restrict (V : Set (Fin n → ℝ))) :=
        (hfV i).aestronglyMeasurable.sub hgV.aestronglyMeasurable
      rw [← eLpNorm_one_eq_lintegral_eNorm (by
        rw [e]
        exact PLaplace.continuous_dot.comp_aestronglyMeasurable
          (hm.prodMk hDφc.aestronglyMeasurable)), e]
      exact PLaplace.eLpNorm_dot_le hm hDφc.aestronglyMeasurable
    have h1 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hL1
      (Or.inr (ENNReal.coe_ne_top (r := (n : NNReal))))) (Or.inr hDφinf)
    rw [mul_zero, zero_mul] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun i => zero_le) hb
  have hpos : ∀ i, 0 ≤ ∫ x in (V : Set (Fin n → ℝ)), dot (b x (H (k (ns i)) x)) (Dφ x) := by
    intro i
    obtain ⟨_, _, ht⟩ := PLaplace.isSupersolution_mono (hsup (k (ns i))) (hVW.trans hWD)
    exact (ht φ hφ hφc hφV hφ0).2
  exact ⟨PLaplace.integrable_dot hgV hDφp, ge_of_tendsto' hlimI hpos⟩

/-- **Bounded pointwise limits from below of supersolutions are supersolutions (local
form).** If supersolutions `h_j` in `D` with values in `[m, M]` lie below `v` and converge to `v`
pointwise in `D`, then `v` is a supersolution on every ball `B(x0, r)` with
`closedBall x0 (4 * r) ⊆ D`
(assembled from `UT2_ball_weakLimit`, `UT2_ball_aeConv` and `UT2_ball_limit`). -/
theorem UT2_isSupersolution_ball_of_approx (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ))
    (hκ : 1 ≤ κ) (D : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ) (hν : 0 < ν)
    (hS : StructureOn D p ν (κ * ν) b)
    (hmb : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (h : ℕ → (Fin n → ℝ) → ℝ) (H : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsup : ∀ j, IsSupersolution D p b (h j) (H j))
    (m M : ℝ) (hbd : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ h j x ∧ h j x ≤ M)
    (v : (Fin n → ℝ) → ℝ)
    (hlim : ∀ x ∈ (D : Set (Fin n → ℝ)), Tendsto (fun j => h j x) atTop (𝓝 (v x)))
    (hle : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), h j x ≤ v x)
    (x0 : Fin n → ℝ) (r : ℝ) (hr : 0 < r) (hball : Metric.closedBall x0 (4 * r) ⊆ D) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      IsSupersolution ⟨Metric.ball x0 r, Metric.isOpen_ball⟩ p b v G := by
  have hp1 : 1 < p := by linarith [hp.1]
  have hfact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hκ0 : 0 ≤ κ := by linarith
  have hΛ : 0 ≤ κ * ν := mul_nonneg hκ0 hν.le
  obtain ⟨G, k, C0, hk, hvW, hGW, hgradW, hHWn, hwk⟩ :=
    UT2_ball_weakLimit n p κ hp hκ D b ν hν hS h H hsup m M hbd v hlim hle x0 r hr hball
  set W : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x0 (2 * r), Metric.isOpen_ball⟩
    with hW
  set V : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x0 r, Metric.isOpen_ball⟩ with hV
  have hWD : (W : Set (Fin n → ℝ)) ⊆ D := Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (by linarith)).trans hball)
  have hVW : (V : Set (Fin n → ℝ)) ⊆ W := Metric.ball_subset_ball (by linarith)
  have hclW : closure (W : Set (Fin n → ℝ)) ⊆ Metric.closedBall x0 (2 * r) :=
    Metric.closure_ball_subset_closedBall
  have hWc : IsCompact (closure (W : Set (Fin n → ℝ))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclW
  have hWcD : closure (W : Set (Fin n → ℝ)) ⊆ D :=
    hclW.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hball)
  have : IsFiniteMeasure (volume.restrict (W : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hvbd : ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ v x ∧ v x ≤ M := fun x hx =>
    ⟨ge_of_tendsto (hlim x hx) (Eventually.of_forall fun j => (hbd j x hx).1),
      le_of_tendsto (hlim x hx) (Eventually.of_forall fun j => (hbd j x hx).2)⟩
  have hhv : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), h j x ≤ v x := hle
  have hjet : ∀ j, MemSobolevLoc D p hp1.le (h j) (H j) := fun j => by
    obtain ⟨_, hj, _⟩ := hsup j
    exact hj
  have hhW : ∀ j, MemLp (h j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) :=
    fun j => (hjet j).1 W hWc hWcD
  have hHW : ∀ j, MemLp (H j) (ENNReal.ofReal p) (volume.restrict (W : Set (Fin n → ℝ))) :=
    fun j => (hjet j).2.1 W hWc hWcD
  have hwW : ∀ j, HasWeakGradient W (h j) (H j) := fun j =>
    PLaplace.hasWeakGradient_mono (hjet j).2.2 hWD
  obtain ⟨ns, -, hGconv⟩ := UT2_ball_aeConv n p κ hp1 D b ν hS hΛ hmb h H hsup v m M hbd
    hvbd hhv hlim x0 r hr W V rfl rfl hWD hVW hhW hHW hwW C0 hHWn G hvW hGW hgradW k hk hwk
  exact ⟨G, UT2_ball_limit n p κ hp1 D b ν hS hΛ h H hsup v W V hWD hVW hHW C0 hHWn G
    hvW hGW hgradW k ns hGconv⟩

/-- **Supersolution limits on the open set.** If supersolutions `h_j` in `D`, bounded between `m`
and `M`, lie below
`v` and converge pointwise in `D` to `v` (for instance an increasing sequence with limit `v`),
then `v` is a weak supersolution in `D` (balls `UT2_isSupersolution_ball_of_approx`, glued by
`UT2_isSupersolution_of_local`). -/
theorem UT2_isSupersolution_of_approx (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ))
    (hκ : 1 ≤ κ) (D : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ) (hν : 0 < ν)
    (hS : StructureOn D p ν (κ * ν) b)
    (hmb : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (h : ℕ → (Fin n → ℝ) → ℝ) (H : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hsup : ∀ j, IsSupersolution D p b (h j) (H j))
    (m M : ℝ) (hbd : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), m ≤ h j x ∧ h j x ≤ M)
    (v : (Fin n → ℝ) → ℝ)
    (hlim : ∀ x ∈ (D : Set (Fin n → ℝ)), Tendsto (fun j => h j x) atTop (𝓝 (v x)))
    (hle : ∀ j, ∀ x ∈ (D : Set (Fin n → ℝ)), h j x ≤ v x) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ), IsSupersolution D p b v G := by
  refine UT2_isSupersolution_of_local (by linarith [hp.1]) fun x hx => ?_
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 D.isOpen x hx
  have hball : Metric.closedBall x (4 * (ε / 8)) ⊆ D :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεD
  obtain ⟨G, hG⟩ := UT2_isSupersolution_ball_of_approx n p κ hp hκ D b ν hν hS hmb h H hsup
    m M hbd v hlim hle x (ε / 8) (by positivity) hball
  exact ⟨⟨Metric.ball x (ε / 8), Metric.isOpen_ball⟩, Metric.mem_ball_self (by positivity),
    Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans
      hball), G, hG⟩

end PLaplace.Positive

end
