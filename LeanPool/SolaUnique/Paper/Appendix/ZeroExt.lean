/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Appendix.A1
public import LeanPool.SolaUnique.Paper.Prelim.Density

/-! # Appendix: Zero Ext -/

public section

open Filter MeasureTheory TopologicalSpace Topology

namespace PLaplace.Paper

private theorem eq_zero_of_density_of_tendsto_average {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {Ω : Set (Fin n → ℝ)} {w : (Fin n → ℝ) → ℝ}
    (hw : MemLp w (ENNReal.ofReal p) volume)
    (hw₀ : w =ᵐ[volume.restrict Ω] (0 : (Fin n → ℝ) → ℝ))
    {x : Fin n → ℝ} {a c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hDensity : ∀ r : ℝ, 0 < r → r ≤ R →
      c * r ^ n ≤ volume.real ((euclidBall x r : Set (Fin n → ℝ)) ∩ Ω))
    (hMean : Tendsto (fun r : ℝ => ⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w y - a|)
      (𝓝[>] 0) (𝓝 0)) :
    a = 0 := by
  let ω := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hLimit : Tendsto
      (fun r : ℝ => ω * (⨍ y in (euclidBall x r : Set (Fin n → ℝ)), |w y - a|))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hMean
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)
  have hBound : c * |a| ≤ 0 := by
    apply ge_of_tendsto hLimit
    filter_upwards [self_mem_nhdsWithin, hSmall] with r (hr : 0 < r) hrR
    let B : Set (Fin n → ℝ) := euclidBall x r
    have hInt : IntegrableOn (fun y => |w y - a|) B volume :=
      ((integrableOn_euclidBall hp hw x r).sub
        (integrableOn_const (C := a) (volume_euclidBall_ne_top x r))).abs
    have hConst : (∫ y in B ∩ Ω, |w y - a|) = volume.real (B ∩ Ω) * |a| := by
      have hEq : (fun y => |w y - a|) =ᵐ[volume.restrict (B ∩ Ω)] (fun _ => |a|) := by
        filter_upwards [ae_mono (Measure.restrict_mono_set volume Set.inter_subset_right) hw₀]
          with y hy
        change w y = 0 at hy
        rw [hy, zero_sub, abs_neg]
      rw [integral_congr_ae hEq, setIntegral_const, smul_eq_mul]
    have hVolume : volume.real B ≠ 0 :=
      (measureReal_ne_zero_iff (volume_euclidBall_ne_top x r)).2
        (volume_euclidBall_ne_zero x hr)
    have hIntegral : (⨍ y in B, |w y - a|) * volume.real B = ∫ y in B, |w y - a| := by
      rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, div_mul_cancel₀ _ hVolume]
    refine le_of_mul_le_mul_right ?_ (pow_pos hr n)
    calc
      c * |a| * r ^ n = (c * r ^ n) * |a| := by ring
      _ ≤ volume.real (B ∩ Ω) * |a| :=
        mul_le_mul_of_nonneg_right (hDensity r hr hrR.le) (abs_nonneg a)
      _ = ∫ y in B ∩ Ω, |w y - a| := hConst.symm
      _ ≤ ∫ y in B, |w y - a| :=
        setIntegral_mono_set hInt (ae_of_all _ fun _ => abs_nonneg _)
          (ae_of_all _ Set.inter_subset_left)
      _ = (ω * (⨍ y in B, |w y - a|)) * r ^ n := by
        rw [← hIntegral, show volume.real B = r ^ n * ω from volume_real_euclidBall x hr]
        ring
  exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hBound hc) (abs_nonneg a))

/-- `lem:zero-ext`. Every whole-space quasi continuous representative of a
Sobolev function that vanishes a.e. in a bounded Lipschitz domain vanishes q.e. on its closure. -/
theorem lem_zero_ext {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ))
    (Ω : Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ w : SobolevSpace (⊤ : Opens (Fin n → ℝ)) p,
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (0 : (Fin n → ℝ) → ℝ) →
      ∀ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousRep p w f →
        QuasiEverywhereOn p (closure (Ω : Set (Fin n → ℝ))) (fun x => f x = 0) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  intro w hw f hf
  obtain ⟨c, R, hc, hR, hDensity⟩ := eq_density Ω hΩb hΩc hΩL
  have hA := A1.{0} (n := n) hp hpn
  obtain ⟨g, hg, hMean⟩ := hA.2.1.1 w
  have hEq : QuasiEverywhereOn p Set.univ (fun x => f x = g x) := by
    simpa only [Opens.coe_top] using hA.2.2.1 ⊤ f g
      (by simpa only [Opens.coe_top] using hf.1)
      (by simpa only [Opens.coe_top] using hg.1)
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using hf.2.trans hg.2.symm)
  have hLp : MemLp (⇑w.value) (ENNReal.ofReal p) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp w.value
  refine isPolar_mono ?_ (isPolar_union (by linarith : 1 < p) hEq hMean)
  intro x hx
  by_cases hfg : f x = g x
  · right
    refine ⟨Set.mem_univ _, fun hAvg => hx.2 ?_⟩
    exact hfg.trans (eq_zero_of_density_of_tendsto_average Fact.out hLp hw hc hR
      (hDensity x hx.1) hAvg)
  · exact Or.inl ⟨Set.mem_univ _, hfg⟩

end PLaplace.Paper

end
