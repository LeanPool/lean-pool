/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.PhaseSpeed

/-! # First spatial correction to the exact coupled acoustic root -/

@[expose] public section

namespace C19KdV

open C19Bogoliubov C19Jeans Filter Set
open scoped Topology
noncomputable section

/-- The exact coefficient after factoring one power of the spatial symbol. -/
def spatialSecant (b k s : ℝ) : ℝ :=
  radialLinear b s * phaseBlock b s +
    carrierSinSq b * s * (s * chiRadial b - timeFactor * regulatorGap b s) *
      regulatorGap b s +
    k * ((phaseBlock b s)^2 + carrierSinSq b * s^2 * (regulatorGap b s)^2)

/-- This derivative is nonzero at either of the isolated seed roots. -/
def slopeSecant (s t : ℝ) : ℝ :=
  radialRest seed * (effectiveInertia seed * (s + t) - linearCoefficient seed)

/-- The correction to the slope per unit native spatial symbol. -/
def slopeCorrection (s : ℝ) : ℝ := -spatialSecant seed 0 s / slopeSecant s s

theorem spatial_secant_identity (b k t : ℝ) :
    acoustic b k t - acoustic b 0 t = k * spatialSecant b k t := by
  unfold acoustic spatialSecant
  ring

theorem slope_secant_nonzero {l r s : ℝ} (hs : IsolatedSlope l r s) :
    slopeSecant s s ≠ 0 := by
  unfold slopeSecant
  apply mul_ne_zero seed_rest_positive.ne'
  rcases hs.difference_sign with h | h
  · exact (h s hs.interior).ne
  · exact (h s hs.interior).ne'

theorem seed_secant_identity {l r s : ℝ} (hs : IsolatedSlope l r s) (k t : ℝ) :
    acoustic seed k t = k * spatialSecant seed k t + (t - s) * slopeSecant s t := by
  have hz := acoustic_at_zero seed_rest_positive.ne' t
  have hl := limiting_difference seed t s
  rw [hs.root, sub_zero] at hl
  rw [hl] at hz
  unfold slopeSecant
  nlinarith only [spatial_secant_identity seed k t, hz]

theorem root_correction_exact {l r s k t : ℝ} (hs : IsolatedSlope l r s)
    (hk : k ≠ 0) (hd : slopeSecant s t ≠ 0) (ht : acoustic seed k t = 0) :
    (t - s) / k = -spatialSecant seed k t / slopeSecant s t := by
  rw [seed_secant_identity hs k t] at ht
  apply (div_eq_div_iff hk hd).2
  linarith

/-- A root has the same first correction for every convergent selection of exact roots. -/
theorem root_correction_tendsto {ι : Type*} {f : Filter ι} {k t : ι → ℝ} {l r s : ℝ}
    (hs : IsolatedSlope l r s) (hk : Tendsto k f (𝓝 0)) (ht : Tendsto t f (𝓝 s))
    (hkn : ∀ᶠ i in f, k i ≠ 0) (hroot : ∀ᶠ i in f, acoustic seed (k i) (t i) = 0) :
    Tendsto (fun i => (t i - s) / k i) f (𝓝 (slopeCorrection s)) := by
  have hnum : Continuous (fun x : ℝ × ℝ => spatialSecant seed x.1 x.2) := by
    unfold spatialSecant radialLinear phaseBlock matterGap regulatorGap
    fun_prop
  have hden : Continuous (slopeSecant s) := by
    unfold slopeSecant
    fun_prop
  have hd := slope_secant_nonzero hs
  have hdenlim := hden.continuousAt.tendsto.comp ht
  have hev := hdenlim.eventually (isOpen_ne.mem_nhds hd)
  have hlim := (hnum.continuousAt.tendsto.comp (hk.prodMk_nhds ht)).neg.div hdenlim hd
  apply hlim.congr'
  filter_upwards [hkn, hev, hroot] with i hi hdi hri
  exact (root_correction_exact hs hi hdi hri).symm

/-- The fundamental mode on the periodic family realizes the first correction. -/
theorem periodic_root_correction {l r s : ℝ} (hs : IsolatedSlope l r s) :
    Tendsto (fun n => (periodicRoot l r s n - s) / periodicSymbol n) atTop
      (𝓝 (slopeCorrection s)) :=
  root_correction_tendsto hs periodic_symbol_tendsto_zero (periodic_root_tendsto hs)
    (Eventually.of_forall fun n => (periodic_symbol_positive n).ne')
    ((periodic_root_exact hs).mono fun _ h => h.2)

end

end C19KdV
