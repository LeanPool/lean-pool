/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerSpatialParameterFubini
public import LeanPool.C187.C187MehlerResponseParameterFubini
public import LeanPool.C187.C187HermiteGaussianDerivatives

/-! # Mehler rectangle Fubini -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C187.PassB

noncomputable section

/-- The closed interval with endpoints minus and plus half the given width. -/
def centeredInterval (d : ℝ) : Set ℝ := Icc (-d/2) (d/2)

/-- The translated planar center determined by two rectangle coordinates. -/
def rectangleCenters (h z : ℝ) (uv : ℝ × ℝ) : KatoPlane :=
  (h, z + uv.1 - uv.2)

private theorem rectangleCenters_continuous (h z : ℝ) : Continuous (rectangleCenters h z) := by
  unfold rectangleCenters
  fun_prop

private theorem rectangleCenters_hasCompactBounds (h z d : ℝ) :
    ∃ B : ℝ, ∀ r ∈ centeredInterval d ×ˢ centeredInterval d, ‖rectangleCenters h z r‖ ≤ B := by
  let I := centeredInterval d
  have hC : IsCompact (I ×ˢ I : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := (hC.image ((rectangleCenters_continuous h z).norm)).bddAbove
  exact ⟨B, fun r hr => hB (mem_image_of_mem _ hr)⟩

private theorem integrableOn_rectangle_of_continuous {d : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) : Integrable F
      (((volume : Measure ℝ).restrict (centeredInterval d)).prod
        (volume.restrict (centeredInterval d))) := by
  rw [Measure.prod_restrict]
  exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Spatial Fubini at positive time for the differentiated rough response on
a compact rectangle of translated centers. -/
theorem integral_spatial_rectangle_jet {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) (k : ℕ) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (h z d : ℝ) :
    (∫ p : KatoPlane, w p * (∫ u in centeredInterval d, ∫ v in centeredInterval d,
      signedMehlerJetPositive ωx ωy k t (h,z+u-v) p)) =
    ∫ u in centeredInterval d, ∫ v in centeredInterval d, ∫ p : KatoPlane,
      signedMehlerJetPositive ωx ωy k t (h,z+u-v) p * w p := by
  let I := centeredInterval d
  let μ := (volume : Measure ℝ).restrict I
  let ρ := μ.prod μ
  have hIC : IsCompact I := isCompact_Icc
  let : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact hIC.measure_lt_top⟩
  let J (uv : ℝ × ℝ) (p : KatoPlane) :=
    signedMehlerJetPositive ωx ωy k t (rectangleCenters h z uv) p
  let F (uv : ℝ × ℝ) (p : KatoPlane) := J uv p * w p
  obtain ⟨B, hB⟩ := rectangleCenters_hasCompactBounds h z d
  have hmem : ∀ᵐ uv ∂ρ, ‖rectangleCenters h z uv‖ ≤ B := by
    change ∀ᵐ uv ∂μ.prod μ, ‖rectangleCenters h z uv‖ ≤ B
    dsimp [μ]
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono hB
  have hInt : Integrable (Function.uncurry F) (ρ.prod volume) :=
    integrable_signedMehlerJet_compact_parameters ρ hx hy ht k hw hKato _
      (rectangleCenters_continuous h z).measurable B hmem
  have hcont (p : KatoPlane) : Continuous (fun uv => J uv p) := by
    have hC := continuousOn_signedMehlerJet hx hy k
    have hMap : Continuous (fun uv : ℝ × ℝ => ((t,rectangleCenters h z uv),p)) :=
      (continuous_const.prodMk (rectangleCenters_continuous h z)).prodMk continuous_const
    have hR : Set.MapsTo (fun uv : ℝ × ℝ => ((t,rectangleCenters h z uv),p))
        Set.univ {x : (ℝ × KatoPlane) × KatoPlane | 0 < x.1.1} := fun _ _ => ht
    have hc := continuousOn_univ.mp (hC.comp hMap.continuousOn hR)
    simpa only [J, signedMehlerJetPositive, ite_eq_left ht, Function.comp_def] using hc
  have hJ (p : KatoPlane) : (∫ uv : ℝ × ℝ, J uv p ∂ρ) =
      ∫ u in I, ∫ v in I, J (u,v) p :=
    integral_prod _ (integrableOn_rectangle_of_continuous (hcont p))
  have hLeft : (∫ p, w p * ∫ u in I, ∫ v in I, J (u,v) p) =
      ∫ p, ∫ uv : ℝ × ℝ, F uv p ∂ρ := by
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    change w p * (∫ u in I, ∫ v in I, J (u,v) p) = ∫ uv, F uv p ∂ρ
    rw [← hJ p]
    unfold F
    rw [integral_mul_const, mul_comm]
  change (∫ p, w p * ∫ u in I, ∫ v in I, J (u,v) p) =
      ∫ u in I, ∫ v in I, ∫ p, F (u,v) p
  rw [hLeft, ← integral_integral_swap hInt]
  exact integral_prod _ hInt.integral_prod_left

/-- The full rough response commutes with the finite rectangle integral,
using the uniform Kato short-time bound and the exponential long-time tail. -/
theorem integral_time_rectangle_response {ωx ωy δ : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (hδ : 0 < δ) (k : ℕ) (hk : 2 ≤ k) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (h z d : ℝ) :
    (∫ t in Ioi (0 : ℝ), ∫ u in centeredInterval d, ∫ v in centeredInterval d,
      roughMehlerTimeIntegrand ωx ωy δ k w t (h,z+u-v)) =
    ∫ u in centeredInterval d, ∫ v in centeredInterval d,
      roughMehlerResponse ωx ωy δ k w (h,z+u-v) := by
  let I := centeredInterval d
  let μ := (volume : Measure ℝ).restrict I
  let ρ := μ.prod μ
  let K := rectangleCenters h z '' (I ×ˢ I)
  have hI : IsCompact I := isCompact_Icc
  let : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact hI.measure_lt_top⟩
  have hK : IsCompact K := (hI.prod hI).image (rectangleCenters_continuous h z)
  have hKmem : ∀ᵐ uv ∂ρ, rectangleCenters h z uv ∈ K := by
    change ∀ᵐ uv ∂μ.prod μ, rectangleCenters h z uv ∈ K
    dsimp [μ]
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono
      fun uv huv => mem_image_of_mem _ huv
  have hi := integrable_roughMehlerTimeIntegrand_compact_parameters ρ hx hy hδ k hk hw hKato _
    (rectangleCenters_continuous h z).measurable hK hKmem
  let J (uv : ℝ × ℝ) (t : ℝ) :=
    roughMehlerTimeIntegrand ωx ωy δ k w t (rectangleCenters h z uv)
  have hrows : (fun t => ∫ u in I, ∫ v in I, J (u,v) t) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] fun t => ∫ uv, J uv t ∂ρ := by
    filter_upwards [hi.prod_left_ae] with t ht
    exact (integral_prod (fun uv => J uv t) ht).symm
  change (∫ t in Ioi (0 : ℝ), ∫ u in I, ∫ v in I, J (u,v) t) =
      ∫ u in I, ∫ v in I, ∫ t in Ioi (0 : ℝ), J (u,v) t
  rw [integral_congr_ae hrows, ← integral_integral_swap hi]
  exact integral_prod _ hi.integral_prod_left

end

end C187.PassB
