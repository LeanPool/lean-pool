/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment

import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry
import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
import LeanPool.KPZDirectedLandscape.Brownian.Reflect.Terminal
import LeanPool.KPZDirectedLandscape.Brownian.Tilt.Window
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The exact finite-window lower hitting law for diffusion two. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

private abbrev WindowPath (T : ℝ≥0) := C(Icc (0 : ℝ) (T : ℝ), ℝ)

private def windowLowerHit (T : ℝ≥0) (u : ℝ) : Set (WindowPath T) :=
  {g | ∃ t, g t ≤ -u}

private theorem measurableSet_windowLowerHit (T : ℝ≥0) (u : ℝ) :
    MeasurableSet (windowLowerHit T u) := by
  let S : Set (WindowPath T × Icc (0 : ℝ) (T : ℝ)) := {p | p.1 p.2 ≤ -u}
  have hS : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have : CompactSpace (Icc (0 : ℝ) (T : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have h : Prod.fst '' S = windowLowerHit T u := by
    ext g
    constructor
    · rintro ⟨⟨_, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(g, t), ht, rfl⟩
  rw [← h]
  exact (isClosedMap_fst_of_compactSpace _ hS).measurableSet

private theorem map_hitEndpoint {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (s : ℝ) {T : ℝ≥0} :
    (W : Measure C(ℝ, ℝ)).map (fun f => f (s + T) - f s) =
      gaussianReal (m * T) (2 * T) := by
  have h := (hasLaw_increment hW s (s + T)).map_eq
  have he : s + (T : ℝ) - s = T := by ring
  simpa only [he, abs_of_nonneg (show (0 : ℝ) ≤ T from T.property), Real.toNNReal_coe] using h

private theorem lowerHit_reflect {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u)
    {A : Set ℝ} (hA : MeasurableSet A) (hle : A ⊆ Ioi (-u)) :
    (W : Measure C(ℝ, ℝ))
      ((window s T ⁻¹' windowLowerHit T u) ∩ ((fun f : C(ℝ, ℝ) => f (s + T) - f s) ⁻¹' A)) =
    (W : Measure C(ℝ, ℝ)) ((fun f : C(ℝ, ℝ) => -2 * u - (f (s + T) - f s)) ⁻¹' A) := by
  let X : C(ℝ, ℝ) → ℝ := fun f => f (s + T) - f s
  let N : C(ℝ, ℝ) → C(ℝ, ℝ) := fun f => -f
  let B : Set ℝ := Neg.neg ⁻¹' A
  have hX : Measurable X := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hB : MeasurableSet B := hA.preimage measurable_neg
  have hBu : B ⊆ Iio u := fun x hx => by
    have hh : -u < -x := hle hx
    change x < u
    linarith
  have hW₀ : is_two_sided_brownian 2 0 W := hW
  have hN := hasLaw_neg hW₀ (V := W) (by simpa only [neg_zero] using hW₀)
  have h₁ : N ⁻¹' (upperHit s T u ∩ X ⁻¹' B) =
      (window s T ⁻¹' windowLowerHit T u) ∩ X ⁻¹' A := by
    ext f
    have hneg : ∀ t : ℝ, (-f) (s + t) - (-f) s = -(f (s + t) - f s) := by
      intro t
      simp only [ContinuousMap.neg_apply, neg_sub_neg, neg_sub]
    change ((∃ t ∈ Icc (0 : ℝ) (T : ℝ), u ≤ (-f) (s + t) - (-f) s) ∧
        -((-f) (s + T) - (-f) s) ∈ A) ↔
      (∃ t : Icc (0 : ℝ) (T : ℝ), f (s + t) - f s ≤ -u) ∧ X f ∈ A
    simp only [hneg, neg_neg, X]
    constructor
    · rintro ⟨⟨t, ht, h⟩, hA'⟩
      exact ⟨⟨⟨t, ht⟩, by linarith⟩, hA'⟩
    · rintro ⟨⟨⟨t, ht⟩, h⟩, hA'⟩
      exact ⟨⟨t, ht, by change f (s + t) - f s ≤ -u at h; linarith⟩, hA'⟩
  have h₂ : N ⁻¹' ((fun f => 2 * u - X f) ⁻¹' B) =
      (fun f => -2 * u - X f) ⁻¹' A := by
    ext f
    change -(2 * u - ((-f) (s + T) - (-f) s)) ∈ A ↔ (-2 * u - X f) ∈ A
    simp only [ContinuousMap.neg_apply, X]
    ring_nf
  have hm₂ : Measurable (fun f => 2 * u - X f) := measurable_const.sub hX
  calc
    _ = ((W : Measure C(ℝ, ℝ)).map N) (upperHit s T u ∩ X ⁻¹' B) := by
      rw [Measure.map_apply (by fun_prop : Measurable N)
        ((measurableSet_upperHit _ _ _).inter (hB.preimage hX)), h₁]
    _ = ((W : Measure C(ℝ, ℝ)).map N) ((fun f => 2 * u - X f) ⁻¹' B) := by
      rw [hN.map_eq]
      exact measure_upperHit_terminal_eq_reflect hW s hT hu hB hBu
    _ = _ := by
      rw [Measure.map_apply (by fun_prop : Measurable N)
        (hB.preimage hm₂), h₂]

private noncomputable def hitTilt (m : ℝ) (T : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (m / 2 * x - m ^ 2 * T / 4))

private theorem measurable_hitTilt (m : ℝ) (T : ℝ≥0) : Measurable (hitTilt m T) := by
  unfold hitTilt
  fun_prop

private theorem hit_reflected_pdf (m u : ℝ) {T : ℝ≥0} (hT : 0 < T) (x : ℝ) :
    gaussianPDF 0 (2 * T) x * hitTilt m T (-2 * u - x) =
      ENNReal.ofReal (Real.exp (-(m * u))) * gaussianPDF (-m * T) (2 * T) x := by
  simp only [gaussianPDF, hitTilt]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_mul, NNReal.coe_ofNat, sub_zero]
  have he : -(x ^ 2) / (2 * (2 * (T : ℝ))) + (m / 2 * (-2 * u - x) - m ^ 2 * T / 4) =
      -(m * u) + (-(x - -m * T) ^ 2 / (2 * (2 * (T : ℝ)))) := by
    have hT' : (T : ℝ) ≠ 0 := (show (0 : ℝ) < T from hT).ne'
    field_simp
    ring
  rw [mul_assoc, ← Real.exp_add, he, Real.exp_add]
  ring

private theorem hit_reflected_integral (m u : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    (∫⁻ x in Iio (-u), hitTilt m T (-2 * u - x) ∂gaussianReal 0 (2 * T)) =
      ENNReal.ofReal (Real.exp (-(m * u))) * gaussianReal (-m * T) (2 * T) (Iio (-u)) := by
  have hv : (2 * T : ℝ≥0) ≠ 0 := mul_ne_zero (by norm_num) hT.ne'
  rw [gaussianReal_of_var_ne_zero _ hv,
    setLIntegral_withDensity_eq_setLIntegral_mul (μ := volume) _ _ measurableSet_Iio]
  · simp only [Pi.mul_apply, hit_reflected_pdf m u hT]
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), ← gaussianReal_apply _ hv]
  · exact measurable_gaussianPDF _ _
  · exact (measurable_hitTilt _ _).comp (measurable_const.sub measurable_id)

theorem measure_hits_lower_by_eq {W : PathLaw} {m : ℝ}
    (hW : is_two_sided_brownian 2 m W) (s : ℝ) {T : ℝ≥0} (hT : 0 < T)
    {u : ℝ} (hu : 0 < u) :
    (W : Measure C(ℝ, ℝ)) {f | ∃ t ∈ Icc (0 : ℝ) (T : ℝ), f (s + t) - f s ≤ -u} =
      gaussianReal (m * T) (2 * T) (Iic (-u)) +
        ENNReal.ofReal (Real.exp (-(m * u))) * gaussianReal (-m * T) (2 * T) (Iio (-u)) := by
  let V := brownianLaw 2 0
  have hV : is_two_sided_wiener₂ V := is_two_sided_brownian_brownianLaw 2 0
  let e : Icc (0 : ℝ) (T : ℝ) := ⟨T, T.property, le_rfl⟩
  let E : WindowPath T → ℝ := fun g => g e
  let X : C(ℝ, ℝ) → ℝ := fun f => f (s + T) - f s
  let H := windowLowerHit T u
  let S := H ∩ E ⁻¹' Ioi (-u)
  let R : ℝ → ℝ := fun x => -2 * u - x
  let ν := (V : Measure C(ℝ, ℝ)).map (window s T)
  have hE : Measurable E := ContinuousMap.measurable_eval e
  have hX : Measurable X := hE.comp (measurable_window s T)
  have hR : Measurable R := measurable_const.sub measurable_id
  have hH : MeasurableSet H := measurableSet_windowLowerHit T u
  have hS : MeasurableSet S := hH.inter (measurableSet_Ioi.preimage hE)
  have hdecomp : H = E ⁻¹' Iic (-u) ∪ S := by
    ext g
    constructor
    · intro hg
      exact (le_or_gt (E g) (-u)).elim Or.inl (fun h => Or.inr ⟨hg, h⟩)
    · rintro (hg | hg)
      · exact ⟨e, hg⟩
      · exact hg.1
  have hdisj : Disjoint (E ⁻¹' Iic (-u)) S :=
    disjoint_left.2 fun _ h₁ h₂ => (not_lt_of_ge h₁) h₂.2
  have hmass : (ν.restrict S).map E = ((gaussianReal 0 (2 * T)).restrict (Iio (-u))).map R := by
    ext A hA
    rw [Measure.map_apply hE hA, Measure.restrict_apply (hA.preimage hE),
      Measure.map_apply (measurable_window s T) ((hA.preimage hE).inter hS),
      Measure.map_apply hR hA, Measure.restrict_apply (hA.preimage hR)]
    let B := A ∩ Ioi (-u)
    have hB : MeasurableSet B := hA.inter measurableSet_Ioi
    have hleft : window s T ⁻¹' (E ⁻¹' A ∩ S) = (window s T ⁻¹' H) ∩ X ⁻¹' B := by
      ext f
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    have hright : R ⁻¹' A ∩ Iio (-u) = R ⁻¹' B := by
      ext x
      change (_ ∈ A ∧ x < -u) ↔ (_ ∈ A ∧ -u < -2 * u - x)
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    rw [hleft, hright, lowerHit_reflect hV s hT hu hB inter_subset_right]
    have hG := map_hitEndpoint hV s (T := T)
    rw [zero_mul] at hG
    rw [← hG, Measure.map_apply hX (hB.preimage hR)]
    rfl
  have hhit : {f : C(ℝ, ℝ) | ∃ t ∈ Icc (0 : ℝ) (T : ℝ), f (s + t) - f s ≤ -u} =
      window s T ⁻¹' H := by
    ext f
    change (∃ t ∈ Icc (0 : ℝ) (T : ℝ), f (s + t) - f s ≤ -u) ↔
      ∃ t : Icc (0 : ℝ) (T : ℝ), f (s + t) - f s ≤ -u
    exact ⟨fun ⟨t, ht, hu'⟩ => ⟨⟨t, ht⟩, hu'⟩, fun ⟨t, hu'⟩ => ⟨t, t.property, hu'⟩⟩
  rw [hhit]
  rw [← Measure.map_apply (measurable_window s T) hH, hdecomp,
    measure_union hdisj hS, Measure.map_apply (measurable_window s T) (measurableSet_Iic.preimage
      hE)]
  change (W : Measure C(ℝ, ℝ)) (X ⁻¹' Iic (-u)) +
    ((W : Measure C(ℝ, ℝ)).map (window s T)) S = _
  rw [← Measure.map_apply hX measurableSet_Iic, map_hitEndpoint hW s]
  congr 1
  rw [map_window_eq_withDensity hV hW s T]
  change (ν.withDensity (hitTilt m T ∘ E)) S = _
  rw [withDensity_apply _ hS]
  change (∫⁻ g in S, hitTilt m T (E g) ∂ν) = _
  rw [← lintegral_map (μ := ν.restrict S) (measurable_hitTilt m T) hE, hmass,
    lintegral_map (measurable_hitTilt m T) hR]
  exact hit_reflected_integral m u hT

end KPZDirectedLandscape.Brownian
