/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeLawInterface
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetTerminalShift
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetReflectionLaw

/-! # Continuum dyadic stationary symmetries -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The raw-field correction in DOV `L:land-props` is affine in the endpoints. -/
theorem dyadic_shear_correction (c t s x y : ℝ) (hts : t < s) :
    ((x - y - (s - t) * c) ^ 2 - (x - y) ^ 2) / (s - t) =
      2 * c * (y - x) + c ^ 2 * (s - t) := by
  have h : s - t ≠ 0 := ne_of_gt (sub_pos.mpr hts)
  field_simp
  ring

/-- The shear correction in DOV `L:land-props` is additive across a seam. -/
theorem dyadic_shear_correction_add (c t r s x z y : ℝ) :
    (2 * c * (z - x) + c ^ 2 * (r - t)) +
      (2 * c * (y - z) + c ^ 2 * (s - r)) =
        2 * c * (y - x) + c ^ 2 * (s - t) := by
  ring

/-- Adding the parabola cancels the shear correction in DOV `E:stat-landscape`. -/
theorem dyadic_shear_stationary_cancellation (c t s x y : ℝ) (hts : t < s) :
    (2 * c * (y - x) + c ^ 2 * (s - t)) + (x - y) ^ 2 / (s - t) =
      ((x + c * t) - (y + c * s)) ^ 2 / (s - t) := by
  have h : s - t ≠ 0 := ne_of_gt (sub_pos.mpr hts)
  field_simp
  ring

/-- The raw dyadic field under the shear of DOV `L:land-props`. -/
noncomputable def dyadicShear (c : ℝ) (f : DyadicLandscape) : DyadicLandscape :=
  fun I =>
    (f I).comp ⟨fun p => (p.1 + c * I.val.1.val, p.2 + c * I.val.2.val), by fun_prop⟩ +
      ⟨fun p => 2 * c * (p.2 - p.1) + c ^ 2 * (I.val.2.val - I.val.1.val), by fun_prop⟩

/-- The whole-field shear in DOV `L:land-props` is measurable. -/
theorem measurable_dyadicShear (c : ℝ) : Measurable (dyadicShear c) := by
  apply measurable_pi_iff.mpr
  intro I
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  change Measurable (fun f : DyadicLandscape =>
    f I (p.1 + c * I.val.1.val, p.2 + c * I.val.2.val) +
      (2 * c * (p.2 - p.1) + c ^ 2 * (I.val.2.val - I.val.1.val)))
  exact ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply I)).add measurable_const

private theorem dyadicShear_apply (c : ℝ) (f : DyadicLandscape) (I : DyadicInterval)
    (x y : ℝ) :
    dyadicShear c f I (x, y) =
      f I (x + c * I.val.1.val, y + c * I.val.2.val) +
        (2 * c * (y - x) + c ^ 2 * (I.val.2.val - I.val.1.val)) := rfl

/-- The stationary version of `dyadicShear` is the uncorrected coordinate
shift, by `dyadic_shear_stationary_cancellation` (DOV `E:stat-landscape`). -/
theorem dyadicShear_stationary (c : ℝ) (f : DyadicLandscape)
    (I : DyadicInterval) (x y : ℝ) :
    dyadicShear c f I (x, y) + (x - y) ^ 2 / (I.val.2.val - I.val.1.val) =
      f I (x + c * I.val.1.val, y + c * I.val.2.val) +
        ((x + c * I.val.1.val) - (y + c * I.val.2.val)) ^ 2 /
          (I.val.2.val - I.val.1.val) := by
  have hc := dyadic_shear_stationary_cancellation c I.val.1.val I.val.2.val x y I.property
  simp only [dyadicShear_apply]
  linarith only [hc]

/-- The shear transports the attained metric composition of DOV
`D:directed-landscape`, using the shifted seam `z + c * r`. -/
theorem dyadicShear_metric (c : ℝ) (f : DyadicLandscape)
    (hf : ∀ (t r s : DyadicClock) (x y : ℝ)
      (htr : t.val < r.val) (hrs : r.val < s.val),
      (∀ z : ℝ, f ⟨(t, r), htr⟩ (x, z) + f ⟨(r, s), hrs⟩ (z, y) ≤
        f ⟨(t, s), htr.trans hrs⟩ (x, y)) ∧
      ∃ z : ℝ, f ⟨(t, r), htr⟩ (x, z) + f ⟨(r, s), hrs⟩ (z, y) =
        f ⟨(t, s), htr.trans hrs⟩ (x, y)) :
    ∀ (t r s : DyadicClock) (x y : ℝ)
      (htr : t.val < r.val) (hrs : r.val < s.val),
      (∀ z : ℝ, dyadicShear c f ⟨(t, r), htr⟩ (x, z) +
        dyadicShear c f ⟨(r, s), hrs⟩ (z, y) ≤
        dyadicShear c f ⟨(t, s), htr.trans hrs⟩ (x, y)) ∧
      ∃ z : ℝ, dyadicShear c f ⟨(t, r), htr⟩ (x, z) +
        dyadicShear c f ⟨(r, s), hrs⟩ (z, y) =
        dyadicShear c f ⟨(t, s), htr.trans hrs⟩ (x, y) := by
  intro t r s x y htr hrs
  obtain ⟨hle, z, hz⟩ := hf t r s (x + c * t.val) (y + c * s.val) htr hrs
  constructor
  · intro w
    have hw := hle (w + c * r.val)
    have hc := dyadic_shear_correction_add c t.val r.val s.val x w y
    simp only [dyadicShear_apply]
    linarith only [hw, hc]
  · refine ⟨z - c * r.val, ?_⟩
    have hc := dyadic_shear_correction_add c t.val r.val s.val x (z - c * r.val) y
    simp only [dyadicShear_apply, sub_add_cancel]
    linarith only [hz, hc]

private theorem measurable_scaleSheet (d : ℝ) (hd : 0 < d) :
    Measurable (continuumLandscapeScaleSheet d hd) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  change Measurable (fun f : C(ℝ × ℝ, ℝ) =>
    d ^ ((1 : ℝ) / 3) * f (p.1 * d ^ (-(2 : ℝ) / 3), p.2 * d ^ (-(2 : ℝ) / 3)))
  exact measurable_const.mul (ContinuousMap.measurable_eval _)

private theorem scaleSheet_congr {d e : ℝ} (hd : 0 < d) (he : 0 < e) (h : d = e) :
    continuumLandscapeScaleSheet d hd = continuumLandscapeScaleSheet e he := by
  subst e
  rfl

/-- Independent shifts of the spatial coordinates of a duration-`d` sheet,
with the parabolic correction from DOV `L:airy-facts` and `E:stat-landscape`. -/
noncomputable def landscapeSheetShift (d : ℝ) (_hd : 0 < d) (α β : ℝ)
    (f : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  ⟨fun p => f (p.1 + α, p.2 + β) +
    (2 * (p.2 - p.1) * (β - α) + (β - α) ^ 2) / d, by fun_prop⟩

private theorem measurable_landscapeSheetShift (d : ℝ) (hd : 0 < d) (α β : ℝ) :
    Measurable (landscapeSheetShift d hd α β) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact (ContinuousMap.measurable_eval _).add measurable_const

private theorem terminalShift_unit_apply (δ : ℝ) (f : C(ℝ × ℝ, ℝ)) (x y : ℝ) :
    terminalShiftFiniteField 1 1 δ f (x, y) =
      f (x, y + δ) + 2 * δ * (y - x) + δ ^ 2 := by
  simp only [terminalShiftFiniteField, ContinuousMap.coe_mk, one_mul]
  ring

private theorem landscapeSheetShift_scale (d : ℝ) (hd : 0 < d) (α β : ℝ) :
    landscapeSheetShift d hd α β ∘ continuumLandscapeScaleSheet d hd =
      continuumLandscapeScaleSheet d hd ∘
        terminalShiftFiniteField 1 1 ((β - α) / d ^ ((2 : ℝ) / 3)) ∘
        airySheetDiagonalShift (α / d ^ ((2 : ℝ) / 3)) := by
  let k : ℝ := d ^ (-(2 : ℝ) / 3)
  have hk : (d ^ ((2 : ℝ) / 3))⁻¹ = k := by
    dsimp [k]
    rw [show -(2 : ℝ) / 3 = -(2 / 3 : ℝ) by ring, Real.rpow_neg hd.le]
  have hscale : d ^ ((1 : ℝ) / 3) * k ^ 2 = d⁻¹ := by
    dsimp [k]
    rw [pow_two, ← Real.rpow_add hd, ← Real.rpow_add hd,
      show (1 : ℝ) / 3 + (-(2 : ℝ) / 3 + -(2 : ℝ) / 3) = -1 by ring,
      Real.rpow_neg_one]
  funext f
  apply ContinuousMap.ext
  rintro ⟨x, y⟩
  -- Conjugate both shifts by the spatial dilation.
  simp only [Function.comp_apply, landscapeSheetShift, continuumLandscapeScaleSheet,
    ContinuousMap.coe_mk, smul_apply, ContinuousMap.comp_apply, smul_eq_mul,
    terminalShift_unit_apply, airySheetDiagonalShift,
    div_eq_mul_inv α, div_eq_mul_inv (β - α),
    div_eq_mul_inv (2 * (y - x) * (β - α) + (β - α) ^ 2) d, hk]
  change d ^ ((1 : ℝ) / 3) * f ((x + α) * k, (y + β) * k) +
      (2 * (y - x) * (β - α) + (β - α) ^ 2) * d⁻¹ =
    d ^ ((1 : ℝ) / 3) * (f (x * k + α * k, y * k + (β - α) * k + α * k) +
      2 * ((β - α) * k) * (y * k - x * k) + ((β - α) * k) ^ 2)
  rw [show (x + α) * k = x * k + α * k by ring,
    show (y + β) * k = y * k + (β - α) * k + α * k by ring]
  -- The vertical dilation multiplies the unit correction by `d^(1/3)`.
  rw [← hscale]
  ring

/-- The scaled whole-sheet law inherits independent coordinate shifts with
parabolic correction from `preliminaryAirySheet_limit_diagonal_stationary`
and `preliminaryAirySheet_terminal_shift_limit` (DOV `L:airy-facts`). -/
theorem landscapeSheetShift_scaled_law (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (hterm : ∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure)
    (d : ℝ) (hd : 0 < d) (α β : ℝ) :
    (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).map
      (landscapeSheetShift d hd α β) = σ.toMeasure.map (continuumLandscapeScaleSheet d hd) := by
  have hs := measurable_scaleSheet d hd
  have hD := measurable_airySheet_diagonalShift (α / d ^ ((2 : ℝ) / 3))
  have hT := (continuous_terminalShiftFiniteField 1 1
    ((β - α) / d ^ ((2 : ℝ) / 3))).measurable
  -- Apply the two unit-law identities in the order of the conjugated shifts.
  rw [Measure.map_map (measurable_landscapeSheetShift d hd α β) hs,
    landscapeSheetShift_scale d hd α β, ← Measure.map_map hs (hT.comp hD),
    ← Measure.map_map hT hD, hdiag, hterm]

private theorem dyadicShear_sheet (c : ℝ) (f : DyadicLandscape) (I : DyadicInterval) :
    dyadicShear c f I =
      landscapeSheetShift (I.val.2.val - I.val.1.val) (sub_pos.mpr I.property)
        (c * I.val.1.val) (c * I.val.2.val) (f I) := by
  apply ContinuousMap.ext
  rintro ⟨x, y⟩
  have hd : I.val.2.val - I.val.1.val ≠ 0 := ne_of_gt (sub_pos.mpr I.property)
  -- The two endpoint shifts differ by slope times duration.
  have hδ : c * I.val.2.val - c * I.val.1.val = c * (I.val.2.val - I.val.1.val) := by ring
  rw [dyadicShear_apply]
  dsimp [landscapeSheetShift]
  rw [hδ]
  field_simp

private theorem dyadicShear_inverse (c : ℝ) (f : DyadicLandscape) :
    dyadicShear (-c) (dyadicShear c f) = f := by
  funext I
  apply ContinuousMap.ext
  rintro ⟨x, y⟩
  simp only [dyadicShear_apply]
  rw [show x + -c * I.val.1.val + c * I.val.1.val = x by ring,
    show y + -c * I.val.2.val + c * I.val.2.val = y by ring]
  ring

private noncomputable def dyadicShearEquiv (c : ℝ) : DyadicLandscape ≃ᵐ DyadicLandscape where
  toFun := dyadicShear c
  invFun := dyadicShear (-c)
  left_inv := dyadicShear_inverse c
  right_inv := fun f => by simpa only [neg_neg] using dyadicShear_inverse (-c) f
  measurable_toFun := measurable_dyadicShear c
  measurable_invFun := measurable_dyadicShear (-c)

private theorem dyadicLaw_map
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} {P : ProbabilityMeasure DyadicLandscape}
    (hP : IsDyadicLandscapeLaw σ P) (F : DyadicLandscape ≃ᵐ DyadicLandscape)
    (e : DyadicInterval ≃ DyadicInterval)
    (S : DyadicInterval → C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
    (hS : ∀ I, Measurable (S I))
    (hF : ∀ f I, F f I = S (e I) (f (e I)))
    (hmarg : ∀ I,
      (σ.toMeasure.map (continuumLandscapeScaleSheet
        ((e I).val.2.val - (e I).val.1.val) (sub_pos.mpr (e I).property))).map (S (e I)) =
      σ.toMeasure.map (continuumLandscapeScaleSheet
        (I.val.2.val - I.val.1.val) (sub_pos.mpr I.property)))
    (hsep : ∀ I J : DyadicInterval, I.val.2.val ≤ J.val.1.val ∨ J.val.2.val ≤ I.val.1.val →
      (e I).val.2.val ≤ (e J).val.1.val ∨ (e J).val.2.val ≤ (e I).val.1.val)
    (hmetric : ∀ f : DyadicLandscape,
      (∀ (t r s : DyadicClock) (x y : ℝ) (htr : t.val < r.val) (hrs : r.val < s.val),
        (∀ z : ℝ, f ⟨(t, r), htr⟩ (x, z) + f ⟨(r, s), hrs⟩ (z, y) ≤
          f ⟨(t, s), htr.trans hrs⟩ (x, y)) ∧
        ∃ z : ℝ, f ⟨(t, r), htr⟩ (x, z) + f ⟨(r, s), hrs⟩ (z, y) =
          f ⟨(t, s), htr.trans hrs⟩ (x, y)) →
      ∀ (t r s : DyadicClock) (x y : ℝ) (htr : t.val < r.val) (hrs : r.val < s.val),
        (∀ z : ℝ, F f ⟨(t, r), htr⟩ (x, z) + F f ⟨(r, s), hrs⟩ (z, y) ≤
          F f ⟨(t, s), htr.trans hrs⟩ (x, y)) ∧
        ∃ z : ℝ, F f ⟨(t, r), htr⟩ (x, z) + F f ⟨(r, s), hrs⟩ (z, y) =
          F f ⟨(t, s), htr.trans hrs⟩ (x, y)) :
    IsDyadicLandscapeLaw σ (P.map F) := by
  obtain ⟨hPsheet, hPind, hPmetric⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · -- The marginal comes from the old interval and its whole-sheet map.
    intro I
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply I) F.measurable]
    change P.toMeasure.map (fun f => F f I) = _
    simp_rw [hF]
    change P.toMeasure.map (S (e I) ∘ fun f : DyadicLandscape => f (e I)) = _
    rw [← Measure.map_map (hS (e I)) (measurable_pi_apply (e I)), hPsheet]
    exact hmarg I
  · -- Reindex the disjoint open intervals and compose their independent readouts.
    intro k I hI
    have hind := hPind k (fun i => e (I i)) (fun i j hij => hsep _ _ (hI i j hij))
    have hcomp := hind.comp (fun i => S (e (I i))) (fun i => hS (e (I i)))
    have hcomp' : iIndepFun (fun i f => F f (I i)) P.toMeasure := by
      simpa only [Function.comp_def, hF] using hcomp
    rw [ProbabilityMeasure.toMeasure_map, iIndepFun_iff_measure_inter_preimage_eq_mul]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hcomp'
    intro s sets hs
    simp only [F.map_apply, Set.preimage_iInter, ← Set.preimage_comp]
    exact hcomp' s hs
  · -- Transport the one almost-sure event for universal attained composition.
    rw [ProbabilityMeasure.toMeasure_map, ← F.map_ae]
    exact hPmetric.mono hmetric

/-- Arbitrary real shear preserves the whole dyadic law in DOV `L:land-props`,
using the unit laws from `preliminaryAirySheet_limit_diagonal_stationary` and
`preliminaryAirySheet_terminal_shift_limit`. -/
theorem dyadicShear_law (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (huniq : ∀ Q : ProbabilityMeasure DyadicLandscape, IsDyadicLandscapeLaw σ Q → Q = P)
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (hterm : ∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure)
    (c : ℝ) : P.map (dyadicShear c) = P := by
  apply huniq
  -- The interval permutation is the identity for shear.
  exact dyadicLaw_map hP (dyadicShearEquiv c) (Equiv.refl _)
    (fun I => landscapeSheetShift (I.val.2.val - I.val.1.val) (sub_pos.mpr I.property)
      (c * I.val.1.val) (c * I.val.2.val))
    (fun _ => measurable_landscapeSheetShift _ _ _ _) (dyadicShear_sheet c)
    (fun _ => landscapeSheetShift_scaled_law σ hdiag hterm _ _ _ _)
    (fun _ _ h => h) (dyadicShear_metric c)

/-- The diagonal law of `preliminaryAirySheet_limit_diagonal_stationary`
is preserved by duration scaling (DOV `D:directed-landscape`). -/
theorem landscapeSheet_diagonal_scaled_law (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (d : ℝ) (hd : 0 < d) (a : ℝ) :
    (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).map (airySheetDiagonalShift a) =
      σ.toMeasure.map (continuumLandscapeScaleSheet d hd) := by
  -- Scaling converts the displacement to unit-sheet coordinates.
  let b := a * d ^ (-(2 : ℝ) / 3)
  have hcomm : airySheetDiagonalShift a ∘ continuumLandscapeScaleSheet d hd =
      continuumLandscapeScaleSheet d hd ∘ airySheetDiagonalShift b := by
    funext f
    apply ContinuousMap.ext
    rintro ⟨x, y⟩
    simp only [Function.comp_apply, airySheetDiagonalShift, continuumLandscapeScaleSheet,
      ContinuousMap.comp_apply, smul_apply, ContinuousMap.coe_mk, b, add_mul]
  have hs := measurable_scaleSheet d hd
  rw [Measure.map_map (measurable_airySheet_diagonalShift a) hs, hcomm,
    ← Measure.map_map hs (measurable_airySheet_diagonalShift b), hdiag]

/-- The whole-sheet law of `preliminaryAirySheet_reflection_limit` is
preserved by duration scaling (DOV `L:airy-facts`). -/
theorem landscapeSheet_reflection_scaled_law (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure)
    (d : ℝ) (hd : 0 < d) :
    (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).map airySheetReflection =
      σ.toMeasure.map (continuumLandscapeScaleSheet d hd) := by
  -- Negating and exchanging the spatial coordinates commutes with dilation.
  have hcomm : airySheetReflection ∘ continuumLandscapeScaleSheet d hd =
      continuumLandscapeScaleSheet d hd ∘ airySheetReflection := by
    funext f
    apply ContinuousMap.ext
    rintro ⟨x, y⟩
    simp only [Function.comp_apply, airySheetReflection, continuumLandscapeScaleSheet,
      ContinuousMap.comp_apply, smul_apply, ContinuousMap.coe_mk, neg_mul]
  have hs := measurable_scaleSheet d hd
  have hr := continuous_airySheetReflection.measurable
  rw [Measure.map_map hr hs, hcomm, ← Measure.map_map hs hr, hreflect]

/-- Addition on the dyadic clock of DOV `L:landscape-S`. -/
noncomputable def dyadicClockAdd (t a : DyadicClock) : DyadicClock := ⟨t.val + a.val, by
  obtain ⟨k, hk⟩ := finite_common_dyadicClockLevel {t, a}
  obtain ⟨i, hi⟩ := hk t (Finset.mem_insert_self _ _)
  obtain ⟨j, hj⟩ := hk a (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact ⟨k, i + j, by rw [mul_add, hi, hj, Int.cast_add]⟩⟩

/-- Negation on the dyadic clock of DOV `L:landscape-S`. -/
def dyadicClockNeg (t : DyadicClock) : DyadicClock := ⟨-t.val, by
  obtain ⟨k, i, hi⟩ := t.property
  exact ⟨k, -i, by rw [mul_neg, hi, Int.cast_neg]⟩⟩

/-- Translation of both endpoints permutes the intervals of DOV `L:landscape-S`. -/
noncomputable def dyadicTimeShiftInterval (a : DyadicClock) : DyadicInterval ≃ DyadicInterval where
  toFun I := ⟨(dyadicClockAdd I.val.1 a, dyadicClockAdd I.val.2 a), add_lt_add_left I.property _⟩
  invFun I := ⟨(dyadicClockAdd I.val.1 (dyadicClockNeg a),
    dyadicClockAdd I.val.2 (dyadicClockNeg a)), add_lt_add_left I.property _⟩
  left_inv I := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> exact add_neg_cancel_right _ _
  right_inv I := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> exact neg_add_cancel_right _ _

/-- Negating and exchanging endpoints permutes the intervals of DOV `L:landscape-S`. -/
def dyadicFlipInterval : DyadicInterval ≃ DyadicInterval where
  toFun I := ⟨(dyadicClockNeg I.val.2, dyadicClockNeg I.val.1), neg_lt_neg I.property⟩
  invFun I := ⟨(dyadicClockNeg I.val.2, dyadicClockNeg I.val.1), neg_lt_neg I.property⟩
  left_inv I := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> exact neg_neg _
  right_inv I := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> exact neg_neg _

private theorem dyadicTimeShift_duration (a : DyadicClock) (I : DyadicInterval) :
    (dyadicTimeShiftInterval a I).val.2.val - (dyadicTimeShiftInterval a I).val.1.val =
      I.val.2.val - I.val.1.val := by
  change I.val.2.val + a.val - (I.val.1.val + a.val) = _
  rw [add_sub_add_right_eq_sub]

private theorem dyadicFlip_duration (I : DyadicInterval) :
    (dyadicFlipInterval I).val.2.val - (dyadicFlipInterval I).val.1.val =
      I.val.2.val - I.val.1.val := neg_sub_neg _ _

/-- The dyadic time translation in DOV `L:land-props`. -/
noncomputable def dyadicTimeShift (a : DyadicClock) (f : DyadicLandscape) : DyadicLandscape :=
  fun I => f (dyadicTimeShiftInterval a I)

/-- The simultaneous spatial translation in DOV `L:land-props`. -/
def dyadicSpatialShift (a : ℝ) (f : DyadicLandscape) : DyadicLandscape :=
  fun I => airySheetDiagonalShift a (f I)

/-- The space-time flip in DOV `L:land-props`. -/
def dyadicFlip (f : DyadicLandscape) : DyadicLandscape :=
  fun I => airySheetReflection (f (dyadicFlipInterval I))

/-- Time translation in DOV `L:land-props` is measurable by reindexing. -/
theorem measurable_dyadicTimeShift (a : DyadicClock) : Measurable (dyadicTimeShift a) :=
  measurable_pi_iff.mpr fun I => measurable_pi_apply (dyadicTimeShiftInterval a I)

/-- Spatial translation in DOV `L:land-props` is measurable by
`measurable_airySheet_diagonalShift`. -/
theorem measurable_dyadicSpatialShift (a : ℝ) : Measurable (dyadicSpatialShift a) :=
  measurable_pi_iff.mpr fun I =>
    (measurable_airySheet_diagonalShift a).comp (measurable_pi_apply I)

/-- The flip in DOV `L:land-props` is measurable by `continuous_airySheetReflection`. -/
theorem measurable_dyadicFlip : Measurable dyadicFlip :=
  measurable_pi_iff.mpr fun I =>
    continuous_airySheetReflection.measurable.comp (measurable_pi_apply (dyadicFlipInterval I))

private noncomputable def dyadicTimeShiftEquiv (a : DyadicClock) :
    DyadicLandscape ≃ᵐ DyadicLandscape where
  toFun := dyadicTimeShift a
  invFun f I := f ((dyadicTimeShiftInterval a).symm I)
  left_inv f := funext fun I => congrArg f ((dyadicTimeShiftInterval a).apply_symm_apply I)
  right_inv f := funext fun I => congrArg f ((dyadicTimeShiftInterval a).symm_apply_apply I)
  measurable_toFun := measurable_dyadicTimeShift a
  measurable_invFun := measurable_pi_iff.mpr fun I =>
    measurable_pi_apply ((dyadicTimeShiftInterval a).symm I)

private theorem dyadicSpatialShift_inverse (a : ℝ) (f : DyadicLandscape) :
    dyadicSpatialShift (-a) (dyadicSpatialShift a f) = f := by
  funext I
  apply ContinuousMap.ext
  rintro ⟨x, y⟩
  simp only [dyadicSpatialShift, airySheetDiagonalShift,
    ContinuousMap.coe_mk, neg_add_cancel_right]

private noncomputable def dyadicSpatialShiftEquiv (a : ℝ) : DyadicLandscape ≃ᵐ DyadicLandscape where
  toFun := dyadicSpatialShift a
  invFun := dyadicSpatialShift (-a)
  left_inv := dyadicSpatialShift_inverse a
  right_inv := fun f => by simpa only [neg_neg] using dyadicSpatialShift_inverse (-a) f
  measurable_toFun := measurable_dyadicSpatialShift a
  measurable_invFun := measurable_dyadicSpatialShift (-a)

private theorem dyadicFlip_inverse (f : DyadicLandscape) : dyadicFlip (dyadicFlip f) = f := by
  have hI (I : DyadicInterval) : dyadicFlipInterval (dyadicFlipInterval I) = I :=
    dyadicFlipInterval.left_inv I
  funext I
  apply ContinuousMap.ext
  rintro ⟨x, y⟩
  simp only [dyadicFlip, airySheetReflection, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    hI, neg_neg]

private def dyadicFlipEquiv : DyadicLandscape ≃ᵐ DyadicLandscape where
  toFun := dyadicFlip
  invFun := dyadicFlip
  left_inv := dyadicFlip_inverse
  right_inv := dyadicFlip_inverse
  measurable_toFun := measurable_dyadicFlip
  measurable_invFun := measurable_dyadicFlip

/-- Dyadic time translation preserves the whole law in DOV `L:land-props`,
by the three clauses of `IsDyadicLandscapeLaw` and uniqueness. -/
theorem dyadicTimeShift_law (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (huniq : ∀ Q : ProbabilityMeasure DyadicLandscape, IsDyadicLandscapeLaw σ Q → Q = P)
    (a : DyadicClock) : P.map (dyadicTimeShift a) = P := by
  apply huniq
  refine dyadicLaw_map hP (dyadicTimeShiftEquiv a) (dyadicTimeShiftInterval a)
    (fun _ => id) (fun _ => measurable_id) (fun _ _ => rfl) ?_ ?_ ?_
  · -- The time translation leaves every duration unchanged.
    intro I
    rw [Measure.map_id]
    rw [scaleSheet_congr _ _ (dyadicTimeShift_duration a I)]
  · -- The same translation preserves the ordering that certifies separation.
    intro I J hsep
    exact hsep.imp (fun h => add_le_add_left h a.val) (fun h => add_le_add_left h a.val)
  · -- Translate all three times, leaving the spatial seam unchanged.
    intro f hf t r s x y htr hrs
    exact hf (dyadicClockAdd t a) (dyadicClockAdd r a) (dyadicClockAdd s a) x y
      (add_lt_add_left htr a.val) (add_lt_add_left hrs a.val)

/-- Simultaneous spatial translation preserves the whole law in DOV
`L:land-props`, by `preliminaryAirySheet_limit_diagonal_stationary` and uniqueness. -/
theorem dyadicSpatialShift_law (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (huniq : ∀ Q : ProbabilityMeasure DyadicLandscape, IsDyadicLandscapeLaw σ Q → Q = P)
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (a : ℝ) : P.map (dyadicSpatialShift a) = P := by
  apply huniq
  refine dyadicLaw_map hP (dyadicSpatialShiftEquiv a) (Equiv.refl _)
    (fun _ => airySheetDiagonalShift a) (fun _ => measurable_airySheet_diagonalShift a)
    (fun _ _ => rfl) (fun _ => landscapeSheet_diagonal_scaled_law σ hdiag _ _ a)
    (fun _ _ h => h) ?_
  -- Translate the seam and pull the maximizing old seam back by subtracting `a`.
  intro f hf t r s x y htr hrs
  obtain ⟨hle, z, hz⟩ := hf t r s (x + a) (y + a) htr hrs
  refine ⟨fun w => hle (w + a), z - a, ?_⟩
  simpa only [dyadicSpatialShiftEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    dyadicSpatialShift, airySheetDiagonalShift, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    sub_add_cancel] using hz

/-- The space-time flip preserves the whole law in DOV `L:land-props`, by
`preliminaryAirySheet_reflection_limit` and uniqueness. -/
theorem dyadicFlip_law (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (huniq : ∀ Q : ProbabilityMeasure DyadicLandscape, IsDyadicLandscapeLaw σ Q → Q = P)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure) :
    P.map dyadicFlip = P := by
  apply huniq
  refine dyadicLaw_map hP dyadicFlipEquiv dyadicFlipInterval (fun _ => airySheetReflection)
    (fun _ => continuous_airySheetReflection.measurable) (fun _ _ => rfl) ?_ ?_ ?_
  · -- Reversing time preserves the duration, and reflecting the sheet preserves its law.
    intro I
    rw [landscapeSheet_reflection_scaled_law σ hreflect, scaleSheet_congr _ _ (dyadicFlip_duration
      I)]
  · -- Reversing time exchanges the two possible separation orders.
    intro I J hsep
    exact hsep.elim (fun h => Or.inr (neg_le_neg h)) (fun h => Or.inl (neg_le_neg h))
  · -- Reverse the order of the children and send the spatial seam to its negative.
    intro f hf t r s x y htr hrs
    obtain ⟨hle, z, hz⟩ := hf (dyadicClockNeg s) (dyadicClockNeg r) (dyadicClockNeg t)
      (-y) (-x) (neg_lt_neg hrs) (neg_lt_neg htr)
    constructor
    · intro w
      exact (add_comm _ _).le.trans (hle (-w))
    · refine ⟨-z, ?_⟩
      change f _ (-(-z), -x) + f _ (-y, -(-z)) = f _ (-y, -x)
      rw [neg_neg, add_comm]
      exact hz

/-- The laws of any preliminary limit satisfy the unit-sheet inputs, by
`preliminaryAirySheet_limit_diagonal_stationary`,
`preliminaryAirySheet_terminal_shift_limit`, and `preliminaryAirySheet_reflection_limit`. -/
theorem preliminaryAirySheet_limit_symmetries
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ)
    (hind : iIndepFun B μ) (V : Ω' → C(ℝ × ℝ, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (φ n + 1) => B (-(i.val : ℤ)) ω))
      Filter.atTop V (fun _ => μ) ν) :
    (∀ a : ℝ, (ν.map V).map (airySheetDiagonalShift a) = ν.map V) ∧
    (∀ a : ℝ, (ν.map V).map (terminalShiftFiniteField 1 1 a) = ν.map V) ∧
    (ν.map V).map airySheetReflection = ν.map V := by
  -- Regard the same convergence as weak convergence of the probability measures.
  let Q (n : ℕ) : ProbabilityMeasure C(ℝ × ℝ, ℝ) :=
    ⟨μ.map (fun ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)),
      isProbabilityMeasure_map_preliminaryAirySheet_brownian μ _ (fun i => hB _)⟩
  let σ : ProbabilityMeasure C(ℝ × ℝ, ℝ) := ⟨ν.map V, inferInstance⟩
  have hdiag := preliminaryAirySheet_limit_diagonal_stationary μ B hB hind Q
    (fun _ => rfl) σ φ hlim.tendsto
  have hterm := preliminaryAirySheet_terminal_shift_limit μ ν B hB hind V φ hφ hlim
  have hreflect := preliminaryAirySheet_reflection_limit μ ν B hB hind V φ hφ hlim
  exact ⟨hdiag, fun a => (hterm a).1.symm, hreflect.symm⟩

/-- The stationary dyadic field of DOV `E:stat-landscape`. -/
noncomputable def dyadicStationary (f : DyadicLandscape) : DyadicLandscape :=
  fun I => f I +
    ⟨fun p => (p.1 - p.2) ^ 2 / (I.val.2.val - I.val.1.val), by fun_prop⟩

/-- The shear of the stationary field in DOV `E:stat-landscape`. -/
noncomputable def dyadicStationaryShear (c : ℝ) (f : DyadicLandscape) : DyadicLandscape :=
  fun I => (f I).comp ⟨fun p => (p.1 + c * I.val.1.val, p.2 + c * I.val.2.val), by fun_prop⟩

/-- The centering in DOV `E:stat-landscape` is measurable on the whole field. -/
theorem measurable_dyadicStationary : Measurable dyadicStationary := by
  refine measurable_pi_iff.mpr fun I => ContinuousMap.measurable_iff_eval.mpr fun p => ?_
  exact ((ContinuousMap.measurable_eval p).comp (measurable_pi_apply I)).add measurable_const

/-- The coordinate shear in DOV `E:stat-landscape` is measurable on the whole field. -/
theorem measurable_dyadicStationaryShear (c : ℝ) : Measurable (dyadicStationaryShear c) := by
  refine measurable_pi_iff.mpr fun I => ContinuousMap.measurable_iff_eval.mpr fun p => ?_
  change Measurable (fun f : DyadicLandscape => f I (p.1 + c * I.val.1.val, p.2 + c * I.val.2.val))
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply I)

/-- The four symmetries of DOV `L:land-props` act on the whole stationary
dyadic field of `E:stat-landscape`, as used in `L:mod-sk`. -/
theorem dyadicStationary_laws (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (huniq : ∀ Q : ProbabilityMeasure DyadicLandscape, IsDyadicLandscapeLaw σ Q → Q = P)
    (hdiag : ∀ a : ℝ, σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure)
    (hterm : ∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure)
    (hreflect : σ.toMeasure.map airySheetReflection = σ.toMeasure) :
    (∀ a : DyadicClock, (P.map dyadicStationary).map (dyadicTimeShift a) = P.map dyadicStationary) ∧
    (∀ a : ℝ, (P.map dyadicStationary).map (dyadicSpatialShift a) = P.map dyadicStationary) ∧
    ((P.map dyadicStationary).map dyadicFlip = P.map dyadicStationary) ∧
    (∀ c : ℝ, (P.map dyadicStationary).map (dyadicStationaryShear c) = P.map dyadicStationary) := by
  -- Push each raw law identity through parabolic centering.
  have transfer {F G : DyadicLandscape → DyadicLandscape} (hF : Measurable F)
      (hG : Measurable G) (h : P.map F = P) (hc : G ∘ dyadicStationary = dyadicStationary ∘ F) :
      (P.map dyadicStationary).map G = P.map dyadicStationary := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hG measurable_dyadicStationary, hc,
      ← Measure.map_map measurable_dyadicStationary hF]
    exact congrArg (fun Q : ProbabilityMeasure DyadicLandscape => Q.toMeasure.map dyadicStationary)
      h
  refine ⟨fun a => transfer (measurable_dyadicTimeShift a) (measurable_dyadicTimeShift a)
      (dyadicTimeShift_law σ P hP huniq a) ?_,
    fun a => transfer (measurable_dyadicSpatialShift a) (measurable_dyadicSpatialShift a)
      (dyadicSpatialShift_law σ P hP huniq hdiag a) ?_,
    transfer measurable_dyadicFlip measurable_dyadicFlip (dyadicFlip_law σ P hP huniq hreflect) ?_,
    fun c => transfer (measurable_dyadicShear c) (measurable_dyadicStationaryShear c)
      (dyadicShear_law σ P hP huniq hdiag hterm c) ?_⟩
  · -- Time translation preserves the duration.
    funext f I
    apply ContinuousMap.ext
    rintro ⟨x, y⟩
    change f (dyadicTimeShiftInterval a I) (x, y) + (x - y) ^ 2 /
      ((dyadicTimeShiftInterval a I).val.2.val - (dyadicTimeShiftInterval a I).val.1.val) = _
    rw [dyadicTimeShift_duration]
    rfl
  · -- Spatial translation preserves the endpoint difference.
    funext f I
    apply ContinuousMap.ext
    rintro ⟨x, y⟩
    change f I (x + a, y + a) + ((x + a) - (y + a)) ^ 2 / (I.val.2.val - I.val.1.val) = _
    rw [add_sub_add_right_eq_sub]
    rfl
  · -- The flip preserves the duration and the squared endpoint difference.
    funext f I
    apply ContinuousMap.ext
    rintro ⟨x, y⟩
    change f (dyadicFlipInterval I) (-y, -x) + (-y - -x) ^ 2 /
      ((dyadicFlipInterval I).val.2.val - (dyadicFlipInterval I).val.1.val) = _
    rw [neg_sub_neg, dyadicFlip_duration]
    rfl
  · -- The raw shear correction cancels against the added parabola.
    funext f I
    apply ContinuousMap.ext
    rintro ⟨x, y⟩
    exact (dyadicShear_stationary c f I x y).symm

end PathLaws.DL
