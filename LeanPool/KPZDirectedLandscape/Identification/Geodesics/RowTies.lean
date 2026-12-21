/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Geodesics.BrownianTies
public import LeanPool.KPZDirectedLandscape.Identification.Geodesics.Regular
public import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.AiryRows
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.DZForm
import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab

/-!
# Uniqueness of the midpoint at a fixed time

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 9.5, at one time: for fixed `(x, s)`,
`(y, t)` and `r ∈ (s, t)` the maximizer of `z ↦ K(x, s; z, r) + K(z, r; y, t)` is almost surely
unique (`ae_isMidpoint_unique`).

The increments of the Airy₂ process on a window have a law dominated by a mixture of drifted
Brownian laws (`airyBrownianMixtureDensity_of_isDirectedLandscapeLaw`, Dauvergne 2024), so by
`brownianLaw_tieSet` the row `z ↦ K(x, s; z, r)` plus any fixed function has no tied maxima over
disjoint intervals (`map_fieldRow_tieSet`, after the Airy rescaling of rows). The column
`z ↦ K(z, r; y, t)` is independent of the row, so it may be taken as the fixed function; two
maximizers would give a tie over disjoint intervals with rational endpoints.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace KPZIdentification.Geodesics

open KPZDirectedLandscape KPZDirectedLandscape.Brownian PathLaws.DL PathLaws.DL.Draft
  KPZIdentification.DZ KPZIdentification.Dau24.Mixture KPZIdentification.LandscapeFacts
  KPZIdentification.Transport

variable {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}

/-- Extend a path on `[a, d]` by constants. -/
private noncomputable def extendWindow {a d : ℝ} (had : a ≤ d) (X : C(Icc a d, ℝ)) : C(ℝ, ℝ) :=
  X.comp ⟨projIcc a d had, continuous_projIcc⟩

private theorem extendWindow_incrementWindow_mem_tieSet {h f : C(ℝ, ℝ)} {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    extendWindow ((hab.trans hbc).trans hcd) (incrementWindow a d f) ∈ tieSet h a b c d ↔
      f ∈ tieSet h a b c d := by
  refine mem_tieSet_congr (κ := -f a) hab hbc hcd fun z hz => ?_
  change f (projIcc a d ((hab.trans hbc).trans hcd) z) - f a = f z + -f a
  rw [projIcc_of_mem _ hz, sub_eq_add_neg]

/-- The unit row from the origin, plus a fixed function, has no tied maxima. -/
private theorem map_unitRow_tieSet (hP : IsDirectedLandscapeLaw P) (h : C(ℝ, ℝ)) {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    (P : Measure C(DirectedLandscapeDomain, ℝ)).map (landscapeRow 0 0 1 zero_lt_one)
      (tieSet h a b c d) = 0 := by
  have had : a ≤ d := (hab.trans hbc.le).trans hcd
  obtain ⟨C, _, -, -, ρ, -, -, hdom⟩ :=
    airyBrownianMixtureDensity_of_isDirectedLandscapeLaw hP a d
      (hab.trans_lt (hbc.trans_le hcd))
  have hext : Measurable (extendWindow had) := (ContinuousMap.continuous_precomp _).measurable
  have hS := hext (measurableSet_tieSet h a b c d)
  have hinc := measurable_incrementWindow a d
  have hpre : incrementWindow a d ⁻¹' (extendWindow had ⁻¹' tieSet h a b c d) =
      tieSet h a b c d :=
    Set.ext fun f => extendWindow_incrementWindow_mem_tieSet hab hbc.le hcd
  have hbm : ∀ σ : ℝ, (brownianLaw 2 σ : Measure C(ℝ, ℝ)).map (incrementWindow a d)
      (extendWindow had ⁻¹' tieSet h a b c d) = 0 := fun σ => by
    rw [Measure.map_apply hinc hS, hpre]
    exact brownianLaw_tieSet σ h hab hbc hcd
  have hle := hdom _ hS
  simp only [hbm, lintegral_zero, mul_zero, nonpos_iff_eq_zero] at hle
  have hrow := measurable_landscapeRow 0 0 1 zero_lt_one
  have hfr : Measurable fun K : Field => incrementWindow a d (fieldRow 0 1 zero_lt_one 0 K) :=
    hinc.comp (ContinuousMap.continuous_precomp _).measurable
  have hcomp : (dovFieldLaw P : Measure Field).map
      (fun K => incrementWindow a d (fieldRow 0 1 zero_lt_one 0 K)) =
      ((P : Measure C(DirectedLandscapeDomain, ℝ)).map (landscapeRow 0 0 1 zero_lt_one)).map
        (incrementWindow a d) := by
    rw [map_dovFieldLaw P hfr, Measure.map_map hinc hrow]
    rfl
  rwa [hcomp, Measure.map_apply hinc hS, hpre] at hle

/-- Ties of a rescaled curve are ties of the curve with a rescaled function. -/
private theorem airyRowRescale_mem_tieSet {D : ℝ} (hD : 0 < D) (x : ℝ) (h : C(ℝ, ℝ))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ h' : C(ℝ, ℝ), ∀ A : C(ℝ, ℝ), airyRowRescale D x A ∈ tieSet h a b c d →
      A ∈ tieSet h' ((a - x) * D ^ (-(2 : ℝ) / 3)) ((b - x) * D ^ (-(2 : ℝ) / 3))
        ((c - x) * D ^ (-(2 : ℝ) / 3)) ((d - x) * D ^ (-(2 : ℝ) / 3)) := by
  set k := D ^ (-(2 : ℝ) / 3)
  set k₁ := D ^ ((1 : ℝ) / 3)
  have hk : 0 < k := Real.rpow_pos_of_pos hD _
  have hk₁ : 0 < k₁ := Real.rpow_pos_of_pos hD _
  refine ⟨⟨fun v => k₁⁻¹ * h (v / k + x), by fun_prop⟩, fun A hA => ?_⟩
  have key : ∀ {a b : ℝ}, a ≤ b →
      sSup ((fun z => airyRowRescale D x A z + h z) '' Icc a b) =
        k₁ * sSup ((fun v => A v + k₁⁻¹ * h (v / k + x)) '' Icc ((a - x) * k) ((b - x) * k)) := by
    intro a b hab
    have hmul : ∀ {u v : ℝ}, u ≤ v → (u - x) * k ≤ (v - x) * k := fun huv =>
      mul_le_mul_of_nonneg_right (by linarith) hk.le
    have hval : ∀ z, airyRowRescale D x A z + h z =
        k₁ * (A ((z - x) * k) + k₁⁻¹ * h ((z - x) * k / k + x)) := by
      intro z
      change k₁ * A ((z - x) * k) + h z = _
      rw [mul_div_cancel_right₀ _ hk.ne', sub_add_cancel, mul_add, mul_inv_cancel_left₀ hk₁.ne']
    obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab)
      (by fun_prop : Continuous fun z => airyRowRescale D x A z + h z).continuousOn
    have h1 : IsGreatest ((fun z => airyRowRescale D x A z + h z) '' Icc a b)
        (airyRowRescale D x A z + h z) :=
      ⟨mem_image_of_mem _ hz, by rintro _ ⟨w, hw, rfl⟩; exact hmax hw⟩
    have h2 : IsGreatest ((fun v => A v + k₁⁻¹ * h (v / k + x)) '' Icc ((a - x) * k) ((b - x) * k))
        (A ((z - x) * k) + k₁⁻¹ * h ((z - x) * k / k + x)) := by
      refine ⟨⟨(z - x) * k, ⟨hmul hz.1, hmul hz.2⟩, rfl⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have hv' : (v / k + x - x) * k = v := by rw [add_sub_cancel_right, div_mul_cancel₀ _ hk.ne']
      have hw : v / k + x ∈ Icc a b := by
        constructor
        · have := (le_div_iff₀ hk).2 hv.1; linarith
        · have := (div_le_iff₀ hk).2 hv.2; linarith
      have hle : airyRowRescale D x A (v / k + x) + h (v / k + x) ≤
        airyRowRescale D x A z + h z := hmax hw
      rw [hval, hval z, hv'] at hle
      exact le_of_mul_le_mul_left hle hk₁
    rw [h1.csSup_eq, h2.csSup_eq, hval]
  have hA' : sSup ((fun z => airyRowRescale D x A z + h z) '' Icc a b) =
      sSup ((fun z => airyRowRescale D x A z + h z) '' Icc c d) := hA
  rw [key hab, key hcd] at hA'
  exact mul_left_cancel₀ hk₁.ne' hA'

/-- **No ties for a row plus a fixed function.** -/
theorem map_landscapeRow_tieSet (hP : IsDirectedLandscapeLaw P) {s r : ℝ} (hsr : s < r) (x : ℝ)
    (h : C(ℝ, ℝ)) {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    (P : Measure C(DirectedLandscapeDomain, ℝ)).map (landscapeRow x s r hsr)
      (tieSet h a b c d) = 0 := by
  obtain ⟨sheet, hsheet, -⟩ := id hP
  obtain ⟨Lens, hLens, -⟩ := exists_lineEnsemble_of_isAirySheet hsheet
  have hD : 0 < r - s := sub_pos.2 hsr
  have hk : 0 < (r - s) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hD _
  obtain ⟨h', hh'⟩ := airyRowRescale_mem_tieSet hD x h hab hcd
  have hres (D x : ℝ) : Measurable fun F : PathLaws.BrownianBridgeGibbs.LineEnsemble =>
      airyRowRescale D x (F 0) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ =>
      measurable_const.mul ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply 0))
  have hunit := map_unitRow_tieSet hP h'
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hab x) hk.le)
    (mul_lt_mul_of_pos_right (sub_lt_sub_right hbc x) hk)
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hcd x) hk.le)
  rw [map_landscapeRow hP hLens, Measure.map_apply (hres _ _) (measurableSet_tieSet ..)] at hunit ⊢
  refine measure_mono_null (fun F hF => ?_) hunit
  have hid : airyRowRescale (1 - 0) 0 (F 0) = F 0 := by
    ext y
    simp [airyRowRescale]
  change airyRowRescale (1 - 0) 0 (F 0) ∈ tieSet h' _ _ _ _
  rw [hid]
  exact hh' _ hF

/-- The two legs of a two-step path are independent. -/
private theorem indepFun_column_row (hP : IsDirectedLandscapeLaw P) {s r t : ℝ} (hsr : s < r)
    (hrt : r < t) (x y : ℝ) :
    IndepFun (landscapeColumn y r t hrt) (landscapeRow x s r hsr)
      (P : Measure C(DirectedLandscapeDomain, ℝ)) := by
  obtain ⟨_, -, hσP⟩ := hP
  let a : Fin 2 → ℝ := ![s, r]
  let b : Fin 2 → ℝ := ![r, t]
  have hts : ∀ i, a i < b i := Fin.forall_fin_two.2 ⟨hsr, hrt⟩
  have hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (le_refl r)
    · exact Or.inr (le_refl r)
    · exact absurd rfl hij
  have hi := (hσP.2.1 2 a b hts hsep).indepFun (show (1 : Fin 2) ≠ 0 by decide)
  have h01 : IndepFun (continuumLandscapeSlab r t hrt) (continuumLandscapeSlab s r hsr)
      (P : Measure C(DirectedLandscapeDomain, ℝ)) := hi
  let φ : C(ℝ × ℝ, ℝ) → C(ℝ, ℝ) := fun S => S.comp ⟨fun z : ℝ => (z, y), by fun_prop⟩
  let ψ : C(ℝ × ℝ, ℝ) → C(ℝ, ℝ) := fun S => S.comp ⟨fun z : ℝ => (x, z), by fun_prop⟩
  have hφ : Measurable φ := (ContinuousMap.continuous_precomp _).measurable
  have hψ : Measurable ψ := (ContinuousMap.continuous_precomp _).measurable
  have e₁ : landscapeColumn y r t hrt = φ ∘ continuumLandscapeSlab r t hrt := rfl
  have e₂ : landscapeRow x s r hsr = ψ ∘ continuumLandscapeSlab s r hsr := rfl
  rw [e₁, e₂]
  exact h01.comp hφ hψ

/-- The sum of the two legs almost surely has no tied maxima over two disjoint intervals. -/
private theorem ae_row_notMem_tieSet (hP : IsDirectedLandscapeLaw P) {s r t : ℝ} (hsr : s < r)
    (hrt : r < t) (x y : ℝ) {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∀ᵐ g ∂(P : Measure C(DirectedLandscapeDomain, ℝ)),
      landscapeRow x s r hsr g ∉ tieSet (landscapeColumn y r t hrt g) a b c d := by
  have hc := measurable_landscapeColumn y r t hrt
  have hr := measurable_landscapeRow x s r hsr
  have hT := (isClosed_tieSet_prod a b c d).measurableSet
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hr.aemeasurable).1
    (indepFun_column_row hP hsr hrt x y)
  have hnull : (P : Measure C(DirectedLandscapeDomain, ℝ)).map
      (fun g => (landscapeColumn y r t hrt g, landscapeRow x s r hsr g))
      {p | p.2 ∈ tieSet p.1 a b c d} = 0 := by
    rw [hprod, Measure.measure_prod_null hT]
    exact Filter.Eventually.of_forall fun h => map_landscapeRow_tieSet hP hsr x h hab hbc hcd
  rw [Measure.map_apply (hc.prodMk hr) hT] at hnull
  exact measure_eq_zero_iff_ae_notMem.1 hnull

/-- Two global maximizers give a tie over any two intervals containing them. -/
private theorem mem_tieSet_of_maximizers {f h : C(ℝ, ℝ)} {z₁ z₂ a b c d : ℝ}
    (hz₁ : z₁ ∈ Icc a b) (hz₂ : z₂ ∈ Icc c d) (h₁ : ∀ w, f w + h w ≤ f z₁ + h z₁)
    (h₂ : ∀ w, f w + h w ≤ f z₂ + h z₂) : f ∈ tieSet h a b c d := by
  have e₁ : IsGreatest ((fun z => f z + h z) '' Icc a b) (f z₁ + h z₁) :=
    ⟨mem_image_of_mem _ hz₁, by rintro _ ⟨w, -, rfl⟩; exact h₁ w⟩
  have e₂ : IsGreatest ((fun z => f z + h z) '' Icc c d) (f z₂ + h z₂) :=
    ⟨mem_image_of_mem _ hz₂, by rintro _ ⟨w, -, rfl⟩; exact h₂ w⟩
  change sSup _ = sSup _
  rw [e₁.csSup_eq, e₂.csSup_eq]
  exact le_antisymm (h₂ z₁) (h₁ z₂)

/-- **Uniqueness at a fixed time.** For fixed endpoints and a fixed intermediate time, almost
surely at most one `z` attains the two-step maximum. -/
theorem ae_isMidpoint_unique (hP : IsDirectedLandscapeLaw P) {s r t : ℝ} (hsr : s < r)
    (hrt : r < t) (x y : ℝ) :
    ∀ᵐ K ∂(dovFieldLaw P : Measure Field), IsComposedParabolic K → ∀ z₁ z₂ : ℝ,
      IsMidpoint K hsr hrt x y z₁ → IsMidpoint K hsr hrt x y z₂ → z₁ = z₂ := by
  rw [ae_dovFieldLaw_iff]
  have hall : ∀ᵐ g ∂(P : Measure C(DirectedLandscapeDomain, ℝ)), ∀ a b c d : ℚ,
      (a : ℝ) ≤ b → (b : ℝ) < c → (c : ℝ) ≤ d →
        landscapeRow x s r hsr g ∉ tieSet (landscapeColumn y r t hrt g) a b c d := by
    simp only [ae_all_iff]
    exact fun a b c d hab hbc hcd => ae_row_notMem_tieSet hP hsr hrt x y hab hbc hcd
  filter_upwards [hall] with g hg hK
  have hmax : ∀ z, IsMidpoint (dovToField g) hsr hrt x y z → ∀ w,
      landscapeRow x s r hsr g w + landscapeColumn y r t hrt g w ≤
        landscapeRow x s r hsr g z + landscapeColumn y r t hrt g z := fun z hz w =>
    (hK.add_le hsr hrt x y w).trans_eq hz
  have hlt : ∀ z₁ z₂, IsMidpoint (dovToField g) hsr hrt x y z₁ →
      IsMidpoint (dovToField g) hsr hrt x y z₂ → ¬z₁ < z₂ := by
    intro z₁ z₂ h₁ h₂ h12
    obtain ⟨a, -, ha⟩ := exists_rat_btwn (sub_one_lt z₁)
    obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn h12
    obtain ⟨c, hc₁, hc₂⟩ := exists_rat_btwn hb₂
    obtain ⟨d, hd, -⟩ := exists_rat_btwn (lt_add_one z₂)
    exact hg a b c d (ha.trans hb₁).le hc₁ (hc₂.trans hd).le
      (mem_tieSet_of_maximizers ⟨ha.le, hb₁.le⟩ ⟨hc₂.le, hd.le⟩ (hmax z₁ h₁) (hmax z₂ h₂))
  exact fun z₁ z₂ h₁ h₂ => le_antisymm (not_lt.1 (hlt z₂ z₁ h₂ h₁)) (not_lt.1 (hlt z₁ z₂ h₁ h₂))

end KPZIdentification.Geodesics

end
