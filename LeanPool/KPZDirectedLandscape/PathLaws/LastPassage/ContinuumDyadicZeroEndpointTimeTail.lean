/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicLandscapeLawInterface
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetMeasurableComposition

/-! # Continuum dyadic zero endpoint time tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

-- The zero-seam choice gives the lower bound in DOV `E:L-to-bd`.
private theorem zero_seam_increment_lower (f : DyadicLandscape)
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val)
    (hmetric : ∀ z : ℝ,
      f ⟨(t, r), htr⟩ (0, z) + f ⟨(r, s), hrs⟩ (z, 0) ≤
        f ⟨(t, s), htr.trans hrs⟩ (0, 0)) :
    f ⟨(r, s), hrs⟩ (0, 0) ≤
      f ⟨(t, s), htr.trans hrs⟩ (0, 0) - f ⟨(t, r), htr⟩ (0, 0) := by
  have h := hmetric 0
  linarith

-- On the stabilization domain, an attained global seam determines the composer.
private theorem composition_eq_of_domain (q : C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ))
    (hq : q ∈ airySheetCompositionDomain) (p : ℝ × ℝ) (w : ℝ)
    (hw : ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤
      q.1 (p.1, w) + q.2 (w, p.2)) :
    airySheetMeasurableComposition q p = q.1 (p.1, w) + q.2 (w, p.2) := by
  have hlim : Filter.Tendsto (fun n => airySheetNatComposition n q)
      Filter.atTop (nhds (airySheetMeasurableComposition q)) := by
    simpa only [airySheetMeasurableComposition, dite_eq_left hq] using
      Classical.choose_spec (airySheetCompositionDomain_exists_limit q hq)
  obtain ⟨N, hN⟩ := exists_nat_gt |w|
  have hevent : ∀ᶠ n : ℕ in Filter.atTop,
      airySheetNatComposition n q p = q.1 (p.1, w) + q.2 (w, p.2) := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hwmem : w ∈ Set.Icc (-(n : ℝ)) (n : ℝ) :=
      ⟨by linarith [neg_abs_le w], by linarith [le_abs_self w]⟩
    obtain ⟨u, hu, heq, hmax⟩ :=
      airySheetCompactComposition_attains n (Nat.cast_nonneg n) q.1 q.2 p
    change airySheetCompactComposition n _ q.1 q.2 p = _
    rw [heq]
    exact le_antisymm (hw u) (hmax w hwmem)
  apply tendsto_nhds_unique ((continuous_eval_const p).continuousAt.tendsto.comp hlim)
  apply tendsto_const_nhds.congr'
  filter_upwards [hevent] with n hn
  exact hn.symm

-- Adjacent coordinates have the product of their scaled-sheet laws.
private theorem adjacent_sheet_product_law
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P)
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val) :
    P.toMeasure.map (fun f => (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩)) =
      (σ.toMeasure.map (continuumLandscapeScaleSheet (r.val - t.val) (sub_pos.mpr htr))).prod
        (σ.toMeasure.map (continuumLandscapeScaleSheet (s.val - r.val) (sub_pos.mpr hrs))) := by
  let I : Fin 2 → DyadicInterval := ![⟨(t, r), htr⟩, ⟨(r, s), hrs⟩]
  have hi : iIndepFun (fun i f => f (I i)) P.toMeasure := by
    apply hP.2.1 2 I
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [I]
  have hind := hi.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have hmap := hind.map_prod_eq_prod_map_map
    (measurable_pi_apply (I 0)).aemeasurable (measurable_pi_apply (I 1)).aemeasurable
  simpa only [I, Matrix.cons_val_zero, Matrix.cons_val_one, hP.1] using hmap

-- The attained metric composition identifies the parent on the conull domain.
private theorem parent_eq_composition_ae
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P)
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val)
    (hdom : ∀ᵐ f ∂P.toMeasure,
      (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) ∈ airySheetCompositionDomain) :
    ∀ᵐ f ∂P.toMeasure,
      airySheetMeasurableComposition (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) (0, 0) =
        f ⟨(t, s), htr.trans hrs⟩ (0, 0) := by
  filter_upwards [hP.2.2, hdom] with f hmetric hdomain
  obtain ⟨hupper, w, hw⟩ := hmetric t r s 0 0 htr hrs
  have hmax : ∀ v : ℝ, f ⟨(t, r), htr⟩ (0, v) + f ⟨(r, s), hrs⟩ (v, 0) ≤
      f ⟨(t, r), htr⟩ (0, w) + f ⟨(r, s), hrs⟩ (w, 0) := by
    intro v
    rw [hw]
    exact hupper v
  exact (composition_eq_of_domain _ hdomain (0, 0) w hmax).trans hw

-- Transfer any measurable event of the independent children to the landscape.
private theorem adjacent_sheet_event_measure
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P)
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val)
    (A : Set (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ))) (hA : MeasurableSet A) :
    P.toMeasure {f | (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) ∈ A} =
      ((σ.toMeasure.map (continuumLandscapeScaleSheet (r.val - t.val) (sub_pos.mpr htr))).prod
        (σ.toMeasure.map (continuumLandscapeScaleSheet (s.val - r.val) (sub_pos.mpr hrs)))) A := by
  let F : DyadicLandscape → C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) :=
    fun f => (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩)
  have hF : Measurable F :=
    (measurable_pi_apply (⟨(t, r), htr⟩ : DyadicInterval)).prodMk
      (measurable_pi_apply (⟨(r, s), hrs⟩ : DyadicInterval))
  change P.toMeasure (F ⁻¹' A) = _
  rw [← Measure.map_apply hF hA, adjacent_sheet_product_law σ P hP t r s htr hrs]

-- The conull stabilization property transfers through the same exact law.
private theorem adjacent_sheet_domain_ae
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P)
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val)
    (hdom : ∀ᵐ q ∂((σ.toMeasure.map
      (continuumLandscapeScaleSheet (r.val - t.val) (sub_pos.mpr htr))).prod
        (σ.toMeasure.map (continuumLandscapeScaleSheet (s.val - r.val) (sub_pos.mpr hrs)))),
      q ∈ airySheetCompositionDomain) :
    ∀ᵐ f ∂P.toMeasure,
      (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) ∈ airySheetCompositionDomain := by
  rw [ae_iff]
  exact (adjacent_sheet_event_measure σ P hP t r s htr hrs airySheetCompositionDomainᶜ
    measurableSet_airySheetCompositionDomain.compl).trans (ae_iff.mp hdom)

-- The zero seam bounds the increment between the short height and that height
-- plus the composition excess, for either choice of the short child.
private theorem increment_bounds_of_composition (f : DyadicLandscape)
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val)
    (hmetric : ∀ z : ℝ,
      f ⟨(t, r), htr⟩ (0, z) + f ⟨(r, s), hrs⟩ (z, 0) ≤
        f ⟨(t, s), htr.trans hrs⟩ (0, 0))
    (hcomp : airySheetMeasurableComposition
        (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) (0, 0) =
      f ⟨(t, s), htr.trans hrs⟩ (0, 0)) :
    let a := f ⟨(t, r), htr⟩ (0, 0)
    let b := f ⟨(r, s), hrs⟩ (0, 0)
    let e := airySheetMeasurableComposition
      (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) (0, 0) - (a + b)
    0 ≤ e ∧ b ≤ f ⟨(t, s), htr.trans hrs⟩ (0, 0) - a ∧
      f ⟨(t, s), htr.trans hrs⟩ (0, 0) - a ≤ b + e ∧
      a ≤ f ⟨(t, s), htr.trans hrs⟩ (0, 0) - b ∧
      f ⟨(t, s), htr.trans hrs⟩ (0, 0) - b ≤ a + e := by
  dsimp only
  have hzero := hmetric 0
  constructor
  · linarith
  constructor
  · exact zero_seam_increment_lower f t r s htr hrs hmetric
  constructor
  · linarith
  constructor <;> linarith

-- The strict bad event is covered by the two strict half-threshold events.
private theorem abs_increment_le_of_half_bounds {x h e u : ℝ}
    (hlower : h ≤ x) (hupper : x ≤ h + e)
    (hh : |h| ≤ u / 2) (hexcess : e ≤ u / 2) : |x| ≤ u := by
  have hleft : -(u / 2) ≤ h := (abs_le.mp hh).1
  have hright : h ≤ u / 2 := (abs_le.mp hh).2
  apply abs_le.mpr
  constructor <;> linarith

-- Transport the unit one-point tail through the exact coordinate marginal.
private theorem zero_endpoint_height_tail
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P) (c d : ℝ)
    (hunit : ∀ m : ℝ, 0 < m →
      σ.toMeasure.real {q | m < |q (0, 0)|} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (I : DyadicInterval) (m : ℝ) (hm : 0 < m) :
    P.toMeasure.real {f | m * (I.val.2.val - I.val.1.val) ^ ((1 : ℝ) / 3) < |f I (0, 0)|} ≤
      c * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
  let a := I.val.2.val - I.val.1.val
  have ha : 0 < a := sub_pos.mpr I.property
  let S : C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ) := continuumLandscapeScaleSheet a ha
  have hS : Measurable S := by
    let g : C(ℝ × ℝ, ℝ × ℝ) :=
      ⟨fun p => (p.1 * a ^ (-(2 : ℝ) / 3), p.2 * a ^ (-(2 : ℝ) / 3)), by fun_prop⟩
    change Measurable (fun q : C(ℝ × ℝ, ℝ) => a ^ ((1 : ℝ) / 3) • q.comp g)
    exact ((ContinuousMap.continuous_precomp (Z := ℝ) g).const_smul
      (a ^ ((1 : ℝ) / 3))).measurable
  let A : Set C(ℝ × ℝ, ℝ) := {q | m * a ^ ((1 : ℝ) / 3) < |q (0, 0)|}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_eval_const (0, 0)).measurable.abs
  have horigin (q : C(ℝ × ℝ, ℝ)) : S q (0, 0) = a ^ ((1 : ℝ) / 3) * q (0, 0) := by
    unfold S continuumLandscapeScaleSheet
    simp
  have hpreimage : S ⁻¹' A = {q | m < |q (0, 0)|} := by
    ext q
    change m * a ^ ((1 : ℝ) / 3) < |S q (0, 0)| ↔ m < |q (0, 0)|
    have hroot : 0 < a ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ha _
    rw [horigin, abs_mul, abs_of_pos hroot, mul_comm (a ^ ((1 : ℝ) / 3))]
    exact mul_lt_mul_iff_of_pos_right hroot
  change P.toMeasure.real ((fun f : DyadicLandscape => f I) ⁻¹' A) ≤ _
  rw [← map_measureReal_apply (measurable_pi_apply I) hA, hP.1 I]
  change (σ.toMeasure.map S).real A ≤ _
  rw [map_measureReal_apply hS hA, hpreimage]
  exact hunit m hm

-- Transfer the strict composition excess and replace the composer by the parent a.e.
private theorem adjacent_parent_excess_tail
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P)
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val)
    (hcomp : ∀ᵐ f ∂P.toMeasure,
      airySheetMeasurableComposition (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩) (0, 0) =
        f ⟨(t, s), htr.trans hrs⟩ (0, 0))
    (u B : ℝ)
    (htail : ((σ.toMeasure.map (continuumLandscapeScaleSheet (r.val - t.val)
        (sub_pos.mpr htr))).prod
      (σ.toMeasure.map (continuumLandscapeScaleSheet (s.val - r.val) (sub_pos.mpr hrs)))).real
      {q | u < airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤ B) :
    P.toMeasure.real {f | u < f ⟨(t, s), htr.trans hrs⟩ (0, 0) -
      (f ⟨(t, r), htr⟩ (0, 0) + f ⟨(r, s), hrs⟩ (0, 0))} ≤ B := by
  let F : DyadicLandscape → C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ) :=
    fun f => (f ⟨(t, r), htr⟩, f ⟨(r, s), hrs⟩)
  let A : Set (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) :=
    {q | u < airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))}
  have hev : Measurable (fun q : C(ℝ × ℝ, ℝ) => q (0, 0)) :=
    (continuous_eval_const (0, 0)).measurable
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    ((hev.comp measurable_airySheetMeasurableComposition).sub
      ((hev.comp measurable_fst).add (hev.comp measurable_snd)))
  have hpush := congrArg ENNReal.toReal (adjacent_sheet_event_measure σ P hP t r s htr hrs A hA)
  have hevent :
      {f | u < f ⟨(t, s), htr.trans hrs⟩ (0, 0) -
        (f ⟨(t, r), htr⟩ (0, 0) + f ⟨(r, s), hrs⟩ (0, 0))} =ᵐ[P.toMeasure] F ⁻¹' A := by
    filter_upwards [hcomp] with f hf
    change (u < f ⟨(t, s), htr.trans hrs⟩ (0, 0) -
      (f ⟨(t, r), htr⟩ (0, 0) + f ⟨(r, s), hrs⟩ (0, 0))) ↔
        u < airySheetMeasurableComposition (F f) (0, 0) - ((F f).1 (0, 0) + (F f).2 (0, 0))
    rw [show airySheetMeasurableComposition (F f) (0, 0) = _ from hf]
  rw [measureReal_congr hevent]
  exact hpush.le.trans htail

-- Two strict half-threshold events cover the increment event on the conull law event.
private theorem abs_increment_tail_le (P : ProbabilityMeasure DyadicLandscape)
    (X H E : DyadicLandscape → ℝ) (u : ℝ)
    (hbounds : ∀ᵐ f ∂P.toMeasure, H f ≤ X f ∧ X f ≤ H f + E f) :
    P.toMeasure.real {f | u < |X f|} ≤
      P.toMeasure.real {f | u / 2 < |H f|} + P.toMeasure.real {f | u / 2 < E f} := by
  let A : Set DyadicLandscape := {f | u / 2 < |H f|}
  let B : Set DyadicLandscape := {f | u / 2 < E f}
  have hcover : {f | u < |X f|} ≤ᵐ[P.toMeasure] A ∪ B := by
    filter_upwards [hbounds] with f hf hbad
    by_contra hgood
    change ¬ (u / 2 < |H f| ∨ u / 2 < E f) at hgood
    have hh := not_or.mp hgood
    exact (not_lt_of_ge (abs_increment_le_of_half_bounds hf.1 hf.2
      (le_of_not_gt hh.1) (le_of_not_gt hh.2))) hbad
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcover)).trans
    (measureReal_union_le A B)

-- Replacing a threshold parameter by its half changes only the rate.
private theorem half_tail_exponent (d m : ℝ) (hm : 0 ≤ m) :
    -d * (m / 2) ^ ((3 : ℝ) / 2) =
      -(d / (2 : ℝ) ^ ((3 : ℝ) / 2)) * m ^ ((3 : ℝ) / 2) := by
  rw [Real.div_rpow hm (by norm_num : (0 : ℝ) ≤ 2)]
  ring

-- DOV E:L-to-bd and E:L-above give both strict one-endpoint extension estimates.
private theorem adjacent_zero_endpoint_time_tail
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (P : ProbabilityMeasure DyadicLandscape)
    (hP : IsDyadicLandscapeLaw σ P) (c d : ℝ)
    (hheight : ∀ (I : DyadicInterval) (m : ℝ), 0 < m →
      P.toMeasure.real {f | m * (I.val.2.val - I.val.1.val) ^ ((1 : ℝ) / 3) < |f I (0, 0)|} ≤
        c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val)
    (hdom : ∀ᵐ q ∂((σ.toMeasure.map
      (continuumLandscapeScaleSheet (r.val - t.val) (sub_pos.mpr htr))).prod
        (σ.toMeasure.map (continuumLandscapeScaleSheet (s.val - r.val) (sub_pos.mpr hrs)))),
      q ∈ airySheetCompositionDomain)
    (htail : ∀ m : ℝ, 0 < m →
      ((σ.toMeasure.map (continuumLandscapeScaleSheet (r.val - t.val) (sub_pos.mpr htr))).prod
        (σ.toMeasure.map (continuumLandscapeScaleSheet (s.val - r.val) (sub_pos.mpr hrs)))).real
        {q | m * min ((r.val - t.val) ^ ((1 : ℝ) / 3)) ((s.val - r.val) ^ ((1 : ℝ) / 3)) <
          airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤
        c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (m : ℝ) (hm : 0 < m) :
    let B := 2 * c * Real.exp (-(d / (2 : ℝ) ^ ((3 : ℝ) / 2)) * m ^ ((3 : ℝ) / 2))
    P.toMeasure.real {f | m * (s.val - r.val) ^ ((1 : ℝ) / 3) <
      |f ⟨(t, s), htr.trans hrs⟩ (0, 0) - f ⟨(t, r), htr⟩ (0, 0)|} ≤ B ∧
    P.toMeasure.real {f | m * (r.val - t.val) ^ ((1 : ℝ) / 3) <
      |f ⟨(t, s), htr.trans hrs⟩ (0, 0) - f ⟨(r, s), hrs⟩ (0, 0)|} ≤ B := by
  let I : DyadicInterval := ⟨(t, r), htr⟩
  let J : DyadicInterval := ⟨(r, s), hrs⟩
  let K : DyadicInterval := ⟨(t, s), htr.trans hrs⟩
  let E : DyadicLandscape → ℝ := fun f => f K (0, 0) - (f I (0, 0) + f J (0, 0))
  -- Attainment and the stabilization domain identify the parent under P.
  have hcomp := parent_eq_composition_ae σ P hP t r s htr hrs
    (adjacent_sheet_domain_ae σ P hP t r s htr hrs hdom)
  have hhalf : 0 < m / 2 := by positivity
  have hexcess := adjacent_parent_excess_tail σ P hP t r s htr hrs hcomp _
    (c * Real.exp (-d * (m / 2) ^ ((3 : ℝ) / 2))) (htail (m / 2) hhalf)
  -- The seam at zero yields the lower bound for either increment.
  have hcompare : ∀ᵐ f ∂P.toMeasure,
      (f J (0, 0) ≤ f K (0, 0) - f I (0, 0) ∧
        f K (0, 0) - f I (0, 0) ≤ f J (0, 0) + E f) ∧
      (f I (0, 0) ≤ f K (0, 0) - f J (0, 0) ∧
        f K (0, 0) - f J (0, 0) ≤ f I (0, 0) + E f) := by
    filter_upwards [hP.2.2, hcomp] with f hmetric hf
    obtain ⟨_, hloJ, hhiJ, hloI, hhiI⟩ :=
      increment_bounds_of_composition f t r s htr hrs (hmetric t r s 0 0 htr hrs).1 hf
    rw [hf] at hhiJ hhiI
    exact ⟨⟨hloJ, hhiJ⟩, ⟨hloI, hhiI⟩⟩
  -- The minimum child scale is at most the scale of the changed endpoint.
  have hsplit (L : DyadicInterval) (X : DyadicLandscape → ℝ)
      (hmin : min ((r.val - t.val) ^ ((1 : ℝ) / 3)) ((s.val - r.val) ^ ((1 : ℝ) / 3)) ≤
        (L.val.2.val - L.val.1.val) ^ ((1 : ℝ) / 3))
      (hX : ∀ᵐ f ∂P.toMeasure, f L (0, 0) ≤ X f ∧ X f ≤ f L (0, 0) + E f) :
      P.toMeasure.real {f | m * (L.val.2.val - L.val.1.val) ^ ((1 : ℝ) / 3) < |X f|} ≤
        2 * c * Real.exp (-(d / (2 : ℝ) ^ ((3 : ℝ) / 2)) * m ^ ((3 : ℝ) / 2)) := by
    let a := (L.val.2.val - L.val.1.val) ^ ((1 : ℝ) / 3)
    have hbound := abs_increment_tail_le P X (fun f => f L (0, 0)) E (m * a) hX
    have hmul : m * a / 2 = (m / 2) * a := by ring
    rw [hmul] at hbound
    have hE : P.toMeasure.real {f | (m / 2) * a < E f} ≤
        c * Real.exp (-d * (m / 2) ^ ((3 : ℝ) / 2)) := by
      refine (measureReal_mono ?_).trans hexcess
      intro f hf
      exact (mul_le_mul_of_nonneg_left hmin hhalf.le).trans_lt hf
    refine hbound.trans ((add_le_add (hheight L (m / 2) hhalf) hE).trans_eq ?_)
    rw [half_tail_exponent d m hm.le]
    ring
  exact ⟨hsplit J _ (min_le_right _ _) (hcompare.mono fun _ hf => hf.1),
    hsplit I _ (min_le_left _ _) (hcompare.mono fun _ hf => hf.2)⟩

-- The triangle inequality covers a strict difference event by two strict tails.
private theorem abs_sub_tail_le (P : ProbabilityMeasure DyadicLandscape)
    (X Y Z : DyadicLandscape → ℝ) (u : ℝ) :
    P.toMeasure.real {f | u + u < |X f - Y f|} ≤
      P.toMeasure.real {f | u < |X f - Z f|} + P.toMeasure.real {f | u < |Y f - Z f|} := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro f hf
  change u < |X f - Z f| ∨ u < |Y f - Z f|
  by_contra! hgood
  have htriangle := abs_sub_le (X f) (Z f) (Y f)
  rw [abs_sub_comm (Z f) (Y f)] at htriangle
  exact (not_lt_of_ge (htriangle.trans (add_le_add hgood.1 hgood.2))) hf

/-- The zero-spatial-endpoint time estimate in DOV `L:mod-sk`, with strict
exceedance and the maximum of the two endpoint discrepancies. The unit
one-point tail (`T:TW-airy`) and the excess-height estimate (`L:airy-max`)
are supplied separately. The latter is on scaled sheet products with conull
stabilization for `airySheetMeasurableComposition`. -/
theorem dyadicLandscape_zero_endpoint_time_tail
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hunit : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℝ, 0 < m →
      σ.toMeasure.real {q | m < |q (0, 0)|} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2)))
    (hexcess : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        let ν := (σ.toMeasure.map (continuumLandscapeScaleSheet a ha)).prod
          (σ.toMeasure.map (continuumLandscapeScaleSheet b hb))
        (∀ᵐ q ∂ν, q ∈ airySheetCompositionDomain) ∧
        ∀ m : ℝ, 0 < m →
          ν.real {q | m * min (a ^ ((1 : ℝ) / 3)) (b ^ ((1 : ℝ) / 3)) <
            airySheetMeasurableComposition q (0, 0) - (q.1 (0, 0) + q.2 (0, 0))} ≤
            c * Real.exp (-d * m ^ ((3 : ℝ) / 2))) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ (P : ProbabilityMeasure DyadicLandscape),
      IsDyadicLandscapeLaw σ P → ∀ (I J : DyadicInterval) (m : ℝ), 0 ≤ m →
      P.toMeasure.real {f | m * (max |I.val.1.val - J.val.1.val| |I.val.2.val - J.val.2.val|) ^
        ((1 : ℝ) / 3) < |f I (0, 0) - f J (0, 0)|} ≤ c * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨c₀, d₀, hc₀, hd₀, hunit⟩ := hunit
  obtain ⟨c₁, d₁, _, hd₁, hexcess⟩ := hexcess
  let c := max c₀ c₁
  let d := min d₀ d₁
  let d' := d / (2 : ℝ) ^ ((3 : ℝ) / 2)
  have hc : 0 < c := hc₀.trans_le (le_max_left _ _)
  have hd : 0 < d := lt_min hd₀ hd₁
  have hd' : 0 < d' := by dsimp [d']; positivity
  refine ⟨max 1 (4 * c), d' / (2 : ℝ) ^ ((3 : ℝ) / 2),
    zero_lt_one.trans_le (le_max_left _ _), by positivity, ?_⟩
  intro P hP
  have hwitness (cᵢ dᵢ m : ℝ) (hcᵢ : cᵢ ≤ c) (hdᵢ : d ≤ dᵢ) (hm : 0 ≤ m) :
      cᵢ * Real.exp (-dᵢ * m ^ ((3 : ℝ) / 2)) ≤
        c * Real.exp (-d * m ^ ((3 : ℝ) / 2)) := by
    refine (mul_le_mul_of_nonneg_right hcᵢ (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hdᵢ) (Real.rpow_nonneg hm _))) hc.le
  -- Choose one pair of constants for the unit-height and product estimates.
  have hheight (I : DyadicInterval) (m : ℝ) (hm : 0 < m) :
      P.toMeasure.real {f | m * (I.val.2.val - I.val.1.val) ^ ((1 : ℝ) / 3) < |f I (0, 0)|} ≤
        c * Real.exp (-d * m ^ ((3 : ℝ) / 2)) :=
    (zero_endpoint_height_tail σ P hP c₀ d₀ hunit I m hm).trans
      (hwitness c₀ d₀ m (le_max_left _ _) (min_le_left _ _) hm.le)
  have hadjacent (t r s : DyadicClock) (htr : t.val < r.val) (hrs : r.val < s.val)
      (m : ℝ) (hm : 0 < m) :=
    let ⟨hdom, htail⟩ := hexcess (r.val - t.val) (s.val - r.val) (sub_pos.mpr htr) (sub_pos.mpr hrs)
    adjacent_zero_endpoint_time_tail σ P hP c d hheight t r s htr hrs hdom
      (fun n hn => (htail n hn).trans
        (hwitness c₁ d₁ n (le_max_right _ _) (min_le_right _ _) hn.le)) m hm
  rintro ⟨⟨t₁, s₁⟩, h₁⟩ ⟨⟨t₂, s₂⟩, h₂⟩ m hm
  let I : DyadicInterval := ⟨(t₁, s₁), h₁⟩
  let J : DyadicInterval := ⟨(t₂, s₂), h₂⟩
  let δ := max |t₁.val - t₂.val| |s₁.val - s₂.val|
  have htδ : |t₁.val - t₂.val| ≤ δ := le_max_left _ _
  have hsδ : |s₁.val - s₂.val| ≤ δ := le_max_right _ _
  -- Equal clock coordinates give an empty strict event.
  change P.toMeasure.real {f | m * δ ^ ((1 : ℝ) / 3) < |f I (0, 0) - f J (0, 0)|} ≤ _
  by_cases hδ : δ = 0
  · have ht : t₁ = t₂ := Subtype.ext (sub_eq_zero.mp
      (abs_eq_zero.mp (le_antisymm (hδ ▸ htδ) (abs_nonneg _))))
    have hs : s₁ = s₂ := Subtype.ext (sub_eq_zero.mp
      (abs_eq_zero.mp (le_antisymm (hδ ▸ hsδ) (abs_nonneg _))))
    have hIJ : I = J := Subtype.ext (Prod.ext ht hs)
    have hempty : {f : DyadicLandscape |
        m * δ ^ ((1 : ℝ) / 3) < |f I (0, 0) - f J (0, 0)|} = ∅ := by
      ext f
      simp [hδ, hIJ]
    rw [hempty, measureReal_empty]
    positivity
  -- At zero threshold parameter the bound follows from total mass one.
  obtain rfl | hm := hm.eq_or_lt
  · simpa only [Real.zero_rpow (show (3 : ℝ) / 2 ≠ 0 by norm_num), mul_zero,
      Real.exp_zero, mul_one, zero_mul] using
      (measureReal_le_one.trans (le_max_left (1 : ℝ) (4 * c)) :
        P.toMeasure.real {f | 0 < |f I (0, 0) - f J (0, 0)|} ≤ max 1 (4 * c))
  let n := m / 2
  let u := n * δ ^ ((1 : ℝ) / 3)
  let B := 2 * c * Real.exp (-d' * n ^ ((3 : ℝ) / 2))
  have hn : 0 < n := by dsimp [n]; positivity
  have hu : 0 ≤ u := mul_nonneg hn.le (Real.rpow_nonneg ((abs_nonneg _).trans htδ) _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hwiden (X : DyadicLandscape → ℝ) (a : ℝ) (ha : 0 ≤ a) (haδ : a ≤ δ)
      (hX : P.toMeasure.real {f | n * a ^ ((1 : ℝ) / 3) < |X f|} ≤ B) :
      P.toMeasure.real {f | u < |X f|} ≤ B := by
    apply (measureReal_mono ?_).trans hX
    intro f hf
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha haδ (by norm_num)) hn.le).trans_lt hf
  -- The two one-endpoint estimates apply in either direction.
  have hstart (t v w : DyadicClock) (htv : t.val < v.val) (htw : t.val < w.val)
      (hvw : |v.val - w.val| ≤ δ) :
      P.toMeasure.real {f | u < |f ⟨(t, v), htv⟩ (0, 0) - f ⟨(t, w), htw⟩ (0, 0)|} ≤ B := by
    rcases lt_trichotomy v.val w.val with hlt | heq | hgt
    · have ha : w.val - v.val ≤ δ := by linarith [neg_abs_le (v.val - w.val)]
      exact hwiden _ _ (sub_nonneg.mpr hlt.le) ha
        (by simpa only [abs_sub_comm] using (hadjacent t v w htv hlt n hn).1)
    · have h : v = w := Subtype.ext heq
      subst w
      simpa only [sub_self, abs_zero, not_lt.mpr hu, Set.ofPred_false, measureReal_empty] using hB
    · exact hwiden _ _ (sub_nonneg.mpr hgt.le) ((le_abs_self _).trans hvw)
        (hadjacent t w v htw hgt n hn).1
  have hend (t v w : DyadicClock) (hvw : v.val < t.val) (hww : w.val < t.val)
      (hvwδ : |v.val - w.val| ≤ δ) :
      P.toMeasure.real {f | u < |f ⟨(v, t), hvw⟩ (0, 0) - f ⟨(w, t), hww⟩ (0, 0)|} ≤ B := by
    rcases lt_trichotomy v.val w.val with hlt | heq | hgt
    · have ha : w.val - v.val ≤ δ := by linarith [neg_abs_le (v.val - w.val)]
      exact hwiden _ _ (sub_nonneg.mpr hlt.le) ha (hadjacent v w t hlt hww n hn).2
    · have h : v = w := Subtype.ext heq
      subst w
      simpa only [sub_self, abs_zero, not_lt.mpr hu, Set.ofPred_false, measureReal_empty] using hB
    · exact hwiden _ _ (sub_nonneg.mpr hgt.le) ((le_abs_self _).trans hvwδ)
        (by simpa only [abs_sub_comm] using (hadjacent w v t hgt hvw n hn).2)
  have hshort (L : DyadicInterval) (hL : L.val.2.val - L.val.1.val ≤ δ) :
      P.toMeasure.real {f | u < |f L (0, 0)|} ≤ B := by
    have hrate : d' ≤ d := div_le_self hd.le (Real.one_le_rpow (by norm_num) (by norm_num))
    refine hwiden _ _ (sub_nonneg.mpr L.property.le) hL ((hheight L n hn).trans ?_)
    calc
      c * Real.exp (-d * n ^ ((3 : ℝ) / 2)) ≤ c * Real.exp (-d' * n ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hrate) (Real.rpow_nonneg hn.le _))) hc.le
      _ ≤ B := mul_le_mul_of_nonneg_right (by linarith [hc.le]) (Real.exp_pos _).le
  have htriangle (Z : DyadicLandscape → ℝ)
      (hleft : P.toMeasure.real {f | u < |f I (0, 0) - Z f|} ≤ B)
      (hright : P.toMeasure.real {f | u < |f J (0, 0) - Z f|} ≤ B) :
      P.toMeasure.real {f | m * δ ^ ((1 : ℝ) / 3) < |f I (0, 0) - f J (0, 0)|} ≤ B + B := by
    have hu : u + u = m * δ ^ ((1 : ℝ) / 3) := by dsimp [u, n]; ring
    rw [← hu]
    exact (abs_sub_tail_le P (fun f => f I (0, 0)) (fun f => f J (0, 0)) Z u).trans
      (add_le_add hleft hright)
  have htime : P.toMeasure.real {f | m * δ ^ ((1 : ℝ) / 3) < |f I (0, 0) - f J (0, 0)|} ≤
      B + B := by
    by_cases hover : t₁.val < s₂.val ∧ t₂.val < s₁.val
    · -- Positive overlap makes the source's mixed interval valid.
      let K : DyadicInterval := ⟨(t₁, s₂), hover.1⟩
      exact htriangle (fun f => f K (0, 0)) (hstart t₁ s₁ s₂ h₁ hover.1 hsδ)
        (hend s₂ t₂ t₁ h₂ hover.1 (by rwa [abs_sub_comm]))
    · -- If the intervals touch or are disjoint, each duration is at most δ.
      push Not at hover
      have hdurations : s₁.val - t₁.val ≤ δ ∧ s₂.val - t₂.val ≤ δ := by
        rcases le_or_gt s₂.val t₁.val with hsep | hcross
        · exact ⟨by linarith [le_abs_self (s₁.val - s₂.val)],
            by linarith [le_abs_self (t₁.val - t₂.val)]⟩
        · have hsep := hover hcross
          exact ⟨by linarith [neg_abs_le (t₁.val - t₂.val)],
            by linarith [neg_abs_le (s₁.val - s₂.val)]⟩
      exact htriangle (fun _ => 0) (by simpa only [sub_zero] using hshort I hdurations.1)
        (by simpa only [sub_zero] using hshort J hdurations.2)
  -- The second half-threshold changes the rate by the same fixed factor.
  refine htime.trans ?_
  dsimp [B, n]
  rw [half_tail_exponent d' m hm.le]
  rw [← add_mul, show 2 * c + 2 * c = 4 * c by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end PathLaws.DL
