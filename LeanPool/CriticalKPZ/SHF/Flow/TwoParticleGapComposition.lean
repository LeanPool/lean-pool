/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.SHF.Flow.TwoParticleGapKernel
public import LeanPool.CriticalPolymerMoments.SHF.Flow.HeatConvolutionENN
public import LeanPool.CriticalKPZ.SHF.Flow.ScalarCutUniqueness
public import LeanPool.CriticalPolymerMoments.SHF.DeltaBose.MomentKernelTwoL2
import Mathlib.Tactic

/-! # Convolution identities for the center and gap heat strands -/

@[expose] public section

open MeasureTheory Set
open Critical2DKPZ.DeltaBose
open scoped ENNReal

namespace Critical2DKPZ.SHF.Flow

/-- Pulling a measurable constant through the time triangle in the ENNReal
form. -/
theorem lintegral_const_mul_timeTriangle {h : ℝ} {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (c : ℝ≥0∞) :
    (∫⁻ r in Ioo (0 : ℝ) h, ∫⁻ u in Ioo r h, c * F r u) =
      c * ∫⁻ r in Ioo (0 : ℝ) h, ∫⁻ u in Ioo r h, F r u := by
  have hInner (r : ℝ) : Measurable (fun u : ℝ => F r u) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hOuter : Measurable (fun r : ℝ => ∫⁻ u in Ioo r h, F r u) :=
    measurable_lintegral_Ioo measurable_id measurable_const hF
  calc
    (∫⁻ r in Ioo (0 : ℝ) h, ∫⁻ u in Ioo r h, c * F r u) =
        ∫⁻ r in Ioo (0 : ℝ) h, c * ∫⁻ u in Ioo r h, F r u := by
          apply lintegral_congr_ae
          filter_upwards [] with r
          exact lintegral_const_mul c (hInner r)
    _ = c * ∫⁻ r in Ioo (0 : ℝ) h, ∫⁻ u in Ioo r h, F r u :=
      lintegral_const_mul c hOuter

/-- Fubini reverses the two integrations on an ordered positive-time triangle. -/
theorem lintegral_positiveTriangle_flip {b : ℝ} {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ v in Ioo (0 : ℝ) b, ∫⁻ w in Ioo v b, F v w) =
      ∫⁻ w in Ioo (0 : ℝ) b, ∫⁻ v in Ioo (0 : ℝ) w, F v w := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < b}
  let G : ℝ → ℝ → ℝ≥0∞ := fun v w => if (v, w) ∈ S then F v w else 0
  have hS : MeasurableSet S := by
    dsimp [S]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hG : Measurable (Function.uncurry G) := by
    dsimp [G]
    exact Measurable.ite hS hF measurable_const
  have hleft : (∫⁻ v in Ioo (0 : ℝ) b, ∫⁻ w in Ioo v b, F v w) =
      ∫⁻ v, ∫⁻ w, G v w := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr_ae
    filter_upwards [] with v
    by_cases hv : v ∈ Ioo (0 : ℝ) b
    · simp only [Set.indicator_of_mem hv]
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr_ae
      filter_upwards [] with w
      by_cases hw : w ∈ Ioo v b
      · have hcond : (v, w) ∈ S := by
          dsimp [S]
          exact ⟨hv.1, ⟨hw.1, hw.2⟩⟩
        change Set.indicator (Ioo v b) (fun w => F v w) w = G v w
        rw [Set.indicator_of_mem hw]
        change F v w = (if (v, w) ∈ S then F v w else 0)
        rw [ite_eq_left hcond]
      · have hcond : (v, w) ∉ S := by
          dsimp [S]
          rintro ⟨_, hvw, hwb⟩
          exact hw ⟨hvw, hwb⟩
        change Set.indicator (Ioo v b) (fun w => F v w) w = G v w
        rw [Set.indicator_of_notMem hw]
        change 0 = (if (v, w) ∈ S then F v w else 0)
        rw [ite_eq_right hcond]
    · have hcond (w : ℝ) : (v, w) ∉ S := by
        dsimp [S]
        rintro ⟨hv0, hvw, hwb⟩
        exact hv ⟨hv0, hvw.trans hwb⟩
      simp only [Set.indicator_of_notMem hv]
      symm
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [] with w
      change (if (v, w) ∈ S then F v w else 0) = 0
      rw [ite_eq_right (hcond w)]
  have hright : (∫⁻ w in Ioo (0 : ℝ) b, ∫⁻ v in Ioo (0 : ℝ) w, F v w) =
      ∫⁻ w, ∫⁻ v, G v w := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr_ae
    filter_upwards [] with w
    by_cases hw : w ∈ Ioo (0 : ℝ) b
    · simp only [Set.indicator_of_mem hw]
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr_ae
      filter_upwards [] with v
      by_cases hv : v ∈ Ioo (0 : ℝ) w
      · have hcond : (v, w) ∈ S := by
          dsimp [S]
          exact ⟨hv.1, ⟨hv.2, hw.2⟩⟩
        change Set.indicator (Ioo (0 : ℝ) w) (fun v => F v w) v = G v w
        rw [Set.indicator_of_mem hv]
        change F v w = (if (v, w) ∈ S then F v w else 0)
        rw [ite_eq_left hcond]
      · have hcond : (v, w) ∉ S := by
          dsimp [S]
          rintro ⟨hv0, hvw, _⟩
          exact hv ⟨hv0, hvw⟩
        change Set.indicator (Ioo (0 : ℝ) w) (fun v => F v w) v = G v w
        rw [Set.indicator_of_notMem hv]
        change 0 = (if (v, w) ∈ S then F v w else 0)
        rw [ite_eq_right hcond]
    · have hcond (v : ℝ) : (v, w) ∉ S := by
        dsimp [S]
        rintro ⟨hv0, hvw, hwb⟩
        exact hw ⟨hv0.trans hvw, hwb⟩
      simp only [Set.indicator_of_notMem hw]
      symm
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [] with v
      change (if (v, w) ∈ S then F v w else 0) = 0
      rw [ite_eq_right (hcond v)]
  calc
    _ = ∫⁻ v, ∫⁻ w, G v w := hleft
    _ = ∫⁻ w, ∫⁻ v, G v w := lintegral_lintegral_swap hG.aemeasurable
    _ = _ := hright.symm

/-- The scalar cut identity in product Lebesgue coordinates, in the form used
when a collision interval crosses a fixed time cut. -/
theorem scalarCutKernelENN_ae_eq_sum_product (θ : ℝ) :
    ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume),
      0 < q.1 → 0 < q.2 →
        scalarCutKernelENN θ q.1 q.2 =
          ENNReal.ofReal (scalarDensity θ (q.1 + q.2)) := by
  let Q : Set Plane := Critical2DKPZ.Analysis.positiveQuadrant
  have hQ : MeasurableSet Q := by
    change MeasurableSet ({p : Plane | 0 < p 0} ∩ {p | 0 < p 1})
    exact (measurableSet_lt measurable_const (by fun_prop)).inter
      (measurableSet_lt measurable_const (by fun_prop))
  have hplane := scalarCutKernelENN_ae_eq_ofReal_scalarDensity_sum θ
  have hplane' : ∀ᵐ p ∂volume,
      p ∈ Q → scalarCutKernelENN θ (planeCoordEquiv p).1 (planeCoordEquiv p).2 =
        ENNReal.ofReal (scalarDensity θ (p 0 + p 1)) :=
    ae_imp_of_ae_restrict hplane
  have hcoords := measurePreserving_planeCoordEquiv.symm.quasiMeasurePreserving.ae hplane'
  filter_upwards [hcoords] with q hq
  have hpos : planeCoordEquiv.symm q ∈ Q ↔ 0 < q.1 ∧ 0 < q.2 := by
    simp [Q, planeCoordEquiv, Critical2DKPZ.Analysis.positiveQuadrant,
      MeasurableEquiv.trans_apply]
  intro hq₁ hq₂
  have hqQ : planeCoordEquiv.symm q ∈ Q := hpos.mpr ⟨hq₁, hq₂⟩
  have h := hq hqQ
  simpa [planeCoordEquiv, MeasurableEquiv.trans_apply] using h


/-- The scalar cut identity remains valid after reflecting its first time
coordinate inside a bounded interval. -/
theorem scalarCutKernelENN_ae_eq_sum_reflect (θ a : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      p.1 ∈ Ioo (0 : ℝ) a → 0 < p.2 →
        scalarCutKernelENN θ (a - p.1) p.2 =
          ENNReal.ofReal (scalarDensity θ (a - p.1 + p.2)) := by
  let τ : ℝ × ℝ → ℝ × ℝ := fun p => (a - p.1, p.2)
  have hτ : MeasurePreserving τ (volume.prod volume) (volume.prod volume) :=
    (volume.measurePreserving_sub_left a).prod (MeasurePreserving.id volume)
  have h := hτ.quasiMeasurePreserving.ae (scalarCutKernelENN_ae_eq_sum_product θ)
  filter_upwards [h] with p hp
  intro hp₁ hp₂
  have hpos₁ : 0 < a - p.1 := sub_pos.mpr hp₁.2
  simpa only [τ] using hp hpos₁ hp₂

/-- Integrating the reflected scalar cut kernel over a rectangle is the same
as integrating the scalar density at the sum of the cut durations. -/
theorem lintegral_scalarCutKernelENN_reflect_rect {θ a b : ℝ}
    {W : ℝ × ℝ → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ v in Ioo (0 : ℝ) b,
      W (r, v) * scalarCutKernelENN θ (a - r) v) =
    (∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ v in Ioo (0 : ℝ) b,
      W (r, v) * ENNReal.ofReal (scalarDensity θ (a - r + v))) := by
  let R : Set (ℝ × ℝ) := Ioo (0 : ℝ) a ×ˢ Ioo (0 : ℝ) b
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => W p * scalarCutKernelENN θ (a - p.1) p.2
  let G : ℝ × ℝ → ℝ≥0∞ := fun p => W p *
    ENNReal.ofReal (scalarDensity θ (a - p.1 + p.2))
  have hF : Measurable F := by
    dsimp [F]
    exact hW.mul ((measurable_scalarCutKernelENN θ).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  have hG : Measurable G := by
    dsimp [G]
    exact hW.mul ((measurable_scalarDensity.comp (by fun_prop :
      Measurable (fun p : ℝ × ℝ => (θ, a - p.1 + p.2)))).ennreal_ofReal)
  have hR : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hEq : ∫⁻ p in R, F p ∂(volume.prod volume) =
      ∫⁻ p in R, G p ∂(volume.prod volume) := by
    apply lintegral_congr_ae
    filter_upwards [(scalarCutKernelENN_ae_eq_sum_reflect θ a).filter_mono ae_restrict_le,
      ae_restrict_mem hR] with p hp hmem
    change p.1 ∈ Ioo (0 : ℝ) a ∧ p.2 ∈ Ioo (0 : ℝ) b at hmem
    have hcut := hp hmem.1 hmem.2.1
    simp only [F, G]
    rw [hcut]
  calc
    _ = ∫⁻ p in R, F p ∂(volume.prod volume) := by
      rw [setLIntegral_prod F (hF.aemeasurable.restrict)]
    _ = ∫⁻ p in R, G p ∂(volume.prod volume) := hEq
    _ = _ := by rw [setLIntegral_prod G (hG.aemeasurable.restrict)]

/-- Fubini exchanges two bounded interval variables. -/
theorem lintegral_Ioo_rectangle_swap {a b c d : ℝ} {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x in Ioo a b, ∫⁻ y in Ioo c d, F x y) =
      ∫⁻ y in Ioo c d, ∫⁻ x in Ioo a b, F x y := by
  exact lintegral_lintegral_swap hF.aemeasurable

private theorem measurable_gap_collision_time_integrand
    {W : Type*} [MeasurableSpace W] (θ t : ℝ) {X Y : W → Plane}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun q : W × (ℝ × ℝ) =>
      ENNReal.ofReal (4 * Real.pi * scalarDensity θ (q.2.2 - q.2.1)) *
        (ENNReal.ofReal (heatKernel (2 * q.2.1) (X q.1)) *
          ENNReal.ofReal (heatKernel (2 * (t - q.2.2)) (Y q.1)))) := by
  have hDensity : Measurable (fun q : W × (ℝ × ℝ) =>
      4 * Real.pi * scalarDensity θ (q.2.2 - q.2.1)) :=
    measurable_const.mul (measurable_scalarDensity.comp
      (measurable_const.prodMk (measurable_snd.snd.sub measurable_snd.fst)))
  have hX' : Measurable (fun q : W × (ℝ × ℝ) => X q.1) := hX.comp measurable_fst
  have hY' : Measurable (fun q : W × (ℝ × ℝ) => Y q.1) := hY.comp measurable_fst
  have hStart : Measurable (fun q : W × (ℝ × ℝ) => heatKernel (2 * q.2.1) (X q.1)) := by
    unfold heatKernel
    fun_prop
  have hEnd : Measurable (fun q : W × (ℝ × ℝ) => heatKernel (2 * (t - q.2.2)) (Y q.1)) := by
    unfold heatKernel
    fun_prop
  exact hDensity.ennreal_ofReal.mul (hStart.ennreal_ofReal.mul hEnd.ennreal_ofReal)

private theorem lintegral_ordered_pair_rectangle (a b : ℝ)
    {F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ p in {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a},
      ∫⁻ q in {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < b}, F p q) =
      ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a,
        ∫⁻ s in Ioo (0 : ℝ) b, ∫⁻ v in Ioo s b, F (r, u) (s, v) := by
  let SA : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a}
  let SB : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < b}
  have hSA : MeasurableSet SA := by
    dsimp [SA]
    measurability
  have hSB : MeasurableSet SB := by
    dsimp [SB]
    measurability
  have hInner (p : ℝ × ℝ) :
      (∫⁻ q in SB, F p q) =
        ∫⁻ s in Ioo (0 : ℝ) b, ∫⁻ v in Ioo s b, F p (s, v) := by
    rw [← lintegral_indicator hSB]
    exact (Critical2DKPZ.DeltaBose.lintegral_orderedPair_eq b (F := fun s v => F p (s, v))
      (hF.comp (measurable_const.prodMk measurable_id))).symm
  have hOuter : Measurable (fun p : ℝ × ℝ => ∫⁻ q in SB, F p q) :=
    hF.lintegral_prod_right (ν := volume.restrict SB)
  calc
    (∫⁻ p in SA, ∫⁻ q in SB, F p q) =
        ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a, ∫⁻ q in SB, F (r, u) q := by
      rw [← lintegral_indicator hSA]
      exact (Critical2DKPZ.DeltaBose.lintegral_orderedPair_eq a
        (F := fun r u => ∫⁻ q in SB, F (r, u) q) hOuter).symm
    _ = _ := by simp_rw [hInner]

private theorem lintegral_colliding_gap_heat_at_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ z : Plane, ENNReal.ofReal (heatKernel (2 * a) z) *
      ENNReal.ofReal (heatKernel (2 * b) z)) =
      ENNReal.ofReal ((4 * Real.pi * (a + b))⁻¹) := by
  have hconv := lintegral_heatKernel_initialProduct
    (mul_pos (show 0 < (2 : ℝ) by norm_num) ha)
    (mul_pos (show 0 < (2 : ℝ) by norm_num) hb) (0 : Plane) (0 : Plane)
  calc
    _ = ENNReal.ofReal (heatKernel (2 * (a + b)) (0 : Plane)) := by
      simpa only [sub_zero, zero_sub, sub_self, heatKernel_neg,
        show 2 * a + 2 * b = 2 * (a + b) by ring] using hconv
    _ = _ := by
      rw [heatKernel_at_zero]
      congr 2
      ring

private noncomputable def supported_gapCollisionIntegrand (a θ : ℝ) (X Y : Plane → Plane)
    (z : Plane) (p : ℝ × ℝ) : ℝ≥0∞ :=
  {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a}.indicator (fun q =>
    ENNReal.ofReal (4 * Real.pi * scalarDensity θ (q.2 - q.1)) *
      (ENNReal.ofReal (heatKernel (2 * q.1) (X z)) *
        ENNReal.ofReal (heatKernel (2 * (a - q.2)) (Y z)))) p

private theorem lintegral_gap_collision_bridges_eq
    (a b θ : ℝ) (x y : Plane) (p q : ℝ × ℝ) :
  let SA : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a}
  let SB : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < b}
  let FA := supported_gapCollisionIntegrand a θ (fun _ => x) id
  let FB := supported_gapCollisionIntegrand b θ id (fun _ => y)
  let H : Plane → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ≥0∞ :=
    fun z q => FA z q.1 * FB z q.2
  let K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun q => ∫⁻ z : Plane, H z q
  let Base : (ℝ × ℝ) → (ℝ × ℝ) → ℝ≥0∞ := fun p q =>
    ENNReal.ofReal (4 * Real.pi * scalarDensity θ (p.2 - p.1)) *
      (ENNReal.ofReal (heatKernel (2 * p.1) x) *
        (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (q.2 - q.1)) *
          (ENNReal.ofReal (heatKernel (2 * (b - q.2)) y) *
            ENNReal.ofReal ((4 * Real.pi * (a - p.2 + q.1))⁻¹))))
  K (p, q) = if p ∈ SA ∧ q ∈ SB then Base p q else 0 := by
  intro SA SB FA FB H K Base
  by_cases hp : p ∈ SA
  · by_cases hq : q ∈ SB
    · have hpoint (z : Plane) : H z (p, q) =
          (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (p.2 - p.1)) *
            (ENNReal.ofReal (heatKernel (2 * p.1) x) *
              (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (q.2 - q.1)) *
                ENNReal.ofReal (heatKernel (2 * (b - q.2)) y)))) *
            (ENNReal.ofReal (heatKernel (2 * (a - p.2)) z) *
              ENNReal.ofReal (heatKernel (2 * q.1) z)) := by
        have hp' : p ∈ {r : ℝ × ℝ | 0 < r.1 ∧ r.1 < r.2 ∧ r.2 < a} := hp
        have hq' : q ∈ {r : ℝ × ℝ | 0 < r.1 ∧ r.1 < r.2 ∧ r.2 < b} := hq
        simp only [H, FA, FB, supported_gapCollisionIntegrand, Set.indicator_of_mem hp',
          Set.indicator_of_mem hq', id_eq]
        ac_rfl
      have hmHeat : Measurable (fun z : Plane =>
          ENNReal.ofReal (heatKernel (2 * (a - p.2)) z) *
            ENNReal.ofReal (heatKernel (2 * q.1) z)) := by
        exact ((measurable_heatKernel (2 * (a - p.2))).ennreal_ofReal).mul
          ((measurable_heatKernel (2 * q.1)).ennreal_ofReal)
      have hconv := lintegral_colliding_gap_heat_at_zero
        (sub_pos.mpr hp.2.2) hq.1
      calc
        K (p, q) = ∫⁻ z : Plane,
            (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (p.2 - p.1)) *
              (ENNReal.ofReal (heatKernel (2 * p.1) x) *
                (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (q.2 - q.1)) *
                  ENNReal.ofReal (heatKernel (2 * (b - q.2)) y)))) *
              (ENNReal.ofReal (heatKernel (2 * (a - p.2)) z) *
                ENNReal.ofReal (heatKernel (2 * q.1) z)) := by
                apply lintegral_congr_ae
                filter_upwards [] with z
                exact hpoint z
        _ = (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (p.2 - p.1)) *
              (ENNReal.ofReal (heatKernel (2 * p.1) x) *
                (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (q.2 - q.1)) *
                  ENNReal.ofReal (heatKernel (2 * (b - q.2)) y)))) *
              ∫⁻ z : Plane,
                ENNReal.ofReal (heatKernel (2 * (a - p.2)) z) *
                  ENNReal.ofReal (heatKernel (2 * q.1) z) :=
                lintegral_const_mul _ hmHeat
        _ = Base p q := by
              rw [hconv]
              dsimp [Base]
              ac_rfl
        _ = if p ∈ SA ∧ q ∈ SB then Base p q else 0 := by
              rw [ite_eq_left ⟨hp, hq⟩]
    · have hz (z : Plane) : H z (p, q) = 0 := by
        have hq' : q ∉ {r : ℝ × ℝ | 0 < r.1 ∧ r.1 < r.2 ∧ r.2 < b} := hq
        simp only [H, FB, supported_gapCollisionIntegrand, Set.indicator_of_notMem hq', mul_zero]
      simp [K, hz, hp, hq]
  · have hz (z : Plane) : H z (p, q) = 0 := by
      have hp' : p ∉ {r : ℝ × ℝ | 0 < r.1 ∧ r.1 < r.2 ∧ r.2 < a} := hp
      simp only [H, FA, supported_gapCollisionIntegrand, Set.indicator_of_notMem hp', zero_mul]
    simp [K, hz, hp]

private theorem lintegral_product_kernel_actions
    {E X Y : Type*} [MeasurableSpace E] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure E) (ν : Measure X) (ρ : Measure Y)
    [SFinite μ] [SFinite ν] [SFinite ρ]
    {F : E → X → ℝ≥0∞} {G : E → Y → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (hG : Measurable (Function.uncurry G)) :
    (∫⁻ z, (∫⁻ x, F z x ∂ν) * (∫⁻ y, G z y ∂ρ) ∂μ) =
      ∫⁻ p : X × Y, ∫⁻ z, F z p.1 * G z p.2 ∂μ ∂ν.prod ρ := by
  let H : E → X × Y → ℝ≥0∞ := fun z p => F z p.1 * G z p.2
  have hH : Measurable (Function.uncurry H) :=
    (hF.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hG.comp (measurable_fst.prodMk measurable_snd.snd))
  calc
    _ = ∫⁻ z, ∫⁻ x, ∫⁻ y, H z (x, y) ∂ρ ∂ν ∂μ := by
      apply lintegral_congr
      intro z
      exact (lintegral_lintegral_mul
        ((hF.comp (measurable_const.prodMk measurable_id)).aemeasurable)
        ((hG.comp (measurable_const.prodMk measurable_id)).aemeasurable)).symm
    _ = ∫⁻ z, ∫⁻ p : X × Y, H z p ∂ν.prod ρ ∂μ := by
      apply lintegral_congr
      intro z
      exact lintegral_lintegral
        ((hH.comp (measurable_const.prodMk measurable_id)).aemeasurable)
    _ = _ := lintegral_lintegral_swap hH.aemeasurable

private noncomputable def gapCollisionBridgeIntegrand (a b θ : ℝ) (x y : Plane)
    (p q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * Real.pi * scalarDensity θ (p.2 - p.1)) *
    (ENNReal.ofReal (heatKernel (2 * p.1) x) *
      (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (q.2 - q.1)) *
        (ENNReal.ofReal (heatKernel (2 * (b - q.2)) y) *
          ENNReal.ofReal ((4 * Real.pi * (a - p.2 + q.1))⁻¹))))

private theorem measurable_gapCollisionBridgeIntegrand (a b θ : ℝ) (x y : Plane) :
    Measurable (Function.uncurry (gapCollisionBridgeIntegrand a b θ x y)) := by
  unfold Function.uncurry gapCollisionBridgeIntegrand
  have hmCoeff₁ : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      4 * Real.pi * scalarDensity θ (w.1.2 - w.1.1)) := by
    exact measurable_const.mul (measurable_scalarDensity.comp (by fun_prop :
      Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (θ, w.1.2 - w.1.1))))
  have hmHeat₁ : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      heatKernel (2 * w.1.1) x) := by
    unfold heatKernel
    fun_prop
  have hmCoeff₂ : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      4 * Real.pi * scalarDensity θ (w.2.2 - w.2.1)) := by
    exact measurable_const.mul (measurable_scalarDensity.comp (by fun_prop :
      Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => (θ, w.2.2 - w.2.1))))
  have hmHeat₂ : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      heatKernel (2 * (b - w.2.2)) y) := by
    unfold heatKernel
    fun_prop
  have hmRecip : Measurable (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
      (4 * Real.pi * (a - w.1.2 + w.2.1))⁻¹) := by fun_prop
  exact hmCoeff₁.ennreal_ofReal.mul (hmHeat₁.ennreal_ofReal.mul
    (hmCoeff₂.ennreal_ofReal.mul (hmHeat₂.ennreal_ofReal.mul hmRecip.ennreal_ofReal)))

private theorem lintegral_eq_of_supported_kernel
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [SFinite μ] [SFinite ν] {S : Set E} {T : Set F}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    {K : E × F → ℝ≥0∞} {G : E → F → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hK : ∀ p, K p = (S ×ˢ T).indicator (Function.uncurry G) p) :
    (∫⁻ p, K p ∂μ.prod ν) = ∫⁻ x in S, ∫⁻ y in T, G x y ∂ν ∂μ := by
  calc
    _ = ∫⁻ p, (S ×ˢ T).indicator (Function.uncurry G) p ∂μ.prod ν :=
      lintegral_congr hK
    _ = ∫⁻ p in S ×ˢ T, Function.uncurry G p ∂μ.prod ν :=
      lintegral_indicator (hS.prod hT) _
    _ = _ := setLIntegral_prod _ hG.aemeasurable.restrict

private theorem measurable_slice_at {E F G : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace G] {f : E → F → G}
    (hf : Measurable (Function.uncurry f)) (z : E) : Measurable (f z) :=
  hf.comp (measurable_const.prodMk measurable_id)

private theorem gapCollisionKernel_eq_lintegral (a θ : ℝ) {X Y : Plane → Plane}
    (hX : Measurable X) (hY : Measurable Y) :
    Measurable (Function.uncurry (supported_gapCollisionIntegrand a θ X Y)) ∧
      ∀ z, twoParticleGapCollisionKernel θ a (X z) (Y z) =
        ∫⁻ p, supported_gapCollisionIntegrand a θ X Y z p ∂volume.prod volume := by
  let F (p : ℝ × ℝ) (z : Plane) :=
    ENNReal.ofReal (4 * Real.pi * scalarDensity θ (p.2 - p.1)) *
      (ENNReal.ofReal (heatKernel (2 * p.1) (X z)) *
        ENNReal.ofReal (heatKernel (2 * (a - p.2)) (Y z)))
  have hF : Measurable (Function.uncurry (fun z p => F p z)) :=
    measurable_gap_collision_time_integrand θ a hX hY
  have hSA : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a} := by measurability
  have hsupport : MeasurableSet {q : Plane × (ℝ × ℝ) |
      0 < q.2.1 ∧ q.2.1 < q.2.2 ∧ q.2.2 < a} :=
    measurableSet_preimage measurable_snd hSA
  refine ⟨?_, fun z => ?_⟩
  · exact hF.indicator hsupport
  · have hslice := measurable_slice_at hF z
    exact Critical2DKPZ.DeltaBose.lintegral_orderedPair_eq a (F := fun r u => F (r, u) z) hslice

/-- The product of two gap collision contributions is the four-time integral
with the reciprocal free bridge between the collisions. -/
theorem twoParticleGapCollisionKernel_mul_collision_quadIntegral
    {a b θ : ℝ} (x y : Plane) :
    (∫⁻ z : Plane,
      twoParticleGapCollisionKernel θ a x z * twoParticleGapCollisionKernel θ b z y) =
      ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a,
        ∫⁻ s in Ioo (0 : ℝ) b, ∫⁻ v in Ioo s b,
          ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
            (ENNReal.ofReal (heatKernel (2 * r) x) *
              (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (v - s)) *
                (ENNReal.ofReal (heatKernel (2 * (b - v)) y) *
                  ENNReal.ofReal ((4 * Real.pi * (a - u + s))⁻¹)))) := by
  let SA : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < a}
  let SB : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < b}
  let FA := supported_gapCollisionIntegrand a θ (fun _ => x) id
  let FB := supported_gapCollisionIntegrand b θ id (fun _ => y)
  have hSA : MeasurableSet SA := by
    dsimp [SA]
    measurability
  have hSB : MeasurableSet SB := by
    dsimp [SB]
    measurability
  obtain ⟨hFA, hCA⟩ := gapCollisionKernel_eq_lintegral a θ
    (measurable_const (a := x)) measurable_id
  obtain ⟨hFB, hCB⟩ := gapCollisionKernel_eq_lintegral b θ
    measurable_id (measurable_const (a := y))
  let K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    ∫⁻ z : Plane, FA z q.1 * FB z q.2
  let Base := gapCollisionBridgeIntegrand a b θ x y
  have hBase := measurable_gapCollisionBridgeIntegrand a b θ x y
  have hKval (p q : ℝ × ℝ) :
      K (p, q) = if p ∈ SA ∧ q ∈ SB then Base p q else 0 :=
    lintegral_gap_collision_bridges_eq a b θ x y p q
  calc
    _ = ∫⁻ q : (ℝ × ℝ) × (ℝ × ℝ), K q
          ∂((volume.prod volume).prod (volume.prod volume)) := by
      rw [show (fun z : Plane =>
          twoParticleGapCollisionKernel θ a x z * twoParticleGapCollisionKernel θ b z y) =
          fun z => (∫⁻ p, FA z p ∂volume.prod volume) *
            (∫⁻ p, FB z p ∂volume.prod volume) from
        funext fun z => congrArg₂ (· * ·) (hCA z) (hCB z)]
      exact lintegral_product_kernel_actions volume (volume.prod volume)
        (volume.prod volume) hFA hFB
    _ = ∫⁻ p in SA, ∫⁻ q in SB, Base p q :=
      lintegral_eq_of_supported_kernel (volume.prod volume) (volume.prod volume) hSA hSB hBase
        (fun q => by
          rcases q with ⟨p, q⟩
          rw [hKval]
          by_cases hpq : p ∈ SA ∧ q ∈ SB
          · rw [ite_eq_left hpq, Set.indicator_of_mem hpq]
            rfl
          · rw [ite_eq_right hpq, Set.indicator_of_notMem hpq])
    _ = ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a,
          ∫⁻ s in Ioo (0 : ℝ) b, ∫⁻ v in Ioo s b,
            ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
              (ENNReal.ofReal (heatKernel (2 * r) x) *
                (ENNReal.ofReal (4 * Real.pi * scalarDensity θ (v - s)) *
                  (ENNReal.ofReal (heatKernel (2 * (b - v)) y) *
                    ENNReal.ofReal ((4 * Real.pi * (a - u + s))⁻¹)))) :=
          lintegral_ordered_pair_rectangle a b hBase


/-- The center heat strand in the two-particle coordinates composes by the
ordinary planar heat semigroup. -/
theorem lintegral_twoParticle_center_heat_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : Plane) :
    (∫⁻ z : Plane,
      ENNReal.ofReal (heatKernel (a / 2) (z - x)) *
        ENNReal.ofReal (heatKernel (b / 2) (y - z))) =
      ENNReal.ofReal (heatKernel ((a + b) / 2) (y - x)) := by
  simpa only [show a / 2 + b / 2 = (a + b) / 2 by ring] using
    lintegral_heatKernel_initialProduct
      (div_pos ha (by norm_num : (0 : ℝ) < 2))
      (div_pos hb (by norm_num : (0 : ℝ) < 2)) x y

/-- The relative free strand composes by the planar heat semigroup with relative time `2t`. -/
theorem lintegral_twoParticle_gapHeat_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : Plane) :
    (∫⁻ z : Plane,
      ENNReal.ofReal (heatKernel (2 * a) (z - x)) *
        ENNReal.ofReal (heatKernel (2 * b) (y - z))) =
      ENNReal.ofReal (heatKernel (2 * (a + b)) (y - x)) := by
  simpa only [show 2 * a + 2 * b = 2 * (a + b) by ring] using
    lintegral_heatKernel_initialProduct
      (mul_pos (show 0 < (2 : ℝ) by norm_num) ha)
      (mul_pos (show 0 < (2 : ℝ) by norm_num) hb) x y


/-- The free relative-coordinate kernels compose. -/
theorem twoParticleGapFreeKernel_semigroup {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : Plane) :
    (∫⁻ z : Plane,
      twoParticleGapFreeKernel a x z * twoParticleGapFreeKernel b z y) =
      twoParticleGapFreeKernel (a + b) x y := by
  simpa only [twoParticleGapFreeKernel] using
    lintegral_twoParticle_gapHeat_mul ha hb x y

/-- A collision completed before the cut composes with a free strand to give
the corresponding part of the longer collision triangle. -/
theorem twoParticleGapCollision_free_piece {a b θ : ℝ} (hb : 0 < b)
    (x y : Plane) :
    (∫⁻ z : Plane,
      twoParticleGapCollisionKernel θ a x z * twoParticleGapFreeKernel b z y) =
      ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a,
        ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
          (ENNReal.ofReal (heatKernel (2 * r) x) *
            ENNReal.ofReal (heatKernel (2 * (a + b - u)) y)) := by
  let H : ℝ → ℝ → Plane → ℝ≥0∞ := fun r u z =>
    ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
      (ENNReal.ofReal (heatKernel (2 * r) x) *
        (ENNReal.ofReal (heatKernel (2 * (a - u)) z) *
          ENNReal.ofReal (heatKernel (2 * b) (y - z))))
  have hH : Measurable (fun q : (ℝ × ℝ) × Plane => H q.1.1 q.1.2 q.2) := by
    dsimp [H]
    have hmCoeff : Measurable (fun q : (ℝ × ℝ) × Plane =>
        4 * Real.pi * scalarDensity θ (q.1.2 - q.1.1)) := by
      exact measurable_const.mul (measurable_scalarDensity.comp (by fun_prop :
        Measurable (fun q : (ℝ × ℝ) × Plane => (θ, q.1.2 - q.1.1))))
    have hmStart : Measurable (fun q : (ℝ × ℝ) × Plane =>
        heatKernel (2 * q.1.1) x) := by
      unfold heatKernel
      fun_prop
    have hmTail : Measurable (fun q : (ℝ × ℝ) × Plane =>
        heatKernel (2 * (a - q.1.2)) q.2) := by
      unfold heatKernel
      fun_prop
    have hmFree : Measurable (fun q : (ℝ × ℝ) × Plane =>
        heatKernel (2 * b) (y - q.2)) :=
      (measurable_heatKernel (2 * b)).comp (measurable_const.sub measurable_snd)
    exact hmCoeff.ennreal_ofReal.mul (hmStart.ennreal_ofReal.mul
      (hmTail.ennreal_ofReal.mul hmFree.ennreal_ofReal))
  have htimeSwap :=
    Critical2DKPZ.DeltaBose.lintegral_timeTriangle_configuration_swap
      (μ := volume) a hH
  calc
    (∫⁻ z : Plane,
        twoParticleGapCollisionKernel θ a x z * twoParticleGapFreeKernel b z y) =
        ∫⁻ z : Plane, ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a, H r u z := by
          apply lintegral_congr_ae
          filter_upwards [] with z
          let B : ℝ → ℝ → ℝ≥0∞ := fun r u =>
            ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
              (ENNReal.ofReal (heatKernel (2 * r) x) *
                ENNReal.ofReal (heatKernel (2 * (a - u)) z))
          have hB : Measurable (Function.uncurry B) := by
            dsimp [B]
            have hmCoeff : Measurable (fun p : ℝ × ℝ =>
                4 * Real.pi * scalarDensity θ (p.2 - p.1)) := by
              exact measurable_const.mul (measurable_scalarDensity.comp (by fun_prop :
                Measurable (fun p : ℝ × ℝ => (θ, p.2 - p.1))))
            have hmStart : Measurable (fun p : ℝ × ℝ => heatKernel (2 * p.1) x) := by
              unfold heatKernel
              fun_prop
            have hmTail : Measurable (fun p : ℝ × ℝ =>
                heatKernel (2 * (a - p.2)) z) := by
              unfold heatKernel
              fun_prop
            exact hmCoeff.ennreal_ofReal.mul
              (hmStart.ennreal_ofReal.mul hmTail.ennreal_ofReal)
          have hpull := lintegral_const_mul_timeTriangle (h := a) hB
            (ENNReal.ofReal (heatKernel (2 * b) (y - z)))
          change (∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a, B r u) *
              ENNReal.ofReal (heatKernel (2 * b) (y - z)) =
            ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a, H r u z
          calc
            _ = ENNReal.ofReal (heatKernel (2 * b) (y - z)) *
                  ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a, B r u := mul_comm _ _
            _ = ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a,
                  ENNReal.ofReal (heatKernel (2 * b) (y - z)) * B r u := hpull.symm
            _ = ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a, H r u z := by
                  apply lintegral_congr_ae
                  filter_upwards [] with r
                  apply lintegral_congr_ae
                  filter_upwards [] with u
                  dsimp [H, B]
                  ac_rfl
    _ = ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a, ∫⁻ z : Plane, H r u z :=
      htimeSwap
    _ = ∫⁻ r in Ioo (0 : ℝ) a, ∫⁻ u in Ioo r a,
          ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
            (ENNReal.ofReal (heatKernel (2 * r) x) *
              ENNReal.ofReal (heatKernel (2 * (a + b - u)) y)) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          let c : ℝ≥0∞ := ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
            ENNReal.ofReal (heatKernel (2 * r) x)
          have hTailMeas : Measurable (fun z : Plane =>
              ENNReal.ofReal (heatKernel (2 * (a - u)) z) *
                ENNReal.ofReal (heatKernel (2 * b) (y - z))) := by
            exact ((measurable_heatKernel (2 * (a - u))).ennreal_ofReal).mul
              (((measurable_heatKernel (2 * b)).comp
                (measurable_const.sub measurable_id)).ennreal_ofReal)
          have hconv : (∫⁻ z : Plane,
              ENNReal.ofReal (heatKernel (2 * (a - u)) z) *
                ENNReal.ofReal (heatKernel (2 * b) (y - z))) =
              ENNReal.ofReal (heatKernel (2 * (a + b - u)) y) := by
            simpa only [show 2 * (a - u) + 2 * b = 2 * (a + b - u) by ring,
              sub_zero] using
                lintegral_heatKernel_initialProduct
                  (mul_pos (show 0 < (2 : ℝ) by norm_num) (sub_pos.mpr hu.2))
                  (mul_pos (show 0 < (2 : ℝ) by norm_num) hb) (0 : Plane) y
          calc
            (∫⁻ z : Plane, H r u z) = ∫⁻ z : Plane, c *
                (ENNReal.ofReal (heatKernel (2 * (a - u)) z) *
                  ENNReal.ofReal (heatKernel (2 * b) (y - z))) := by
                    apply lintegral_congr
                    intro z
                    dsimp [H, c]
                    ac_rfl
            _ = c * ∫⁻ z : Plane,
                ENNReal.ofReal (heatKernel (2 * (a - u)) z) *
                  ENNReal.ofReal (heatKernel (2 * b) (y - z)) :=
                    lintegral_const_mul c hTailMeas
            _ = ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
                  (ENNReal.ofReal (heatKernel (2 * r) x) *
                    ENNReal.ofReal (heatKernel (2 * (a + b - u)) y)) := by
                    rw [hconv]
                    dsimp [c]
                    ac_rfl

/-- A free strand before a collision gives the part of the longer collision
triangle completed entirely after the cut. -/
theorem twoParticleGapFree_collision_piece {a b θ : ℝ} (ha : 0 < a)
    (x y : Plane) :
    (∫⁻ z : Plane,
      twoParticleGapFreeKernel a x z * twoParticleGapCollisionKernel θ b z y) =
      ∫⁻ r in Ioo (0 : ℝ) b, ∫⁻ u in Ioo r b,
        ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
          (ENNReal.ofReal (heatKernel (2 * (a + r)) x) *
            ENNReal.ofReal (heatKernel (2 * (b - u)) y)) := by
  let H : ℝ → ℝ → Plane → ℝ≥0∞ := fun r u z =>
    ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
      (ENNReal.ofReal (heatKernel (2 * (b - u)) y) *
        (ENNReal.ofReal (heatKernel (2 * a) (z - x)) *
          ENNReal.ofReal (heatKernel (2 * r) z)))
  have hH : Measurable (fun q : (ℝ × ℝ) × Plane => H q.1.1 q.1.2 q.2) := by
    dsimp [H]
    have hmCoeff : Measurable (fun q : (ℝ × ℝ) × Plane =>
        4 * Real.pi * scalarDensity θ (q.1.2 - q.1.1)) := by
      exact measurable_const.mul (measurable_scalarDensity.comp (by fun_prop :
        Measurable (fun q : (ℝ × ℝ) × Plane => (θ, q.1.2 - q.1.1))))
    have hmTail : Measurable (fun q : (ℝ × ℝ) × Plane =>
        heatKernel (2 * (b - q.1.2)) y) := by
      unfold heatKernel
      fun_prop
    have hmFree : Measurable (fun q : (ℝ × ℝ) × Plane =>
        heatKernel (2 * a) (q.2 - x)) :=
      (measurable_heatKernel (2 * a)).comp (measurable_snd.sub_const x)
    have hmStart : Measurable (fun q : (ℝ × ℝ) × Plane =>
        heatKernel (2 * q.1.1) q.2) := by
      unfold heatKernel
      fun_prop
    exact hmCoeff.ennreal_ofReal.mul (hmTail.ennreal_ofReal.mul
      (hmFree.ennreal_ofReal.mul hmStart.ennreal_ofReal))
  have htimeSwap :=
    Critical2DKPZ.DeltaBose.lintegral_timeTriangle_configuration_swap
      (μ := volume) b hH
  calc
    (∫⁻ z : Plane,
        twoParticleGapFreeKernel a x z * twoParticleGapCollisionKernel θ b z y) =
        ∫⁻ z : Plane, ∫⁻ r in Ioo (0 : ℝ) b, ∫⁻ u in Ioo r b, H r u z := by
          apply lintegral_congr_ae
          filter_upwards [] with z
          let B : ℝ → ℝ → ℝ≥0∞ := fun r u =>
            ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
              (ENNReal.ofReal (heatKernel (2 * r) z) *
                ENNReal.ofReal (heatKernel (2 * (b - u)) y))
          have hB : Measurable (Function.uncurry B) := by
            dsimp [B]
            have hmCoeff : Measurable (fun p : ℝ × ℝ =>
                4 * Real.pi * scalarDensity θ (p.2 - p.1)) := by
              exact measurable_const.mul (measurable_scalarDensity.comp (by fun_prop :
                Measurable (fun p : ℝ × ℝ => (θ, p.2 - p.1))))
            have hmTail : Measurable (fun p : ℝ × ℝ =>
                heatKernel (2 * (b - p.2)) y) := by
              unfold heatKernel
              fun_prop
            have hmStart : Measurable (fun p : ℝ × ℝ => heatKernel (2 * p.1) z) := by
              unfold heatKernel
              fun_prop
            exact hmCoeff.ennreal_ofReal.mul
              (hmStart.ennreal_ofReal.mul hmTail.ennreal_ofReal)
          have hpull := lintegral_const_mul_timeTriangle (h := b) hB
            (ENNReal.ofReal (heatKernel (2 * a) (z - x)))
          dsimp [twoParticleGapFreeKernel, twoParticleGapCollisionKernel]
          change ENNReal.ofReal (heatKernel (2 * a) (z - x)) *
              ∫⁻ r in Ioo (0 : ℝ) b, ∫⁻ u in Ioo r b, B r u =
            ∫⁻ r in Ioo (0 : ℝ) b, ∫⁻ u in Ioo r b, H r u z
          calc
            _ = ∫⁻ r in Ioo (0 : ℝ) b, ∫⁻ u in Ioo r b,
                  ENNReal.ofReal (heatKernel (2 * a) (z - x)) * B r u :=
              hpull.symm
            _ = ∫⁻ r in Ioo (0 : ℝ) b, ∫⁻ u in Ioo r b, H r u z := by
                  apply lintegral_congr_ae
                  filter_upwards [] with r
                  apply lintegral_congr_ae
                  filter_upwards [] with u
                  dsimp [H, B]
                  ac_rfl
    _ = ∫⁻ r in Ioo (0 : ℝ) b, ∫⁻ u in Ioo r b, ∫⁻ z : Plane, H r u z :=
      htimeSwap
    _ = ∫⁻ r in Ioo (0 : ℝ) b, ∫⁻ u in Ioo r b,
          ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
            (ENNReal.ofReal (heatKernel (2 * (a + r)) x) *
              ENNReal.ofReal (heatKernel (2 * (b - u)) y)) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          let c : ℝ≥0∞ := ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
            ENNReal.ofReal (heatKernel (2 * (b - u)) y)
          have hPairMeas : Measurable (fun z : Plane =>
              ENNReal.ofReal (heatKernel (2 * a) (z - x)) *
                ENNReal.ofReal (heatKernel (2 * r) z)) := by
            have hmStart : Measurable (fun z : Plane => heatKernel (2 * r) z) := by
              unfold heatKernel
              fun_prop
            exact (((measurable_heatKernel (2 * a)).comp
              (measurable_id.sub_const x)).ennreal_ofReal).mul
                hmStart.ennreal_ofReal
          have hconv : (∫⁻ z : Plane,
              ENNReal.ofReal (heatKernel (2 * a) (z - x)) *
                ENNReal.ofReal (heatKernel (2 * r) z)) =
              ENNReal.ofReal (heatKernel (2 * (a + r)) x) := by
            have hconv' := lintegral_heatKernel_initialProduct
              (mul_pos (show 0 < (2 : ℝ) by norm_num) ha)
              (mul_pos (show 0 < (2 : ℝ) by norm_num) hr.1) x (0 : Plane)
            have heven : ∀ z : Plane, heatKernel (2 * r) (0 - z) = heatKernel (2 * r) z := by
              intro z
              rw [show 0 - z = -z by abel, heatKernel_neg]
            have htime : 2 * a + 2 * r = 2 * (a + r) := by ring
            have hneg : 0 - x = -x := by abel
            simpa only [heven, htime, hneg, heatKernel_neg] using hconv'
          calc
            (∫⁻ z : Plane, H r u z) = ∫⁻ z : Plane, c *
                (ENNReal.ofReal (heatKernel (2 * a) (z - x)) *
                  ENNReal.ofReal (heatKernel (2 * r) z)) := by
                    apply lintegral_congr
                    intro z
                    dsimp [H, c]
                    ac_rfl
            _ = c * ∫⁻ z : Plane,
                ENNReal.ofReal (heatKernel (2 * a) (z - x)) *
                  ENNReal.ofReal (heatKernel (2 * r) z) :=
                    lintegral_const_mul c hPairMeas
            _ = ENNReal.ofReal (4 * Real.pi * scalarDensity θ (u - r)) *
                  (ENNReal.ofReal (heatKernel (2 * (a + r)) x) *
                    ENNReal.ofReal (heatKernel (2 * (b - u)) y)) := by
                    rw [hconv]
                    dsimp [c]
                    ac_rfl

end Critical2DKPZ.SHF.Flow

end
