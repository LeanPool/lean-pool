/-
Copyright (c) 2026 Yoshitsugu Kojima. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshitsugu Kojima
-/

module

public import Mathlib.Analysis.Convex.FunctionTopology
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import LeanPool.LogConcaveMoments.General
public import LeanPool.LogConcaveMoments.Unique

/-! Determination of the equality case: the centered uniform laws. -/

/- Adapted from https://github.com/YK-math/log-concave-moments/tree/bc9436889b1ed426db43155a9f9b91dbd92532ab.
   Adjusted imports and code for Lean Pool. -/

@[expose] public section

namespace LogConcaveMoments
open Real MeasureTheory Set Filter Topology

variable {f : ℝ → ℝ}

lemma IsLogConcave.measurable (hf : IsLogConcave f) : Measurable f := by
  refine measurable_of_Ici fun c => ?_
  refine OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
  have hx : c ≤ f x := hx
  have hy : c ≤ f y := hy
  change c ≤ f z
  rcases le_total c 0 with h | h
  · exact h.trans (hf.nonneg z)
  rcases (hz.1.trans hz.2).eq_or_lt with e | e
  · have : z = x := le_antisymm (e ▸ hz.2) hz.1
    rwa [this]
  have hd : 0 < y - x := sub_pos.2 e
  have ha : 0 ≤ (y - z) / (y - x) := div_nonneg (by linarith [hz.2]) hd.le
  have hb : 0 ≤ (z - x) / (y - x) := div_nonneg (by linarith [hz.1]) hd.le
  have hab : (y - z) / (y - x) + (z - x) / (y - x) = 1 := by field_simp; ring
  have := hf.le x y _ _ ha hb hab
  rw [show (y - z) / (y - x) * x + (z - x) / (y - x) * y = z by field_simp; ring] at this
  refine le_trans ?_ this
  rw [← rpow_split h ha hb hab]
  exact mul_le_mul (rpow_le_rpow h hx ha) (rpow_le_rpow h hy hb) (rpow_nonneg h _)
    (rpow_nonneg (hf.nonneg _) _)

lemma fold {F : ℝ → ℝ} (hF : Integrable F) :
    IntegrableOn (fun x => F x + F (-x)) (Ioi 0) ∧ ∫ x, F x = ∫ x in Ioi 0, (F x + F (-x)) := by
  have h1 := hF.integrableOn (s := Ioi 0)
  have h2 := hF.comp_neg.integrableOn (s := Ioi 0)
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_comp_neg_Ioi, neg_zero, add_comm,
    intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn]

/-- sign propagation -/
lemma sgn (hf : IsLogConcave f) {c x0 x : ℝ} (h0 : 0 < x0) (hx : x0 < x)
    (e0 : f x0 + f (-x0) = c) (e : f x + f (-x) = c) (h : f (-x0) < f x0) : f (-x) < f x := by
  have hs : 0 < x + x0 := by linarith
  set a := 2 * x0 / (x + x0) with ha
  set b := (x - x0) / (x + x0) with hb
  have a0 : 0 < a := by positivity
  have b0 : 0 < b := div_pos (by linarith) hs
  have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
  have k := hf.le (-x) x0 a b a0.le b0.le hab
  rw [show a * -x + b * x0 = -x0 by rw [ha, hb]; field_simp; ring] at k
  have fx0 : 0 < f x0 := lt_of_le_of_lt (hf.nonneg _) h
  by_contra hcon
  have hcon : f x ≤ f (-x) := not_lt.1 hcon
  have big : f (-x0) < f (-x) := by linarith
  have p1 : f (-x0) ^ a < f (-x) ^ a := rpow_lt_rpow (hf.nonneg _) big a0
  have p2 : f (-x0) ^ b ≤ f x0 ^ b := rpow_le_rpow (hf.nonneg _) h.le b0.le
  have p3 : 0 < f x0 ^ b := rpow_pos_of_pos fx0 _
  have : f (-x0) < f (-x0) := calc
    f (-x0) = f (-x0) ^ a * f (-x0) ^ b := (rpow_split (hf.nonneg _) a0.le b0.le hab).symm
    _ ≤ f (-x0) ^ a * f x0 ^ b := mul_le_mul_of_nonneg_left p2 (rpow_nonneg (hf.nonneg _) _)
    _ < f (-x) ^ a * f x0 ^ b := mul_lt_mul_of_pos_right p1 p3
    _ ≤ _ := k
  exact lt_irrefl _ this

lemma no_pos (hf : IsLogConcave f) {c : ℝ} (hc : 0 < c)
    (hi : IntegrableOn (fun x => x * (f x - f (-x))) (Ioi 0))
    (hm : ∫ x in Ioi 0, x * (f x - f (-x)) = 0)
    (g1 : ∀ᵐ x, 0 < x → x < c → f x + f (-x) = c⁻¹)
    (g2 : ∀ᵐ x, 0 < x → c ≤ x → f x + f (-x) = 0)
    {x0 : ℝ} (h0 : 0 < x0) (hx0 : x0 < c) (e0 : f x0 + f (-x0) = c⁻¹) : f x0 ≤ f (-x0) := by
  by_contra hcon
  have hcon : f (-x0) < f x0 := not_le.1 hcon
  have ci : 0 < c⁻¹ := inv_pos.2 hc
  have nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => x * (f x - f (-x)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [g1, g2] with x a1 a2 hx
    have hx : 0 < x := hx
    refine mul_nonneg hx.le ?_
    rcases lt_or_ge x c with h | h
    · by_contra hn
      have hn : f x < f (-x) := by linarith [not_le.1 hn]
      rcases lt_trichotomy x x0 with h' | rfl | h'
      · have := sgn hf.reflect (c := c⁻¹) hx h' (by rw [neg_neg, add_comm]; exact a1 hx h)
          (by rw [neg_neg, add_comm]; exact e0) (by rwa [neg_neg])
        rw [neg_neg] at this
        linarith
      · linarith
      · have := sgn hf h0 h' e0 (a1 hx h) hcon
        linarith
    · have := a2 hx h
      linarith [hf.nonneg x, hf.nonneg (-x)]
  have z := (setIntegral_eq_zero_iff_of_nonneg_ae nn hi).1 hm
  have z := (ae_restrict_iff' measurableSet_Ioi).1 z
  have bad : ∀ᵐ x, x ∉ Ioo x0 c := by
    filter_upwards [z, g1] with x a1 a2 hx
    have hx' : 0 < x := h0.trans hx.1
    have s := sgn hf h0 hx.1 e0 (a2 hx' hx.2) hcon
    have := a1 hx'
    simp only [Pi.zero_apply] at this
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have : volume (Ioo x0 c) = 0 := by
    rw [ae_iff] at bad
    simp only [not_not] at bad
    exact bad
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

/-- The centered uniform density on `[-c, c]`. -/
noncomputable def unif (c : ℝ) : ℝ → ℝ := (Icc (-c) c).indicator fun _ => 1 / (2 * c)

theorem unif_of_mom (hf : IsLogConcave f) (hi : Integrable f) (hm : ∫ x, x * f x = 0)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (h : ∀ s, 0 ≤ s → s ≤ q → Mom f s = c ^ s) :
    f =ᵐ[volume] unif c := by
  have ci : 0 < c⁻¹ := inv_pos.2 hc
  have hu := mellin_unique (g1 := fun x => x ^ (q / 2) * (f x + f (-x)))
    (g2 := fun x => x ^ (q / 2) * (Iio c).indicator (fun _ => c⁻¹) x) (δ := q / 2)
    (fun x hx => mul_nonneg (rpow_nonneg hx.le _) (add_nonneg (hf.nonneg _) (hf.nonneg _)))
    (fun x hx => mul_nonneg (rpow_nonneg hx.le _) (indicator_nonneg (fun _ _ => ci.le) _))
    (by positivity)
  have E1 : ∀ s : ℝ, 0 ≤ s → ∀ x ∈ Ioi (0 : ℝ), |x|^s * f x + |(-x)|^s * f (-x) =
      x ^ s * (f x + f (-x)) := by
    intro s _ x hx
    have hx : 0 < x := hx
    rw [abs_neg, abs_of_pos hx]; ring
  have R1 : ∀ s ∈ Ioo (-(q / 2)) (q / 2), ∀ g : ℝ → ℝ, ∀ x ∈ Ioi (0 : ℝ),
      x ^ s * (x ^ (q / 2) * g x) = x ^ (s + q / 2) * g x := by
    intro s _ g x hx
    rw [← mul_assoc, ← rpow_add hx]
  have R2 : ∀ u : ℝ, ∀ x, x ^ u * (Iio c).indicator (fun _ => c⁻¹) x =
      (Iio c).indicator (fun x => x ^ u * c⁻¹) x := by
    intro u x; simp only [indicator]; split_ifs <;> simp
  have set1 : Iio c ∩ Ioi 0 = Ioo 0 c := by ext; simp [and_comm]
  have set2 : Ioi 0 ∩ Iio c = Ioo 0 c := by ext; simp
  have rI : ∀ u : ℝ, 0 ≤ u → IntegrableOn (fun x : ℝ => x ^ u * c⁻¹) (Ioo 0 c) := by
    intro u hu
    have : Continuous fun x : ℝ => x ^ u * c⁻¹ := (continuous_rpow_const hu).mul continuous_const
    exact this.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have key := hu ?_ ?_ ?_
  rotate_left
  · intro s hs
    have hsu : 0 ≤ s + q / 2 := by linarith [hs.1]
    refine (integrableOn_congr_fun (fun x hx => R1 s hs (fun x => f x + f (-x)) x hx)
      measurableSet_Ioi).2 ?_
    exact (integrableOn_congr_fun (E1 _ hsu) measurableSet_Ioi).1
      (fold (abs_moment_integrable hf hi hsu)).1
  · intro s hs
    have hsu : 0 ≤ s + q / 2 := by linarith [hs.1]
    refine (integrableOn_congr_fun (fun x hx => R1 s hs _ x hx) measurableSet_Ioi).2 ?_
    simp only [R2]
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, set1]
    exact rI _ hsu
  · intro s hs
    have hsu : 0 ≤ s + q / 2 := by linarith [hs.1]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => R1 s hs (fun x => f x + f (-x)) x hx),
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => R1 s hs _ x hx),
      ← setIntegral_congr_fun measurableSet_Ioi (E1 _ hsu),
      ← (fold (abs_moment_integrable hf hi hsu)).2]
    simp only [R2]
    rw [setIntegral_indicator measurableSet_Iio, set2, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hc.le, intervalIntegral.integral_mul_const,
      integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith), sub_zero]
    have := h (s + q / 2) hsu (by linarith [hs.2])
    rw [Mom] at this
    have p : 0 < 1 + (s + q / 2) := by linarith
    rw [rpow_add_one hc.ne', ← this]
    have p' : s + q / 2 + 1 ≠ 0 := by linarith
    generalize (∫ x, |x| ^ (s + q / 2) * f x) = I
    generalize s + q / 2 = u at p' ⊢
    field_simp
    ring
  have key := (ae_restrict_iff' measurableSet_Ioi).1 key
  have G : ∀ᵐ x, 0 < x → f x + f (-x) = (Iio c).indicator (fun _ => c⁻¹) x := by
    filter_upwards [key] with x a hx
    exact mul_left_cancel₀ (rpow_pos_of_pos hx _).ne' (a hx)
  have g1 : ∀ᵐ x, 0 < x → x < c → f x + f (-x) = c⁻¹ := by
    filter_upwards [G] with x a hx hxc
    rw [a hx, indicator_of_mem (mem_Iio.2 hxc)]
  have g2 : ∀ᵐ x, 0 < x → c ≤ x → f x + f (-x) = 0 := by
    filter_upwards [G] with x a hx hxc
    rw [a hx, indicator_of_notMem (by simpa using hxc)]
  have hxf : Integrable fun x => x * f x := by
    refine Integrable.mono' (abs_moment_integrable hf hi zero_le_one)
      (continuous_id.aestronglyMeasurable.mul hi.1) (Eventually.of_forall fun x => ?_)
    rw [rpow_one, norm_mul, norm_of_nonneg (hf.nonneg x), norm_eq_abs]
  have F := fold hxf
  rw [hm] at F
  have ed : ∀ x, x * f x + -x * f (-x) = x * (f x - f (-x)) := fun x => by ring
  simp only [ed] at F
  have ed' : ∀ x, x * (f (-x) - f (- -x)) = -(x * (f x - f (-x))) := fun x => by
    rw [neg_neg]; ring
  have half : ∀ᵐ x, 0 < x → f x = unif c x ∧ f (-x) = unif c (-x) := by
    filter_upwards [g1, g2, Measure.ae_ne volume c] with x a1 a2 a3 hx
    rcases lt_or_ge x c with hh | hh
    · have b1 := no_pos hf hc F.1 F.2.symm g1 g2 hx hh (a1 hx hh)
      have b2 := no_pos hf.reflect hc (by simp only [ed']; exact F.1.neg)
        (by simp only [ed', integral_neg, ← F.2, neg_zero])
        (by simpa only [neg_neg, add_comm] using g1) (by simpa only [neg_neg, add_comm] using g2)
        hx hh (by rw [neg_neg, add_comm]; exact a1 hx hh)
      rw [neg_neg] at b2
      have b3 := a1 hx hh
      have b4 : f x = 1 / (2 * c) := by
        rw [show 1 / (2 * c) = c⁻¹ / 2 by field_simp]; linarith
      unfold unif
      rw [indicator_of_mem (by constructor <;> linarith),
          indicator_of_mem (by constructor <;> linarith)]
      exact ⟨b4, by linarith⟩
    · have hh : c < x := lt_of_le_of_ne hh (Ne.symm a3)
      have b := a2 hx hh.le
      have := hf.nonneg x; have := hf.nonneg (-x)
      unfold unif
      rw [indicator_of_notMem (fun h => by linarith [h.2]),
        indicator_of_notMem (fun h => by linarith [h.1])]
      constructor <;> linarith
  have half' : ∀ᵐ x : ℝ, 0 < -x → f (-x) = unif c (-x) ∧ f (- -x) = unif c (- -x) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae half
  filter_upwards [half, half', Measure.ae_ne volume (0 : ℝ)] with x a b hx
  rcases lt_or_gt_of_ne hx with h | h
  · simpa using (b (by linarith)).2
  · exact (a h).1

lemma mom_unif {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) : Mom (unif c) s = c ^ s := by
  have e : ∀ x, |x| ^ s * unif c x = (Icc (-c) c).indicator (fun x => |x| ^ s * (1 / (2 * c))) x
      := by
    intro x; simp only [unif, indicator]; split_ifs <;> simp
  have e1 : ∫ u in (0 : ℝ)..c, |u| ^ s = c ^ (s + 1) / (s + 1) := by
    rw [intervalIntegral.integral_congr (g := fun u => u ^ s) fun x hx => by
      rw [uIcc_of_le hc.le] at hx; simp [abs_of_nonneg hx.1],
      integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith), sub_zero]
  have ct := cont_abs_rpow hs
  have e2 : ∫ u in (-c)..c, |u| ^ s = 2 * (c ^ (s + 1) / (s + 1)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (ct.intervalIntegrable _ _)
      (ct.intervalIntegrable _ _), e1, ← neg_zero, ← intervalIntegral.integral_comp_neg]
    simp only [abs_neg, e1]; ring
  simp only [Mom, e]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const, e2,
    rpow_add_one hc.ne']
  field_simp
  ring

end LogConcaveMoments
