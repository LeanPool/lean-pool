/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.Basic

/-! Brownian interval shifts and Lebesgue time transport for [BI-4.2]. -/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Brownian increments restricted to a deterministic interval are
Brownian in the shifted specified filtration. This is the block input to
[BI-4.2]. -/
theorem brownian_shift_interval
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι ℝ} {T : ℝ≥0} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Iic T → Ω → EuclideanSpace ℝ ι} {P : Measure Ω}
    (hB : IsBrownianVectorOn ℱ a T B P) (s t : Iic T) (hst : s ≤ t) :
    ∃ F : Filtration ℝ≥0 mΩ,
      (∀ r, F r = ℱ (s.val + r)) ∧
      IsBrownianVectorOn F a (t.val - s.val)
        (fun u ω => B (intervalTime s t hst u) ω - B s ω) P := by
  let F : Filtration ℝ≥0 mΩ :=
    ⟨fun r => ℱ (s.val + r), fun _ _ h => ℱ.mono (add_le_add (le_refl s.val) h), fun r => ℱ.le _⟩
  have hz : intervalTime s t hst ⟨0, Set.mem_Iic.mpr (show (0 : ℝ≥0) ≤ t.val - s.val from bot_le)⟩ =
      s
    := by
    apply Subtype.ext
    exact add_zero _
  have hc : Continuous (intervalTime s t hst) :=
    (continuous_const.add continuous_subtypeVal).subtype_mk _
  refine ⟨F, fun _ => rfl, hB.probability, hB.posSemidef, ?_, ?_, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun ω => by rw [hz, sub_self]
  · intro u
    exact (hB.adapted (intervalTime s t hst u)).sub
      ((hB.adapted s).mono (ℱ.mono (le_add_of_nonneg_right u.val.val_nonneg)) le_rfl)
  · filter_upwards [hB.continuous] with ω hω
    exact (hω.comp hc).sub continuous_const
  · intro u v huv
    have huv' : intervalTime s t hst u ≤ intervalTime s t hst v := add_le_add (le_refl s.val) huv
    have hinc : (fun ω => (B (intervalTime s t hst v) ω - B s ω) -
        (B (intervalTime s t hst u) ω - B s ω)) =
        (fun ω => B (intervalTime s t hst v) ω - B (intervalTime s t hst u) ω) := by
      funext ω
      abel
    have hd : (((intervalTime s t hst v).val : ℝ) - ((intervalTime s t hst u).val : ℝ)) =
        ((v.val : ℝ) - (u.val : ℝ)) := by
      simp only [intervalTime, NNReal.coe_add]
      ring
    rw [hinc]
    have h := hB.hasLaw_sub _ _ huv'
    rw [hd] at h
    exact h
  · intro u v huv
    have hinc : (fun ω => (B (intervalTime s t hst v) ω - B s ω) -
        (B (intervalTime s t hst u) ω - B s ω)) =
        (fun ω => B (intervalTime s t hst v) ω - B (intervalTime s t hst u) ω) := by
      funext ω
      abel
    rw [hinc]
    exact hB.indep_past _ _ (add_le_add (le_refl s.val) huv)

/-- Occupation on an initial interval splits into the earlier initial
interval and the intervening block. Singleton endpoints have zero time
measure. This is additivity in the block iteration of [BI-4.2]. -/
theorem lintegral_prefix_add_interval {T : ℝ≥0} (f : Iic T → ℝ≥0∞)
    (s t : Iic T) (hst : s ≤ t) :
    (∫⁻ u, f (prefixTime t u) ∂occupationTimeMeasure t.val) =
      (∫⁻ u, f (prefixTime s u) ∂occupationTimeMeasure s.val) +
      (∫⁻ u, f (intervalTime s t hst u) ∂occupationTimeMeasure (t.val - s.val)) := by
  let μ := occupationTimeMeasure T
  have hp (r : Iic T) : (∫⁻ u, f (prefixTime r u) ∂occupationTimeMeasure r.val) = ∫⁻ u in Iic r,
    f u ∂μ := by
    have hc : Continuous (prefixTime r) := continuous_subtypeVal.subtype_mk _
    have he := (hc.isClosedEmbedding (fun u v h => Subtype.ext (congrArg (fun w : Iic T => w.val)
      h))).measurableEmbedding
    exact (show MeasurePreserving (prefixTime r) (occupationTimeMeasure r.val) (μ.restrict (Iic r))
      from
      ⟨hc.measurable, map_time_prefix r⟩).lintegral_comp_emb he f
  have hb : (∫⁻ u, f (intervalTime s t hst u) ∂occupationTimeMeasure (t.val - s.val)) =
      ∫⁻ u in Icc s t,
    f u ∂μ := by
    have hc : Continuous (intervalTime s t hst) := (continuous_const.add
      continuous_subtypeVal).subtype_mk _
    have he := (hc.isClosedEmbedding (fun u v h =>
      Subtype.ext (add_left_cancel (congrArg Subtype.val h)))).measurableEmbedding
    exact (show MeasurePreserving (intervalTime s t hst) (occupationTimeMeasure (t.val - s.val))
      (μ.restrict (Icc s t)) from ⟨hc.measurable, map_time_interval s t hst⟩).lintegral_comp_emb he
        f
  have hne : ∀ᵐ u ∂μ, u ≠ s := ae_iff.mpr (by simp)
  have ha : Icc s t =ᵐ[μ] Ioc s t := by
    filter_upwards [hne] with u hu
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hu), h.2⟩,
      fun h => ⟨h.1.le, h.2⟩⟩
  have hunion : Iic s ∪ Ioc s t = Iic t := by
    ext u
    constructor
    · rintro (h | h)
      · exact h.trans hst
      · exact h.2
    · intro h
      by_cases hu : u ≤ s
      · exact Or.inl hu
      · exact Or.inr ⟨lt_of_not_ge hu, h⟩
  have hdisj : Disjoint (Iic s) (Ioc s t) :=
    Set.disjoint_left.mpr fun u hs ht => (not_lt_of_ge hs) ht.1
  rw [hp t, hp s, hb, Measure.restrict_congr_set ha, ← lintegral_union measurableSet_Ioc hdisj,
    hunion]

/-- The zero time measure is zero, giving initial exponential weight one
in [BI-4.2]. -/
theorem occupationTimeMeasure_zero : occupationTimeMeasure 0 = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  have h := congrArg (fun ν : Measure ℝ => ν univ) (map_occupationTimeMeasure 0)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ] at h
  simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
    NNReal.coe_zero, sub_self, ENNReal.ofReal_zero] using h

end PathLaws.OccupationExponential
