/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetTightnessInputs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetLogEdgeTail

/-! # Preliminary Airy sheet compact-square tightness -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

private theorem log_modulus_le_quarter_power {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    Real.sqrt t * (1 + |Real.log t|) ^ ((2 : ℝ)/3) ≤ 5 * t ^ ((1 : ℝ)/4) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hp : t ^ ((1 : ℝ)/4) ≤ 1 := Real.rpow_le_one ht.le ht₁ (by norm_num)
  have hlog := Real.abs_log_mul_self_rpow_lt t (1/4) ht ht₁ (by norm_num)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)] at hlog
  have hlog' : |Real.log t| * t ^ ((1 : ℝ)/4) ≤ 4 := by linarith
  have hs : Real.sqrt t = t ^ ((1 : ℝ)/4) * t ^ ((1 : ℝ)/4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
    norm_num
  calc
    _ ≤ Real.sqrt t * (1 + |Real.log t|) := by
      gcongr
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (Real.log t)])
          (by norm_num : (2 : ℝ)/3 ≤ 1))
    _ = t ^ ((1 : ℝ)/4) * (t ^ ((1 : ℝ)/4) + |Real.log t| * t ^ ((1 : ℝ)/4)) := by
      rw [hs]
      ring
    _ ≤ _ := by
      rw [mul_comm (5 : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hp, hlog']) (by positivity)

/-- DOV L:Sn-tight on compact squares: the point tail E:Sn-m and corrected
logarithmic modulus tail E:Cn-m give compact containment of the literal laws. -/
theorem preliminary_sheet_square_laws_tight {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ)
    (R : ℝ) (hR : 0 < R) :
    let W := {u : (Set.univ : Set ℝ) // |(u : ℝ)| ≤ R}
    let e : C(W × W, ℝ × ℝ) := ⟨fun u => (u.1.val.val, u.2.val.val),
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))⟩
    IsTightMeasureSet (Set.range fun n : ℕ => μ.map (fun ω =>
      (preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)).comp e)) := by
  intro W e
  classical
  -- The coordinate inclusion identifies the window with a compact interval.
  let c : W → ℝ := fun u => u.val.val
  have hc : Isometry c := fun _ _ => rfl
  have hrange : Set.range c = Set.Icc (-R) R := by
    ext t
    exact ⟨fun ⟨u, hu⟩ => hu ▸ abs_le.mp u.property,
      fun ht => ⟨⟨⟨t, trivial⟩, abs_le.mpr ht⟩, rfl⟩⟩
  have : CompactSpace W := ⟨hc.isEmbedding.isInducing.isCompact_iff.mpr (by
    rw [Set.image_univ, hrange]
    exact isCompact_Icc)⟩
  have he : Isometry e := fun _ _ => rfl
  let F (n : ℕ) (ω : Ω) := preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)
  let G (n : ℕ) (ω : Ω) := (F n ω).comp e
  have hG (n : ℕ) : AEMeasurable (G n) μ :=
    (ContinuousMap.continuous_precomp e).measurable.comp_aemeasurable
      (aemeasurable_preliminary_sheet_brownian μ B hB n)
  let P (n : ℕ) : ProbabilityMeasure C(W × W, ℝ) :=
    ⟨μ.map (G n), (Measure.isProbabilityMeasure_map_iff (hG n)).2 inferInstance⟩
  obtain ⟨A, b, _, hb, hlog⟩ := preliminary_sheet_square_log_modulus_tail R hR
  obtain ⟨C₀, C₁, K, a, hC₀, hC₁, _, ha, hpoint⟩ := preliminary_sheet_compact_point_tail R hR.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.and hpoint)
  let J := {n : ℕ // N ≤ n}
  let o : W := ⟨⟨0, trivial⟩, by simpa using hR.le⟩
  -- The normalized square distance lies in [0,1].
  have hside : 0 < 2 * R := by positivity
  let φ (d : ℝ) := Real.sqrt (d / (2 * R)) *
    (1 + |Real.log (d / (2 * R))|) ^ ((2 : ℝ) / 3)
  have hdiam (u v : W × W) : dist u v / (2 * R) ≤ 1 := by
    apply (div_le_one hside).2
    rw [← he.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    apply max_le
    · have hu : |(e u).1| ≤ R := u.1.property
      have hv : |(e v).1| ≤ R := v.1.property
      have h := abs_sub_le (e u).1 0 (e v).1
      simp only [sub_zero, zero_sub, abs_neg] at h
      exact h.trans (by linarith only [hu, hv])
    · have hu : |(e u).2| ≤ R := u.2.property
      have hv : |(e v).2| ≤ R := v.2.property
      have h := abs_sub_le (e u).2 0 (e v).2
      simp only [sub_zero, zero_sub, abs_neg] at h
      exact h.trans (by linarith only [hu, hv])
  have hsize (u v : W × W) : φ (dist u v) ≤ 5 * (dist u v / (2 * R)) ^ ((1 : ℝ)/4) :=
    log_modulus_le_quarter_power (by positivity) (hdiam u v)
  have hbounded : ∃ M : ℝ, ∀ u v : W × W, φ (dist u v) ≤ M := by
    refine ⟨5, fun u v => (hsize u v).trans ?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (by positivity) (hdiam u v) (by norm_num : 0 ≤ (1 : ℝ)/4))
      (by norm_num : (0 : ℝ) ≤ 5)
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u v : W × W, dist u v < δ → φ (dist u v) < ε := by
    intro ε hε
    have hcont : Continuous (fun d : ℝ => 5 * (d / (2 * R)) ^ ((1 : ℝ)/4)) :=
      continuous_const.mul ((continuous_id.div_const _).rpow_const (fun _ => Or.inr (by norm_num)))
    obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp
      (hcont.continuousAt (x := (0 : ℝ))) ε hε
    refine ⟨δ, hδ, fun u v huv => (hsize u v).trans_lt ?_⟩
    have h := hbound (x := dist u v) (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using huv)
    change dist (5 * (dist u v / (2 * R)) ^ ((1 : ℝ)/4))
      (5 * (0 / (2 * R)) ^ ((1 : ℝ)/4)) < ε at h
    rw [Real.dist_eq, zero_div, Real.zero_rpow (by norm_num : (1 : ℝ)/4 ≠ 0),
      mul_zero, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hbudget (ρ : ℝ≥0∞) (hρ : 0 < ρ) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ρ := by
    by_cases ht : ρ = ∞
    · exact ⟨1, zero_lt_one, ht ▸ le_top⟩
    · exact ⟨ρ.toReal, ENNReal.toReal_pos hρ.ne' ht, (ENNReal.ofReal_toReal ht).le⟩
  let S := Set.range fun n : J => P n
  have ht : IsTightMeasureSet ((fun Q : ProbabilityMeasure C(W × W, ℝ) => Q.toMeasure) '' S) := by
    apply isTightMeasureSet_of_modulus_tails (o,o) φ hbounded hsmall S
    · -- The point tail at the origin tends to zero, uniformly in the tail of the sequence.
      intro ρ hρ
      obtain ⟨r, hr, hrρ⟩ := hbudget ρ hρ
      have hlim := (Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha)).comp
          (tendsto_rpow_atTop (show (0 : ℝ) < 3/2 by norm_num)))).const_mul K
      have hs : ∀ᶠ m : ℝ in atTop, K * Real.exp (-a * m ^ ((3 : ℝ)/2)) < r := by
        apply (show Tendsto (fun m : ℝ => K * Real.exp (-a * m ^ ((3 : ℝ)/2))) atTop (nhds 0)
          by simpa using hlim).eventually_lt_const hr
      obtain ⟨m, hm, hsmall⟩ := (eventually_ge_atTop (0 : ℝ)).and hs |>.exists
      refine ⟨C₀ + C₁*m, by positivity, ?_⟩
      rintro _ ⟨n, rfl⟩
      change μ.map (G n) _ ≤ _
      have hmset : MeasurableSet {f : C(W × W, ℝ) | C₀ + C₁*m < |f (o,o)|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (ContinuousMap.measurable_eval (o,o)))
      rw [Measure.map_apply_of_aemeasurable (hG n) hmset, ← ofReal_measureReal]
      exact (ENNReal.ofReal_le_ofReal (((hN n n.property).2 0 0 (by simpa using hR.le)
        (by simpa using hR.le) μ B hB hind m hm).trans hsmall.le)).trans hrρ
    · -- Transfer the logarithmic modulus event to the restricted field law.
      intro ρ hρ
      obtain ⟨r, hr, hrρ⟩ := hbudget ρ hρ
      have hlim := (Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hb)).comp
          (tendsto_rpow_atTop (show (0 : ℝ) < 3/2 by norm_num)))).const_mul A
      have hs : ∀ᶠ m : ℝ in atTop, A * Real.exp (-b * m ^ ((3 : ℝ)/2)) < r := by
        apply (show Tendsto (fun m : ℝ => A * Real.exp (-b * m ^ ((3 : ℝ)/2))) atTop (nhds 0)
          by simpa using hlim).eventually_lt_const hr
      obtain ⟨m, hm, htail⟩ := (eventually_ge_atTop (0 : ℝ)).and hs |>.exists
      refine ⟨m, hm, ?_⟩
      rintro _ ⟨n, rfl⟩
      let E : Set C(W × W, ℝ) :=
        {f | ∃ u v : W × W, m * φ (dist u v) < dist (f u) (f v)}
      have hE : IsOpen E := by
        have hUnion : E = ⋃ (u : W × W) (v : W × W),
            {f : C(W × W, ℝ) | m * φ (dist u v) < dist (f u) (f v)} := by
          ext f
          simp [E]
        rw [hUnion]
        exact isOpen_iUnion fun u => isOpen_iUnion fun v =>
          isOpen_lt continuous_const ((continuous_eval_const u).dist
            (continuous_eval_const v))
      change μ.map (G n) E ≤ ρ
      rw [Measure.map_apply_of_aemeasurable (hG n) hE.measurableSet, ← ofReal_measureReal]
      have htail' := (hN n n.property).1 μ B hB hind m hm
      refine (ENNReal.ofReal_le_ofReal ((measureReal_mono (μ := μ) ?_
        (measure_ne_top μ _)).trans (htail'.trans htail.le))).trans hrρ
      rintro ω ⟨u, v, huv⟩
      refine ⟨e u, e v, u.1.property, u.2.property, v.1.property, v.2.property, ?_⟩
      simpa only [φ, he.dist_eq, Real.dist_eq, G, ContinuousMap.comp_apply] using huv
  -- Each of the finitely many initial probability laws is individually tight.
  have hprefix (k : ℕ) : IsTightMeasureSet ((fun n => (P n).toMeasure) '' Set.Iio k) := by
    induction k with
    | zero =>
      have : IsProbabilityMeasure (P 0).toMeasure := inferInstance
      exact (isTightMeasureSet_singleton (μ := (P 0).toMeasure)).subset (by simp)
    | succ k ih =>
      have : IsProbabilityMeasure (P k).toMeasure := inferInstance
      apply (ih.union (isTightMeasureSet_singleton (μ := (P k).toMeasure))).subset
      rintro _ ⟨n, hn, rfl⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
      · exact Or.inl ⟨n, hlt, rfl⟩
      · exact Or.inr rfl
  apply ((hprefix N).union ht).subset
  rintro _ ⟨n, rfl⟩
  exact if hn : n < N then Or.inl ⟨n, hn, rfl⟩
    else Or.inr ⟨P n, ⟨⟨n, le_of_not_gt hn⟩, rfl⟩, rfl⟩
end PathLaws.DL
