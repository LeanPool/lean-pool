/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetPlaneLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetNormTail

/-! # Preliminary airy sheet compact law norm tail -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace PathLaws.DL

/-- DOV L:Sn-tight reduces to compact squares. The accepted
`preliminaryAirySheet_compact_square_norm_tail` supplies the square estimate.
The norm comparison and pushforward calculation here derive the omitted transfer
to restrictions of the exact preliminary sheet law on arbitrary compact sets. -/
theorem preliminary_sheet_compact_law_norm_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (hind : iIndepFun B μ)
    (Q : ℕ → ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hQ : ∀ n, (Q n : Measure C(ℝ × ℝ, ℝ)) =
      μ.map (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let e : C(K, ℝ × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, 0 < t →
        (Q n : Measure C(ℝ × ℝ, ℝ)).real {f | t < ‖f.comp e‖} ≤
          A * Real.exp (-b * t ^ ((3 : ℝ)/2)) := by
  intro inst e
  -- Compact boundedness places both coordinates in a common square.
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  let W := Icc (-R) R
  let _ : CompactSpace W := isCompact_iff_compactSpace.mp isCompact_Icc
  let s : C(W × W, ℝ × ℝ) :=
    ⟨fun uv => (uv.1.val, uv.2.val),
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)⟩
  have hcoords (p : K) : |p.val.1| ≤ R ∧ |p.val.2| ≤ R := by
    have hp := hbound p.val p.property
    rw [Prod.norm_def] at hp
    exact ⟨le_trans (le_max_left _ _) hp, le_trans (le_max_right _ _) hp⟩
  -- The supremum over K is bounded by the supremum over the square.
  have hnorm (f : C(ℝ × ℝ, ℝ)) : ‖f.comp e‖ ≤ ‖f.comp s‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro p
    let q : W × W := (⟨p.val.1, abs_le.mp (hcoords p).1⟩,
      ⟨p.val.2, abs_le.mp (hcoords p).2⟩)
    simpa [e, s, q] using (ContinuousMap.norm_coe_le_norm (f.comp s) q)
  obtain ⟨A, b, hA, hb, htail⟩ := preliminaryAirySheet_compact_square_norm_tail R hR
  refine ⟨A, b, hA, hb, ?_⟩
  filter_upwards [htail] with n hn
  intro t ht
  -- Rewrite the law of the measurable restriction event and enlarge it.
  have hevent : MeasurableSet {f : C(ℝ × ℝ, ℝ) | t < ‖f.comp e‖} :=
    measurableSet_lt measurable_const ((ContinuousMap.continuous_precomp e).norm.measurable)
  rw [hQ n, measureReal_def, Measure.map_apply_of_aemeasurable
    (aemeasurable_preliminary_sheet_brownian μ B hB n) hevent, ← measureReal_def]
  exact (measureReal_mono (fun ω hω => lt_of_lt_of_le hω (hnorm _))
    (measure_ne_top μ _)).trans (hn μ B hB hind t ht)

end PathLaws.DL
