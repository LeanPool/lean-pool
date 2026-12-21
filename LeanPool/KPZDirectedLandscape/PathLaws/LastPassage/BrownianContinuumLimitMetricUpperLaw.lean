/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitMetricUpper
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Brownian continuum limit metric upper law -/

@[expose] public section

namespace PathLaws.DL

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

local notation "X" => {p : Fin 4 → ℝ // p 2 < p 3}

local instance : LocallyCompactSpace X :=
  (isOpen_lt (continuous_apply (2 : Fin 4)) (continuous_apply (3 : Fin 4))).locallyCompactSpace

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by change μ Set.univ = 1; exact measure_univ⟩

private theorem continuous_left_seam_curve (x t u : ℝ) (htu : t < u) :
    Continuous (fun z : ℝ => (⟨![x, z, t, u], htu⟩ : X)) := by
  -- The spatial seam is the only varying coordinate of this strict-time point.
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

private theorem continuous_right_seam_curve (y u s : ℝ) (hus : u < s) :
    Continuous (fun z : ℝ => (⟨![z, y, u, s], hus⟩ : X)) := by
  -- The right child varies only in its first spatial coordinate.
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- The child sum in the compact-window step of DOV §11 attains its maximum,
by `IsCompact.exists_isMaxOn`. -/
theorem brownian_compact_child_sum_attains
    (g : C(X, ℝ)) (x y t u s R : ℝ) (htu : t < u) (hus : u < s) (hR : 0 ≤ R) :
    ∃ z ∈ Set.Icc (-R) R, ∀ w ∈ Set.Icc (-R) R,
      g ⟨![x, w, t, u], htu⟩ + g ⟨![w, y, u, s], hus⟩ ≤
        g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩ := by
  -- Continuity of both child curves makes their sum continuous on the window.
  have hc : Continuous (fun z : ℝ =>
      g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩) :=
    (g.continuous.comp (continuous_left_seam_curve x t u htu)).add
      (g.continuous.comp (continuous_right_seam_curve y u s hus))
  -- The interval is compact and contains zero, so the extreme value theorem applies.
  exact isCompact_Icc.exists_isMaxOn ⟨0, by constructor <;> linarith only [hR]⟩ hc.continuousOn

/-- The compact-window upper event used after
`brownian_limit_finite_net_upper_mass` is closed, by continuous evaluation and
`isClosedMap_fst_of_compactSpace` (DOV §11). -/
theorem brownian_compact_upper_event_isClosed
    (x y t u s R ε : ℝ) (htu : t < u) (hus : u < s) :
    IsClosed {g : C(X, ℝ) | ∃ z ∈ Set.Icc (-R) R,
      g ⟨![x, y, t, s], htu.trans hus⟩ ≤
        g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩ + ε} := by
  let : CompactSpace (Set.Icc (-R) R) := isCompact_iff_compactSpace.mp isCompact_Icc
  -- Joint evaluation is continuous in the sample and the compact seam coordinate.
  have hl : Continuous (fun a : C(X, ℝ) × Set.Icc (-R) R =>
      a.1 ⟨![x, a.2.val, t, u], htu⟩) :=
    continuous_eval.comp (continuous_fst.prodMk
      ((continuous_left_seam_curve x t u htu).comp (continuous_subtype_val.comp continuous_snd)))
  have hr : Continuous (fun a : C(X, ℝ) × Set.Icc (-R) R =>
      a.1 ⟨![a.2.val, y, u, s], hus⟩) :=
    continuous_eval.comp (continuous_fst.prodMk
      ((continuous_right_seam_curve y u s hus).comp (continuous_subtype_val.comp continuous_snd)))
  let D : Set (C(X, ℝ) × Set.Icc (-R) R) := {a |
    a.1 ⟨![x, y, t, s], htu.trans hus⟩ ≤
      a.1 ⟨![x, a.2.val, t, u], htu⟩ + a.1 ⟨![a.2.val, y, u, s], hus⟩ + ε}
  have hD : IsClosed D := isClosed_le
    ((continuous_eval_const _).comp continuous_fst) ((hl.add hr).add continuous_const)
  -- Projection preserves closedness because its seam fiber is compact.
  have heq : {g : C(X, ℝ) | ∃ z ∈ Set.Icc (-R) R,
      g ⟨![x, y, t, s], htu.trans hus⟩ ≤
        g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩ + ε} = Prod.fst '' D := by
    ext g
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(g, ⟨z, hz⟩), h, rfl⟩
    · rintro ⟨⟨g, z⟩, h, rfl⟩
      exact ⟨z.val, z.property, h⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace D hD

/-- For the fixed window in `brownian_limit_finite_net_upper_mass`, decreasing
positive errors recover the exact upper event, using the same compact maximizer
from `brownian_compact_child_sum_attains` (DOV §11). -/
theorem brownian_compact_upper_event_iInter
    (x y t u s R : ℝ) (htu : t < u) (hus : u < s) (hR : 0 ≤ R) :
    {g : C(X, ℝ) | ∃ z ∈ Set.Icc (-R) R,
      g ⟨![x, y, t, s], htu.trans hus⟩ ≤ g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩} =
    ⋂ n : ℕ, {g : C(X, ℝ) | ∃ z ∈ Set.Icc (-R) R,
      g ⟨![x, y, t, s], htu.trans hus⟩ ≤
        g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩ + 1 / ((n : ℝ) + 1)} := by
  ext g
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨z, hz, h⟩ n
    exact ⟨z, hz, h.trans (le_add_of_nonneg_right (by positivity))⟩
  · intro h
    -- Choose the window's maximizer once, before decreasing the errors.
    obtain ⟨z, hz, hmax⟩ := brownian_compact_child_sum_attains g x y t u s R htu hus hR
    refine ⟨z, hz, ?_⟩
    have ht : Tendsto (fun n : ℕ =>
        g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩ + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩)) := by
      have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using hε.const_add
        (g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩)
    -- Every approximate witness is bounded by this same maximizing value.
    apply ge_of_tendsto ht
    filter_upwards with n
    obtain ⟨w, hw, hbound⟩ := h n
    exact hbound.trans (add_le_add (hmax w hw) le_rfl)

/-- Holding the radius from `brownian_limit_finite_net_upper_mass` fixed while
the errors decrease gives the exact compact-window upper event with the same
three exceptional-mass budgets, by continuity from above (DOV §11). -/
theorem brownian_limit_compact_upper_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (q : Fin m → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W q (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (q j)) (fun _ => μ.completion) P.toMeasure)
    (x y t u s η : ℝ) (htu : t < u) (hus : u < s) (hη : 0 < η) :
    ∃ R : ℝ, 0 ≤ R ∧ P.toMeasure {g | ¬ ∃ z ∈ Set.Icc (-R) R,
      g ⟨![x, y, t, s], htu.trans hus⟩ ≤
        g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩} ≤
          ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
  -- The finite-net theorem chooses R before any approximation error.
  obtain ⟨R, hR, hnet⟩ :=
    brownian_limit_finite_net_upper_mass μ W hW hind P φ hφ hlim x y t u s η htu hus hη
  let A (ε : ℝ) : Set C(X, ℝ) := {g | ∃ z ∈ Set.Icc (-R) R,
    g ⟨![x, y, t, s], htu.trans hus⟩ ≤
      g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩ + ε}
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let B := ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η
  have hmeas (ε : ℝ) : MeasurableSet (A ε) :=
    (brownian_compact_upper_event_isClosed x y t u s R ε htu hus).measurableSet
  have hbound (n : ℕ) : P.toMeasure (A (e n))ᶜ ≤ B := by
    obtain ⟨m, w, hw, hmass⟩ := hnet (e n) (by dsimp [e]; positivity)
    -- Every good net point is already a witness in the fixed compact interval.
    apply (measure_mono ?_).trans hmass
    intro g hg hgood
    obtain ⟨j, hj⟩ := hgood
    exact hg ⟨w j, hw j, hj⟩
  have hanti : Antitone (fun n => A (e n)) := by
    -- Positive reciprocal errors decrease, so the compact-window events decrease.
    intro i j hij g hg
    obtain ⟨z, hz, h⟩ := hg
    refine ⟨z, hz, ?_⟩
    have he : e j ≤ e i := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact h.trans (add_le_add le_rfl he)
  have hlow (n : ℕ) : 1 - B ≤ P.toMeasure (A (e n)) := by
    -- Convert the complement estimate into a lower mass bound for each event.
    rw [tsub_le_iff_right]
    exact (prob_add_prob_compl (μ := P.toMeasure) (hmeas (e n))).symm.le.trans
      (add_le_add le_rfl (hbound n))
  have heq : A 0 = ⋂ n : ℕ, A (e n) := by
    simpa only [A, e, add_zero] using
      brownian_compact_upper_event_iInter x y t u s R htu hus hR
  -- Continuity from above retains the lower mass at zero error, at this same R.
  have hinter : P.toMeasure (A 0) = ⨅ n : ℕ, P.toMeasure (A (e n)) := by
    rw [heq]
    exact hanti.measure_iInter (fun n => (hmeas (e n)).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩
  have hmass : 1 - B ≤ P.toMeasure (A 0) := by
    rw [hinter]
    exact le_iInf hlow
  have hc : P.toMeasure (A 0)ᶜ ≤ B := by
    rw [measure_compl (hmeas 0) (measure_ne_top _ _), measure_univ, tsub_le_iff_right]
    simpa only [add_comm] using (tsub_le_iff_right.mp hmass)
  refine ⟨R, hR, ?_⟩
  change P.toMeasure {g | ¬ ∃ z ∈ Set.Icc (-R) R,
    g ⟨![x, y, t, s], htu.trans hus⟩ ≤
      g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩ + 0} ≤ B at hc
  simpa only [add_zero] using hc

/-- At each fixed pair of endpoints and fixed intermediate time, the actual
Brownian limit law admits a seam whose child sum is at least the parent.
This is the DOV §11 upper metric inequality, obtained from
`brownian_limit_compact_upper_mass` on the supplied shared FDD certificate. -/
theorem brownian_limit_metric_composition_upper {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (q : Fin m → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W q (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (q j)) (fun _ => μ.completion) P.toMeasure)
    (x y t u s : ℝ) (htu : t < u) (hus : u < s) :
    ∀ᵐ g ∂P.toMeasure, ∃ z : ℝ,
      g ⟨![x, y, t, s], htu.trans hus⟩ ≤
        g ⟨![x, z, t, u], htu⟩ + g ⟨![z, y, u, s], hus⟩ := by
  -- The three exceptional budgets vanish together as η decreases to zero.
  have hη : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
  have hbudgets := (hη.add hη).add hη
  simp only [add_zero] at hbudgets
  rw [ae_iff]
  apply le_antisymm ?_ zero_le
  apply ge_of_tendsto hbudgets
  filter_upwards with n
  obtain ⟨R, _, hmass⟩ := brownian_limit_compact_upper_mass μ W hW hind P φ hφ hlim
    x y t u s (1 / ((n : ℝ) + 1)) htu hus (by positivity)
  -- Failure over all real seams implies failure on each chosen compact window.
  -- Outer-measure containment suffices here; no varying seam is selected measurably.
  apply (measure_mono ?_).trans hmass
  intro g hg hcompact
  obtain ⟨z, _, hbound⟩ := hcompact
  exact hg ⟨z, hbound⟩

end PathLaws.DL
