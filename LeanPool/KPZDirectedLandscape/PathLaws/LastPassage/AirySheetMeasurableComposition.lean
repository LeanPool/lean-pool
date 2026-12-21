/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCompactComposition
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.AirySquareExhaustionTightness
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Airy sheet measurable composition -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)

/-- An auxiliary square for exhausting compact endpoint sets in the Lean
construction of the whole-field composition map. -/
def airySheetEndpointSquare (m : ℕ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ (m : ℝ) ∧ |p.2| ≤ (m : ℝ)}

/-- The radius-`n` compact composition, from `airySheetCompactComposition`. -/
noncomputable def airySheetNatComposition (n : ℕ) (q : Sheet × Sheet) : Sheet :=
  airySheetCompactComposition n (Nat.cast_nonneg n) q.1 q.2

/-- The Borel stabilization domain used in Lean to realize the real-seam
operation of DOV Proposition 9.2 as a measurable whole-field map. -/
def airySheetCompositionDomain : Set (Sheet × Sheet) :=
  {q | ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ p ∈ airySheetEndpointSquare m, airySheetNatComposition n q p
    = airySheetNatComposition N q p}

private theorem closed_agreement (m n N : ℕ) :
    IsClosed {q : Sheet × Sheet | ∀ p ∈ airySheetEndpointSquare m, airySheetNatComposition n q p
      = airySheetNatComposition N q p} := by
  -- Intersect the closed pointwise equalities over the endpoint square.
  have heq : {q : Sheet × Sheet | ∀ p ∈ airySheetEndpointSquare m, airySheetNatComposition n q p
    = airySheetNatComposition N q p} =
      ⋂ p ∈ airySheetEndpointSquare m, {q | airySheetNatComposition n q p = airySheetNatComposition
        N q p} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
  rw [heq]
  apply isClosed_iInter
  intro p
  apply isClosed_iInter
  intro hp
  exact isClosed_eq ((continuous_eval_const p).comp (continuous_airySheetCompactComposition _ _))
    ((continuous_eval_const p).comp (continuous_airySheetCompactComposition _ _))

/-- The eventual-agreement domain is Borel, by `continuous_airySheetCompactComposition`
(DOV Proposition 9.2). -/
theorem measurableSet_airySheetCompositionDomain : MeasurableSet airySheetCompositionDomain := by
  classical
  -- The stabilization quantifiers form a countable intersection and union.
  have heq : airySheetCompositionDomain =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {q : Sheet × Sheet | ∀ p ∈ airySheetEndpointSquare m, airySheetNatComposition n q p
          = airySheetNatComposition N q p} := by
    ext q
    simp only [airySheetCompositionDomain, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [heq]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (closed_agreement m n
      N).measurableSet

private theorem square_contains_compact (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    ∃ m, K ⊆ airySheetEndpointSquare m := by
  -- Bound both coordinate projections and choose one common integer radius.
  obtain ⟨M, _, hM⟩ := (hK.image continuous_fst).isBounded.exists_pos_norm_le
  obtain ⟨N, _, hN⟩ := (hK.image continuous_snd).isBounded.exists_pos_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt (max M N)
  refine ⟨m, fun p hp => ⟨?_, ?_⟩⟩
  · exact (hM _ ⟨p, hp, rfl⟩).trans ((le_max_left _ _).trans hm.le)
  · exact (hN _ ⟨p, hp, rfl⟩).trans ((le_max_right _ _).trans hm.le)

 /-- Stabilization yields a compact-open limit by
 `ContinuousMap.exists_tendsto_compactOpen_iff_forall`. -/
theorem airySheetCompositionDomain_exists_limit (q : Sheet × Sheet) (hq : q ∈
  airySheetCompositionDomain) :
    ∃ f : Sheet, Tendsto (fun n => airySheetNatComposition n q) atTop (𝓝 f) := by
  -- On each compact restriction, the sequence is eventually constant.
  apply (ContinuousMap.exists_tendsto_compactOpen_iff_forall _).2
  intro K hK
  obtain ⟨m, hm⟩ := square_contains_compact K hK
  obtain ⟨N, hN⟩ := hq m
  refine ⟨(airySheetNatComposition N q).restrict K, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  ext p
  exact (hN n hn p (hm p.property)).symm

/-- The Lean construction takes the compact-open limit on the stabilization
domain and uses zero elsewhere. DOV Proposition 9.2 gives the real-seam
composition that this map realizes on the confined pairs. -/
noncomputable def airySheetMeasurableComposition (q : Sheet × Sheet) : Sheet := by
  classical
  exact
  if h : q ∈ airySheetCompositionDomain then Classical.choose
    (airySheetCompositionDomain_exists_limit q h) else 0

private theorem limit_composition (q : Sheet × Sheet) (hq : q ∈ airySheetCompositionDomain) :
    Tendsto (fun n => airySheetNatComposition n q) atTop (𝓝 (airySheetMeasurableComposition q))
      := by
  simpa only [airySheetMeasurableComposition, dite_eq_left hq] using Classical.choose_spec
    (airySheetCompositionDomain_exists_limit q hq)

/-- Measurability follows from the Borel domain and the measurable limit of
the continuous finite-window operations. -/
theorem measurable_airySheetMeasurableComposition : Measurable airySheetMeasurableComposition := by
  classical
  -- Restrict each measurable approximant to the Borel domain and pass to the limit.
  apply measurable_of_tendsto_metrizable (f := fun n q =>
    if q ∈ airySheetCompositionDomain then airySheetNatComposition n q else 0)
  · intro n
    exact ((continuous_airySheetCompactComposition n (Nat.cast_nonneg n)).measurable).piecewise
      measurableSet_airySheetCompositionDomain measurable_const
  · apply tendsto_pi_nhds.mpr
    intro q
    by_cases hq : q ∈ airySheetCompositionDomain
    · simpa only [ite_eq_left hq] using limit_composition q hq
    · simpa only [ite_eq_right hq, airySheetMeasurableComposition, dite_eq_right hq] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Sheet)) atTop (𝓝 0))

/-- A uniform attained global maximum on each endpoint square implies stabilization
of the compact compositions, using `airySheetCompactComposition_attains`
(DOV Proposition 9.2). -/
theorem mem_airySheetCompositionDomain_of_maximizers (q : Sheet × Sheet)
    (h : ∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
      ∃ w ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
        ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤ q.1 (p.1, w) + q.2 (w, p.2)) :
    q ∈ airySheetCompositionDomain := by
  intro m
  obtain ⟨N, hN⟩ := h m
  refine ⟨N, fun n hn p hp => ?_⟩
  obtain ⟨w, hw, hmax⟩ := hN p hp
  -- The confined global maximizer lies in both seam windows.
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hwn : w ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
  obtain ⟨u, hu, heu, hmu⟩ := airySheetCompactComposition_attains n (Nat.cast_nonneg n) q.1 q.2 p
  obtain ⟨v, hv, hev, hmv⟩ := airySheetCompactComposition_attains N (Nat.cast_nonneg N) q.1 q.2 p
  change airySheetCompactComposition n _ q.1 q.2 p = airySheetCompactComposition N _ q.1 q.2 p
  rw [heu, hev]
  exact le_antisymm ((hmax u).trans (hmv w hw)) ((hmax v).trans (hmu w hwn))

/-- At every endpoint, an attained global seam maximum gives the value of the
whole-field composition, using `airySheetCompactComposition_attains`
(DOV Proposition 9.2). -/
theorem airySheetMeasurableComposition_eq_of_maximizers (q : Sheet × Sheet)
    (h : ∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
      ∃ w ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
        ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤ q.1 (p.1, w) + q.2 (w, p.2))
    (p : ℝ × ℝ) (w : ℝ)
    (hw : ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤ q.1 (p.1, w) + q.2 (w, p.2)) :
    airySheetMeasurableComposition q p = q.1 (p.1, w) + q.2 (w, p.2) := by
  have hq := mem_airySheetCompositionDomain_of_maximizers q h
  obtain ⟨m, hm⟩ := square_contains_compact {p} isCompact_singleton
  obtain ⟨N, hN⟩ := h m
  obtain ⟨v, hv, hvmax⟩ := hN p (hm (mem_singleton p))
  -- Evaluation preserves the whole-field limit; the values eventually equal the maximum.
  have hlim := (continuous_eval_const p).continuousAt.tendsto.comp (limit_composition q hq)
  have hevent : ∀ᶠ n : ℕ in atTop, airySheetNatComposition n q p = q.1 (p.1, w) + q.2 (w, p.2) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hvn : v ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    obtain ⟨u, hu, heu, hmu⟩ := airySheetCompactComposition_attains n (Nat.cast_nonneg n) q.1 q.2 p
    change airySheetCompactComposition n _ q.1 q.2 p = _
    rw [heu]
    exact le_antisymm ((hvmax u).trans (hw v)) ((hvmax w).trans (hmu v hvn))
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [hevent] with n hn
  exact hn.symm

end PathLaws.DL
