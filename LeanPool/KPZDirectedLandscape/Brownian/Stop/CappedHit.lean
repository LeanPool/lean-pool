/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

-- Adapted from cjanjigi/KPZ (Chris Janjigian),
-- PathLaws/Frozen/Markov/BrownianNaturalFiltration.lean at commit 83ea996.
module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianNaturalFiltration

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! First relative upper hits in the raw coordinate filtration of continuous paths. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZDirectedLandscape.Brownian

/-- The natural filtration of the coordinate process on one-sided continuous paths. -/
@[expose] def brownianNaturalFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0,
  ℝ)) :=
  PathLaws.brownianNaturalFiltration

/-- The first relative upper hit, capped at `T`. -/
@[expose] noncomputable def cappedUpperHit (T : ℝ≥0) (u : ℝ) (f : C(ℝ≥0, ℝ)) : ℝ≥0 :=
  sInf (insert T {t | t ≤ T ∧ u ≤ f t - f 0})

theorem cappedUpperHit_le (T : ℝ≥0) (u : ℝ) (f : C(ℝ≥0, ℝ)) :
    cappedUpperHit T u f ≤ T :=
  csInf_le (OrderBot.bddBelow _) (mem_insert _ _)

private theorem cappedUpperHit_compact_Iic (t : ℝ≥0) : IsCompact (Iic t) := by
  convert isCompact_Icc (a := (0 : ℝ≥0)) (b := t) using 1
  ext x
  exact ⟨fun h => ⟨bot_le, h⟩, fun h => h.2⟩

private theorem cappedUpperHit_isLeast (T : ℝ≥0) (u : ℝ) (f : C(ℝ≥0, ℝ)) :
    IsLeast (insert T {t | t ≤ T ∧ u ≤ f t - f 0}) (cappedUpperHit T u f) := by
  have hc : IsCompact {t : ℝ≥0 | t ≤ T ∧ u ≤ f t - f 0} :=
    (cappedUpperHit_compact_Iic T).inter_right (isClosed_Ici.preimage (f.continuous.sub
      continuous_const))
  obtain ⟨x, hx⟩ := (isCompact_singleton.union hc).exists_isLeast
    (show (insert T {t | t ≤ T ∧ u ≤ f t - f 0}).Nonempty from ⟨T, mem_insert _ _⟩)
  change IsLeast (insert T _) x at hx
  rwa [cappedUpperHit, hx.csInf_eq]

private theorem cappedUpperHit_sublevel_iff {t T : ℝ≥0} (ht : t < T) (u : ℝ)
    (f : C(ℝ≥0, ℝ)) :
    cappedUpperHit T u f ≤ t ↔ ∃ x ≤ t, u ≤ f x - f 0 := by
  constructor
  · intro h
    rcases (cappedUpperHit_isLeast T u f).1 with he | hh
    · exact (ht.not_ge (he ▸ h)).elim
    · exact ⟨_, h, hh.2⟩
  · rintro ⟨x, hx, hu⟩
    exact ((cappedUpperHit_isLeast T u f).2 (mem_insert_of_mem _ ⟨hx.trans ht.le, hu⟩)).trans hx

private theorem cappedUpperHit_dense_test {t : ℝ≥0} {D : Set ℝ≥0}
    (hD : D ⊆ Iic t) (hdense : Iic t ⊆ closure D) (u : ℝ) (f : C(ℝ≥0, ℝ)) :
    (∃ x ≤ t, u ≤ f x - f 0) ↔
      ∀ n : ℕ, ∃ d ∈ D, u - 1 / (n + 1 : ℝ) < f d - f 0 := by
  let g : ℝ≥0 → ℝ := fun x => f x - f 0
  have hg : Continuous g := f.continuous.sub continuous_const
  constructor
  · rintro ⟨x, hx, hu⟩ n
    have hε : 0 < 1 / (n + 1 : ℝ) := by positivity
    have hopen : IsOpen (g ⁻¹' Ioi (u - 1 / (n + 1 : ℝ))) := isOpen_Ioi.preimage hg
    have hx' : x ∈ g ⁻¹' Ioi (u - 1 / (n + 1 : ℝ)) :=
      (sub_lt_self _ hε).trans_le hu
    obtain ⟨d, hd, hdD⟩ := mem_closure_iff.1 (hdense hx) _ hopen hx'
    exact ⟨d, hdD, hd⟩
  · intro h
    obtain ⟨x, hx, hmax⟩ := (cappedUpperHit_compact_Iic t).exists_isMaxOn
      (show (Iic t).Nonempty from ⟨0, mem_Iic.2 (show (0 : ℝ≥0) ≤ t from bot_le)⟩) hg.continuousOn
    refine ⟨x, hx, le_of_not_gt fun hlt => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    obtain ⟨d, hdD, hd⟩ := h n
    exact (not_lt_of_ge (hmax (hD hdD))) (lt_trans (by linarith only [hn]) hd)

theorem cappedUpperHit_isStoppingTime (T : ℝ≥0) (u : ℝ) :
    IsStoppingTime brownianNaturalFiltration (fun f => (cappedUpperHit T u f : WithTop ℝ≥0)) := by
  intro t
  by_cases ht : T ≤ t
  · have he : {f : C(ℝ≥0, ℝ) | (cappedUpperHit T u f : WithTop ℝ≥0) ≤ t} = univ := by
      ext f
      simp only [mem_ofPred_eq, mem_univ, iff_true, WithTop.coe_le_coe]
      exact (cappedUpperHit_le T u f).trans ht
    rw [he]
    exact MeasurableSet.univ
  · have ht' := lt_of_not_ge ht
    obtain ⟨D, hcount, hD, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (Iic t)
    have hzero : (0 : ℝ≥0) ∈ Iic t := mem_Iic.2 (show (0 : ℝ≥0) ≤ t from bot_le)
    let past : C(ℝ≥0, ℝ) → (Iic t → ℝ) := fun f d => f d
    let tests : Set (Iic t → ℝ) :=
      ⋂ n : ℕ, ⋃ d : D, {g | u - 1 / (n + 1 : ℝ) < g ⟨d, hD d.property⟩ - g ⟨0, hzero⟩}
    have htests : MeasurableSet tests := by
      have : Countable D := hcount.to_subtype
      exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun d =>
        measurableSet_lt measurable_const
          ((measurable_pi_apply (X := fun _ : Iic t => ℝ) ⟨d, hD d.property⟩).sub
            (measurable_pi_apply (X := fun _ : Iic t => ℝ) ⟨0, hzero⟩))
    have he : {f : C(ℝ≥0, ℝ) | (cappedUpperHit T u f : WithTop ℝ≥0) ≤ t} = past ⁻¹' tests := by
      ext f
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, cappedUpperHit_sublevel_iff ht',
        cappedUpperHit_dense_test hD hdense, mem_preimage, tests, mem_iInter, mem_iUnion]
      exact forall_congr' fun n => ⟨fun ⟨d, hd, h⟩ => ⟨⟨d, hd⟩, h⟩,
        fun ⟨d, h⟩ => ⟨d, d.property, h⟩⟩
    rw [he, brownianNaturalFiltration, PathLaws.brownianNaturalFiltration,
      Filtration.natural_eq_comap]
    exact ⟨tests, htests, rfl⟩

theorem cappedUpperHit_attains (T : ℝ≥0) {u : ℝ} (hu : 0 < u) (f : C(ℝ≥0, ℝ))
    (hhit : ∃ t ≤ T, u ≤ f t - f 0) :
    f (cappedUpperHit T u f) - f 0 = u := by
  let a := cappedUpperHit T u f
  have ha := cappedUpperHit_isLeast T u f
  have hau : u ≤ f a - f 0 := by
    rcases ha.1 with hT | h
    · change a = T at hT
      obtain ⟨t, htT, htu⟩ := hhit
      have hat := ha.2 (mem_insert_of_mem _ ⟨htT, htu⟩)
      have hta : t ≤ a := by simpa only [hT] using htT
      rwa [le_antisymm hta hat] at htu
    · exact h.2
  have hc : Continuous (fun x : ℝ≥0 => f x - f 0) := f.continuous.sub continuous_const
  have hi := intermediate_value_Icc (show (0 : ℝ≥0) ≤ a from bot_le) hc.continuousOn
  obtain ⟨x, hx, hxu⟩ := hi (show u ∈ Icc (f 0 - f 0) (f a - f 0) from
    ⟨by simpa only [sub_self] using hu.le, hau⟩)
  have hax : a ≤ x := ha.2 (mem_insert_of_mem _
    ⟨hx.2.trans (cappedUpperHit_le T u f), hxu.ge⟩)
  rwa [le_antisymm hx.2 hax] at hxu

end KPZDirectedLandscape.Brownian
