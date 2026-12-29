/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.WholeLineProducts

/-! # Airy square exhaustion tightness -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.DL

/-- DOV L:Sn-tight: tight restrictions to the exhaustion squares imply
compact-open tightness on the plane. The subsequent compact-square coupling
and exponential convergence in DOV L:Sn-tight are separate steps. -/
theorem isTightMeasureSet_plane_of_square_restrictions
    (S : Set (ProbabilityMeasure C(ℝ × ℝ, ℝ))) :
    let W (m : ℕ) := {u : (Set.univ : Set ℝ) // |(u : ℝ)| ≤ (m + 1 : ℕ)}
    let e (m : ℕ) : C(W m × W m, ℝ × ℝ) :=
      ⟨fun u => (u.1.val.val, u.2.val.val),
        (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
          (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd))⟩
    (∀ m : ℕ, IsTightMeasureSet
      ((fun P : ProbabilityMeasure C(ℝ × ℝ, ℝ) =>
        (P.map (fun f => f.comp (e m))).toMeasure) '' S)) →
    IsTightMeasureSet ((fun P : ProbabilityMeasure C(ℝ × ℝ, ℝ) => P.toMeasure) '' S) := by
  intro W e h
  classical
  let r (m : ℕ) : C(ℝ × ℝ, ℝ) → C(W m × W m, ℝ) := fun f => f.comp (e m)
  have hr (m : ℕ) : Continuous (r m) := ContinuousMap.continuous_precomp (e m)
  have hcompact (K : ∀ m, Set C(W m × W m, ℝ)) (hK : ∀ m, IsCompact (K m)) :
      IsCompact {f : C(ℝ × ℝ, ℝ) | ∀ m, r m f ∈ K m} := by
    apply isCompact_iff_ultrafilter_le_nhds'.mpr
    intro u hu
    -- All window limits are taken along the same ultrafilter.
    have hw : ∀ m, ∃ g ∈ K m, Tendsto (r m) (u : Filter C(ℝ × ℝ, ℝ)) (𝓝 g) := by
      intro m
      apply (hK m).ultrafilter_le_nhds' (u.map (r m))
      exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset hu fun f hf => hf m)
    -- Bounded coordinate projections put each compact set in one square.
    have hc : ∀ A : Set (ℝ × ℝ), IsCompact A → ∃ g : C(A, ℝ),
        Tendsto (fun f : C(ℝ × ℝ, ℝ) => f.restrict A) (u : Filter C(ℝ × ℝ, ℝ)) (𝓝 g) := by
      intro A hA
      obtain ⟨M, _, hM⟩ := (hA.image continuous_fst).isBounded.exists_pos_norm_le
      obtain ⟨N, _, hN⟩ := (hA.image continuous_snd).isBounded.exists_pos_norm_le
      obtain ⟨m, hm⟩ := exists_nat_gt (max M N)
      have hsub (x : A) : |x.val.1| ≤ (m + 1 : ℕ) ∧ |x.val.2| ≤ (m + 1 : ℕ) := by
        have hm' : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
        exact ⟨(hM _ ⟨x.val, x.property, rfl⟩).trans ((le_max_left _ _).trans (hm.le.trans hm')),
          (hN _ ⟨x.val, x.property, rfl⟩).trans ((le_max_right _ _).trans (hm.le.trans hm'))⟩
      let j : C(A, W m × W m) :=
        ⟨fun x => (⟨⟨x.val.1, trivial⟩, (hsub x).1⟩, ⟨⟨x.val.2, trivial⟩, (hsub x).2⟩),
          ((continuous_fst.comp continuous_subtypeVal).subtype_mk _ |>.subtype_mk _).prodMk
            ((continuous_snd.comp continuous_subtypeVal).subtype_mk _ |>.subtype_mk _)⟩
      obtain ⟨g, _, hg⟩ := hw m
      exact ⟨g.comp j, (ContinuousMap.continuous_precomp j).continuousAt.tendsto.comp hg⟩
    obtain ⟨f, hf⟩ :=
      (ContinuousMap.exists_tendsto_compactOpen_iff_forall (fun f : C(ℝ × ℝ, ℝ) => f)).mpr hc
    refine ⟨f, ?_, hf⟩
    intro m
    -- Compact constraints are closed and contain the ultrafilter limit.
    apply (hK m).isClosed.mem_of_tendsto ((hr m).continuousAt.tendsto.comp hf)
    exact Filter.Eventually.filter_mono (show (u : Filter C(ℝ × ℝ, ℝ)) ≤
      𝓟 {f : C(ℝ × ℝ, ℝ) | ∀ m, r m f ∈ K m} from
        le_principal_iff.mpr hu) (Filter.eventually_principal.mpr fun f hf => hf m)
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  -- Allocate a summable error budget to the square restrictions.
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have hex : ∀ m, ∃ K : Set C(W m × W m, ℝ), IsCompact K ∧
      ∀ P ∈ S, ((P.map (r m)).toMeasure) Kᶜ ≤ δ m := by
    intro m
    obtain ⟨K, hK, hb⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h m) (δ m) (hδ m)
    exact ⟨K, hK, fun P hP => hb _ ⟨P, hP, rfl⟩⟩
  choose K hK hb using hex
  refine ⟨{f | ∀ m, r m f ∈ K m}, hcompact K hK, ?_⟩
  rintro μ ⟨P, hP, rfl⟩
  -- The union bound applies to the same law on every square.
  have hcover : {f : C(ℝ × ℝ, ℝ) | ∀ m, r m f ∈ K m}ᶜ =
      ⋃ m : ℕ, r m ⁻¹' (K m)ᶜ := by
    ext f
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, mem_preimage]
  rw [hcover]
  calc
    P.toMeasure (⋃ m : ℕ, r m ⁻¹' (K m)ᶜ) ≤
        ∑' m : ℕ, P.toMeasure (r m ⁻¹' (K m)ᶜ) := measure_iUnion_le _
    _ ≤ ∑' m : ℕ, δ m := tsum_le_tsum fun m => by
      rw [← Measure.map_apply (hr m).measurable (hK m).measurableSet.compl]
      exact hb m P hP
    _ ≤ ε := hsum.le

end PathLaws.DL
