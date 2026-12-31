/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSpacedBridgePrefixTight
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeHalfPathTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianCoalescedBridgeInteriorFDD
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.Provider.WeakIdentification

/-! # Weak convergence of coalescing Brownian bridges -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace PathLaws.DL

private theorem coalesced_bridge_vector_marginal {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (B : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha ∘
          brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q)
    (hB : (B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (fun Y i => bridgeToMotion hT (Y i)) = (P : Measure (Fin n → C(ℝ≥0, ℝ)))) :
    let pack := ContinuousMap.piEquiv (Set.Icc (0 : ℝ) (T : ℝ)) (fun _ : Fin n => ℝ)
    let D : Set (Set.Icc (0 : ℝ) (T : ℝ)) := {u | 0 < (u : ℝ) ∧ (u : ℝ) < T}
    ∀ F : Finset D,
    Tendsto (fun ε : Set.Ioi (0 : ℝ) =>
      (ProbabilityMeasure.map (⟨orderedBrownianBridgeKernel T hT (fun i => (ε : ℝ) * (i : ℝ))
        ⟨fun i => (ε : ℝ) * (i : ℝ), strictMono_spaced_start ε.property⟩,
        (orderedBrownianBridgeKernel_isMarkov T hT _
          (strictMono_spaced_start ε.property)).isProbabilityMeasure _⟩ :
        ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) pack).map
          (fun f (u : F) => f u.val.val))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 ((B.map pack).map (fun f (u : F) => f u.val.val))) := by
  intro pack D F
  classical
  -- Enumerate all time-coordinate pairs, including the empty product.
  let e := (Fintype.equivFin (F × Fin n)).symm
  let i : Fin (Fintype.card (F × Fin n)) → Fin n := fun j => (e j).2
  let t : Fin (Fintype.card (F × Fin n)) → ℝ≥0 := fun j =>
    ⟨((e j).1.val.val : ℝ), (e j).1.val.val.property.1⟩
  have ht0 : ∀ j, (0 : ℝ) < t j := fun j => (e j).1.val.property.1
  have htT : ∀ j, t j < T := fun j => (e j).1.val.property.2
  let ev := fun (X : Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) j =>
    X (i j) ⟨t j, (t j).coe_nonneg, (htT j).le⟩
  let r := fun z : (Fin (Fintype.card (F × Fin n)) → ℝ) =>
    fun (u : F) (k : Fin n) => z (e.symm (u,k))
  have hr : Continuous r := by dsimp [r]; fun_prop
  have hev : Measurable ev := Measurable.of_eval fun j =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  have hp : Measurable pack := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact Measurable.of_eval fun j => (ContinuousMap.measurable_eval x).comp (measurable_pi_apply j)
  have he : Measurable (fun f : C(Set.Icc (0 : ℝ) (T : ℝ), Fin n → ℝ) =>
      fun u : F => f u.val.val) := Measurable.of_eval fun u => ContinuousMap.measurable_eval _
  have hm (Q : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) :
      (Q.map ev).map r = (Q.map pack).map (fun f (u : F) => f u.val.val) := by
    -- Reindex the scalar evaluations into the vector at each time.
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hr.measurable hev, Measure.map_map he hp]
    congr 1
    funext X u k
    simp only [Function.comp_def, ev, r, i, t, pack, e, Equiv.apply_symm_apply,
      ContinuousMap.piEquiv_apply]
    congr 1
  -- The scalar finite-evaluation law transfers through the continuous reindexing.
  have hf := brownianCoalescedBridgePathLaw_interior_fdd_tendsto T hT P B hP hB i t ht0 htT
  change Tendsto (fun ε => ProbabilityMeasure.map _ ev) _ (𝓝 (B.map ev)) at hf
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hf hr
  convert h using 1
  · funext a
    exact (hm _).symm
  · rw [hm]
/-- The actual equally spaced ordered bridges converge weakly to the same
entrance-law bridge, by `brownianCoalescedBridgePathLaw_interior_fdd_tendsto`,
`isTightMeasureSet_spaced_ordered_bridge_prefix`, and
`tendsto_compact_path_laws_of_tight_of_dense_fdd` (DOV SS:brownian). -/
theorem brownianCoalescedBridgePathLaw_tendsto {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (P : ProbabilityMeasure (Fin n → C(ℝ≥0, ℝ)))
    (B : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
    (hP : ∀ (a q : ℝ≥0) (ha : 0 < a),
      (P : Measure (Fin n → C(ℝ≥0, ℝ))).map
        (brownianChamberEntranceGlobalRestrict a q ha ∘
          brownianChamberEntrancePositiveRestrict) = brownianChamberEntranceWindow n a q)
    (hB : (B : Measure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).map
      (fun Y i => bridgeToMotion hT (Y i)) = (P : Measure (Fin n → C(ℝ≥0, ℝ)))) :
    let L : Set.Ioi (0 : ℝ) → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := fun ε =>
      ⟨orderedBrownianBridgeKernel T hT (fun i => (ε : ℝ) * (i : ℝ))
        ⟨fun i => (ε : ℝ) * (i : ℝ), strictMono_spaced_start ε.property⟩,
        (orderedBrownianBridgeKernel_isMarkov T hT _
          (strictMono_spaced_start ε.property)).isProbabilityMeasure _⟩
    Tendsto L (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 B) := by
  intro L
  classical
  -- Bundle paths into one vector-valued path and retain the continuous inverse.
  let pack := ContinuousMap.piEquiv (Set.Icc (0 : ℝ) (T : ℝ)) (fun _ : Fin n => ℝ)
  let unpack := pack.symm
  have hp : Continuous pack := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_pi fun i =>
      continuous_eval.comp ((continuous_apply i).comp continuous_fst |>.prodMk continuous_snd)
  have hu : Continuous unpack := continuous_pi fun i =>
    ContinuousMap.continuous_postcomp (ContinuousMap.eval i)
  -- It suffices to treat every positive spacing sequence converging to zero.
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro ε hε
  have hε0 : Tendsto (fun j => (ε j : ℝ)) atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hε)).1
  let x : ℕ → {x : Fin n → ℝ // StrictMono x} := fun j =>
    ⟨fun i => (ε j : ℝ) * (i : ℝ), strictMono_spaced_start (ε j).property⟩
  let Q : ℕ → ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := fun j =>
    ⟨orderedBrownianBridgeKernel T hT (x j).val (x j),
      (orderedBrownianBridgeKernel_isMarkov T hT _ (x j).property).isProbabilityMeasure _⟩
  -- Prefix tightness and equal-endpoint reversal give tightness of the full paths.
  have hpref := isTightMeasureSet_spaced_ordered_bridge_prefix (n := n) T hT ε hε0
  have hpref' : IsTightMeasureSet ((fun x : {x : Fin n → ℝ // StrictMono x} =>
      (orderedBrownianBridgeKernel T hT x.val x).map
        (fun X i => prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)) (X i))) '' Set.range
          x) := by
    simpa only [← Set.range_comp', Function.comp_def, x] using hpref
  have ht := isTightMeasureSet_orderedBrownianBridgeKernel_of_prefix T hT (Set.range x) hpref'
  have ht' : IsTightMeasureSet (Set.range fun j => (Q j).toMeasure) := by
    change IsTightMeasureSet (Set.range fun j => orderedBrownianBridgeKernel T hT (x j).val (x j))
    simpa only [← Set.range_comp', Function.comp_def] using ht
  have htpack : IsTightMeasureSet (Set.range fun j => ((Q j).map pack).toMeasure) := by
    simpa only [← Set.range_comp', Function.comp_def, ProbabilityMeasure.toMeasure_map] using
      ht'.map hp
  -- The interior is dense in the compact time interval when T is positive.
  let D : Set (Set.Icc (0 : ℝ) (T : ℝ)) := {u | 0 < (u : ℝ) ∧ (u : ℝ) < T}
  have hd : Dense D := by
    intro z
    apply closure_subtype.mpr
    have hi : Set.Ioo (0 : ℝ) (T : ℝ) ⊆ Subtype.val '' D := by
      intro t ht
      exact ⟨⟨t, ht.1.le, ht.2.le⟩, ht, rfl⟩
    have hz : (z : ℝ) ∈ closure (Set.Ioo (0 : ℝ) (T : ℝ)) := by
      rw [closure_Ioo hT.ne]
      exact z.property
    exact closure_mono hi hz
  have hf : ∀ F : Finset D,
      Tendsto (fun j => ((Q j).map pack).map (fun f (u : F) => f u.val.val)) atTop
        (𝓝 ((B.map pack).map (fun f (u : F) => f u.val.val))) := by
    intro F
    exact (coalesced_bridge_vector_marginal T hT P B hP hB F).comp hε
  -- Dense finite marginals identify the bundled weak limit.
  have hlim := tendsto_compact_path_laws_of_tight_of_dense_fdd
    (fun j => (Q j).map pack) (B.map pack) D hd htpack hf
  have hunpack := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hu
  -- Mapping through the inverse returns the original laws and their limit.
  have hmap (R : ProbabilityMeasure (Fin n → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) :
      (R.map pack).map unpack = R := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hu.measurable hp.measurable]
    have he : unpack ∘ pack = id := funext pack.left_inv
    rw [he, Measure.map_id]
  have hQ : Tendsto Q atTop (𝓝 B) := by
    simpa only [hmap] using hunpack
  exact hQ

end PathLaws.DL

end
