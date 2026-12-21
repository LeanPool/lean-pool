/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Closed-order weak compactness for probability couplings with convergent marginals. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PathLaws

/-- Corwin–Hammond §6's invariance principle for ordered couplings: a weak limit of
couplings with convergent marginals and full mass on a closed set retains both limiting
marginals and full mass on that set. The helper supplies the tightness/cluster point,
marginal identification, and closed-set mass details explicitly. -/
theorem exists_closed_coupling_of_marginal_tendsto {A B : Type*}
    [MetricSpace A] [CompleteSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompleteSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B]
    (Q : ℕ → ProbabilityMeasure (A × B))
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (hμ : Tendsto (fun n => (Q n).map Prod.fst) atTop (𝓝 μ))
    (hν : Tendsto (fun n => (Q n).map Prod.snd) atTop (𝓝 ν))
    (C : Set (A × B)) (hC : IsClosed C)
    (hQC : ∀ n, (Q n : Measure (A × B)) C = 1) :
    ∃ P : ProbabilityMeasure (A × B),
      P.map Prod.fst = μ ∧
      P.map Prod.snd = ν ∧
      (P : Measure (A × B)) C = 1 := by
  -- Each convergent marginal family, together with its limit, lies in a compact closure.
  have hcompμ : IsCompact
      (closure (range fun n => (Q n).map Prod.fst)) :=
    hμ.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert μ _) hμ.isCompact_insert_range.isClosed)
  have hcompν : IsCompact
      (closure (range fun n => (Q n).map Prod.snd)) :=
    hν.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert ν _) hν.isCompact_insert_range.isClosed)
  have htightμ : IsTightMeasureSet
      ((fun P : ProbabilityMeasure A => (P : Measure A)) ''
        (range fun n => (Q n).map Prod.fst)) :=
    isTightMeasureSet_of_isCompact_closure hcompμ
  have htightν : IsTightMeasureSet
      ((fun P : ProbabilityMeasure B => (P : Measure B)) ''
        (range fun n => (Q n).map Prod.snd)) :=
    isTightMeasureSet_of_isCompact_closure hcompν
  -- Product tightness of the marginal ranges gives tightness of the coupling family.
  have htightQ : IsTightMeasureSet
      ((fun P : ProbabilityMeasure (A × B) => (P : Measure (A × B))) '' range Q) := by
    apply IsTightMeasureSet.prodMk
    · apply htightμ.subset
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(Q n).map Prod.fst, mem_range_self n, rfl⟩
    · apply htightν.subset
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(Q n).map Prod.snd, mem_range_self n, rfl⟩
  have hQcompact : IsCompact (closure (range Q)) :=
    isCompact_closure_of_isTightMeasureSet htightQ
  obtain ⟨P, -, hP⟩ := hQcompact.exists_mapClusterPt (f := atTop) (u := Q)
    (tendsto_principal.mpr (Eventually.of_forall fun n => subset_closure (mem_range_self n)))
  have hne : (atTop ⊓ comap Q (𝓝 P)).NeBot := by
    rw [neBot_inf_comap_iff_map]
    simpa only [MapClusterPt, ClusterPt, inf_comm] using hP

  have hQlim : Tendsto Q (atTop ⊓ comap Q (𝓝 P)) (𝓝 P) :=
    tendsto_comap.mono_left inf_le_right
  -- Continuity of each coordinate projection transfers weak convergence to the limit marginals.
  have hfstP : Tendsto
      (fun n => (Q n).map Prod.fst)
      (atTop ⊓ comap Q (𝓝 P))
      (𝓝 (P.map Prod.fst)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q P hQlim continuous_fst
  have hsndP : Tendsto
      (fun n => (Q n).map Prod.snd)
      (atTop ⊓ comap Q (𝓝 P))
      (𝓝 (P.map Prod.snd)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q P hQlim continuous_snd
  have hfst : P.map Prod.fst = μ :=
    tendsto_nhds_unique' hne hfstP (hμ.mono_left inf_le_left)
  have hsnd : P.map Prod.snd = ν :=
    tendsto_nhds_unique' hne hsndP (hν.mono_left inf_le_left)
  -- Portmanteau on the fixed closed set gives the lower mass bound, hence equality.
  have hlim := P.limsup_measure_closed_le_of_tendsto hQlim hC
  have hPC_ge : 1 ≤ (P : Measure (A × B)) C := by
    simpa only [hQC, limsup_const] using hlim
  have hPC_le : (P : Measure (A × B)) C ≤ 1 := by
    calc
      (P : Measure (A × B)) C ≤ (P : Measure (A × B)) univ :=
        measure_mono (subset_univ C)
      _ = 1 := by simp
  exact ⟨P, hfst, hsnd, le_antisymm hPC_le hPC_ge⟩

end PathLaws
