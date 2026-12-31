/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Interval equicontinuity -/

@[expose] public section

namespace PathLaws

open Set

/-- Billingsley, Theorem 7.3: a compact family of continuous interval paths has a
uniform modulus, including pairs at the boundary of the chosen time scale. -/
theorem exists_uniform_modulus_of_isCompact
    (s t : ℝ) (K : Set C(Icc s t, ℝ)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Disjoint K
      {f | ∃ u v : Icc s t, dist u v ≤ δ ∧ ε < dist (f u) (f v)} := by
  -- Evaluation is uniformly continuous on the compact family times the interval.
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have heval : Continuous (fun p : K × Icc s t => p.1.val p.2) :=
    (continuous_subtypeVal.comp continuous_fst).eval continuous_snd
  have hunif := CompactSpace.uniformContinuous_of_continuous heval
  obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  -- Halve the open modulus to include the closed time-distance test.
  refine ⟨d / 2, half_pos hd, Set.disjoint_left.mpr ?_⟩
  rintro f hf ⟨u, v, huv, hbad⟩
  have hclose : dist ((⟨f, hf⟩ : K), u) ((⟨f, hf⟩ : K), v) < d := by
    simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
      (lt_of_le_of_lt huv (half_lt_self hd))
  exact (not_lt_of_ge (hdist hclose).le) hbad

end PathLaws
