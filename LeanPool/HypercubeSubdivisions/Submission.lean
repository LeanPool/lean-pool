/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.HypercubeSubdivisions.Main
meta import LeanPoolLinters.Challenge

/-! # Average-degree thresholds for hypercube subdivisions -/

challenge_pair

open KimLiu2401

public theorem problem_exists_hypercube_witness :
    ∀ {d : ℕ}, 4 ≤ d →
      ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
        ¬ ContainsSubdivision G (hypercube d) ∧
        (15 : ℝ) / 32768 * ((d : ℝ) * (2 : ℝ) ^ d) ≤ avgDegree G :=
  exists_hypercube_witness

public theorem problem_no_sublinear_threshold :
    ¬ HypercubeSubdivisionProblem :=
  no_sublinear_threshold
