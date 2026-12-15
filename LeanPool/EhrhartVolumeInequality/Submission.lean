/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.EhrhartVolumeInequality.Convergence
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_ehrhart_volume_inequality_for_sets :
    ∀ {n : ℕ},
      0 < n →
        ∀ (S : Set (Ehrhart.Space n)),
          Convex ℝ S →
            IsCompact S →
              (interior S).Nonempty →
                Ehrhart.barycenter S = 0 →
                  Ehrhart.interiorLatticePoints S = {0} →
                    Ehrhart.normalizedVolume S ≤ ((↑n : ℝ) + 1) ^ n / (↑n.factorial : ℝ) :=
  _root_.Ehrhart.Volume.ehrhart_volume_inequality_for_sets
