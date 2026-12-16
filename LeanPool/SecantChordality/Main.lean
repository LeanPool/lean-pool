/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.SecantChordality.Definitions
public import LeanPool.SecantChordality.Obstruction
public import LeanPool.SecantChordality.Gallery

/-! # The odd-cycle obstruction in Choe and Jung’s Question 7.1

Lean Pool adapted the upstream `Solution.lean` to use the project modules here, then removed
the unused Boolean answer wrapper and the redundant positivity arguments in the proof.
-/

@[expose] public section

namespace ChoeJung2502

/-- Every finite simple graph `G` with `q ≥ 3` that is `\mathcal F_{q,1}`-, `\mathcal F_{q,2}`-,
and `C_{2q+3}`-free is `\mathcal F_{q+1,1}`-free (`arXiv:2502.20987v2`, Section 7, p. 26). -/
theorem secantChordalStep_true : SecantChordalStepQuestion := by
  intro n₀ q G₀ _hq3 hfq1₀ hfq2₀ hnoC₀ W₀ hW₀
  rcases heredity_to_univ G₀ W₀ hfq1₀ hfq2₀ hnoC₀ hW₀ with
    ⟨n, G, hfq1, hfq2, hnoC, hcrit⟩
  exact hnoC (endgame_hasInducedCycle G hfq2 hcrit
    (crit_no_indep G hcrit)
    (crit_min_deg_pos G hfq1 hcrit)
    (crit_clique_misses_indep G hfq1 hcrit)
    (crit_mem_indep G hfq1 hcrit)
    (crit_card_ge G hfq1 hcrit)
    (crit_connected G hfq1 hcrit))

end ChoeJung2502

end
