/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.SecantChordality.Definitions
public import LeanPool.SecantChordality.Obstruction
public import LeanPool.SecantChordality.Gallery

/-! # The odd-cycle obstruction in Choe and Jung’s Question 7.1 -/

@[expose] public section

namespace ChoeJung2502

/-- Affirmative answer to Question 7.1 of Choe and Jung (`arXiv:2502.20987v2`, Section 7, p. 26). -/
def answer : Bool := true

/-- Every finite simple graph `G` with `q ≥ 3` that is `\mathcal F_{q,1}`-, `\mathcal F_{q,2}`-,
and `C_{2q+3}`-free is `\mathcal F_{q+1,1}`-free. -/
theorem secantChordalStep_true : SecantChordalStepQuestion := by
  intro n₀ q G₀ hq3 hfq1₀ hfq2₀ hnoC₀ W₀ hW₀
  have hq1 : 1 ≤ q := by omega
  rcases heredity_to_univ G₀ W₀ hfq1₀ hfq2₀ hnoC₀ hW₀ with
    ⟨n, G, hfq1, hfq2, hnoC, hcrit⟩
  exact hnoC (endgame_hasInducedCycle hq1 G hfq2 hcrit
    (crit_no_indep G hcrit)
    (crit_min_deg_pos hq1 G hfq1 hcrit)
    (crit_clique_misses_indep hq1 G hfq1 hcrit)
    (crit_mem_indep hq1 G hfq1 hcrit)
    (crit_card_ge hq1 G hfq1 hcrit)
    (crit_connected hq1 G hfq1 hcrit))

/-- Main target settling Question 7.1 of Choe and Jung affirmatively (`answer = true`). -/
theorem main_target :
    if answer then SecantChordalStepQuestion else ¬ SecantChordalStepQuestion := by
  change if true then SecantChordalStepQuestion else ¬ SecantChordalStepQuestion
  simp only [↓reduceIte]
  exact secantChordalStep_true

end ChoeJung2502

end
