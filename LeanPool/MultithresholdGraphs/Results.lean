/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MultithresholdGraphs.Basic
public import LeanPool.MultithresholdGraphs.Separation
public import LeanPool.MultithresholdGraphs.ThresholdDimension

/-!
# Multithreshold graph classes and threshold dimension

For parameters above one, `ClassesCt.mem_classCt_iff_rank_sum` characterizes the parity-based
classes by rank-sum bands. The separation theorem resolves Puleo's Open Questions 2 and 3.
The grid construction in `ThresholdDimension` gives the unboundedness in Open Question 4.
That module also constructs representations and covers attaining the two threshold invariants.
-/

@[expose] public section

namespace MultithresholdGraphs

/-- Pairwise distinctness of the `(-1, 1, t)`-threshold classes `C_t` for all `t, t' > 1` with
`t ≠ t'`. -/
theorem classCt_ne_of_ne {t t' : ℝ} (ht : 1 < t) (ht' : 1 < t') (hne : t ≠ t') :
    classCt t ≠ classCt t' := by
  intro heq
  exact hne (ClassesCt.injOn_classCt_of_sep_below_three ClassesCt.sep_below_three ht ht' heq)

/-- Negative resolution of Puleo (2020), Section 4, Open Question 3: no two distinct real numbers
`t, t' > 1` satisfy `C_t = C_{t'}`. -/
theorem puleo_open_question_3_false : ¬ OpenQuestion3 :=
  ClassesCt.puleo_open_question_3_false

/-- Affirmative resolution of Puleo (2020), Section 4, Open Question 2: the family
`{C_t : t > 1}` of `(-1, 1, t)`-threshold graph classes is uncountable. -/
theorem puleo_open_question_2_true : OpenQuestion2 :=
  ClassesCt.puleo_open_question_2_true

end MultithresholdGraphs
