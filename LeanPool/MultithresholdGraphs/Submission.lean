/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.MultithresholdGraphs.Results
meta import LeanPoolLinters.Challenge

/-! # Three open questions on multithreshold graphs -/

challenge_pair

open MultithresholdGraphs

public theorem problem_thresholdNumber_spec :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      IsKThreshold G (thresholdNumber G) :=
  MultithresholdGraphs.thresholdNumber_spec

public theorem problem_thresholdDim_spec :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      HasThresholdCover G (thresholdDim G) :=
  MultithresholdGraphs.thresholdDim_spec

public theorem problem_classCt_ne_of_ne :
    ∀ {t t' : ℝ}, 1 < t → 1 < t' → t ≠ t' → classCt t ≠ classCt t' :=
  MultithresholdGraphs.classCt_ne_of_ne

public theorem problem_puleo_open_question_2_true :
    OpenQuestion2 :=
  MultithresholdGraphs.puleo_open_question_2_true

public theorem problem_puleo_open_question_3_false :
    ¬ OpenQuestion3 :=
  MultithresholdGraphs.puleo_open_question_3_false

public theorem problem_puleo_open_question_4_false :
    ¬ OpenQuestion4 :=
  MultithresholdGraphs.puleo_open_question_4_false
