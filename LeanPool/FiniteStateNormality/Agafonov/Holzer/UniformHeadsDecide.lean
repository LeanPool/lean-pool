/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadsToLogspace
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadProgramPaths
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadProgramNumbering

/-!
# Deterministic head programs decide logarithmic-space languages

Holzer (2002), Theorem 6 and Lemma 7. A syntactically deterministic
Boolean head program whose exact acceptance set is a language decides a
language of `LogspaceL`.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- A deterministic Boolean head program with exact acceptance from the
origin decides a language in `LogspaceL`. -/
theorem uniformHeadDecide_mem {k : ℕ} (hk : 0 < k) (P : HeadProg k Bool)
    (hP : HeadDet P) (Q : Set (List Bool))
    (hQ : ∀ w, w ∈ Q ↔ ∃ v, HeadExec w P (headOrigin k w.length) true v) :
    Q ∈ LogspaceL := by
  obtain ⟨C, hC⟩ := headCompile_holds k Bool P
  refine holzerHeadsToLogspace_holds.1 k hk ?_
  refine ⟨inferInstance, inferInstance, hk, C.states, headAcceptMachine C,
    fun _ => hC.2.2.1 hP, fun h => absurd h Bool.false_ne_true, ?_⟩
  ext w
  change HolzerUniformAccepts (headAcceptMachine C) w ↔ _
  rw [headCompiledAccept_holds k P C hC w]
  exact (hQ w).symm

end Agafonov.Holzer
