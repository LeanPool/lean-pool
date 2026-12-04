/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1FastFrameChecks000
public import LeanPool.Freely290.Candidate27KernelGrouped5278Genus1FastFrameChecks012

/-! # Candidate 27 kernel grouped 5278 genus 1 frames

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped5278Genus1Gram :
    ∀ i,
      scaledMatrixTransferCheck (detSeventyFourFamilySources 0)
          (detSeventyFourFamilySources 1) (candidate27KernelGrouped5278Genus1Frames i)
          5278 =
        true :=
  by
  have checked :
    ∀ i : Fin 119,
      ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
          (candidate27KernelGrouped5278Genus1Frames i) 5278 =
        true :=
    by
    apply
      forall_fin_of_bool_tiles (p :=
        (fun i : Fin 119 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped5278Genus1Frames i) 5278))
        (depth := 3) (count := 15) (by decide)
    intro j
    fin_cases j
    · exact candidate27KernelGrouped5278Genus1FastGramTile0
    · exact candidate27KernelGrouped5278Genus1FastGramTile1
    · exact candidate27KernelGrouped5278Genus1FastGramTile2
    · exact candidate27KernelGrouped5278Genus1FastGramTile3
    · exact candidate27KernelGrouped5278Genus1FastGramTile4
    · exact candidate27KernelGrouped5278Genus1FastGramTile5
    · exact candidate27KernelGrouped5278Genus1FastGramTile6
    · exact candidate27KernelGrouped5278Genus1FastGramTile7
    · exact candidate27KernelGrouped5278Genus1FastGramTile8
    · exact candidate27KernelGrouped5278Genus1FastGramTile9
    · exact candidate27KernelGrouped5278Genus1FastGramTile10
    · exact candidate27KernelGrouped5278Genus1FastGramTile11
    · exact candidate27KernelGrouped5278Genus1FastGramTile12
    · exact candidate27KernelGrouped5278Genus1FastGramTile13
    · exact candidate27KernelGrouped5278Genus1FastGramTile14
  exact fun i ↦ ternaryGramSix_sound (checked i)

end Freely290
