/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped2130Genus1FrameData
public import LeanPool.Freely290.TernaryGramSix

/-! # Candidate 27 kernel grouped 2130 genus 1 fast frame checks 024

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped2130Genus1FastGramTile24 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 192 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile25 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 200 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped2130Genus1FastGramTile26 :
    finiteBoolTile
        (fun i : Fin 209 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped2130Genus1Frames i) 2130)
        3 208 =
      true :=
  by decide +kernel

end Freely290
