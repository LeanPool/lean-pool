/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped3542Genus1FrameData
public import LeanPool.Freely290.TernaryGramSix

/-! # Candidate 27 kernel grouped 3542 genus 1 fast frame checks 012

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped3542Genus1FastGramTile12 :
    finiteBoolTile
        (fun i : Fin 143 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped3542Genus1Frames i) 3542)
        3 96 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped3542Genus1FastGramTile13 :
    finiteBoolTile
        (fun i : Fin 143 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped3542Genus1Frames i) 3542)
        3 104 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped3542Genus1FastGramTile14 :
    finiteBoolTile
        (fun i : Fin 143 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped3542Genus1Frames i) 3542)
        3 112 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped3542Genus1FastGramTile15 :
    finiteBoolTile
        (fun i : Fin 143 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped3542Genus1Frames i) 3542)
        3 120 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped3542Genus1FastGramTile16 :
    finiteBoolTile
        (fun i : Fin 143 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped3542Genus1Frames i) 3542)
        3 128 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped3542Genus1FastGramTile17 :
    finiteBoolTile
        (fun i : Fin 143 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped3542Genus1Frames i) 3542)
        3 136 =
      true :=
  by decide +kernel

end Freely290
