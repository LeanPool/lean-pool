/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27KernelGrouped20254Genus1FrameData
public import LeanPool.Freely290.TernaryGramSix

/-! # Candidate 27 kernel grouped 20254 genus 1 fast frame checks 048

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

theorem candidate27KernelGrouped20254Genus1FastGramTile48 :
    finiteBoolTile
        (fun i : Fin 450 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped20254Genus1Frames i) 20254)
        3 384 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1FastGramTile49 :
    finiteBoolTile
        (fun i : Fin 450 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped20254Genus1Frames i) 20254)
        3 392 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1FastGramTile50 :
    finiteBoolTile
        (fun i : Fin 450 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped20254Genus1Frames i) 20254)
        3 400 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1FastGramTile51 :
    finiteBoolTile
        (fun i : Fin 450 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped20254Genus1Frames i) 20254)
        3 408 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1FastGramTile52 :
    finiteBoolTile
        (fun i : Fin 450 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped20254Genus1Frames i) 20254)
        3 416 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1FastGramTile53 :
    finiteBoolTile
        (fun i : Fin 450 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped20254Genus1Frames i) 20254)
        3 424 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1FastGramTile54 :
    finiteBoolTile
        (fun i : Fin 450 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped20254Genus1Frames i) 20254)
        3 432 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1FastGramTile55 :
    finiteBoolTile
        (fun i : Fin 450 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped20254Genus1Frames i) 20254)
        3 440 =
      true :=
  by decide +kernel
theorem candidate27KernelGrouped20254Genus1FastGramTile56 :
    finiteBoolTile
        (fun i : Fin 450 ↦
          ternaryGramSix (detSeventyFourFamilySources 0) (detSeventyFourFamilySources 1)
            (candidate27KernelGrouped20254Genus1Frames i) 20254)
        3 448 =
      true :=
  by decide +kernel

end Freely290
