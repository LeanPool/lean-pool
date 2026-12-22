/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Lemma3_2
public import LeanPool.PlanarHalvingLines.Prop3_8.Choice
public import LeanPool.PlanarHalvingLines.Prop3_8.Segments
public import LeanPool.PlanarHalvingLines.Prop3_8.Family
public import LeanPool.PlanarHalvingLines.Process.TreeInputGood

/-! # The core bound on activity exponents -/

@[expose] public section

namespace Halving

theorem dExp_eq_one : dExp = 1 := by
  by_contra hne
  have hd : dExp < 1 := lt_of_le_of_ne dExp_le_one hne
  obtain ⟨Nf, Fw, hFev, hFb⟩ :=
    Flags.lemma3_2_exact dExp dExp_le_one hlow_dExp hup_dExp
  obtain ⟨CA, CI, CL, hCL, hG⟩ := geomHyp_holds
  obtain ⟨F⟩ :=
    SlopeTree.treeModels_of_windows hd hCL hG Nf Fw
      (hFev.mono fun m h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hFb
  let ζ := (1 - dExp) * F.g0 / 20
  have hp : 0 < (1 - dExp) * F.g0 := mul_pos (by linarith) F.g0_pos
  have hζ0 : 0 < ζ := by dsimp [ζ]; linarith
  have hζ : ζ < (1 - dExp) * F.g0 / 10 := by dsimp [ζ]; linarith
  exact Prop38.incompatible_bounds hd TreeInput.hGood_holds Prop38.depth_holds
    Prop38.nextSeg_holds Prop38.rpos_holds Prop38.paths_holds Prop38.l62_holds
    Prop38.near_holds F ζ hζ0 hζ

theorem core : ∀ ε : ℝ, 0 < ε → ∃ l : ℕ, 2 ≤ l ∧ A l ≤ (l : ℝ) ^ (-(1 - ε)) :=
  core_of_dExp_eq_one dExp_eq_one

end Halving
