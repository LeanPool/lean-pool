/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Shift

/-! Reduction to an initial cut at zero. The fine vertical grid is unchanged by the horizontal
translation. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

theorem encounterSet_card_le_translate (μ : PtNorm 1) (t : ℝ) (n : ℕ) {L : ℕ} (hL : 0 < L)
    (a b : ℤ) (f g : Fin 2 → ℤ → EReal) (Pstar Rstar : ℝ) (ω : Config 1) :
    (encounterSet μ t n L a b f g Pstar Rstar ω).card ≤
      (encounterSet μ t n L 0 (b - a) f g Pstar Rstar (translate (vtx (a * L) 0) ω)).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun z : ℤ × ℤ => (z.1 - a, z.2)) ?_ ?_
  · intro z hz
    simp only [Finset.mem_coe, encounterSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hz ⊢
    obtain ⟨⟨⟨hi, hi'⟩, hj⟩, hd, hd', hv, he⟩ := hz
    refine ⟨⟨⟨by omega, by omega⟩, hj⟩, ?_, ?_, hv, ?_⟩
    · simpa only [sub_zero] using hd
    · rwa [show b - a - (z.1 - a) = b - z.1 by omega]
    · apply isEncounter_translate_of_shift μ t hL a 0 (b - a) (z.1 - a) _ (by omega) (by omega)
      rwa [zero_add, sub_add_cancel, sub_add_cancel]
  · intro z _ z' _ he
    have hh := congrArg Prod.fst he
    have hv := congrArg Prod.snd he
    exact Prod.ext (by dsimp at hh; omega) hv

end FPPCurvature
