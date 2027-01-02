/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Input.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PhaseTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PriceTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Kernel
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KernelProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.Provided
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Price
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Kernel.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.PriceTask.Consequences

/-! # Prices for phase families -/

namespace OAI.NumberTheory.BSD.RADCOM.C08

public instance phasePriceTheory :
    PhasePriceTheory where
  bridge {W} _ _ _ _ _ {F R} h := by
    have : R.rotor.Law := Rotation.rotor_law h.rotation_haar
    have ht : R.rotor.HasTapes := by
      constructor
      intro w hw
      have hp := inv_pos.mpr (h.input w).ρ_pos
      obtain ⟨A, -, -, hA, -, hr, -⟩ := Coh.Scaled.exists_scale (W := W) _ hp
      refine ⟨_, (h.input w).amplify hA (hr.symm ▸ hp), ?_, ?_⟩
      · exact max_eq_left hw
      · rw [Kernel.amplify_ρ, hr, inv_mul_cancel₀ (h.input w).ρ_pos.ne']
    have he (w) {P} (hp : Profile.Lsc P) : F.h w P = R.rotor.price.cost w P := by
      rw [← (h.input w).cost_eq_of_width hp rfl]
      by_cases hr : W.Reg (F.fam.T w) (F.ker w P)
      · rw [h.k.h_eq hr, (F.kernel w).cost_of_reg hr]
        rfl
      · rw [not_ne_iff.mp (F.h_ne_top.not.mpr hr),
            not_ne_iff.mp ((F.kernel w).cost_ne_top.not.mpr hr)]
    refine ⟨ht, he, fun {P} => ⟨fun t => ⟨t.lsc, ?_⟩, fun r => ⟨?_, r.lsc⟩⟩⟩
    · intro w
      rw [← he w t.lsc]
      exact h.k.h_ne_top t.regular w
    · obtain ⟨w, hw⟩ := exists_gt P.mass
      exact h.k.regular_of_h_ne_top h.interpolates hw (by rw [he w r.lsc]; exact r.finite w)

end OAI.NumberTheory.BSD.RADCOM.C08
