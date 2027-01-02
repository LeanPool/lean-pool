/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Services
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Kernel
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.PrSlot.Task
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KernelProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.PrSlot.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.PrSlot.Task.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Kernel.Consequences

/-! # Bridge to the separator property -/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open OAI.NumberTheory.BSD.RADCOM.ST Profile Sheet Filter

variable
  {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G}

public theorem Valid.charge_shift (h : F.Valid) {B : Box} {P}
    (hP : P ≤ B.profile) (w : ℝ) :
    F.charge B w P = F.charge B 0 P + ↑(w * F.intensity.M P : ℝ) := by
  simpa only [zero_add, inf_eq_left.mpr hP] using h.ps.charge_add B P 0 w

public theorem Seeded.sep (h : F.Seeded R) {w} (hw : 0 < w) :
    SepTheory w F.intensity F.Regular (fun B => F.charge B 0) (F.h w) where
  w_pos := hw
  separates := h.separates
  reg_zero := h.k.regular_zero
  reg_sup := fun _ _ => h.k.regular_sup
  reg_of_charge_lt _ _ hb hc := h.k.regular_of_charge_ne_top hb hc.ne
  cost_zero := h.k.h_zero w
  cost_sup := h.k.h_sup w
  cost_le _ _ hb hm := (h.k.h_le_charge hb hm).trans_eq (h.charge_shift hb w)

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
