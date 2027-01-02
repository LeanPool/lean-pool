/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Kernel
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Coset.Tape
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.KernelProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Kernel.Consequences

/-!
# Bridge to tape laws
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF
open Sheet

lemma Valid.tapeLaws {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}
    {F : PhaseRF W P G} (h : F.Valid) {w} (hw : 0 < w) :
    ST.TapeLaws w F.fam.ρ F.intensity (F.ker w) where
  width_pos := hw
  ρ_pos := h.ρ_pos
  bot := Cut.len_bot
  sup := h.k.ker_sup w
  lip := h.k.dist_ker_le w
  frame hB hP := h.k.len_ker_of_le_box hP hB.le
  separate B d := h.k.separating B d hw

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
