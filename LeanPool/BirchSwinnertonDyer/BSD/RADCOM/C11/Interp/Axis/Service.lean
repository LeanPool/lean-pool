/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.Unary
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.Binary
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.SecService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathFacts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.CodeFacts
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.Axis.Match
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.XY.Anchor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.Hull
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.BinaryProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Interp.SecProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.CodeProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.CodeFacts.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathFacts.Consequences

/-!
# Interpolation theorem, unary case
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open AG AG.Space C11EC

instance unaryService
:
    GrAssign.UnaryService := by
  constructor
  intro Ω C D _ _ _ _ _ _ _ _ _ _ X W Λ _ gr ops sel T setup moment detect
  have h : Sharp gr ops sel T := ⟨⟨setup,detect⟩,moment⟩
  obtain ⟨b,hb⟩ := exists_long T setup.symm
  obtain ⟨P,hm,hn,comm,predict⟩ := anchor_gauge (U := h.U) (h.grid hb)
  have compat : ∀ p, sel.Commutes p → gr.Keeps p → P.Comm p :=
    fun p hc hk => comm p (h.transfer_U hb p hc hk)
  have pred : h.Predicts b P :=
    fun i c n h' => predict i c n h' (hb.one_le.trans h')
  exact ⟨P,hm,hn,compat,fun _ =>
    h.matched hb pred (fun s => compat _ (sel.commutes_event s) (setup.keeps s))⟩

end OAI.NumberTheory.BSD.RADCOM.C11.XY
