/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Rank
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Euler.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.EPoly.Fit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.QGram.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Proof.Laws

/-!
# Diagonals of Euler Gram
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Tests
open Sheet Eul

variable {T : Tower} {C : Sheet} [T.Laws]
    [C.Tensor] [C.Reg] [C.Linear KB] [C.Compatible KB]
variable {Y : Tests T C} {P : C.Ob → Prop} {ν : C.Ob → ℝ} {J : PSys}
    {F : Pen T C} {w : HMat ℕ} {i : ℕ}

theorem Tuned.diagonal_gram (h : Y.Tuned J P ν) (f : F.Sound P)
    (hw : w ∈ F.dom) (hi : i ∈ F.supp) :
    (F.gram Y ν w).diagonal i =
      ν (F.obj (w + HMat.diagId {i})) - ν (F.obj w) := by
  have step := HMat.Step.axis i
  have on := (HMat.on_diagId _).mono (Finset.singleton_subset_iff.mpr hi)
  rw [← f.ep_eq h.additiveOn hw, ← f.ep_eq h.additiveOn (f.add_step hw on step),
    ← ((f.shell_ep h.additiveOn).along_step step).d_eval,
    h.gram_deriv f (f.width hw).on on (.diagId _) (HMat.entriesIn_diagId _ _),
    real_inner_comm, ← QMat.cov_unitCol, HMat.inner_cov, HMat.quad_unitCol]

variable [C.Length] [C.Biexact] [C.Rectangle] [C.ProductLength]

theorem Good.diagonal_gram (h : Y.Good) (f : F.Fine)
    (hw : w ∈ F.dom) (hi : i ∈ F.supp) :
    (F.gram Y Ob.rk w).diagonal i =
      (F.obj (w + HMat.diagId {i})).rk - (F.obj w).rk :=
  h.tuned.diagonal_gram f.sound_true hw hi

end OAI.NumberTheory.BSD.RADCOM.Tests
