/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Stack.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Word
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Maps

/-!
# Repetition of a cut on columns

`A.rep`: repetition on columns as map of rank lattices, multiplying
ranks by the column count. Allows pushing flags via `pushF A.rep`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Col
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} {W : C.Ob} (A : W.Col)

/-- The repetition of a cut on every column, as an element of the lattice of the total object. -/
def rep (x : W.Lat) : A.total.Lat :=
  ⟨A.stack.box (fun _ => x.val), A.stack.box_le_full _⟩

lemma rep_val (x : W.Lat) : (A.rep x).val = A.stack.box (fun _ => x.val) := rfl

lemma rep_top : A.rep ⊤ = ⊤ := Subtype.ext (by
  change A.stack.box (fun _ => W.full) = A.stack.total.full
  simpa only [A.part] using A.stack.box_full)

lemma embed_rep [C.Length] [C.Complete] :
    Embed (Nat.card A.I : ℝ) A.rep where
  nonneg := Nat.cast_nonneg _
  top := A.rep_top
  mono _ _ h := A.stack.box_mono (fun _ => h)
  len_eq x := by
    let _ := Fintype.ofFinite A.I
    change len (A.stack.box (fun _ => x.val)) = _ * len x.val
    rw [A.stack.len_box (fun i => by rw [A.part]; exact x.property)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  inf x y := Subtype.ext (A.stack.box_inf (fun _ => x.val) (fun _ => y.val))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Col
