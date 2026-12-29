/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Plus

/-! # Cylindrical extension of graphs -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle] {X Y : C.Ob} {f : C.Arr}

theorem map_plusMul_graph (hf : f :ₒ X ⟶ Y) (Z : C.Ob) :
    (plusMul X Y Z).map (f.graph * Z.full) = (f * Z.id).graph := by
  unfold graph
  rwₒ [← im_id, ← im_mul, ← im_comp, plusMul_pair, src_mul, src_id, id_mul]

theorem map_mulPlus_graph (Z : C.Ob) (hf : f :ₒ X ⟶ Y) :
    (mulPlus Z X Y).map (Z.full * f.graph) = (Z.id * f).graph := by
  unfold graph
  rwₒ [← im_id, ← im_mul, ← im_comp, mulPlus_pair, src_mul, src_id, id_mul]

theorem comap_plusMul_graph (hf : f :ₒ X ⟶ Y) (Z : C.Ob) :
    (plusMul X Y Z).comap (f * Z.id).graph = f.graph * Z.full := by
  rw [← map_plusMul_graph hf]
  exact (iso_plusMul ..).mono.comap_map (by wt)

theorem comap_mulPlus_graph (Z : C.Ob) (hf : f :ₒ X ⟶ Y) :
    (mulPlus Z X Y).comap (Z.id * f).graph = Z.full * f.graph := by
  rw [← map_mulPlus_graph Z hf]
  exact (iso_mulPlus ..).mono.comap_map (by wt)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
