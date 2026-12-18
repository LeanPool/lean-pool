/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.MixedPlan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanMark
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Parallel

/-!
# Ambient presentation of a split with a bigon

Forgetting the distinction between the two edge names takes each
old attaching word back to its original value. The new face reads
the parallel-edge relation in the enlarged alphabet.
-/

@[expose] public section

namespace WhiteheadDirect.Model.Polygon
universe u

variable {m : Model.{u}} (P : Polygon m) (i : Fin m.dirs)
    (H : Finset (Fin m.positions)) (positive : 0 < (mixedEdges m.X i H).card)

private theorem mixedRead (l : List (Fin m.positions)) :
    FreeGroup.map (fun x : Option (Fin m.letters) => x.getD (m.X.letter i))
      ((((l.map Sum.inl).map (m.mixedStart i H)).map Plan.letter).prod) =
      readWord m.X (l.map m.W.start) := by
  have he (p : Fin m.positions) :
      FreeGroup.map (fun x : Option (Fin m.letters) => x.getD (m.X.letter i))
        (Plan.letter (m.mixedStart i H (.inl p))) = WhiteheadDirect.signed m.X (m.W.start p) := by
    rw [mixedStart]
    simp only [Plan.letter, WhiteheadDirect.signed]
    split <;> simp only [map_inv, FreeGroup.map.of, m.rename_getD]
  induction l with
  | nil => simp [readWord]
  | cons p l ih =>
    simp only [List.map_cons, readWord, List.prod_cons, map_mul] at ih ⊢
    rw [he, ih]

theorem mixedAmbient : Ambient.{u} (P.mixedPlan i H positive).relator := by
  let W := P.mixedPlan i H positive
  let e : Option (Fin m.letters) ≃ Fin m.letters ⊕ Unit := Equiv.optionEquivSumPUnit _
  let s (j : Fin m.faces) := FreeGroup.map e (W.relator (.inl j))
  have proj : Sum.elim id (fun _ : Unit => m.X.letter i) ∘ e =
      fun x => x.getD (m.X.letter i) := by
    funext x
    cases x <;> rfl
  have h := P.tgt.ambient.parallel (m.X.letter i) s (fun j => by
    unfold s
    rw [FreeGroup.map.comp, proj]
    exact mixedRead i H (P.tgt.positions j))
  apply h.renumber (Equiv.refl _) e
  rintro (j|⟨⟩)
  · rfl
  · change FreeGroup.map e
      (FreeGroup.of (some (m.X.letter i)) * ((FreeGroup.of none)⁻¹ * 1)) = Parallel.bigon _
    rw [mul_one, map_mul, map_inv, FreeGroup.map.of, FreeGroup.map.of]
    rfl

end WhiteheadDirect.Model.Polygon
