/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ShortCW

/-!
# Oriented edges after shortening the attaching maps

Reparametrizing the two-cells leaves every one-cell unchanged. Both
oriented walks are therefore the original walks followed by projection
and the canonical homeomorphism of the reparametrized carrier.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Model.Polygon
universe u

attribute [local instance] Stage.internal

theorem changed_oriented (A : Stage.{u}) (d : RelCWComplex.cell A.carrier 2 → C(Disk 2, A.carrier))
    (hf : CWComplex.Finite A.carrier) (hd : RechartCW (X := A.carrier) d)
    (i : RelCWComplex.cell A.carrier 1) (b : Bool) (t : I) :
    EdgeMap.oriented (X := (changed A d hf hd).carrier) i b t =
      changedEquiv A d hf hd (EdgeMap.oriented (X := A.carrier) i b t) := by
  apply Subtype.ext
  cases b with
  | false =>
    exact RetainedCW.internal_value (changed A d hf hd) 1 i
      (TwoSphere.pack (fun _ : Fin 1 => unitInterval.symm t)).val (mem_univ _)
  | true =>
    exact RetainedCW.internal_value (changed A d hf hd) 1 i
      (TwoSphere.pack (fun _ : Fin 1 => t)).val (mem_univ _)

variable {m : Model.{u}} (P : Polygon m) (F : Finset (Fin m.faces))
  (L : Finset (Fin m.letters)) (h : Supported m.X F L)

theorem retained_target_walk (l : Fin m.letters) (hl : l ∉ L) (b : Bool) (t : I) :
    EdgeMap.oriented (X := (P.targetStage F L h).carrier) (P.newLetters F L h ⟨l, hl⟩) b t =
      P.targetProj F L h (P.tgt.marking.b.edge l (if b then t else unitInterval.symm t)).val := by
  let := Rose.Charts.cw P.tgt.marking
  refine ((P.targetCW F L h).oriented (P.newLetters F L h ⟨l, hl⟩) b t).trans ?_
  apply congrArg (P.targetProj F L h)
  let s := if b then t else unitInterval.symm t
  let z := TwoSphere.pack (fun _ : Fin 1 => s)
  have ht : Rose.Charts.time z = s := congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => s)) 0
  have he : Rose.Charts.total P.tgt.marking (.edge l) z.val = (P.tgt.marking.b.edge l s).val :=
    (Rose.Charts.total_apply P.tgt.marking (.edge l) z.val z.property).trans
      (congrArg (fun r => (P.tgt.marking.b.edge l r).val) ht)
  dsimp only [s, z] at he
  cases b <;> exact he

namespace Shortened
variable {P F L h} (S : P.Shortened F L h)

theorem walk (a : m.End) (ha : m.X.letter (m.X.label (a.1, true)) ∉ L) (t : I) :
    EdgeMap.oriented (X := S.src.carrier) (P.newEdges F L h ⟨a.1, ha⟩) a.2 t =
      S.sourceHomeo (P.sourceProj F L h (m.walk P.src.edge a t)) :=
  (changed_oriented _ S.upper (P.source_finite F L h) S.sourceCW
    (P.newEdges F L h ⟨a.1, ha⟩) a.2 t).trans
      (congrArg S.sourceHomeo (P.retained_walk F L h a ha t))

theorem target_walk (l : Fin m.letters) (hl : l ∉ L) (b : Bool) (t : I) :
    EdgeMap.oriented (X := S.tgt.carrier) (P.newLetters F L h ⟨l, hl⟩) b t =
      S.targetHomeo
        (P.targetProj F L h (P.tgt.marking.b.edge l (if b then t else unitInterval.symm t)).val) :=
  (changed_oriented _ S.lower (P.target_finite F L h) S.targetCW
    (P.newLetters F L h ⟨l, hl⟩) b t).trans
      (congrArg S.targetHomeo (P.retained_target_walk F L h l hl b t))

theorem reads (a : m.End) (ha : m.X.letter (m.X.label (a.1, true)) ∉ L) (t : I) :
    S.map (EdgeMap.oriented (X := S.src.carrier) (P.newEdges F L h ⟨a.1, ha⟩) a.2 t) =
      S.targetHomeo (P.targetProj F L h (P.src.label (m.X.label a) t)) := by
  rw [S.walk, S.commutes, ← P.src.reads]
  exact congrArg S.targetHomeo (DFunLike.congr_fun (P.quotient_commutes F L h) _).symm

end Shortened
end WhiteheadDirect.Model.Polygon
