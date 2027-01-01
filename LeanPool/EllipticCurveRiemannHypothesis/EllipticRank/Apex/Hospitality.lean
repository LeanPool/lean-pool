/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Host
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Star.Spec
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Leak.Spirit
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Relay.Call
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Bank.FromScene
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # Hospitality from the star goal -/

public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum

open scoped Classical in
private def chart (ι : Type) [Fintype ι] : Wind.Chart Star.scene ι :=
  ⟨_,Star.flat_chart ((Fintype.equivFin ι).toEmbedding.trans
    ⟨Fin.val, Fin.val_injective⟩)
    (r := fun _ => 0) (s := fun _ => 1) (fun _ => show (0 : Star.Ray) ≠ 1 by decide)⟩

open scoped Classical in
/-- Supplies one host (costs, desk, etc.) with activation in every
normalization. The main Apex deliverable; uses arenas over two. -/
theorem hospitality (h : Star.Goal) : Casting.Hospitality := by
  intro K _ _ _ _ d
  obtain ⟨C,f⟩ := from_scene K h
  choose R bank using f
  obtain ⟨k,⟨e⟩⟩ := DeskTheory.Proof.exists_estate (C := C) R
  let v : FinEmb K Beacon.two := Classical.ofNonempty
  exact ⟨{
    scene := Star.scene
    costs := C
    desk := k
    chart := chart _
    tripods := Star.tripods
    estate := e
    spirit := fun _ _ => by
      apply Call.spirit
      exact call (bank _ v)
  }⟩

end OAI.NumberTheory.EllipticRank.Apex
