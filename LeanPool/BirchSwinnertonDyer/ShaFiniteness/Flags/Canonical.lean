/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Basic
import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.ExtendedProof
import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.CutProof
import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Displ
import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.ScoreProof
import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canon.Moment
import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canon.Cone

/-! # Existence of flags over rank lattices -/

noncomputable section
open OAI.NumberTheory.HeckeWeil.AR ELat

namespace OAI.NumberTheory.ShaFiniteness
namespace FrameFlags

universe u
variable {L : Type u} [RankLat L]

private theorem indicator (U : L) :
    IsFil (fun t => if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥) := by
  let x : First L := 0
  let y := move x 1
  have e : (fun t : ℝ => if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥) =
      (fun t => x t ⊔ (y t ⊓ U)) := by
    funext t
    simp only [y, x, First.move_apply, First.zero_apply, sub_nonpos]
    split_ifs <;> simp
  refine CutProof.bounded _ ?_ ?_ 0 1 (fun _ h => ite_eq_left h) (fun _ h => ?_)
  · rw [e]
    exact x.anti.sup (y.anti.inf antitone_const)
  · rw [e]
    exact fun t => (x.left t).sup ((y.left t).inf continuousWithinAt_const)
  · simp [h.not_ge, (zero_lt_one.trans h).not_ge]

private def ofIsFil (f : ℝ → L) (h : IsFil f) : Space L :=
  ⟨⟨f, h.anti, h.left, First.of_isFil_int h⟩, (First.near_iff _).mpr h⟩

theorem has (L : Type u) [RankLat L] : Nonempty (HasFlags L) := by
  let := extendedAPI.{u}
  exact ⟨{
    X := Space L
    cut x := x.val
    ind U := ofIsFil _ (indicator U)
    reads := {
      isFil_cut x := (First.near_iff _).mp x.near
      exists_cut f h := ⟨ofIsFil f h, rfl⟩
      le_iff_cut := Part.le_iff_val
      len_eq_cut := Space.len_trace
      cut_zero t := by simp only [Part.val_zero, First.zero_apply]
      cut_shift x s t := by simp only [Part.val_shift, First.move_apply]
      cut_dil := Space.dil_apply
      cut_ind _ _ := rfl
    }
  }⟩

end FrameFlags

public instance : FlagTheory where
  toCutAPI := cutAPI
  toDisplAPI := displAPI
  toScoreAPI := scoreAPI
  has := FrameFlags.has

end OAI.NumberTheory.ShaFiniteness
