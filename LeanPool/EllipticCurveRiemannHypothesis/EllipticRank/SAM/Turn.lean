/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.SAM.Balance

/-! # Averages over nested indices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally

variable {G : Scale}

variable {A B C D : Obj.{0}}
variable [Testable A] [Nonempty A] [Testable B] [Nonempty B]
variable [Testable C] [Nonempty C] [Testable D] [Nonempty D]

theorem ravg_last (f : A → B → C → G.R) (l : Legal f := by legal) :
    ravg (fun a => ravg fun b => ravg (f a b)) =
      ravg fun b => ravg fun c => ravg fun a => f a b c := by
  rw [ravg_swap _]; congr; funext; rw [ravg_swap _]

theorem ravg_first (f : A → B → C → G.R) (l : Legal f := by legal) :
    ravg (fun a => ravg fun b => ravg (f a b)) =
      ravg fun c => ravg fun a => ravg fun b => f a b c := by
  symm; rw [ravg_last _]

theorem ravg_blocks (f : A → B → C → D → G.R) (l : Legal f := by legal) :
    ravg (fun a => ravg fun b => ravg fun c => ravg (f a b c)) =
      ravg fun c => ravg fun d => ravg fun a => ravg fun b => f a b c d := by
  rw [ravg_first _]; congr; funext; rw [ravg_first _]

end OAI.NumberTheory.EllipticRank.SAM
