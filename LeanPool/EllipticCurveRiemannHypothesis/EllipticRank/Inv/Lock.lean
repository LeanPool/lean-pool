/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Lock.Seal
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Lock.Tower

/-! # Existence of seals -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

/-- Prepare a snapshot with the required hierarchy of production labels
and a final price lock. -/
theorem Bank.seal (W : Bank E) (B : P.Book) : Nonempty (Seal W B) := by
  obtain ⟨μ,x,t,l,c,m⟩ := W.stabilize B.toCabinet (B.atoms none)
    (by pay [B.atoms_card none]) (fun _ => B.atom)
  exact ⟨⟨μ,x,t,l,c _,m _⟩⟩

end OAI.NumberTheory.EllipticRank.Inv.Palette
