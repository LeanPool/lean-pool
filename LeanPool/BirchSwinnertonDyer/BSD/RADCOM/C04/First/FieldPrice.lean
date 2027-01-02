/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Price
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.API
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.FieldProof
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Field price estimates -/

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open First OAI.NumberTheory.RankCircuits Filter OAI.NumberTheory.HeckeWeil

/-- Field overhead for the packet tower grows at most linearly in k. -/
public theorem packet_fieldLog (E : Curve) :
    ∃ C : ℝ, ∀ k, fieldLog (E.packetField k) ≤ C * (1 + k) := by
  classical
  let s := (mem_cofinite.mp E.eventually_pgood).toFinset
  let r := ∑ p ∈ s, Real.log p.val
  refine ⟨10 + |r|, fun k => ?_⟩
  have h : rdLog (E.packetField k) ≤ Real.log (absDeg (E.packetField k)) + r := by
    refine PlaceAPI.rdLog_le _ s fun p hp => ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_compl_iff, Set.mem_ofPred_eq, Decidable.not_not,
        s] at hp
    exact hp.2 k
  have hlog : Real.log (absDeg (E.packetField k)) ≤ (4*k+2) * Real.log 2 := by
    have : Real.log (absDeg (E.packetField k)) ≤ Real.log (2 ^ (4*k+2)) := by
      unfold absDeg
      apply Real.log_le_log
      · exact Nat.cast_pos.mpr Module.finrank_pos
      · exact_mod_cast PacketFields.degree E k
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  unfold fieldLog
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  nlinarith [le_abs_self r, abs_nonneg r]

end OAI.NumberTheory.BSD.RADCOM.Curve
