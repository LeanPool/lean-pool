/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call17WickSlots
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! # Finite Wick polynomials for native spring clocks -/

public section
noncomputable section
open List

namespace C173.SpringBridge

/-- Two measured bridge labels and two original observation labels.
All covariance cells remain symbolic except the checked probe cross zero. -/
inductive SpringWickLabel where
  | u | v | s | t
  deriving DecidableEq

/-- The symmetric covariance of the augmented Gaussian quadruple.
The only imposed zero is the verified cross-covariance of the two bridges. -/
@[expose] def springPairCovariance (nu nv ss st tt us ut vs vt : ℝ) :
    SpringWickLabel → SpringWickLabel → ℝ
  | .u,.u => nu
  | .v,.v => nv
  | .s,.s => ss
  | .s,.t | .t,.s => st
  | .t,.t => tt
  | .u,.s | .s,.u => us
  | .u,.t | .t,.u => ut
  | .v,.s | .s,.v => vs
  | .v,.t | .t,.v => vt
  | .u,.v | .v,.u => 0

/-- The centered version of the already-verified finite Wick occurrence
recursion, preserving repeated observations. -/
@[expose] def springWick (C : SpringWickLabel → SpringWickLabel → ℝ)
    (l : List SpringWickLabel) : ℝ :=
  C173.Call17.wickFuel (fun _ => 0) C l.length l

/-- Exact finite contraction of two centered squared Gaussian bridges
against two squared physical observations. The final mixed product
vanishes at every pair of times for disjoint bridge supports. -/
theorem spring_centered_bridge_wick_square_pair
    (nu nv ss st tt us ut vs vt : ℝ) :
    let C := springPairCovariance nu nv ss st tt us ut vs vt
    springWick C [.u,.u,.v,.v,.s,.s,.t,.t] -
      nu*springWick C [.v,.v,.s,.s,.t,.t] -
      nv*springWick C [.u,.u,.s,.s,.t,.t] +
      nu*nv*springWick C [.s,.s,.t,.t] =
      4*(us^2*vt^2+ut^2*vs^2)+16*us*ut*vs*vt := by
  simp only [springWick,springPairCovariance,List.length_cons,List.length_nil,Nat.reduceAdd,
    C173.Call17.wickFuel, C173.Call17.chooseOne, List.map_nil, List.map_cons,
    List.sum_nil, List.sum_cons,
    zero_mul,zero_add,add_zero,mul_one]
  ring

/-- Exact pointwise E6 coefficient after disjointness of the two bridge
directions at each original time. The two allocations are kept separate. -/
theorem spring_centered_bridge_wick_disjoint_pair
    (nu nv ss st tt us ut vs vt : ℝ) (hs : us * vs = 0) :
    let C := springPairCovariance nu nv ss st tt us ut vs vt
    springWick C [.u,.u,.v,.v,.s,.s,.t,.t] -
      nu*springWick C [.v,.v,.s,.s,.t,.t] -
      nv*springWick C [.u,.u,.s,.s,.t,.t] +
      nu*nv*springWick C [.s,.s,.t,.t] =
      4*(us^2*vt^2+ut^2*vs^2) := by
  dsimp only
  rw [spring_centered_bridge_wick_square_pair]
  have z : 16*us*ut*vs*vt = 0 := by
    calc
      _ = 16*ut*vt*(us*vs) := by ring
      _ = 0 := by rw [hs,mul_zero]
  rw [z,add_zero]

end C173.SpringBridge
