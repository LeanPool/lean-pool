/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Budget
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Foundation

/-! # Staging a filing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Filing
open Igneous OAI.NumberTheory.EllipticRank.Casting

/-- Stage with final parameters `z.params`. -/
abbrev stage (z : Filing) (h : 10 ^ 12 ≤ z.K0) : Soundstage where
  k := z.k
  kit := z.staff.kit
  K0 := z.K0
  n := Camp.main.n
  bar := Camp.main.r.v
  L := z.lanes
  primes := Camp.main.primes
  q := z.params.q
  size := {
    complex := z.ambient.complex
    bound_K0 := ⟨h,z.bound_K0.2⟩
    bar := rfl
    n := rfl
    lanes := z.lanes_card
    q_mem := z.params.q_mem
    small := z.params.small
    num := fun p hp => (Camp.main.mem_primes p).mp hp
    log_dg := z.params.fits.log_dg
    rd := z.params.fits.rd
    kit := z.params.fits.kit
    ram := z.params.fits.ram }

lemma finish_stage (z : Filing) (h) : (z.stage h).finish = z.params := rfl

end OAI.NumberTheory.RankCircuits.Filing
