/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Price
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Rules
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Transmitter
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveIntegral

/-!
# Building a first system

Above an entropy geometry with C02's Transmitter, using a chosen coefficient field K.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First

open Tape OAI.NumberTheory.HeckeWeil AR Ent OAI.NumberTheory.RankCircuits

/-- A standard modulus of prescribed width. -/
def standard (w : ℝ) := radix ⟨2,Nat.prime_two⟩ w

variable {F : NF} {M : WeightPlan}

/-- The label over the field `K` of dimension `d` at the standard width `w`. -/
abbrev reg (K : NF) (d : Dim M) (w : ℝ) := label K d (standard w)

variable (S : Sys M.scale (weight F)) (K : NF)

/-- The arithmetic object of `S` at the label `reg K d w`. -/
abbrev obj (d : Dim M) (w : ℝ) := S.arith (reg K d w)

/-- Data extending the prescribed tapes. -/
structure Kit where
  le : K ≤ F
  gal : IsGalois ℚ K
  /-- The arrow between tape objects induced by a matrix from `d` to `e`. -/
  mat {d e} : IMat d e → (w u : ℝ) → Arrow (obj S K d w) (obj S K e u)
  /-- The cut on the tape object for a box and a Galois element. -/
  slot (d : Dim M) (w : ℝ) (B : Box) (g : Gal(K/ℚ)) : (obj S K d w).L
  /-- The local window element for a box and Galois element at place `v`. -/
  beta (d : Dim M) (w : ℝ) (B : Box) (g : Gal(K/ℚ)) (v : FinPlace F) (t : ℝ) :
    Win ((obj S K d w).Y v) t
  /-- The action of a matrix on local windows at place `v`. -/
  radial {d e : Dim M} (A : IMat d e) (w : ℝ) (v : FinPlace F) (t : ℝ) :
    Pull (Win ((obj S K d w).Y v) t) (Win ((obj S K e w).Y v) t)

variable {S K}

/-- First system above the prescribed geometry. -/
abbrev Kit.born (k : Kit S K) : First where
  big := F
  K := K
  le := k.le
  galois := k.gal
  M := M
  arith := obj S K
  mat := k.mat
  slot := k.slot
  beta := k.beta
  radial := k.radial

/-- First system theorem. -/
class Factory : Prop where
  get {F : NF} {M : WeightPlan} {C : ℝ} {S : Sys M.scale (weight F)}
    (hc : 0 < C) (hF : FieldOK F) (hs : S.FullEA)
    (t : Transmitter F M C S)
    {K : NF} (hK : FieldOK K) (h : K ≤ F) :
    ∃ k : Kit S K, k.born.Valid ∧ k.born.Price C

end OAI.NumberTheory.BSD.RADCOM.First
