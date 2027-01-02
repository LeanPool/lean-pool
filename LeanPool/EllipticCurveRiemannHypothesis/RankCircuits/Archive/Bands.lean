/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Giant
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.ScaleEj
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Job
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.Station

/-! # Parameter scales and prime sets of the camp -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square

/-- The type of parameter regimes, with the single value `main`. -/
inductive Camp | main
  deriving DecidableEq

namespace Camp

/-- The rank `Q`. -/
@[trop_unfold] abbrev rank (_ : Camp) := Q
/-- The rank `QN`. -/
@[trop_unfold] abbrev rankN (_ : Camp) := QN
/-- The rank `QS`. -/
@[trop_unfold] abbrev rankS (_ : Camp) := QS

variable (s : Camp)

/-- Test-prime ceiling. -/
@[trop_unfold] abbrev roof := s.rank 100000000
/-- The parameter `u`, given by `rankS 200000000`. -/
@[trop_unfold] abbrev u := s.rankS 200000000
/-- The parameter `r`, given by `rankS 300000000`. -/
@[trop_unfold] abbrev r := s.rankS 300000000
/-- The parameter `h`, given by `rankS 400000000`. -/
@[trop_unfold] abbrev h := s.rankS 400000000
/-- The slack parameter `SlackS 600000000`. -/
@[trop_unfold] abbrev G (_ : Camp) := SlackS 600000000
/-- The parameter `EjS 54`. -/
@[trop_unfold] abbrev sharp (_ : Camp) := EjS 54
/-- The parameter `T`, given by `rankN 700000000`. -/
abbrev T : ℕˢ := s.rankN 700000000
/-- The parameter `n`, given by `rankN 1000000000`. -/
abbrev n : ℕˢ := s.rankN 1000000000

/-- The primes up to the roof of the camp. -/
def primes (_ : Camp) : HFinset hPrimes :=
  ★[x := Q 100000000]((Finset.range (⌊x⌋₊+1)).subtype Nat.Prime)

theorem mem_primes (p : HPrime) : p ∈ s.primes ↔ p.num ≤ s.roof := by
  have h : 0 ≤ s.roof := by cases s; trop
  unfold primes
  standardize with h
  unfold Nat.Primes at *
  rw [Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff h]

instance : s.u.Light s.primes := by
  constructor
  have h : 0 ≤ s.roof := by cases s; trop
  have p : 0 ≤ (HFinset.card s.primes : ℝˢ) ∧
      (HFinset.card s.primes : ℝˢ) ≤ s.roof + 1 := by
    unfold primes
    standardize with h
    constructor
    · positivity
    unfold Nat.Primes
    rw [Finset.card_subtype]
    refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans ?_
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    gcongr; exact Nat.floor_le h
  cases s; trop

theorem standard_mem (p : Nat.Primes) : std p ∈ s.primes := by
  rw [s.mem_primes]
  have h : HPrime.num (std p) = std (p.val : ℝ) := by standardize; rfl
  rw [h]; cases s; trop

/-- Settings at a camp for arbitrary lane set. -/
abbrev settings (E : EC.Env) (L : Obj.{0}) [HFinite L] [Nonempty L] : Settings where
  G := s.G
  sharp := s.sharp
  sharp_ge := by cases s; trop
  h := s.h
  r := s.r
  bar := s.r.v
  u := s.u
  gaps := by cases s; trop
  n := s.n
  T := s.T
  bounds := by cases s; trop
  L := L
  primes := s.primes
  log_mod p hp := by
    have := (s.mem_primes p).mp hp
    cases s; trop
  q := std E.ell
  q_mem := s.standard_mem _

theorem bad_mem (E : EC.Env) (p : HPrime) (hp : ★(p ∈ E.bad)) : p ∈ s.primes := by
  have b : p.num ≤ std (E.C : ℝ) := by
    standardize with hp
    exact_mod_cast E.bad_le p hp
  rw [s.mem_primes]
  cases s; trop

theorem main_n : main.n = pencilWidthN := rfl

end Camp

end OAI.NumberTheory.RankCircuits.Igneous
