/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Ratpoints.Proof.BruteForce
public import LeanPool.Ratpoints.Proof.FastSieve
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_mem_bruteForce_iff :
    ∀ {c : List ℤ} {H : ℕ} {p : ℤ × ℤ × ℤ},
      p ∈ Ratpoints.bruteForce c H ↔ Ratpoints.IsPoint c H p :=
  _root_.Ratpoints.mem_bruteForce_iff

public theorem problem_isPoint_and_inRegion_of_mem_fastPoints :
    ∀ {c : List ℤ} {H : ℕ} {bLow bHigh : ℤ} {tu : Ratpoints.Fast.Tuning} {p : ℤ × ℤ × ℤ},
      p ∈ Ratpoints.Fast.fastPoints c H bLow bHigh tu →
        Ratpoints.IsPoint c H p ∧ Ratpoints.InRegion [] bLow bHigh p :=
  _root_.Ratpoints.Fast.isPoint_and_inRegion_of_mem_fastPoints

public theorem problem_mem_fastPoints_iff :
    ∀ {c : List ℤ} {H : ℕ} {bLow bHigh : ℤ} {tu : Ratpoints.Fast.Tuning} {p : ℤ × ℤ × ℤ},
      p ∈ Ratpoints.Fast.fastPoints c H bLow bHigh tu ↔
        Ratpoints.IsPoint c H p ∧ Ratpoints.InRegion [] bLow bHigh p :=
  _root_.Ratpoints.Fast.mem_fastPoints_iff

public theorem problem_nodup_fastPoints :
    ∀ (c : List ℤ) (H : ℕ) (bLow bHigh : ℤ) (tu : Ratpoints.Fast.Tuning),
      (Ratpoints.Fast.fastPoints c H bLow bHigh tu).Nodup :=
  _root_.Ratpoints.Fast.nodup_fastPoints
