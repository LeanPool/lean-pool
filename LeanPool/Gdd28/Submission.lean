/-
Copyright (c) 2026 Multipass AI, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Nelson
-/

module

public import LeanPool.Gdd28
public import LeanPool.Gdd28.Verifier
meta import LeanPoolLinters.Challenge

/-! # Main theorems for the group-divisible designs of type `2^t 8^s` -/

challenge_pair

open Gdd28

public theorem problem_exists_all_fifty_one :
    Exists4GDD 26 2 ∧ Exists4GDD 22 3 ∧ Exists4GDD 18 4 ∧ Exists4GDD 14 5 ∧ Exists4GDD 6 7 ∧ Exists4GDD 2 8 ∧
    Exists4GDD 29 2 ∧ Exists4GDD 25 3 ∧ Exists4GDD 21 4 ∧ Exists4GDD 13 6 ∧ Exists4GDD 9 7 ∧ Exists4GDD 5 8 ∧
    Exists4GDD 32 2 ∧ Exists4GDD 28 3 ∧ Exists4GDD 24 4 ∧ Exists4GDD 16 6 ∧ Exists4GDD 12 7 ∧ Exists4GDD 8 8 ∧ Exists4GDD 4 9 ∧
    Exists4GDD 35 2 ∧ Exists4GDD 31 3 ∧ Exists4GDD 27 4 ∧ Exists4GDD 23 5 ∧ Exists4GDD 19 6 ∧ Exists4GDD 15 7 ∧ Exists4GDD 11 8 ∧ Exists4GDD 3 10 ∧
    Exists4GDD 38 2 ∧ Exists4GDD 34 3 ∧ Exists4GDD 30 4 ∧ Exists4GDD 26 5 ∧ Exists4GDD 22 6 ∧ Exists4GDD 18 7 ∧ Exists4GDD 14 8 ∧ Exists4GDD 6 10 ∧ Exists4GDD 2 11 ∧
    Exists4GDD 29 5 ∧ Exists4GDD 25 6 ∧ Exists4GDD 21 7 ∧ Exists4GDD 17 8 ∧ Exists4GDD 5 11 ∧
    Exists4GDD 4 12 ∧
    Exists4GDD 11 11 ∧ Exists4GDD 3 13 ∧
    Exists4GDD 14 11 ∧ Exists4GDD 6 13 ∧ Exists4GDD 2 14 ∧
    Exists4GDD 5 14 ∧
    Exists4GDD 4 15 ∧
    Exists4GDD 5 17 ∧
    Exists4GDD 4 18 :=
  Gdd28.exists_all_fifty_one

public theorem problem_certify :
    ∀ (t s : Nat) (_ : 2 * t + 8 * s ≤ 256) (raw : List RawBlock)
      (_ : checkRaw t s raw = true), Exists4GDD t s :=
  Gdd28.certify
