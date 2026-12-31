/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns
meta import LeanPoolLinters.Challenge

/-! # Uniform bounds for visits to rational grids in OEIS A096535 -/

challenge_pair

open ReturnWindow

public theorem uniformGrid :
    ∀ (q K : Nat) (_qp : 1 ≤ q) (r : Nat),
      ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → ∀ s : Nat, r * visits s X q K < X :=
  ReturnWindow.gridSparsity

public theorem uniformValue :
    ∀ (k r : Nat),
      ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → ∀ s : Nat, r * occurrences s X k < X :=
  ReturnWindow.valueSparsity

public theorem translatedBlocks :
    ∀ (q K g : Nat) (_qp : 1 ≤ q)
      (_big : 2*(q:Int)*(2*(K:Int)+9) < (2:Int)^g) (s X w : Nat),
      visits s X q K ≤ cutoff w q K + cap q g * ((X+w)/(w+1)) :=
  ReturnWindow.translatedBound

public theorem logarithmicBound :
    ∀ (q K g : Nat) (_qp : 1 ≤ q)
      (_big : 2*(q:Int)*(2*(K:Int)+9) < (2:Int)^g) (s X : Nat) (_pos : 0 < X),
      (X.log2 + 1) * visits s X q K ≤ cap q g * X :=
  ReturnWindow.logBound

public theorem lateWindow :
    ∀ (q K g : Nat) (_qp : 1 ≤ q)
      (_big : 2*(q:Int)*(2*(K:Int)+9) < (2:Int)^g) (s w : Nat)
      (_late : cutoff w q K ≤ s),
      visits s (w+1) q K ≤ cap q g :=
  ReturnWindow.windowBound
