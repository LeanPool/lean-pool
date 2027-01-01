/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines
meta import LeanPoolLinters.Challenge

/-! # Almost-linear bounds for halving lines and planar k-sets -/

challenge_pair

open Halving Filter
open scoped Topology

public theorem problem_h_exponent :
    Tendsto (fun k : ℕ => Real.log (h (2 * k)) / Real.log (2 * k)) atTop (𝓝 1) :=
  Halving.h_exponent

public theorem problem_kSets_upper :
    ∀ (ε : ℝ) (_ : 0 < ε),
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Pt, NoThreeCollinear S → ∀ k : ℕ, 1 ≤ k → 2 * k ≤ S.card →
      ((kSets S k).card : ℝ) ≤ C * S.card * (k : ℝ) ^ ε :=
  Halving.kSets_upper

public theorem problem_packing_theorem :
    ∀ (ε : ℝ) (_ : 0 < ε),
    ∃ Cε : ℝ, 0 < Cε ∧
    ∀ (N k m : ℕ) (X : Sweep (Fin N)),
      (∀ i j a b : Fin N, i < j → a < b →
        (X.y j - X.y i) / (X.x j - X.x i) =
        (X.y b - X.y a) / (X.x b - X.x a) → i = a ∧ j = b) →
      1 ≤ k → k < N → 1 ≤ m →
      ∀ I : Fin m → Set ℝ, (∀ j, (I j).OrdConnected) →
        (∀ i j, i ≠ j → Disjoint (interior (I i)) (interior (I j))) →
        ∃ j, X.activityOn k (I j) ≤ Cε * (m : ℝ) ^ (-1 + ε) :=
  Halving.packing_theorem
