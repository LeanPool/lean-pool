/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Algebra.Ring.Periodic

/-! # Affine and periodic forms of ordinary Chowla -/

@[expose] public section
open Filter
open scoped Topology
namespace Chowla

/-- Fixed periodic tests of products at distinct shifts. -/
def PeriodicChowla : Prop :=
  ∀ (s : Finset ℕ), s.Nonempty → ∀ (c : ℕ → ℝ) (d : ℕ), 0 < d →
    Function.Periodic c d →
    Tendsto (fun N => mean N (fun n => c n * ∏ h ∈ s, L (n + h))) atTop (𝓝 0)

/-- Pairwise nonproportional affine forms. -/
def AffineChowla : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (a b : Fin k → ℕ), (∀ i, 0 < a i) →
    (∀ i j, i ≠ j → a i * b j ≠ a j * b i) →
    ∀ (c : ℕ → ℝ) (d : ℕ), 0 < d → Function.Periodic c d →
    Tendsto (fun N => mean N (fun n => c n * ∏ i, L (a i * n + b i))) atTop (𝓝 0)

end Chowla
