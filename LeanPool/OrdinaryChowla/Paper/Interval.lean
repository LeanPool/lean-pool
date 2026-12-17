/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The interval norm in the public local-uniformity statements -/

@[expose] public section
noncomputable section

namespace OrdinaryChowla

/-- The vertex of an integer cube with steps `p.1` and base point `p.2`. -/
def vertex {s : ℕ} (p : (Fin s → ℤ) × ℤ) (ω : Fin s → Bool) : ℤ :=
  p.2 + ∑ i, if ω i then p.1 i else 0

/-- All ordered cubes contained in the integer interval [0,H).
Steps can be negative or zero, and repeated vertices are retained. -/
abbrev Cube (s H : ℕ) :=
  {p : (Fin s → ℤ) × ℤ // ∀ ω, vertex p ω ∈ Finset.Ico 0 (H : ℤ)}

/-- The interval Gowers norm of Liouville on [n,n+H). The sum is over a
finite type. It is divided by the exact number of supported cubes before
the 2^s-th root is taken. Conjugation has no effect on real signs. -/
def intervalNorm (s H n : ℕ) : ℝ :=
  ((∑' p : Cube s H, ∏ ω, (ArithmeticFunction.liouville (n + (vertex p.val ω).toNat) : ℝ)) /
    Nat.card (Cube s H)) ^ (((2 ^ s : ℕ) : ℝ)⁻¹)

end OrdinaryChowla
