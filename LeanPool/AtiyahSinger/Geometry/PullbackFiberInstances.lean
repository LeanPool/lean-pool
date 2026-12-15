/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The native additive and topological structure on pullback fibers -/

public section

namespace AtiyahSinger.PullbackFiber

open Bundle

variable {B C : Type*} {W : B → Type*} {f : C → B}

/-- A pullback fiber keeps the additive group of the original fiber. -/
scoped instance addCommGroup [∀ b, AddCommGroup (W b)] (x : C) :
    AddCommGroup ((f *ᵖ W) x) :=
  inferInstanceAs (AddCommGroup (W (f x)))

/-- The original fiber topology is compatible with its original additive group. -/
scoped instance isTopologicalAddGroup [∀ b, AddCommGroup (W b)]
    [∀ b, TopologicalSpace (W b)] [∀ b, IsTopologicalAddGroup (W b)] (x : C) :
    IsTopologicalAddGroup ((f *ᵖ W) x) :=
  inferInstanceAs (IsTopologicalAddGroup (W (f x)))

/-- A pullback keeps the original continuous scalar action. -/
scoped instance continuousSMul {R : Type*} [TopologicalSpace R] [Semiring R]
    [∀ b, AddCommMonoid (W b)] [∀ b, Module R (W b)]
    [∀ b, TopologicalSpace (W b)] [∀ b, ContinuousSMul R (W b)] (x : C) :
    ContinuousSMul R ((f *ᵖ W) x) :=
  inferInstanceAs (ContinuousSMul R (W (f x)))

/-- The topology on a pullback fiber is Hausdorff whenever the original one is. -/
scoped instance t2Space [∀ b, TopologicalSpace (W b)] [∀ b, T2Space (W b)] (x : C) :
    T2Space ((f *ᵖ W) x) :=
  inferInstanceAs (T2Space (W (f x)))

/-- The pullback does not change finite dimensionality of its fibers. -/
scoped instance finiteDimensional {R : Type*} [DivisionRing R]
    [∀ b, AddCommGroup (W b)] [∀ b, Module R (W b)]
    [∀ b, FiniteDimensional R (W b)] (x : C) : FiniteDimensional R ((f *ᵖ W) x) :=
  inferInstanceAs (FiniteDimensional R (W (f x)))

end AtiyahSinger.PullbackFiber
