/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeanPool.PlanarHalvingLines.Definitions

/-! # Planar sweeps and their extremal activity -/

@[expose] public section

noncomputable section

open Finset

namespace Halving

namespace Sweep

variable {ι : Type*} [Fintype ι] (C : Sweep ι)

open scoped Classical in
/--
The existence condition `∃ s t, u ≤ s ∧ s ≤ v ∧ u ≤ t ∧ t ≤ v ∧ C.Generic s ∧ C.Generic t ∧ i
∈ C.marked k s ∧ i ∉ C.marked k t`.
-/
def Active (k : ℕ) (u v : ℝ) (i : ι) : Prop :=
  ∃ s t, u ≤ s ∧ s ≤ v ∧ u ≤ t ∧ t ≤ v ∧ C.Generic s ∧ C.Generic t ∧
    i ∈ C.marked k s ∧ i ∉ C.marked k t

open scoped Classical in
/-- The filtered set `(univ.filter fun i => C.Active k u v i).card` used by `Sweep`. -/
def activity (k : ℕ) (u v : ℝ) : ℕ :=
  (univ.filter fun i => C.Active k u v i).card

end Sweep

open scoped Classical in
/-- The intervals data used by `Halving`, carrying `u`, `v`, `gen_u`, `gen_v`, `lt`. -/
structure Intervals {ι : Type*} [Fintype ι] (C : Sweep ι) (m : ℕ) where
  /-- The `u` component of `Intervals`, of type `Fin m → ℝ`. -/
  u : Fin m → ℝ
  /-- The `v` component of `Intervals`, of type `Fin m → ℝ`. -/
  v : Fin m → ℝ
  gen_u : ∀ i, C.Generic (u i)
  gen_v : ∀ i, C.Generic (v i)
  lt : ∀ i, u i < v i
  disj : ∀ i j, i < j → v i ≤ u j

open scoped Classical in
/-- The numerical avalues used in the halving estimate. -/
def AValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m), 0 < N ∧
      ∀ t, a * N ≤ C.activity k (I.u t) (I.v t)}

open scoped Classical in
/-- The a given by `sSup (AValues m)`. -/
def A (m : ℕ) : ℝ := sSup (AValues m)

open scoped Classical in
/-- The sintervals data used by `Halving`, carrying `le`, `disj`. -/
structure SIntervals (n l : ℕ) where
  /-- The t₀ component of `SIntervals`, of type `Fin l → Fin n`. -/
  t₀ : Fin l → Fin n
  /-- The t₁ component of `SIntervals`, of type `Fin l → Fin n`. -/
  t₁ : Fin l → Fin n
  le : ∀ j, t₀ j ≤ t₁ j
  disj : ∀ j j', j < j' → t₁ j ≤ t₀ j'

open scoped Classical in
/-- The numerical dvalues used in the halving estimate. -/
def DValues (m : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m), 0 < N ∧
      ∀ t, a * N ≤ ((C.marked k (I.u t)) \ (C.marked k (I.v t))).card}

open scoped Classical in
/-- The dfun given by `sSup (DValues m)`. -/
def Dfun (m : ℕ) : ℝ := sSup (DValues m)

open scoped Classical in
/-- The d exp given by `sSup ((fun l : ℕ => -Real.log (A l) / Real.log l) '' {l | 2 ≤ l})`. -/
def dExp : ℝ :=
  sSup ((fun l : ℕ => -Real.log (A l) / Real.log l) '' {l | 2 ≤ l})

namespace TSys

variable {n : ℕ}

open scoped Classical in
/-- The uniform condition `∀ j, t₀ ≤ I.t₀ j ∧ I.t₁ j ≤ t₁`. -/
def Inside {l : ℕ} (I : SIntervals n l) (t₀ t₁ : Fin n) : Prop := ∀ j, t₀ ≤ I.t₀ j ∧ I.t₁ j ≤ t₁

end TSys

end Halving
