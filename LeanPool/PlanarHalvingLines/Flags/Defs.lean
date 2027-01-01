/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Threshold sets and weighted flag systems -/

@[expose] public section

noncomputable section

open Finset

namespace Halving.Flags

section

variable {κ : Type*} [Fintype κ]

open scoped Classical in
/-- The filtered set `univ.filter fun i => θ j < σ j * x i - y i` used by `Flags`. -/
def thrSet (x y : κ → ℝ) (σ θ : ℕ → ℝ) (j : ℕ) : Finset κ :=
  univ.filter fun i => θ j < σ j * x i - y i

open scoped Classical in
/-- The is threshold data used by `Flags`, carrying `mono`, `noTie`, `rank`. -/
structure IsThr (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a b : ℕ) : Prop where
  mono : ∀ j, a ≤ j → j < b → σ j < σ (j + 1)
  noTie : ∀ j, a ≤ j → j ≤ b → ∀ i, σ j * x i - y i ≠ θ j
  rank : ∀ j, a ≤ j → j ≤ b → (thrSet x y σ θ j).card = (thrSet x y σ θ a).card

end

open scoped Classical in
/-- The step sys data used by `Flags`, carrying `x`, `y`, `T`, `σ`, `θ`. -/
structure StepSys (N : ℕ) where
  /-- The `x` component of `StepSys`, of type `Fin N → ℝ`. -/
  x : Fin N → ℝ
  /-- The `y` component of `StepSys`, of type `Fin N → ℝ`. -/
  y : Fin N → ℝ
  /-- The `T` component of `StepSys`, of type `ℕ`. -/
  T : ℕ
  /-- The sampling weights. -/
  σ : ℕ → ℝ
  /-- The threshold parameter. -/
  θ : ℕ → ℝ
  /-- The out component of `StepSys`, of type `ℕ → Fin N`. -/
  out : ℕ → Fin N
  /-- The inn component of `StepSys`, of type `ℕ → Fin N`. -/
  inn : ℕ → Fin N
  hx : Function.Injective x
  thr : IsThr x y σ θ 0 T
  step : ∀ j < T, thrSet x y σ θ (j + 1) = thrSet x y σ θ j ∨
    (out j ∈ thrSet x y σ θ j ∧ inn j ∉ thrSet x y σ θ j ∧
      thrSet x y σ θ (j + 1) = insert (inn j) ((thrSet x y σ θ j).erase (out j)))
  sep : ∀ j < T, thrSet x y σ θ (j + 1) ≠ thrSet x y σ θ j → ∀ s ∈ Set.Icc (σ j) (σ (j + 1)), ∀ i,
    (i ∈ thrSet x y σ θ j → i ∈ thrSet x y σ θ (j + 1) →
      min (s * x (out j) - y (out j)) (s * x (inn j) - y (inn j)) < s * x i - y i) ∧
    (i ∉ thrSet x y σ θ j → i ∉ thrSet x y σ θ (j + 1) →
      s * x i - y i < max (s * x (out j) - y (out j)) (s * x (inn j) - y (inn j)))

namespace StepSys

variable {N : ℕ} (S : StepSys N)

open scoped Classical in
/-- The m given by `thrSet S.x S.y S.σ S.θ j`. -/
def M (j : ℕ) : Finset (Fin N) := thrSet S.x S.y S.σ S.θ j

open scoped Classical in
/-- The ex slope given by `(S.y (S.inn j) - S.y (S.out j)) / (S.x (S.inn j) - S.x (S.out j))`. -/
def exSlope (j : ℕ) : ℝ :=
  (S.y (S.inn j) - S.y (S.out j)) / (S.x (S.inn j) - S.x (S.out j))

end StepSys

open scoped Classical in
/-- The flag setup data used by `Flags`, carrying `m`, `u`, `v`, `uv`, `vu`. -/
structure FlagSetup (N : ℕ) extends StepSys N where
  /-- The `m` component of `FlagSetup`, of type `ℕ`. -/
  m : ℕ
  /-- The `u` component of `FlagSetup`, of type `ℕ → ℕ`. -/
  u : ℕ → ℕ
  /-- The `v` component of `FlagSetup`, of type `ℕ → ℕ`. -/
  v : ℕ → ℕ
  uv : ∀ t < m, u t < v t
  vu : ∀ t, t + 1 < m → v t ≤ u (t + 1)
  vT : ∀ t < m, v t ≤ T
  /-- The `c` component of `FlagSetup`, of type `ℕ`. -/
  c : ℕ
  c_pos : 0 < c
  dist : ∀ t < m, (thrSet x y σ θ (u t) \ thrSet x y σ θ (v t)).card = c
  /-- The exit component of `FlagSetup`, of type `ℕ → Fin N → ℕ`. -/
  exit : ℕ → Fin N → ℕ
  exit_spec : ∀ t < m, ∀ P ∈ thrSet x y σ θ (u t) \ thrSet x y σ θ (v t),
    u t ≤ exit t P ∧ exit t P < v t ∧ P ∈ thrSet x y σ θ (exit t P) ∧
      P ∉ thrSet x y σ θ (exit t P + 1)

namespace FlagSetup

variable {N : ℕ} (F : FlagSetup N)

open scoped Classical in
/-- The l given by `F.M (F.u t) \ F.M (F.v t)`. -/
def L (t : ℕ) : Finset (Fin N) := F.M (F.u t) \ F.M (F.v t)

open scoped Classical in
/-- The b given by `(F.c : ℝ) / N`. -/
def b : ℝ := (F.c : ℝ) / N

open scoped Classical in
/-- The filtered set `(range F.m ×ˢ univ).filter fun f => f.2 ∈ F.L f.1` used by `FlagSetup`. -/
def flags : Finset (ℕ × Fin N) :=
  (range F.m ×ˢ univ).filter fun f => f.2 ∈ F.L f.1

open scoped Classical in
/-- The flag slope given by `F.exSlope (F.exit f.1 f.2)`. -/
def flagSlope (f : ℕ × Fin N) : ℝ := F.exSlope (F.exit f.1 f.2)

end FlagSetup

section

variable {N : ℕ}

open scoped Classical in
/-- The vl given by `s * x i - y i`. -/
def vl (x y : Fin N → ℝ) (i : Fin N) (s : ℝ) : ℝ := s * x i - y i

open scoped Classical in
/--
The filtered set `univ.filter fun i => (univ.filter fun j => vl x y i s < vl x y j s).card <
k` used by `Flags`.
-/
def topSet (x y : Fin N → ℝ) (k : ℕ) (s : ℝ) : Finset (Fin N) :=
  univ.filter fun i => (univ.filter fun j => vl x y i s < vl x y j s).card < k

open scoped Classical in
/-- The gen at given by `Function.Injective fun i => vl x y i s`. -/
def GenAt (x y : Fin N → ℝ) (s : ℝ) : Prop := Function.Injective fun i => vl x y i s

open scoped Classical in
/-- The csl given by `(y j - y i) / (x j - x i)`. -/
def csl (x y : Fin N → ℝ) (i j : Fin N) : ℝ := (y j - y i) / (x j - x i)

open scoped Classical in
/--
The uniform condition `∀ a b a' b', a ≠ b → a' ≠ b' → ¬((a = a' ∧ b = b') ∨ (a = b' ∧ b =
a')) → csl x y a b ≠ csl x y a' b'`.
-/
def PairGeneric (x y : Fin N → ℝ) : Prop :=
  ∀ a b a' b', a ≠ b → a' ≠ b' → ¬((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) →
    csl x y a b ≠ csl x y a' b'

open scoped Classical in
/-- The numerical full sweep used in the step sys estimate. -/
def StepSys.FullSweep (F : StepSys N) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ k < N ∧ ∀ j ≤ F.T,
    GenAt F.x F.y (F.σ j) ∧ F.M j = topSet F.x F.y k (F.σ j)) ∧
  (∀ a b, a ≠ b → ∃ j < F.T, csl F.x F.y a b ∈ Set.Ioo (F.σ j) (F.σ (j + 1))) ∧
  ∀ j < F.T, ∀ a b a' b', a ≠ b → a' ≠ b' →
    csl F.x F.y a b ∈ Set.Ioo (F.σ j) (F.σ (j + 1)) →
    csl F.x F.y a' b' ∈ Set.Ioo (F.σ j) (F.σ (j + 1)) →
      (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')

end

section Thr

variable {κ : Type*} [Fintype κ]

open scoped Classical in
theorem mem_thrSet {x y : κ → ℝ} {σ θ : ℕ → ℝ} {j : ℕ} {i : κ} :
    i ∈ thrSet x y σ θ j ↔ θ j < σ j * x i - y i := by
  classical
  simp [thrSet]

open Classical in
/-- The block activity data in the flags construction. -/
noncomputable def blockAct (x y : κ → ℝ) (σ θ : ℕ → ℝ) (a b : ℕ) : ℕ :=
  (univ.filter fun i => ∃ j ∈ Finset.Icc a b, ∃ j' ∈ Finset.Icc a b,
    i ∈ thrSet x y σ θ j ∧ i ∉ thrSet x y σ θ j').card

end Thr

open scoped Classical in
/-- The uniform condition on prop eq2 1 used in the flags argument. -/
def Prop_eq2_1 (p : ℝ) : Prop :=
  ∀ q : ℝ, p < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ (κ : Type) [Fintype κ] (x y : κ → ℝ) (σ θ : ℕ → ℝ)
    (a b : ℕ), Function.Injective x → IsThr x y σ θ a b → ∀ (l : ℕ) (blk : Fin l → ℕ × ℕ),
    (∀ i, a ≤ (blk i).1 ∧ (blk i).1 ≤ (blk i).2 ∧ (blk i).2 ≤ b) →
    (∀ i i', i ≠ i' → (blk i).2 ≤ (blk i').1 ∨ (blk i').2 ≤ (blk i).1) →
    ∑ i, ((blockAct x y σ θ (blk i).1 (blk i).2 : ℕ) : ℝ) ^ q ≤
      C * ((blockAct x y σ θ a b : ℕ) : ℝ) ^ q

namespace StepSys

variable {N : ℕ} (S : StepSys N)

open scoped Classical in
/-- The value given by `s * S.x i - S.y i`. -/
def val (i : Fin N) (s : ℝ) : ℝ := s * S.x i - S.y i

open scoped Classical in
/-- The is ex given by `j < S.T ∧ S.M (j + 1) ≠ S.M j`. -/
def IsEx (j : ℕ) : Prop := j < S.T ∧ S.M (j + 1) ≠ S.M j

open Classical in
/--
The filtered set `(range S.T).filter fun j => S.M (j + 1) ≠ S.M j ∧ S.exSlope j ∈ I` used by
`StepSys`.
-/
noncomputable def exSteps (I : Set ℝ) : Finset ℕ :=
  (range S.T).filter fun j => S.M (j + 1) ≠ S.M j ∧ S.exSlope j ∈ I

open Classical in
/--
The filtered set `univ.filter fun i => ∃ j ∈ S.exSteps I, i = S.out j ∨ i = S.inn j` used by
`StepSys`.
-/
noncomputable def active (I : Set ℝ) : Finset (Fin N) :=
  univ.filter fun i => ∃ j ∈ S.exSteps I, i = S.out j ∨ i = S.inn j

open Classical in
/--
The filtered set `(S.exSteps I).filter fun j => (S.out j ∈ U ↔ S.inn j ∉ U)` used by
`StepSys`.
-/
noncomputable def crossSteps (I : Set ℝ) (U : Finset (Fin N)) : Finset ℕ :=
  (S.exSteps I).filter fun j => (S.out j ∈ U ↔ S.inn j ∉ U)

open scoped Classical in
/-- The bm given by `((S.crossSteps I U).card : ℝ) / N`. -/
noncomputable def Bm (I : Set ℝ) (U : Finset (Fin N)) : ℝ := ((S.crossSteps I U).card : ℝ) / N

open scoped Classical in
/-- The numerical cross used in the step sys estimate. -/
noncomputable def cross (α β : ℕ) (U : Finset (Fin N)) : ℝ :=
  ((((S.M α \ S.M β) ∩ U).card * ((S.M β \ S.M α) \ U).card +
      ((S.M α \ S.M β) \ U).card * ((S.M β \ S.M α) ∩ U).card : ℕ) : ℝ) /
    ((N : ℝ) * (S.M α \ S.M β).card)

end StepSys

namespace FlagSetup

variable {N : ℕ} (F : FlagSetup N)

open scoped Classical in
/-- The g given by `F.M (F.v t) \ F.M (F.u t)`. -/
noncomputable def G (t : ℕ) : Finset (Fin N) := F.M (F.v t) \ F.M (F.u t)

open scoped Classical in
/-- The ρ given by `if i % 2 = 0 then F.u (i / 2) else F.v (i / 2)`. -/
def ρ (i : ℕ) : ℕ := if i % 2 = 0 then F.u (i / 2) else F.v (i / 2)

open Classical in
/--
The sum over `i ∈ range (2 * F.m - 1)` of `if Set.Icc (F.σ (F.ρ i)) (F.σ (F.ρ (i + 1))) ⊆ I
then F.cross (F.ρ i) (F.ρ (i + 1)) U else 0`.
-/
noncomputable def B' (I : Set ℝ) (U : Finset (Fin N)) : ℝ :=
  ∑ i ∈ range (2 * F.m - 1),
    if Set.Icc (F.σ (F.ρ i)) (F.σ (F.ρ (i + 1))) ⊆ I then F.cross (F.ρ i) (F.ρ (i + 1)) U else 0

open scoped Classical in
/-- The r given by `((F.active I ∩ U).card : ℝ) / N + F.Bm I U + F.B' I U`. -/
noncomputable def r (I : Set ℝ) (U : Finset (Fin N)) : ℝ :=
  ((F.active I ∩ U).card : ℝ) / N + F.Bm I U + F.B' I U

open scoped Classical in
/-- The a s given by `F.flagSlope f * F.x f.2 - F.y f.2`. -/
noncomputable def aS (f : ℕ × Fin N) : ℝ := F.flagSlope f * F.x f.2 - F.y f.2

open scoped Classical in
/-- The probability given by `((E ∩ F.flags).card : ℝ) / (F.m * F.c)`. -/
noncomputable def prob (E : Finset (ℕ × Fin N)) : ℝ := ((E ∩ F.flags).card : ℝ) / (F.m * F.c)

end FlagSetup

end Halving.Flags
