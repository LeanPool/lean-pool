/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Sensor gates

This is the interface format for a **single-gate** variant of §S
of paper 1. The state (A to C) and memory (W to B) are just matrix
indices. Restrictions correspond to local changes at each port; they
include rectangular restrictions and are not required unitary or even
norm-bounded.

The ideal target has idle and two exchange wires as well as a read
operation. It has no catalyst in this format: a separate linear lift
will convert it to a product of planar shared labels, using an auxiliary
catalyst and wiring. Thus all finite-precision criteria can be formulated
on the gates themselves, independently of the catalyst.

Sizes in this interface are measured in bits (`Real.logb 2`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

/-- Data for `Ports`, including the fields `A`, `W`, `C`, `B`, `finA`. -/
structure Ports where
  /-- The index type `A` of `Ports`. -/
  A : Type
  /-- The index type `W` of `Ports`. -/
  W : Type
  /-- The index type `C` of `Ports`. -/
  C : Type
  /-- The index type `B` of `Ports`. -/
  B : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [finC : Fintype C]
  [finB : Fintype B]

attribute [instance] Ports.finA Ports.finW Ports.finC Ports.finB

/-- The `Sensor` value assembled from `Matrix (p.C × p.B) (p.A × p.W) K`. -/
abbrev Gate (p : Ports) (K : Type) := Matrix (p.C × p.B) (p.A × p.W) K

/-- The `Ports` value assembled from `(p.C × p.B) × (p.A × p.W)`. -/
abbrev Ports.Index (p : Ports) := (p.C × p.B) × (p.A × p.W)

variable {p q : Ports} {K : Type}

/-- As a vector indexed by the flattened format. -/
def Gate.asFn (T : Gate p K) : p.Index → K := fun i => T i.1 i.2

/-- Data for `Restr`, including the fields `a`, `w`, `c`, `b`. -/
@[ext] structure Restr (p q : Ports) (K : Type) where
  /-- The `Restr` parameter `a`, with type `Matrix p.A q.A K`. -/
  a : Matrix p.A q.A K
  /-- The `Restr` parameter `w`, with type `Matrix p.W q.W K`. -/
  w : Matrix p.W q.W K
  /-- The `Restr` parameter `c`, with type `Matrix q.C p.C K`. -/
  c : Matrix q.C p.C K
  /-- The `Restr` parameter `b`, with type `Matrix q.B p.B K`. -/
  b : Matrix q.B p.B K

/-- The action used by `Restr`, given by `g.c.kronecker g.b * T * g.a.kronecker g.w`. -/
def Restr.act [Semiring K] (g : Restr p q K) (T : Gate p K) : Gate q K :=
  g.c.kronecker g.b * T * g.a.kronecker g.w

/-- Target data. The ideal target reads the state label W ∈ X by
adding it to the query x ∈ X in memory (using `add x W`); also swaps
the two Y-labels, and carries the idle wire. -/
structure Target where
  /-- The index type `I` of `Target`. -/
  I : Type
  /-- The index type `X` of `Target`. -/
  X : Type
  /-- The index type `Y` of `Target`. -/
  Y : Type
  /-- The index type `Z` of `Target`. -/
  Z : Type
  [finI : Fintype I]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finZ : Fintype Z]
  /-- The map `add` in the `Target` data, with type `X → X → Z`. -/
  add : X → X → Z
  /-- The `Target` parameter `γ`, with type `ℝ`. -/
  γ : ℝ
  /-- The `Target` parameter `ν`, with type `ℝ`. -/
  ν : ℝ
  /-- The `Target` parameter `τ`, with type `ℝ`. -/
  τ : ℝ
  /-- The `Target` parameter `C`, with type `ℝ`. -/
  C : ℝ
  /-- The `Target` parameter `R`, with type `ℝ`. -/
  R : ℝ
  /-- The `Target` parameter `L`, with type `ℝ`. -/
  L : ℝ

attribute [instance] Target.finI Target.finX Target.finY Target.finZ

namespace Target

variable (t : Target)

/--
The `Target` construction `ports` with data `⟨t.I × t.X × t.Y, t.X × t.Y, t.I × t.X × t.Y, t.Z ×
t.Y⟩`.
-/
abbrev ports : Ports :=
  ⟨t.I × t.X × t.Y, t.X × t.Y, t.I × t.X × t.Y, t.Z × t.Y⟩

open Classical in
/--
The `Target` value assembled from `Matrix.of fun cb aw => let ((i, w, h), (x, y)) := aw if cb =
((i, w, y), (t.add x w, h)) then 1 else 0`.
-/
def ideal (K : Type) [Zero K] [One K] : Gate t.ports K :=
  Matrix.of fun cb aw =>
    let ((i, w, h), (x, y)) := aw
    if cb = ((i, w, y), (t.add x w, h)) then 1 else 0

/-- The `Target` value assembled from `Real.logb 2 (Fintype.card t.I)`. -/
def bitI : ℝ := Real.logb 2 (Fintype.card t.I)
/-- The `Target` value assembled from `Real.logb 2 (Fintype.card t.X)`. -/
def bitX : ℝ := Real.logb 2 (Fintype.card t.X)
/-- The `Target` value assembled from `Real.logb 2 (Fintype.card t.Y)`. -/
def bitY : ℝ := Real.logb 2 (Fintype.card t.Y)
/-- The `Target` value assembled from `Real.logb 2 (Fintype.card t.Z)`. -/
def bitZ : ℝ := Real.logb 2 (Fintype.card t.Z)

/-- The `Target` value assembled from `t.bitX + t.bitY`. -/
def M : ℝ := t.bitX + t.bitY
/-- The `Target` value assembled from `t.bitI + t.M`. -/
def N : ℝ := t.bitI + t.M

/-- The `Target` value assembled from `(2 : ℝ) ^ (t.N + t.M - 1000 * t.R)`. -/
def rankBudget : ℝ := (2 : ℝ) ^ (t.N + t.M - 1000 * t.R)

/-- Sufficient numerical hypotheses. C is a dimension slack in bits,
R controls all excess prices over the baseline needed in the obstruction,
L controls format sizes in bits. -/
structure Valid : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L
  catalyst : (Fintype.card t.X : ℝ) ≤ t.L

end Target

/-- Indices in a seam cell: P horizontal, U slant, V vertical. -/
structure CellShape where
  /-- The index type `P` of `CellShape`. -/
  P : Type
  /-- The index type `U` of `CellShape`. -/
  U : Type
  /-- The index type `V` of `CellShape`. -/
  V : Type
  [finP : Fintype P]
  [finU : Fintype U]
  [finV : Fintype V]

attribute [instance] CellShape.finP CellShape.finU CellShape.finV

/-- The network for one cell (eq:S-cell), with memory tuple (b,w). -/
def IsCell [Semiring K] (s : CellShape) (T : Gate p K) : Prop :=
  ∃ (A : p.A → s.P → s.U → K) (C : p.C → s.P → s.U → K)
    (D : s.P → s.P → s.V → K) (E : p.B → p.W → s.U → s.U → s.V → K),
    ∀ c b a w, T (c,b) (a,w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, A a i x * C c j y * D i j v * E b w x y v

/--
The compatibility conditions on the `Sensor` data given by `count`, `slant`, `vertical`, `tag`,
`mass`.
-/
structure CellBounds (t : Target) {ι : Type} [Fintype ι] (s : ι → CellShape) : Prop where
  count : (Fintype.card ι : ℝ) ≤ (2 : ℝ)^t.ν
  slant (i : ι) : (Fintype.card (s i).U : ℝ) ≤ (2 : ℝ)^t.τ
  vertical (i : ι) : 2 * √t.γ * Real.logb 2 (Fintype.card (s i).V) ≤ t.C
  tag (i : ι) : Real.logb 2 (Fintype.card (s i).V) ≤ t.L
  mass : ∑ i, (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U ≤ (2 : ℝ)^(t.N + t.C)

/-- Terminal seam test. Cell arrays have no height or norm restriction. -/
def Seam [Semiring K] (t : Target) (T : Gate p K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → CellShape) (M : ι → Gate p K),
    CellBounds t s ∧ (∀ i, IsCell (s i) (M i)) ∧ T = ∑ i, M i

end OAI.NumberTheory.Transcendence.Tensor.Sensor
