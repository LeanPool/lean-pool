/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

/-!
# Displacement boards, phases and reads

Fixed finite combinatorial data for the probes in the exponential argument (paper 4).
Our proof has a nonlinear variant of the masking mechanism; see later modules.

A slot consists of one A island followed by `ib` B islands. Displacements `T` and
the modulus `n` are independent of Galois place. At each place we will also have a
`Pad`, a not-necessarily-linear map. The reads are the probe outcomes on the final
r-by-c grid (each cell labeled independently).

The reference condition will be used just at the distinguished complex realization.
It says all probe outputs in one slot are jointly uniform (for uniform labels).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

/-- The finite sets, moduli, coordinate bounds, and matrices specifying a system of simultaneous
probes. -/
structure Board where
  /-- The scale parameter of the board family. -/
  s : ℕ
  /-- The main size bound controlling the fixed probe data. -/
  b : ℕ
  /-- The modulus used for the labels and probe outputs. -/
  n : ℕ
  /-- The cardinality of the payload alphabet. -/
  m : ℕ
  /-- The cardinality of the alphabet of finite input values. -/
  U : ℕ
  /-- The number of probe slots. -/
  L : ℕ
  /-- The exponent spacing used in the positional encoding. -/
  stride : ℕ
  /-- The number of secondary islands in addition to the distinguished island. -/
  ib : ℕ
  /-- The number of rows in the board. -/
  r : ℕ
  /-- The number of columns in the board. -/
  c : ℕ
  /-- The coordinate type of each island. -/
  I : Option (Fin ib) → Type
  /-- The common row index type of the probe matrices and the first part of the labels. -/
  W : Type
  /-- The index type of the label coordinates used by the pad. -/
  M : Type
  /-- The integer probe matrix for each island and slot. -/
  T : (i : Option (Fin ib)) → Fin L → Matrix W (I i) ℤ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  [nz_ib : NeZero ib]
  [nz_r : NeZero r]
  [nz_c : NeZero c]
  [finI : ∀ i, Fintype (I i)]
  [finW : Fintype W]
  [finM : Fintype M]
  [decI : ∀ i, DecidableEq (I i)]
  [decW : DecidableEq W]
  [decM : DecidableEq M]
  [neI : ∀ i, Nonempty (I i)]

namespace Board

attribute [instance] nz_s nz_b nz_n nz_m nz_U nz_L nz_stride nz_ib nz_r nz_c
attribute [instance] finI finW finM decI decW decM neI

open scoped Matrix

variable (B : Board)

/-- `none` is A, `some j` the j-th B. -/
abbrev Island := Option (Fin B.ib)

/-- The finite index type of the probe slots. -/
abbrev Slot := Fin B.L
/-- The finite index type of the board rows. -/
abbrev Row := Fin B.r
/-- The finite index type of the board columns. -/
abbrev Col := Fin B.c
/-- A row and column position of the board. -/
abbrev Cell := B.Row × B.Col

/-- Positional exponent used in the exponential kernel. -/
def pos (i : B.Island) (k : B.Slot) : ℕ :=
  k.val * B.stride + i.elim 0 (fun j => j.val + 1)

/-- An offset vector on each island determined by the second component of the label. -/
abbrev Pad := (i : B.Island) → (B.M → ZMod B.n) → B.I i → ZMod B.n
/-- The pair of residue-valued vectors labeling a cell. -/
abbrev Label := (B.W → ZMod B.n) × (B.M → ZMod B.n)
/-- An assignment of one label to each cell. -/
abbrev Sig := B.Cell → B.Label

/-- The finite-alphabet inputs at the cells and coordinates of the given island. -/
abbrev Arg (i : B.Island) := B.Cell → B.I i → Fin B.U
/-- The modular readings at the cells and coordinates of the given island. -/
abbrev Reads (i : B.Island) := B.Cell → B.I i → ZMod B.n

/-- The cell-coordinate indices of the distinguished island. -/
abbrev Ia := B.Cell × B.I none
/-- The island, cell, and coordinate indices of the secondary islands. -/
abbrev Ib := (j : Fin B.ib) × B.Cell × B.I (some j)
/-- Payload values at the indices of the distinguished island. -/
abbrev PayloadA := B.Ia → Fin B.m
/-- Payload values at the indices of all secondary islands. -/
abbrev PayloadB := B.Ib → Fin B.m
/-- Finite input values at the indices of the distinguished island. -/
abbrev RailA := B.Ia → Fin B.U
/-- Finite input values at the indices of all secondary islands. -/
abbrev RailB := B.Ib → Fin B.U

/-- Evaluate the modular probe matrix against the first label component and add the offset from
the second. -/
noncomputable def probe (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Label) :
    B.I i → ZMod B.n :=
  z.1 ᵥ* (B.T i k).map (fun a => (a : ZMod B.n)) + pad i z.2

/-- Apply the probe to each cell label for a fixed island and slot. -/
noncomputable def reads (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Sig) : B.Reads i :=
  fun x => B.probe pad i k (z x)

/-- For each slot the label assignments decompose as all possible joint readings with an
auxiliary uniform multiplicity. -/
def Reference (pad : B.Pad) : Prop :=
  ∃ t > 0, ∀ k : B.Slot, ∃ e : B.Sig ≃ ((i : B.Island) → B.Reads i) × Fin t,
    ∀ z i, (e z).1 i = B.reads pad i k z

theorem nonempty_ib : Nonempty B.Ib :=
  ⟨⟨0, Classical.choice inferInstance⟩⟩

end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
