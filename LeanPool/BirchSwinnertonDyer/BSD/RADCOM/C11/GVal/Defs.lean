/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Grade values and label bounds -/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.C11

/-- Real 2x2 matrices. -/
abbrev GBin := Matrix (Fin 2) (Fin 2) ℝ
/-- Integer 2x2 matrices. -/
abbrev TBin := Matrix (Fin 2) (Fin 2) ℤ

/-- A grade value: a pair of a real and an integer 2x2 matrix. -/
abbrev GVal := GBin × TBin

variable {ι κ α : Type*}

/-- Like `blockDiagonal`, with blocks indexed by first factor. -/
def blocks [DecidableEq ι] [Zero α] (f : ι → Matrix κ κ α) :
    Matrix (ι × κ) (ι × κ) α :=
  of fun i j => if i.1 = j.1 then f i.1 i.2 j.2 else 0

@[simp] lemma blocks_apply [DecidableEq ι] [Zero α]
    (f : ι → Matrix κ κ α) (i j) :
    blocks f i j = if i.1 = j.1 then f i.1 i.2 j.2 else 0 := rfl

/-- The entrywise real cast of an integer matrix. -/
def realM (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := A.map (↑)

@[simp]
lemma realM_apply (A : Matrix ι κ ℤ) (i j) :
    realM A i j = (A i j : ℝ) := rfl

/-- The quadratic form `u ⬝ᵥ (A *ᵥ u)`. -/
def quadM [Fintype ι] [Semiring α] (A : Matrix ι ι α) (u : ι → α) : α :=
  u ⬝ᵥ (A *ᵥ u)

namespace GVal

/-- The real matrix component of a grade value. -/
abbrev g (x : GVal) : GBin := x.1
/-- The integer matrix component of a grade value. -/
abbrev t (x : GVal) : TBin := x.2

/-- The block diagonal matrix of the real components over a word. -/
abbrev wordG [DecidableEq ι] (x : ι → GVal) := blocks (fun i => (x i).g)
/-- The block diagonal matrix of the integer components over a word. -/
abbrev wordT [DecidableEq ι] (x : ι → GVal) := blocks (fun i => (x i).t)

end GVal

/-- Bounds on weighted families of matrix pairs: symmetry, finite integer range, fourth moments and
limiting moments. -/
structure LabelBounds {γ : ι → Type*} [∀ i, Fintype (γ i)]
    (β : ℝ) (l : Filter ι) (S : Finset TBin)
    (w : ∀ i, γ i → ℝ) (g : ∀ i, γ i → GBin) (t : ∀ i, γ i → TBin) : Prop where
  g_symm i a : (g i a).IsSymm
  t_symm i a : (t i a).IsSymm
  t_mem i a : t i a ∈ S
  fourth : IsBoundedUnder (· ≤ ·) l fun i => ∑ a, w i a * ‖g i a‖ ^ 4
  mean_g : Tendsto (fun i => ∑ a, w i a • g i a) l (𝓝 0)
  mean_t : Tendsto (fun i => ∑ a, w i a • realM (t i a)) l (𝓝 0)
  det : Tendsto (fun i => ∑ a, w i a * (realM (t i a)).det) l (𝓝 0)
  mixed u v : Tendsto (fun i => ∑ a, w i a * (quadM (g i a) u *
    quadM (realM (t i a)) v)) l (𝓝 (β⁻¹ * (u ⬝ᵥ v)^2))

end OAI.NumberTheory.BSD.RADCOM.C11
