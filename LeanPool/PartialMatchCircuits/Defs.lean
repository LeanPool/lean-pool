/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Partial-match matrices and exact circuits

Defines the partial-match matrix, integer matrix factorizations, and the degree exponent.
-/

@[expose] public section

namespace Ye2612

/-- Binary string alphabet `{0, 1}` (`Fin 2`) of length `n` (`arXiv:2612.05835v1`, Section 3.1 &
Section 12, p. 97). -/
abbrev BinStr (n : ℕ) : Type := Fin n → Fin 2

/-- Wildcard query alphabet `{0, 1, *}` (`Fin 3`, with `0 ↦ 0`, `1 ↦ 1`, `2 ↦ *`) of length `n`
(`arXiv:2612.05835v1`, Section 3.1 & Section 12, p. 97). -/
abbrev Query (n : ℕ) : Type := Fin n → Fin 3

/-- Query symbol `0` in `{0, 1, *}`. -/
abbrev qZero : Fin 3 := 0

/-- Query symbol `1` in `{0, 1, *}`. -/
abbrev qOne : Fin 3 := 1

/-- Wildcard query symbol `*` in `{0, 1, *}`. -/
abbrev qStar : Fin 3 := 2

/-- Partial match seed matrix `P₁ = ((1, 0, 1), (0, 1, 1))` (`arXiv:2612.05835v1`, Section 1.1,
p. 6 & Section 12, p. 96), with rows indexed by `{0, 1}` and columns by `{0, 1, *}`. -/
def P₁ : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun (a : Fin 2) (b : Fin 3) ↦
    if b = qStar then 1
    else if a.val = b.val then 1
    else 0

/-- The `n`-th Kronecker power `P₁^{\otimes n} ∈ {0, 1}^{{0, 1}^n × {0, 1, *}^n}` of the partial
match seed matrix (`arXiv:2612.05835v1`, Definition 3.1, p. 13). -/
def partialMatchKron (n : ℕ) : Matrix (BinStr n) (Query n) ℤ :=
  Matrix.of fun (x : BinStr n) (y : Query n) ↦ ∏ i : Fin n, P₁ (x i) (y i)

/-- A depth-2 linear circuit recognized by `P₁^{\otimes n}` under the exact integer arithmetic
model `EXACT_ℤ` (`arXiv:2612.05835v1`, Definitions 3.2 & 3.3, pp. 13–14): `m` middle gates with
integer matrices `L ∈ ℤ^{{0, 1}^n × [m]}` and `R ∈ ℤ^{[m] × {0, 1, *}^n}` satisfying
`L * R = P₁^{\otimes n}`. -/
abbrev ExactZCircuit (n : ℕ) : Type :=
  {c : Σ (m : ℕ), Matrix (BinStr n) (Fin m) ℤ × Matrix (Fin m) (Query n) ℤ //
    c.2.1 * c.2.2 = partialMatchKron n}

/-- Number `m` of middle gates of an `EXACT_ℤ` circuit `C`. -/
abbrev ExactZCircuit.m {n : ℕ} (C : ExactZCircuit n) : ℕ := C.val.1

/-- Left factor matrix `L ∈ ℤ^{{0, 1}^n × [m]}` of `C`. -/
abbrev ExactZCircuit.L {n : ℕ} (C : ExactZCircuit n) :
    Matrix (BinStr n) (Fin C.val.1) ℤ := C.val.2.1

/-- Right factor matrix `R ∈ ℤ^{[m] × {0, 1, *}^n}` of `C`. -/
abbrev ExactZCircuit.R {n : ℕ} (C : ExactZCircuit n) :
    Matrix (Fin C.val.1) (Query n) ℤ := C.val.2.2

/-- Exact factorization identity `L * R = P₁^{\otimes n}` of `C`. -/
theorem ExactZCircuit.mul_eq {n : ℕ} (C : ExactZCircuit n) :
    C.val.2.1 * C.val.2.2 = partialMatchKron n := C.property

namespace CircuitDegree

/-- Number of nonzero entries in a row or column of a circuit factor. -/
abbrev nonzeroCount {m : ℕ} (entries : Fin m → ℤ) : ℕ :=
  (Finset.univ.filter fun j => entries j ≠ 0).card

/-- Largest number of nonzero entries among a finite family of rows or columns. -/
abbrev maximumSide {ι : Type*} {m : ℕ} [Fintype ι] (entries : ι → Fin m → ℤ) : ℕ :=
  Finset.univ.sup fun i => nonzeroCount (entries i)

/-- Largest row degree of the left factor or column degree of the right factor. -/
abbrev maximum {X Y : Type*} {m : ℕ} [Fintype X] [Fintype Y]
    (left : Matrix X (Fin m) ℤ) (right : Matrix (Fin m) Y ℤ) : ℕ :=
  max (maximumSide left) (maximumSide fun y j => right j y)

end CircuitDegree

/-- Degree `deg_L(C, x) = nnz(L_{x, *})` of input gate `x` in `C` (`arXiv:2612.05835v1`,
Definition 3.2, p. 13). -/
def ExactZCircuit.degL {n : ℕ} (C : ExactZCircuit n) (x : BinStr n) : ℕ :=
  CircuitDegree.nonzeroCount (C.L x)

/-- Degree `deg_R(C, y) = nnz(R_{*, y})` of output gate `y` in `C` (`arXiv:2612.05835v1`,
Definition 3.2, p. 13). -/
def ExactZCircuit.degR {n : ℕ} (C : ExactZCircuit n) (y : Query n) : ℕ :=
  CircuitDegree.nonzeroCount fun j => C.R j y

/-- Maximum input-gate degree `deg_L(C) = max_{x ∈ {0, 1}^n} deg_L(C, x)` (`arXiv:2612.05835v1`,
Definition 3.2, p. 13). -/
def ExactZCircuit.maxDegL {n : ℕ} (C : ExactZCircuit n) : ℕ :=
  CircuitDegree.maximumSide C.L

/-- Maximum output-gate degree `deg_R(C) = max_{y ∈ {0, 1, *}^n} deg_R(C, y)`
(`arXiv:2612.05835v1`, Definition 3.2, p. 13). -/
def ExactZCircuit.maxDegR {n : ℕ} (C : ExactZCircuit n) : ℕ :=
  CircuitDegree.maximumSide fun y j => C.R j y

/-- Maximum degree `D(C) = max{deg_L(C), deg_R(C)}` of `C` (`arXiv:2612.05835v1`, Definition 3.2,
p. 13). -/
def ExactZCircuit.maxDeg {n : ℕ} (C : ExactZCircuit n) : ℕ :=
  CircuitDegree.maximum C.L C.R

/-- Minimum maximum degree `D_{EXACT_ℤ}(P₁^{\otimes n})` over all `EXACT_ℤ` depth-2 linear circuits
computing `P₁^{\otimes n}` (`arXiv:2612.05835v1`, Definition 3.3, p. 14). -/
noncomputable def minExactZDeg (n : ℕ) : ℕ :=
  sInf (Set.range (ExactZCircuit.maxDeg (n := n)))

/-- Asymptotic degree constant `δ_{EXACT_ℤ}(P₁) = inf_{n ≥ 1} D_{EXACT_ℤ}(P₁^{\otimes n})^{1/n}
= lim_{n → ∞} D_{EXACT_ℤ}(P₁^{\otimes n})^{1/n}` (`arXiv:2612.05835v1`, Definition 3.3 &
Lemma 3.4, pp. 14–15). -/
noncomputable def deltaExactZ : ℝ :=
  sInf ((fun (n : ℕ) ↦ (minExactZDeg n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

/-- Asymptotic degree exponent `Γ_δ(P₁; EXACT_ℤ) = log₂ δ_{EXACT_ℤ}(P₁)` (`arXiv:2612.05835v1`,
§3.3, p. 15). -/
noncomputable def gammaDeltaExactZ : ℝ :=
  Real.logb 2 deltaExactZ

/-- Auxiliary strictly increasing function `ψ(t) = (1 + t) log₂ (1 + t) - t log₂ t` defining the
Fredman–Volper exponent (`arXiv:2612.05835v1`, Corollary 12.5, p. 99 & Appendix A.12, p. 195). -/
noncomputable def fvPsi (t : ℝ) : ℝ :=
  (1 + t) * Real.logb 2 (1 + t) - t * Real.logb 2 t

/-- The Fredman–Volper global `OR`/`PAR` degree exponent `γ_FV = 0.293815373340415…` of `P₁`
(`arXiv:2612.05835v1`, Corollary 12.5, p. 99), the unique positive solution of
`(1 + t) log₂ (1 + t) - t log₂ t = 1`. -/
noncomputable def gammaFV : ℝ :=
  sInf {t : ℝ | 0 < t ∧ 1 ≤ fvPsi t}

/-- The strict exponent comparison in Ye’s Question 12.28 (`arXiv:2612.05835v1`,
Section 12.7, p. 115), expressed as `Γ_δ(P₁; EXACT_ℤ) < γ_FV`. -/
def Question1228 : Prop :=
  gammaDeltaExactZ < gammaFV

end Ye2612

end
