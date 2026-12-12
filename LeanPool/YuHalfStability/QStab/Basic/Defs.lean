/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Spec
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# QStab: internal definitions (not trusted)

Definitions used by the proofs. The trusted statements are in `QStab/Spec.lean`; this file
generalises the cube
`Fin N → Bool` of the Spec to `ι → Bool` for a finite type `ι` (so that coordinates can be split off
without
reindexing) and introduces the objects of the papers: Walsh characters, Fourier coefficients,
sections and
compressions, the functions `φ`, `ω`, the moment majorants `E_k`, `P_k`, and the bulk function `G`
of (M) Sec. 7.5.

Owner: lead. Workers must not edit this file (ask the lead to add definitions).
-/

@[expose] public section

namespace QStab

open Finset

/-! ## The cube over a finite index type -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `±1` value of a Boolean coordinate: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform expectation over the cube `ι → Bool`. -/
noncomputable def E (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ Fintype.card ι

/-- One factor of the noise kernel: `(1 + ρ)/2` if `a = b`, `(1 - ρ)/2` otherwise. -/
noncomputable def kfac (ρ : ℝ) (a b : Bool) : ℝ :=
  if a = b then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The noise operator `T_ρ f (x) = Σ_y ∏_i kfac ρ (x i) (y i) · f y` (same formula as
`Spec.noiseOp`). -/
noncomputable def T (ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y, (∏ i, kfac ρ (x i) (y i)) * f y

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`. -/
def chi (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

/-- The Fourier coefficient `f̂(S) = E[f χ_S]`. -/
noncomputable def fc (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  E (fun x => f x * chi S x)

/-- The level-one weight `W_1(f) = Σ_i f̂({i})²`. -/
noncomputable def W1 (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ i, fc f {i} ^ 2

/-- `f` is Boolean (`±1`-valued). -/
def IsBoolean (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- `f` takes values in `[-1, 1]`. -/
def IsBounded (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is a dictator `±x_i`. -/
def IsDictator (f : (ι → Bool) → ℝ) : Prop :=
  ∃ i : ι, (∀ x, f x = sgn (x i)) ∨ (∀ x, f x = -sgn (x i))

/-- The variance `Var X = E X² - (E X)²`. -/
noncomputable def Var (f : (ι → Bool) → ℝ) : ℝ :=
  E (fun x => f x ^ 2) - E f ^ 2

/-- The section `s_i f = (f|_{x_i = 1} + f|_{x_i = -1}) / 2` (a function on the whole cube,
independent of
`x_i`). -/
noncomputable def secS (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f (Function.update x i true) + f (Function.update x i false)) / 2

/-- The section `d_i f = (f|_{x_i = 1} - f|_{x_i = -1}) / 2`. -/
noncomputable def secD (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (f (Function.update x i true) - f (Function.update x i false)) / 2

/-- The compression `S_i f = s_i f + x_i |d_i f|` ((M) Sec. 7.2). -/
noncomputable def compress (i : ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  secS i f x + sgn (x i) * |secD i f x|

/-- Reflection of the coordinates in the mask `m`: `x ↦ x xor m`. -/
def reflectMask (m : ι → Bool) (x : ι → Bool) : ι → Bool :=
  fun i => xor (x i) (m i)

end Cube

/-! ## Scalar functions -/

/-- `φ(x) = 1 - D(x)/√2` ((M) Sec. 7.1). -/
noncomputable def phi (x : ℝ) : ℝ :=
  1 - Spec.D x / Real.sqrt 2

/-- `ω(t) = √(1 + √(1 - t))`, so that `D(x) = ω(x²)` ((M) Sec. 7.5). -/
noncomputable def omega (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t))

/-- `ω'(t) = -1 / (4 √(1-t) √(1 + √(1-t)))` for `t < 1`. -/
noncomputable def omegaDeriv (t : ℝ) : ℝ :=
  -1 / (4 * Real.sqrt (1 - t) * Real.sqrt (1 + Real.sqrt (1 - t)))

/-- Series coefficients `c₁ = 1/8`, `c₂ = 5/128`, `c₃ = 21/1024` of `φ` ((M) Lemma 7.1). -/
def c1 : ℚ := 1 / 8
/-- `c₂ = 5/128`. -/
def c2 : ℚ := 5 / 128
/-- `c₃ = 21/1024`. -/
def c3 : ℚ := 21 / 1024

/-- The series tail `τ₃ = 1 - 1/√2 - c₁ - c₂ - c₃` ((M) Sec. 7.5). -/
noncomputable def tau3 : ℝ :=
  1 - 1 / Real.sqrt 2 - c1 - c2 - c3

/-- The rational upper bound `1 - 7071067/10⁷ - c₁ - c₂ - c₃` for `τ₃` used by `small_noise.py`. -/
def tauU : ℚ :=
  1 - 7071067 / 10 ^ 7 - c1 - c2 - c3

/-! ## The low-influence cap ((M) Lemma 7.5) -/

/-- `N_H = 4042912500`. -/
def NH : ℚ := 4042912500

/-- The coefficients `e₀, …, e₆` of (M) Sec. 7.4. -/
def ecoef : Fin 7 → ℚ :=
  ![3487476486, -214438410, 1507452800, 1459014320, -4285317120, -2928765440, 5060755456]

/-- `K_β(t) = e₀ + e₁ t + e₂ t² + β t (e₃ + e₄ t) + (e₅ + e₆ β) t³`. -/
def Kpoly (β t : ℝ) : ℝ :=
  ecoef 0 + ecoef 1 * t + ecoef 2 * t ^ 2 + β * t * (ecoef 3 + ecoef 4 * t) + (ecoef 5 + ecoef 6 *
    β) * t ^ 3

/-! ## The bulk function of (M) Sec. 7.5, as corrected by (C) Prop. `small` -/

/-- `E₂(a, W) = 3W² - 2a⁴`. -/
def E2 (a W : ℝ) : ℝ := 3 * W ^ 2 - 2 * a ^ 4

/-- `E₃(a, W) = 15W³ - 30Wa⁴ + 16a⁶`. -/
def E3 (a W : ℝ) : ℝ := 15 * W ^ 3 - 30 * W * a ^ 4 + 16 * a ^ 6

/-- The double factorials `(4k-3)!!` for `k = 2, 3`: `5!! = 15`, `9!! = 945`. -/
def dfac (k : ℕ) : ℝ := if k = 2 then 15 else 945

/-- `P_k = E_k + 2kρ²√((4k-3)!! W^{2k-1}(1-W)) + Σ_{j=2}^{2k} C(2k,j) ℓ^{2k-j} r^j` with
`ℓ = E_k^{1/(2k)}` and `r = (2k-1)ρ√(1-W)` ((M) Lemma 7.4; `k ∈ {2, 3}`). -/
noncomputable def Pk (k : ℕ) (Ek ρ W : ℝ) : ℝ :=
  Ek + 2 * k * ρ ^ 2 * Real.sqrt (dfac k * W ^ (2 * k - 1) * (1 - W)) +
    ∑ j ∈ Finset.Icc 2 (2 * k),
      ((2 * k).choose j : ℝ) * (Ek ^ ((1 : ℝ) / (2 * k))) ^ (2 * k - j) *
        ((2 * k - 1) * ρ * Real.sqrt (1 - W)) ^ j

/-- The bulk function `G(a, W)` of (M) Sec. 7.5 at `ρ_* = 1/4`, with the series tail `τ₃` replaced
by its
rational upper bound `tauU` (as in `small_noise.py`):
`G = c₁(1-ρ_*²)(1-W) + Σ_{k=2,3} c_k ρ_*^{2k-2} min{0, 1-P_k} - tauU ρ_*⁴ P₃`. -/
noncomputable def Gbulk (a W : ℝ) : ℝ :=
  (c1 : ℝ) * (1 - (1 / 4 : ℝ) ^ 2) * (1 - W) +
    (c2 : ℝ) * (1 / 4 : ℝ) ^ 2 * min 0 (1 - Pk 2 (E2 a W) (1 / 4) W) +
    (c3 : ℝ) * (1 / 4 : ℝ) ^ 4 * min 0 (1 - Pk 3 (E3 a W) (1 / 4) W) -
    (tauU : ℝ) * (1 / 4 : ℝ) ^ 4 * Pk 3 (E3 a W) (1 / 4) W

/-- The feasible domain `𝒟` of (M) Sec. 7.5 as used by `small_noise.py` (with `c' = 1435/10000 <
c_⋆` in the
FKN-type constraint and the low-influence cap in the form produced by (M) Lemma 7.5's proof). -/
def Dbulk : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 9 / 10 ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ 1 ∧
    p.2 ≤ 1 - p.1 + p.1 ^ 2 ∧ p.2 ≤ p.1 ^ 2 + Real.sqrt (3 * (1 - p.1) ^ 3) ∧
    (1435 / 10000 : ℝ) * p.2 * (p.2 - p.1 ^ 2) ≤ 1 - p.2 ∧
    (0 < p.2 → 3 * p.1 ^ 2 ≤ p.2 →
      ∃ t ∈ Set.Icc (0 : ℝ) (p.1 ^ 2 / p.2), Real.sqrt p.2 ≤ Kpoly (p.1 ^ 2 / p.2) t / NH)}

end QStab
