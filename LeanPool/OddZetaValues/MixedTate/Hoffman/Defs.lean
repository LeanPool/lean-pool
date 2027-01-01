/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Multiple zeta values and target statements

Here indices are in the **increasing** convention, so the condition ≥ 2 is on the
last entry. Hoffman words are encoded by `List Bool`, with `false` for 3 and
`true` for 2. Thus the Bool order agrees with the alphabet order 3 < 2 specified
for Lyndon words.

The algebraic independence and basis statements come from Theorems 1.1 and 1.2
of [Algebraic independence of odd zeta values](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf).
The Lyndon generator family and graded monomial spans come from the
[upstream Lean theorem `Hoffman.free_generators`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean#L28-L36).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-- Empty or positive entries with last entry ≥ 2. -/
def Admissible (s : List ℕ) : Prop :=
  (∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k

/-- Defining summand. Values of `m` are shifted up by one. -/
def mzvTerm (s : List ℕ) (m : {m : Fin s.length → ℕ // StrictMono m}) : ℝ :=
  ∏ i : Fin s.length, 1 / ((m.val i : ℝ) + 1) ^ (s.get i)

/-- Multiple zeta value. Used on admissible inputs. -/
def mzv (s : List ℕ) : ℝ := ∑' m, mzvTerm s m

/-- Letter in the alphabet 3 < 2. -/
def digit (b : Bool) : ℕ := if b then 2 else 3

/-- The `Hoffman` value assembled from `w.map digit`. -/
def digits (w : List Bool) : List ℕ := w.map digit

/-- Hoffman-word weight. -/
def weight (w : List Bool) : ℕ := (digits w).sum

/-- The Hoffman family, including weight zero. -/
def hoffman (w : List Bool) : ℂ := mzv (digits w)

/-- Nonempty, lexicographically smaller than each proper nonempty suffix. -/
def Lyndon (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ v, v ≠ [] → v ≠ w → v <:+ w → w < v

/-- Lyndon words with at least two threes. -/
abbrev Multi := {w : List Bool // Lyndon w ∧ 2 ≤ w.count false}

/-- Odd zeta values and Hoffman values of Lyndon words with at least two threes.
Together with π², these are the generators in the upstream Lean theorem
`Hoffman.free_generators`. -/
def genS : ℕ ⊕ Multi → ℂ
  | .inl n => riemannZeta (2 * n + 3)
  | .inr w => hoffman w.val

/-- π² together with S. -/
def generators : Option (ℕ ⊕ Multi) → ℂ
  | none => (Real.pi : ℂ) ^ 2
  | some j => genS j

/-- The weight of a generator: 2 for π², the zeta argument for an odd zeta value,
and the Hoffman word weight for a Lyndon generator. -/
def generatorsWeight : Option (ℕ ⊕ Multi) → ℕ
  | none => 2
  | some (.inl n) => 2 * n + 3
  | some (.inr w) => weight w.val

variable (E : Type*) [Field E] [Algebra E ℂ]

/-- Span in a given weight. -/
def mzvSpace (n : ℕ) : Submodule E ℂ :=
  Submodule.span E {z | ∃ s, Admissible s ∧ s.sum = n ∧ (mzv s : ℂ) = z}

/-- E-algebra of multiple zeta values. -/
def mzvAlgebra : Subalgebra E ℂ :=
  Algebra.adjoin E {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}

/-- The Hoffman words form a basis across all weights and at each fixed weight.
The dimensions are the coefficients of the inverse of 1 − X² − X³. -/
def HoffmanBasisOver : Prop :=
  LinearIndependent E hoffman ∧
  (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) ∧
  ∀ n,
    mzvSpace E n = Submodule.span E (hoffman '' {w | weight w = n}) ∧
    (Module.finrank E (mzvSpace E n) : ℚ) =
      PowerSeries.coeff n
        ((1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹)

/-- The generators are algebraically independent and generate the multiple zeta algebra.
Products of the prescribed total weight span each weight space. -/
def FreeGeneratorsOver : Prop :=
  AlgebraicIndependent E generators ∧
  mzvAlgebra E = Algebra.adjoin E (Set.range generators) ∧
  ∀ n, mzvSpace E n =
    Submodule.span E
      ((fun d : Option (ℕ ⊕ Multi) →₀ ℕ => d.prod (fun i k => generators i ^ k)) ''
        {d | d.sum (fun i k => generatorsWeight i * k) = n})

/-! ## Targets -/

/-- Joint algebraic independence in Theorem 1.1 of the cited paper. -/
def PiOddIndependent : Prop :=
  AlgebraicIndependent qbar
    (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3))

/-- The Hoffman basis over both fields in Theorem 1.2 of the cited paper,
with the dimensions in each weight given by equation (1.1). -/
def HoffmanBasis : Prop :=
  HoffmanBasisOver ℚ ∧ HoffmanBasisOver qbar

/-- The polynomial-algebra assertions and graded monomial spans over ℚ and
its algebraic closure, proved in the upstream Lean theorem `Hoffman.free_generators`. -/
def FreeGenerators : Prop :=
  FreeGeneratorsOver ℚ ∧ FreeGeneratorsOver qbar

/--
The condition `∀ s, Admissible s → s ≠ [] → Transcendental qbar (mzv s : ℂ)` in the `Hoffman`
construction.
-/
def MZVTranscendence : Prop :=
  ∀ s, Admissible s → s ≠ [] → Transcendental qbar (mzv s : ℂ)

/-- Series convergence, including conventions in depths 0 and 1. -/
def MZVSeries : Prop :=
  (∀ s, Admissible s → Summable (mzvTerm s)) ∧
  mzv [] = 1 ∧
  ∀ n : ℕ, 2 ≤ n → (mzv [n] : ℂ) = riemannZeta n

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
