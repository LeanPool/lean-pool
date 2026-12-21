/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.MoreParties

/-!
# Quantum correlations with 3 settings and 3 outcomes are not semialgebraic: proved

A Bell experiment has `n` parties. Party `i` chooses a setting in `X i` and gets an outcome in
`A i`. The experiment is described by its table of joint probabilities `p(a | x)`, where `x` lists
the settings and `a` the outcomes of all the parties.

* `Cq X A`: the tables of finite-dimensional tensor-product strategies.
* `Cqa X A`: the closure of `Cq X A`.
* `Cqc X A`: the tables of commuting-operator strategies.

Strategies here use projective measurements and unit vectors.

Open Quantum Problem 34 of the IQOQI Vienna list, "Algebraic nature of quantum nonlocality"
(https://oqp.iqoqi.oeaw.ac.at/the-geometry-of-quantum-nonlocality/), asks whether the closure of
the set of quantum tables is semialgebraic in every such experiment. M. Gao, Z. Ji and C. Liu,
"Quantum Behaviors Are Not Semialgebraic" (arXiv:2609.18865), answer no for two parties with at
least 4 settings and at least 2 outcomes each. The theorems here concern at least 3 settings and
at least 3 outcomes.

**Theorem A.** For two parties with 3 settings and 3 outcomes each, no set `C` of tables with
`Cq ⊆ C ⊆ Cqc` is semialgebraic (`theorem_A`), and neither is `Cqa` (`theorem_A_closure`).

**Theorem B.** Take at least two parties, of which two have at least 3 settings and at least 3
outcomes each; the other parties have any nonempty finite sets of settings and outcomes. Then no
set `C` of tables with `Cq ⊆ C ⊆ Cqc` is semialgebraic (`theorem_B`), and neither is `Cqa`
(`theorem_B_closure`).

The problem is posed for general measurements and density operators. They give the same closure by
standard arguments (dilation of the measurements and purification of the state), which are not
formalised.
-/

@[expose] public section

noncomputable section

namespace QuantumCorrelations

/-! ### Tables and semialgebraic sets of tables -/

/-- A table of joint probabilities `p(a | x)` for `n` parties, where party `i` has settings `X i`
and outcomes `A i`. The type contains every real table; that the entries are probabilities comes
from membership in `Cq`, `Cqa` or `Cqc`. -/
abbrev Table {n : ℕ} (X A : Fin n → Type*) : Type _ :=
  ((i : Fin n) → X i) → ((i : Fin n) → A i) → ℝ

/-- A set of real vectors with coordinates indexed by `σ` is semialgebraic if it is a finite
Boolean combination of sets `{v | f(v) = 0}` and `{v | 0 < f(v)}`, where `f` is a real polynomial
in the coordinates. Mathlib's `generateSetAlgebra` closes a family of sets under complements and
finite unions. -/
def IsSemialgebraic {σ : Type*} (S : Set (σ → ℝ)) : Prop :=
  TauCeti.IsSemialgebraic S

/-- A set of tables is semialgebraic if it is semialgebraic as a set of real vectors, with one
coordinate for each entry `(x, a)` of the table. -/
def IsSemialgebraicTables {n : ℕ} {X A : Fin n → Type*} (C : Set (Table X A)) : Prop :=
  OQP34.IsSemialgebraicMultiSet C

/-! ### Measurements and strategies -/

/-- A projective measurement for each setting: for every setting `x` the operators `E x a` are
orthogonal projections, projections for different outcomes are orthogonal to each other, and they
sum to the identity. -/
def IsProjectiveMeasurement {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X A : Type*} [Fintype A] (E : X → A → H →L[ℂ] H) : Prop :=
  CStarAlgebra.IsCompletePVMSystem H E

/-- The Born rule: `p(a | x) = Re ⟪ξ, E 0 (x 0) (a 0) ⋯ E (n-1) (x (n-1)) (a (n-1)) ξ⟫`. In `Cq`
and `Cqc` the operators of different parties commute, so their order does not matter and the
inner product is a real number in `[0, 1]`. -/
def bornTable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    {X A : Fin n → Type*} (E : (i : Fin n) → X i → A i → H →L[ℂ] H) (ξ : H) : Table X A :=
  OQP34.multiTable E ξ

/-- The tensor product `ℂ^(d 0) ⊗ ⋯ ⊗ ℂ^(d (n-1))`, as the space of vectors with one coordinate
for each choice of a basis vector for every party. -/
abbrev JointSpace {n : ℕ} (d : Fin n → ℕ) : Type :=
  EuclideanSpace ℂ ((i : Fin n) → Fin (d i))

/-- Party `i`'s operator `T` acting on the joint space, with the identity on the other parties: it
applies `T` to the coordinate of party `i` and leaves the other coordinates fixed. -/
def onParty {n : ℕ} {d : Fin n → ℕ} (i : Fin n)
    (T : EuclideanSpace ℂ (Fin (d i)) →L[ℂ] EuclideanSpace ℂ (Fin (d i))) :
    JointSpace d →L[ℂ] JointSpace d :=
  OQP34.ampCLM i T

section Sets

variable {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)]

/-- `C_q`: party `i` has a space `ℂ^(d i)` of some finite dimension `d i ≥ 1` and a projective
measurement on it for each setting, and the parties share a unit vector in the tensor product. -/
def Cq : Set (Table X A) :=
  OQP34.MultiFiniteTensorCorrelations X A

/-- `C_qa`: the closure of `C_q`, in the space of all tables. -/
def Cqa : Set (Table X A) :=
  OQP34.MultiApproxTensorCorrelations X A

/-- `C_qc`: all the parties measure one Hilbert space, of any dimension. Each party has a
projective measurement for each setting, operators of different parties commute, and the state is
a unit vector. (The space is in `Type`. For finitely many settings this is no restriction, because
the closed span of the vectors that the operators make from `ξ` is separable.) -/
def Cqc : Set (Table X A) :=
  OQP34.MultiCommutingOperatorCorrelations X A

end Sets

/-- The sets of tables called semialgebraic here are the ones called so in the library. The library
uses `TauCeti.IsSemialgebraic`, which is defined in the same way as `IsSemialgebraic`. The sets
`Cq`, `Cqa` and `Cqc` agree with the library's by definition. -/
theorem isSemialgebraicTables_iff {n : ℕ} {X A : Fin n → Type*} {C : Set (Table X A)} :
    IsSemialgebraicTables C ↔ OQP34.IsSemialgebraicMultiSet C :=
  Iff.rfl

/-! ### The theorems -/

/-- **Theorem A.** For two parties with 3 settings and 3 outcomes each, no set of tables between
`C_q` and `C_qc` is semialgebraic. -/
theorem theorem_A (C : Set (Table (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 3)))
    (hq : Cq _ _ ⊆ C) (hqc : C ⊆ Cqc _ _) : ¬IsSemialgebraicTables C :=
  isSemialgebraicTables_iff.not.2 <| OQP34.not_isSemialgebraic_multi_pair (i := 0) (j := 1)
    (by decide) (by simp) (by simp) (by simp) (by simp) C hq hqc

/-- **Theorem A, the closure.** For two parties with 3 settings and 3 outcomes each, `C_qa` is not
semialgebraic. -/
theorem theorem_A_closure :
    ¬IsSemialgebraicTables (Cqa (fun _ : Fin 2 => Fin 3) (fun _ : Fin 2 => Fin 3)) :=
  isSemialgebraicTables_iff.not.2 <| OQP34.not_isSemialgebraic_multi_pair_cqa (i := 0) (j := 1)
    (by decide) (by simp) (by simp) (by simp) (by simp)

/-- **Theorem B.** Take `m + 2` parties, each with a nonempty finite set of settings and a nonempty
finite set of outcomes. If two of them, `i` and `j`, have at least 3 settings and at least 3
outcomes each, then no set of tables between `C_q` and `C_qc` is semialgebraic. -/
theorem theorem_B {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j))
    (C : Set (Table X A)) (hq : Cq X A ⊆ C) (hqc : C ⊆ Cqc X A) : ¬IsSemialgebraicTables C :=
  isSemialgebraicTables_iff.not.2 <|
    OQP34.not_isSemialgebraic_multi_pair hij hXi hXj hAi hAj C hq hqc

/-- **Theorem B, the closure.** In the situation of `theorem_B`, with the sets of settings and
outcomes in `Type`, `C_qa` is not semialgebraic. -/
theorem theorem_B_closure {m : ℕ} {X A : Fin (m + 2) → Type} [∀ i, Fintype (X i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] {i j : Fin (m + 2)}
    (hij : i ≠ j) (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j)) :
    ¬IsSemialgebraicTables (Cqa X A) :=
  isSemialgebraicTables_iff.not.2 <|
    OQP34.not_isSemialgebraic_multi_pair_cqa hij hXi hXj hAi hAj

end QuantumCorrelations
