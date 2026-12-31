/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import LeanPool.ForbiddenDifferences.Defs

import LeanPool.ForbiddenDifferences.NumberTheory.Equidistribution.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanPool.ForbiddenDifferences.RuzsaMeasure

/-!
# Local Intersectivity, Equidistribution Counterexamples, and the Local Avoidance Conjecture

Formalizes locally intersective forbidden-difference sets `X ⊆ ℤ`, congruence-solvability
characterizations, the implication from intersectivity to local intersectivity (`μ(X) ≥ 1 / m` when
`X` contains no nonzero multiples of `m`), the irrational Beatty counterexample to the converse,
local intersectivity of factorials, modular avoidance `d_X(m)` and the local avoidance conjecture
for polynomial images `h(ℤ)` and `h(ℙ)`, and the `S + 3` example showing `μ(X)` can exceed
`1 / m^*`.

## Main declarations

- `IsLocallyIntersective`, `isLocallyIntersective_def`, `isLocallyIntersective_iff`,
  `isLocallyIntersective_iff_congr_ne_zero`, `isLocallyIntersective_iff_congr_of_zero_notMem`,
  `not_isLocallyIntersective_singleton_zero`, `congr_solvable_singleton_zero`: local intersectivity
  and its congruence-solvability characterizations.
- `ceil_div_le_forbidDiffMax_of_not_dvd`, `inv_le_intersectivityMeasure_of_not_dvd`,
  `isLocallyIntersective_of_isIntersective`: congruence lower bounds and intersectivity implies
  local intersectivity.
- `irrationalBeattySet`, `irrationalTargetSet`, `isNatDiffFree_irrationalBeattySet`,
  `hasNaturalDensity_irrationalBeattySet`, `isLocallyIntersective_irrationalTargetSet`,
  `not_isIntersective_irrationalTargetSet`, `exists_locallyIntersective_not_intersective`,
  `factorialDiffSet`, `isLocallyIntersective_factorialDiffSet`: irrational equidistribution
  counterexample to the converse and local intersectivity of factorials.
- `modClassImage`, `localAvoidanceMax`, `localAvoidanceMax_def`, `localAvoidanceMax_le`,
  `localAvoidanceMax_div_le_intersectivityMeasure`, `modClassImageNonzero`,
  `localAvoidanceMaxRepaired`, `localAvoidanceMaxRepaired_def`,
  `localAvoidanceMaxRepaired_eq_of_zero_notMem`,
  `localAvoidanceMaxRepaired_div_le_intersectivityMeasure`,
  `isLocallyIntersective_iff_forall_localAvoidanceMaxRepaired_eq_zero`,
  `iSup_localAvoidanceMaxRepaired_div_le_intersectivityMeasure`: modular avoidance counts and
  their repaired zero-excluding versions.
- `polyImageInt`, `polyImagePrime`, `LocalAvoidanceConjectureUnguarded`, `LocalAvoidanceConjecture`,
  `localAvoidanceMax_primeSubTwo_eq_zero`, `not_isLocallyIntersective_primeSubTwo`,
  `quarter_le_intersectivityMeasure_primeSubTwo`, `not_localAvoidanceConjectureUnguarded`:
  polynomial image conjectures and disproof of the unguarded formulation via `h(x) = x - 2`.
- `posSquareSet_add_three_intersects_two_three_four`,
  `quarter_le_intersectivityMeasure_posSquareSet_add_three`: example `X = S + 3` intersecting
  `2ℤ`, `3ℤ`, and `4ℤ` while `1 / 4 ≤ μ(S + 3)`.

## Source correspondence

Corresponds to `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`):
- Section 2 (`prelim`): local intersectivity definition, implication `μ(X) = 0 →` locally
  intersective, irrational `α > 5` counterexample to the converse, local intersectivity of
  factorials, modular avoidance `d_X(m)`, and the local avoidance conjecture (`locconj`).
- Section 3 (`forms`): compatibility remark for `ℙ` and `S + 3` (`X = S + 3` intersects `2ℤ`,
  `3ℤ`, `4ℤ` while `1 / 4 ≤ μ(S + 3)`).

## Formalization Notes

1. In `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`), Section 2 defines `X ⊆ ℤ` to be
   locally intersective if `X` contains a nonzero multiple of every positive integer `m`, and states
   that this is equivalent to `x - y ≡ z (mod m)` being solvable with distinct `x, y ∈ A` and
   `z ∈ X` for every infinite `A ⊆ ℕ` and every `m`. Without requiring `z ≠ 0` (or `0 ∉ X`), the
   set `X = {0}` satisfies the congruence condition via `z = 0` (`congr_solvable_singleton_zero`)
   yet is not locally intersective (`not_isLocallyIntersective_singleton_zero`).
2. In Section 2 (`locconj`), `d_X(m)` is defined using all congruence classes `X_m` meeting `X`
   rather than classes meeting `X \ {0}`. Whenever `0 ∈ X`, `0 ∈ X_m` forces `d_X(m) = 0` for
   all `m > 0`. For `h(x) = x - 2` and `X = h(ℙ) = ℙ - 2`, `0 = 2 - 2 ∈ X` gives
   `localAvoidanceMax X m = 0` for all `m > 0`, while `X` is not locally intersective and
   `1 / 4 ≤ μ(X)`, falsifying `LocalAvoidanceConjectureUnguarded` and the unguarded equivalence
   between local intersectivity and `d_X(m) = 0` for all `m`.
-/

public section

namespace ForbiddenDifferences

section LocalIntersectivity

/-- A subset $X \subseteq \mathbb{Z}$ is *locally intersective* if $X$ contains a nonzero multiple
of every positive integer $m \ge 1$. -/
def IsLocallyIntersective (X : Set ℤ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ z ∈ X, z ≠ 0 ∧ (m : ℤ) ∣ z

/-- Definitional unfolding of `IsLocallyIntersective`. -/
theorem isLocallyIntersective_def (X : Set ℤ) :
    IsLocallyIntersective X = (∀ m : ℕ, 0 < m → ∃ z ∈ X, z ≠ 0 ∧ (m : ℤ) ∣ z) := by
  rfl

/-- Elementwise characterization of `IsLocallyIntersective`. -/
@[simp, grind =]
theorem isLocallyIntersective_iff (X : Set ℤ) :
    IsLocallyIntersective X ↔ ∀ m : ℕ, 0 < m → ∃ z ∈ X, z ≠ 0 ∧ (m : ℤ) ∣ z :=
  Iff.rfl

private lemma exists_ne_modEq_of_infinite {A : Set ℕ} (hinf : A.Infinite) {m : ℕ}
    (hm : 0 < m) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ (x : ℤ) ≡ (y : ℤ) [ZMOD (m : ℤ)] := by
  have hinfA : Infinite ↥A := Set.infinite_coe_iff.mpr hinf
  let f : ↥A → Fin m := fun n ↦ ⟨n.val % m, Nat.mod_lt n.val hm⟩
  obtain ⟨⟨x, hxA⟩, ⟨y, hyA⟩, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hxy : x ≠ y := fun h ↦ hne (Subtype.ext h)
  have hmod : x % m = y % m := congrArg Fin.val hfeq
  refine ⟨x, hxA, y, hyA, hxy, ?_⟩
  exact Int.natCast_modEq_iff.mpr hmod

/-- Congruence-solvability characterization of `IsLocallyIntersective` requiring the witness
`z ∈ X` to be nonzero. -/
theorem isLocallyIntersective_iff_congr_ne_zero (X : Set ℤ) :
    IsLocallyIntersective X ↔
      ∀ (A : Set ℕ), (∀ n ∈ A, 0 < n) → A.Infinite → ∀ m : ℕ, 0 < m →
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ z ∈ X, z ≠ 0 ∧ (x : ℤ) - (y : ℤ) ≡ z [ZMOD (m : ℤ)] := by
  rw [isLocallyIntersective_iff]
  constructor
  · intro hX A _ hinf m hm
    obtain ⟨z, hzX, hz0, hmz⟩ := hX m hm
    obtain ⟨x, hxA, y, hyA, hxy, hmod⟩ := exists_ne_modEq_of_infinite hinf hm
    have hsub0 : (x : ℤ) - (y : ℤ) ≡ 0 [ZMOD (m : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact Int.ModEq.dvd hmod.symm
    have h0z : (0 : ℤ) ≡ z [ZMOD (m : ℤ)] :=
      (Int.modEq_zero_iff_dvd.mpr hmz).symm
    exact ⟨x, hxA, y, hyA, hxy, z, hzX, hz0, hsub0.trans h0z⟩
  · intro h m hm
    let A : Set ℕ := {n : ℕ | ∃ k : ℕ, 0 < k ∧ n = m * k}
    have hpos : ∀ n ∈ A, 0 < n := by
      rintro n ⟨k, hk, rfl⟩
      exact Nat.mul_pos hm hk
    have hinj : Function.Injective (fun k : ℕ ↦ m * (k + 1)) := by
      intro k₁ k₂ hEq
      dsimp only at hEq
      have h1 : k₁ + 1 = k₂ + 1 := Nat.eq_of_mul_eq_mul_left hm hEq
      omega
    have hinf : A.Infinite :=
      Set.infinite_of_injective_forall_mem hinj fun k ↦ ⟨k + 1, Nat.succ_pos k, rfl⟩
    obtain ⟨x, hxA, y, hyA, _, z, hzX, hz0, hcongr⟩ := h A hpos hinf m hm
    rcases hxA with ⟨kx, _, rfl⟩
    rcases hyA with ⟨ky, _, rfl⟩
    have hsub0 : ((m * kx : ℕ) : ℤ) - ((m * ky : ℕ) : ℤ) ≡ 0 [ZMOD (m : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      refine ⟨(kx : ℤ) - (ky : ℤ), ?_⟩
      push_cast
      ring
    have hz0mod : (0 : ℤ) ≡ z [ZMOD (m : ℤ)] := hsub0.symm.trans hcongr
    exact ⟨z, hzX, hz0, Int.modEq_zero_iff_dvd.mp hz0mod.symm⟩

/-- Congruence-solvability characterization of `IsLocallyIntersective` when `0 ∉ X`. -/
theorem isLocallyIntersective_iff_congr_of_zero_notMem {X : Set ℤ} (h0 : (0 : ℤ) ∉ X) :
    IsLocallyIntersective X ↔
      ∀ (A : Set ℕ), (∀ n ∈ A, 0 < n) → A.Infinite → ∀ m : ℕ, 0 < m →
        ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ z ∈ X, (x : ℤ) - (y : ℤ) ≡ z [ZMOD (m : ℤ)] := by
  rw [isLocallyIntersective_iff_congr_ne_zero]
  constructor
  · intro h A hpos hinf m hm
    obtain ⟨x, hxA, y, hyA, hxy, z, hzX, _, hcongr⟩ := h A hpos hinf m hm
    exact ⟨x, hxA, y, hyA, hxy, z, hzX, hcongr⟩
  · intro h A hpos hinf m hm
    obtain ⟨x, hxA, y, hyA, hxy, z, hzX, hcongr⟩ := h A hpos hinf m hm
    have hz0 : z ≠ 0 := fun hEq ↦ h0 (hEq ▸ hzX)
    exact ⟨x, hxA, y, hyA, hxy, z, hzX, hz0, hcongr⟩

/-- Counterexample for unguarded congruence solvability: `{0}` is not locally intersective. -/
theorem not_isLocallyIntersective_singleton_zero : ¬ IsLocallyIntersective ({0} : Set ℤ) := by
  rw [isLocallyIntersective_iff]
  intro h
  obtain ⟨z, hz, hz0, _⟩ := h 1 Nat.one_pos
  exact hz0 (Set.mem_singleton_iff.mp hz)

/-- Counterexample for unguarded congruence solvability: for `X = {0}`, the congruence
`x - y ≡ z (mod m)` is still solvable for every infinite `A ⊆ ℕ` and every `m > 0` via `z = 0`. -/
theorem congr_solvable_singleton_zero :
    ∀ (A : Set ℕ), (∀ n ∈ A, 0 < n) → A.Infinite → ∀ m : ℕ, 0 < m →
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ z ∈ ({0} : Set ℤ), (x : ℤ) - (y : ℤ) ≡ z [ZMOD (m : ℤ)] := by
  intro A _ hinf m hm
  obtain ⟨x, hxA, y, hyA, hxy, hmod⟩ := exists_ne_modEq_of_infinite hinf hm
  refine ⟨x, hxA, y, hyA, hxy, 0, Set.mem_singleton (0 : ℤ), ?_⟩
  rw [Int.modEq_zero_iff_dvd]
  exact Int.ModEq.dvd hmod.symm

end LocalIntersectivity

section IntersectiveImpliesLocal

private lemma isNatDiffFree_mod_one {X : Set ℤ} {m : ℕ}
    (hno : ∀ z ∈ X, z ≠ 0 → ¬ (m : ℤ) ∣ z) :
    IsNatDiffFree X {n : ℕ | 0 < n ∧ n % m = 1 % m} := by
  rw [isNatDiffFree_iff]
  refine ⟨fun _ hn ↦ hn.1, fun a ha b hb _ hx ↦ ?_⟩
  have hne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
  have hdvd : (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    have hmod : a % m = b % m := ha.2.trans hb.2.symm
    exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod).symm
  exact hno _ hx hne hdvd

private lemma ceil_div_eq_nat_div {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ⌈(N : ℝ) / (m : ℝ)⌉₊ = (N + m - 1) / m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hlt : m - 1 < m := Nat.sub_lt hm Nat.one_pos
    simp [Nat.div_eq_of_lt hlt]
  · have hk_pos : 0 < (N + m - 1) / m := Nat.div_pos (by omega) hm
    rw [Nat.ceil_eq_iff hk_pos.ne']
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiv : (N + m - 1) / m * m + (N + m - 1) % m = N + m - 1 := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (N + m - 1) m
    have hmod : (N + m - 1) % m < m := Nat.mod_lt (N + m - 1) hm
    have hsub_mul : ((N + m - 1) / m - 1) * m + m = (N + m - 1) / m * m := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos]
    have hlo : (((N + m - 1) / m - 1 : ℕ) : ℝ) * (m : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega : ((N + m - 1) / m - 1) * m < N)
    have hhi : (N : ℝ) ≤ (((N + m - 1) / m : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast (by omega : N ≤ (N + m - 1) / m * m)
    exact ⟨(lt_div_iff₀ hm_pos).mpr hlo, (div_le_iff₀ hm_pos).mpr hhi⟩

/-- Finitary congruence-obstruction lower bound: if `X` contains no nonzero multiple of `m > 0`,
then `⌈N / m⌉ ≤ D(X, N)` for every `N : ℕ`, witnessed by `{n ∈ [1, N] : n ≡ 1 (mod m)}`. -/
theorem ceil_div_le_forbidDiffMax_of_not_dvd {X : Set ℤ} {m : ℕ} (hm : 0 < m)
    (hno : ∀ z ∈ X, z ≠ 0 → ¬ (m : ℤ) ∣ z) (N : ℕ) :
    ⌈(N : ℝ) / (m : ℝ)⌉₊ ≤ forbidDiffMax X N := by
  let A : Set ℕ := {n : ℕ | 0 < n ∧ n % m = 1 % m}
  have hfreeA : IsNatDiffFree X A := isNatDiffFree_mod_one hno
  let k : ℕ := (N + m - 1) / m
  let S : Finset ℕ := (Finset.range k).image (fun j ↦ j * m + 1)
  have hsub : S ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hj
    have hj1 : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m hj
    have hkm : k * m ≤ N + m - 1 := Nat.div_mul_le_self (N + m - 1) m
    have hle : j * m + 1 ≤ N := by
      have : j * m + m = (j + 1) * m := by ring
      omega
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  have hfreeS : IsDiffFreeFinset X S := by
    refine (isDiffFreeFinset_iff_natDiffFree X S fun x hx ↦ ?_).mpr ?_
    · exact (Finset.mem_Icc.mp (hsub hx)).1
    · refine hfreeA.mono_set fun x hx ↦ ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨by omega, ?_⟩
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  have hinj : Function.Injective (fun j : ℕ ↦ j * m + 1) := by
    intro j₁ j₂ hEq
    dsimp only at hEq
    have hj : j₁ * m = j₂ * m := by omega
    exact Nat.eq_of_mul_eq_mul_left hm (by simpa [Nat.mul_comm] using hj)
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  rw [ceil_div_eq_nat_div hm N]
  change k ≤ forbidDiffMax X N
  rw [← hcard]
  exact card_le_forbidDiffMax hsub hfreeS

/-- Congruence-obstruction lower bound: if `X` contains no nonzero multiple of `m > 0`, then
`1 / m ≤ μ(X)` (via `A = {n : ℕ | 0 < n ∧ n % m = 1 % m}`). -/
theorem inv_le_intersectivityMeasure_of_not_dvd {X : Set ℤ} {m : ℕ} (hm : 0 < m)
    (hno : ∀ z ∈ X, z ≠ 0 → ¬ (m : ℤ) ∣ z) :
    (1 : ℝ) / (m : ℝ) ≤ intersectivityMeasure X := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ge_of_tendsto (tendsto_forbidDiffMax_div X) ?_
  refine (Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hceil : (N : ℝ) / (m : ℝ) ≤ (forbidDiffMax X N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ceil_div_le_forbidDiffMax_of_not_dvd hm hno N)
  calc (1 : ℝ) / (m : ℝ)
      = ((N : ℝ) / (m : ℝ)) / (N : ℝ) := by field_simp
    _ ≤ (forbidDiffMax X N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hceil hN_pos.le

/-- Every intersective set `X ⊆ ℤ` (`μ(X) = 0`) is locally intersective. -/
theorem isLocallyIntersective_of_isIntersective {X : Set ℤ} (hX : IsIntersective X) :
    IsLocallyIntersective X := by
  rw [isLocallyIntersective_iff]
  intro m hm
  by_contra hno
  push Not at hno
  have hle : (1 : ℝ) / (m : ℝ) ≤ intersectivityMeasure X :=
    inv_le_intersectivityMeasure_of_not_dvd hm hno
  have h0 : intersectivityMeasure X = 0 := (isIntersective_def X) ▸ hX
  have hpos : (0 : ℝ) < (1 : ℝ) / (m : ℝ) := by positivity
  linarith

end IntersectiveImpliesLocal

section ConverseCounterexamples

/-- The Beatty set `⌊n * α⌋` for positive integers `n ≥ 1`. -/
def irrationalBeattySet (α : ℝ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∃ n : ℕ, 0 < n ∧ m = Int.toNat ⌊(n : ℝ) * α⌋}

/-- Definitional unfolding of `irrationalBeattySet`. -/
theorem irrationalBeattySet_def (α : ℝ) :
    irrationalBeattySet α =
      {m : ℕ | 0 < m ∧ ∃ n : ℕ, 0 < n ∧ m = Int.toNat ⌊(n : ℝ) * α⌋} := by
  rfl

/-- Membership characterization for `irrationalBeattySet`. -/
theorem mem_irrationalBeattySet_iff (α : ℝ) (m : ℕ) :
    m ∈ irrationalBeattySet α ↔ 0 < m ∧ ∃ n : ℕ, 0 < n ∧ m = Int.toNat ⌊(n : ℝ) * α⌋ :=
  Iff.rfl

/-- The target difference set `{z > 0 : ∃ k > 0, |z - (k + 1/2) * α| < 1}`. -/
def irrationalTargetSet (α : ℝ) : Set ℤ :=
  {z : ℤ | 0 < z ∧ ∃ k : ℕ, 0 < k ∧ |(z : ℝ) - ((k : ℝ) + 1 / 2) * α| < 1}

/-- Definitional unfolding of `irrationalTargetSet`. -/
theorem irrationalTargetSet_def (α : ℝ) :
    irrationalTargetSet α =
      {z : ℤ | 0 < z ∧ ∃ k : ℕ, 0 < k ∧ |(z : ℝ) - ((k : ℝ) + 1 / 2) * α| < 1} := by
  rfl

/-- Membership characterization for `irrationalTargetSet`. -/
theorem mem_irrationalTargetSet_iff (α : ℝ) (z : ℤ) :
    z ∈ irrationalTargetSet α ↔
      0 < z ∧ ∃ k : ℕ, 0 < k ∧ |(z : ℝ) - ((k : ℝ) + 1 / 2) * α| < 1 :=
  Iff.rfl

/-- For `5 < α`, the Beatty set `irrationalBeattySet α` is an `(irrationalTargetSet α)`-set. -/
theorem isNatDiffFree_irrationalBeattySet {α : ℝ} (h5 : 5 < α) :
    IsNatDiffFree (irrationalTargetSet α) (irrationalBeattySet α) := by
  rw [isNatDiffFree_iff]
  refine ⟨fun _ hm ↦ hm.1, fun a ha b hb _ hmem ↦ ?_⟩
  rw [mem_irrationalBeattySet_iff] at ha hb
  rw [mem_irrationalTargetSet_iff] at hmem
  rcases ha with ⟨_, n₁, hn₁, rfl⟩
  rcases hb with ⟨_, n₂, hn₂, rfl⟩
  rcases hmem with ⟨hdiff_pos, k, _, hk_lt⟩
  have hα_pos : 0 < α := by linarith
  have h1_nonneg : (0 : ℤ) ≤ ⌊(n₁ : ℝ) * α⌋ := by
    have : (0 : ℝ) ≤ (n₁ : ℝ) * α := by positivity
    exact Int.floor_nonneg.mpr this
  have h2_nonneg : (0 : ℤ) ≤ ⌊(n₂ : ℝ) * α⌋ := by
    have : (0 : ℝ) ≤ (n₂ : ℝ) * α := by positivity
    exact Int.floor_nonneg.mpr this
  have hcast1 : ((Int.toNat ⌊(n₁ : ℝ) * α⌋ : ℕ) : ℝ) = (⌊(n₁ : ℝ) * α⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h1_nonneg
  have hcast2 : ((Int.toNat ⌊(n₂ : ℝ) * α⌋ : ℕ) : ℝ) = (⌊(n₂ : ℝ) * α⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h2_nonneg
  have hn₂_lt_n₁ : n₂ < n₁ := by
    by_contra hle
    push Not at hle
    have hmul : (n₁ : ℝ) * α ≤ (n₂ : ℝ) * α := by gcongr
    have hfl : ⌊(n₁ : ℝ) * α⌋ ≤ ⌊(n₂ : ℝ) * α⌋ := Int.floor_mono hmul
    have hnat : Int.toNat ⌊(n₁ : ℝ) * α⌋ ≤ Int.toNat ⌊(n₂ : ℝ) * α⌋ := Int.toNat_le_toNat hfl
    omega
  let n : ℕ := n₁ - n₂
  have hn_pos : 0 < n := Nat.sub_pos_of_lt hn₂_lt_n₁
  have hn_real : (n : ℝ) = (n₁ : ℝ) - (n₂ : ℝ) := by
    exact_mod_cast (by omega : (n : ℤ) = (n₁ : ℤ) - (n₂ : ℤ))
  have hf1_le : (⌊(n₁ : ℝ) * α⌋ : ℝ) ≤ (n₁ : ℝ) * α := Int.floor_le _
  have hf1_gt : (n₁ : ℝ) * α - 1 < (⌊(n₁ : ℝ) * α⌋ : ℝ) := Int.sub_one_lt_floor _
  have hf2_le : (⌊(n₂ : ℝ) * α⌋ : ℝ) ≤ (n₂ : ℝ) * α := Int.floor_le _
  have hf2_gt : (n₂ : ℝ) * α - 1 < (⌊(n₂ : ℝ) * α⌋ : ℝ) := Int.sub_one_lt_floor _
  have hsub_abs : |((⌊(n₁ : ℝ) * α⌋ : ℝ) - (⌊(n₂ : ℝ) * α⌋ : ℝ)) - (n : ℝ) * α| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [show (n : ℝ) * α = (n₁ : ℝ) * α - (n₂ : ℝ) * α by rw [hn_real]; ring]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcast1, hcast2] at hk_lt
  have htri : |((n : ℝ) - ((k : ℝ) + 1 / 2)) * α| < 2 := by
    have heq : ((n : ℝ) - ((k : ℝ) + 1 / 2)) * α =
        ((n : ℝ) * α - ((⌊(n₁ : ℝ) * α⌋ : ℝ) - (⌊(n₂ : ℝ) * α⌋ : ℝ))) +
          (((⌊(n₁ : ℝ) * α⌋ : ℝ) - (⌊(n₂ : ℝ) * α⌋ : ℝ)) - ((k : ℝ) + 1 / 2) * α) := by ring
    rw [heq]
    calc |((n : ℝ) * α - ((⌊(n₁ : ℝ) * α⌋ : ℝ) - (⌊(n₂ : ℝ) * α⌋ : ℝ))) +
            (((⌊(n₁ : ℝ) * α⌋ : ℝ) - (⌊(n₂ : ℝ) * α⌋ : ℝ)) - ((k : ℝ) + 1 / 2) * α)|
        ≤ |(n : ℝ) * α - ((⌊(n₁ : ℝ) * α⌋ : ℝ) - (⌊(n₂ : ℝ) * α⌋ : ℝ))| +
            |((⌊(n₁ : ℝ) * α⌋ : ℝ) - (⌊(n₂ : ℝ) * α⌋ : ℝ)) - ((k : ℝ) + 1 / 2) * α| :=
          abs_add_le _ _
      _ = |((⌊(n₁ : ℝ) * α⌋ : ℝ) - (⌊(n₂ : ℝ) * α⌋ : ℝ)) - (n : ℝ) * α| +
            |((⌊(n₁ : ℝ) * α⌋ : ℝ) - (⌊(n₂ : ℝ) * α⌋ : ℝ)) - ((k : ℝ) + 1 / 2) * α| := by
          rw [abs_sub_comm]
      _ < 1 + 1 := add_lt_add hsub_abs hk_lt
      _ = 2 := by norm_num
  have hodd : (1 : ℝ) ≤ |2 * ((n : ℝ) - (k : ℝ)) - 1| := by
    have hne0 : (2 * (n : ℤ) - 2 * (k : ℤ) - 1) ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ ((|2 * (n : ℤ) - 2 * (k : ℤ) - 1| : ℤ) : ℝ) := by
      exact_mod_cast Int.one_le_abs hne0
    have hcast : ((|2 * (n : ℤ) - 2 * (k : ℤ) - 1| : ℤ) : ℝ) =
        |2 * ((n : ℝ) - (k : ℝ)) - 1| := by
      push_cast
      ring_nf
    rwa [hcast] at h1
  have hhalf : (1 / 2 : ℝ) ≤ |(n : ℝ) - ((k : ℝ) + 1 / 2)| := by
    have heq : 2 * ((n : ℝ) - (k : ℝ)) - 1 = 2 * ((n : ℝ) - ((k : ℝ) + 1 / 2)) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hodd
    linarith
  rw [abs_mul, abs_of_pos hα_pos] at htri
  have hlow : (1 / 2 : ℝ) * α ≤ |(n : ℝ) - ((k : ℝ) + 1 / 2)| * α :=
    mul_le_mul_of_nonneg_right hhalf hα_pos.le
  linarith

/-- For `5 < α`, the Beatty set `irrationalBeattySet α` has natural density `1 / α`. -/
theorem hasNaturalDensity_irrationalBeattySet {α : ℝ} (h5 : 5 < α) :
    HasNaturalDensity (irrationalBeattySet α) (1 / α) := by
  rw [hasNaturalDensity_def]
  let f : ℕ → ℕ := fun n ↦ Int.toNat ⌊(n : ℝ) * α⌋
  have hα_pos : 0 < α := by linarith
  have hf_pos : ∀ {n : ℕ}, 0 < n → 0 < f n := by
    intro n hn
    have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgt5 : 5 < (n : ℝ) * α := by nlinarith
    have hfl1 : (1 : ℤ) ≤ ⌊(n : ℝ) * α⌋ := Int.le_floor.mpr (by norm_num; linarith)
    exact Int.lt_toNat.mpr (by omega)
  have hf_cast : ∀ n : ℕ, ((f n : ℕ) : ℤ) = ⌊(n : ℝ) * α⌋ := by
    intro n
    have hnn : 0 ≤ (n : ℝ) * α := by positivity
    exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
  have hf_inj : Function.Injective f := by
    intro a b hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have habR : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
      have hfl_a : (⌊(a : ℝ) * α⌋ : ℝ) ≤ (a : ℝ) * α := Int.floor_le _
      have hfl_b : (b : ℝ) * α - 1 < (⌊(b : ℝ) * α⌋ : ℝ) := Int.sub_one_lt_floor _
      have hlt_fl : (⌊(a : ℝ) * α⌋ : ℝ) < (⌊(b : ℝ) * α⌋ : ℝ) := by nlinarith
      have hlt_int : ⌊(a : ℝ) * α⌋ < ⌊(b : ℝ) * α⌋ := Int.cast_lt.mp hlt_fl
      have hcast_eq : (⌊(a : ℝ) * α⌋ : ℤ) = (⌊(b : ℝ) * α⌋ : ℤ) := by
        rw [← hf_cast a, ← hf_cast b, hEq]
      omega
    · have hbaR : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hba
      have hfl_b : (⌊(b : ℝ) * α⌋ : ℝ) ≤ (b : ℝ) * α := Int.floor_le _
      have hfl_a : (a : ℝ) * α - 1 < (⌊(a : ℝ) * α⌋ : ℝ) := Int.sub_one_lt_floor _
      have hlt_fl : (⌊(b : ℝ) * α⌋ : ℝ) < (⌊(a : ℝ) * α⌋ : ℝ) := by nlinarith
      have hlt_int : ⌊(b : ℝ) * α⌋ < ⌊(a : ℝ) * α⌋ := Int.cast_lt.mp hlt_fl
      have hcast_eq : (⌊(a : ℝ) * α⌋ : ℤ) = (⌊(b : ℝ) * α⌋ : ℤ) := by
        rw [← hf_cast a, ← hf_cast b, hEq]
      omega
  let L : ℕ → ℕ := fun N ↦ Int.toNat ⌊(N : ℝ) / α⌋
  let U : ℕ → ℕ := fun N ↦ Int.toNat ⌊((N : ℝ) + 1) / α⌋
  have hbounds : ∀ N : ℕ, 1 ≤ N →
      (1 / α - 1 / (N : ℝ)) ≤ (Dynamics.prefixCardIcc (irrationalBeattySet α) N : ℝ) / (N : ℝ) ∧
      (Dynamics.prefixCardIcc (irrationalBeattySet α) N : ℝ) / (N : ℝ) ≤
        1 / α + 1 / (α * (N : ℝ)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hL_cast : (L N : ℝ) = (⌊(N : ℝ) / α⌋ : ℝ) := by
      have hnn : 0 ≤ (N : ℝ) / α := by positivity
      dsimp only [L]
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
    have hU_cast : (U N : ℝ) = (⌊((N : ℝ) + 1) / α⌋ : ℝ) := by
      have hnn : 0 ≤ ((N : ℝ) + 1) / α := by positivity
      dsimp only [U]
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
    have hL_sub : (((Finset.Icc 1 (L N)).image f : Finset ℕ) : Set ℕ) ⊆
        irrationalBeattySet α ∩ Set.Icc 1 N := by
      intro m hm
      rw [Finset.mem_coe, Finset.mem_image] at hm
      obtain ⟨n, hn, rfl⟩ := hm
      rw [Finset.mem_Icc] at hn
      have hn_le : (n : ℝ) ≤ (N : ℝ) / α := by
        have h1 : (n : ℝ) ≤ (L N : ℝ) := by exact_mod_cast hn.2
        have h2 : (⌊(N : ℝ) / α⌋ : ℝ) ≤ (N : ℝ) / α := Int.floor_le _
        linarith
      have hmul : (n : ℝ) * α < (N : ℝ) + 1 := by
        have : (n : ℝ) * α ≤ (N : ℝ) := (le_div_iff₀ hα_pos).mp hn_le
        linarith
      have hfl_lt : ⌊(n : ℝ) * α⌋ < (N : ℤ) + 1 := Int.floor_lt.mpr (by exact_mod_cast hmul)
      have hfn_le : f n ≤ N := by
        have hfl_le : ⌊(n : ℝ) * α⌋ ≤ (N : ℤ) := by omega
        rw [← hf_cast n] at hfl_le
        omega
      refine ⟨⟨hf_pos hn.1, n, hn.1, rfl⟩, ⟨hf_pos hn.1, hfn_le⟩⟩
    have hL_le : L N ≤ Dynamics.prefixCardIcc (irrationalBeattySet α) N := by
      rw [Dynamics.prefixCardIcc_def]
      calc L N = (Finset.Icc 1 (L N)).card := by rw [Nat.card_Icc]; omega
        _ = ((Finset.Icc 1 (L N)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ = (((Finset.Icc 1 (L N)).image f : Finset ℕ) : Set ℕ).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ (irrationalBeattySet α ∩ Set.Icc 1 N).ncard :=
            Set.ncard_le_ncard hL_sub ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
    have hU_sub : irrationalBeattySet α ∩ Set.Icc 1 N ⊆
        (((Finset.Icc 1 (U N)).image f : Finset ℕ) : Set ℕ) := by
      rintro m ⟨⟨_, n, hn, rfl⟩, ⟨_, hmN⟩⟩
      have hfl_le : ⌊(n : ℝ) * α⌋ ≤ (N : ℤ) := by
        rw [← hf_cast n]
        exact_mod_cast hmN
      have hfl_lt : ⌊(n : ℝ) * α⌋ < ((N + 1 : ℕ) : ℤ) := by omega
      have hmul_lt : (n : ℝ) * α < (N : ℝ) + 1 := by
        exact_mod_cast Int.floor_lt.mp hfl_lt
      have hn_lt : (n : ℝ) < ((N : ℝ) + 1) / α := (lt_div_iff₀ hα_pos).mpr hmul_lt
      have hn_le_fl : (n : ℤ) ≤ ⌊((N : ℝ) + 1) / α⌋ := Int.le_floor.mpr (by exact_mod_cast hn_lt.le)
      have hn_le_U : n ≤ U N := by
        have hcastU : (U N : ℤ) = ⌊((N : ℝ) + 1) / α⌋ := by
          have hnn : 0 ≤ ((N : ℝ) + 1) / α := by positivity
          exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
        omega
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨n, Finset.mem_Icc.mpr ⟨hn, hn_le_U⟩, rfl⟩
    have h_le_U : Dynamics.prefixCardIcc (irrationalBeattySet α) N ≤ U N := by
      rw [Dynamics.prefixCardIcc_def]
      calc (irrationalBeattySet α ∩ Set.Icc 1 N).ncard
          ≤ (((Finset.Icc 1 (U N)).image f : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_le_ncard hU_sub (Finset.finite_toSet _)
        _ = ((Finset.Icc 1 (U N)).image f).card := Set.ncard_coe_finset _
        _ ≤ (Finset.Icc 1 (U N)).card := Finset.card_image_le
        _ = U N := by rw [Nat.card_Icc]; omega
    have hL_gt : (N : ℝ) / α - 1 < (L N : ℝ) := by
      rw [hL_cast]
      exact Int.sub_one_lt_floor _
    have hU_le : (U N : ℝ) ≤ ((N : ℝ) + 1) / α := by
      rw [hU_cast]
      exact Int.floor_le _
    have hcard_L : (L N : ℝ) ≤ (Dynamics.prefixCardIcc (irrationalBeattySet α) N : ℝ) := by
      exact_mod_cast hL_le
    have hcard_U : (Dynamics.prefixCardIcc (irrationalBeattySet α) N : ℝ) ≤ (U N : ℝ) := by
      exact_mod_cast h_le_U
    constructor
    · rw [show 1 / α - 1 / (N : ℝ) = ((N : ℝ) / α - 1) / (N : ℝ) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    · rw [show 1 / α + 1 / (α * (N : ℝ)) = (((N : ℝ) + 1) / α) / (N : ℝ) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hlow_lim : Filter.Tendsto (fun N : ℕ ↦ 1 / α - 1 / (N : ℝ)) Filter.atTop (nhds (1 / α)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := 1 / α)).sub tendsto_one_div_atTop_nhds_zero_nat
  have hupp_lim :
      Filter.Tendsto (fun N : ℕ ↦ 1 / α + 1 / (α * (N : ℝ))) Filter.atTop (nhds (1 / α)) := by
    have htail : Filter.Tendsto (fun N : ℕ ↦ α⁻¹ * (1 / (N : ℝ))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul α⁻¹
    have htail' : Filter.Tendsto (fun N : ℕ ↦ 1 / (α * (N : ℝ))) Filter.atTop (nhds 0) :=
      htail.congr fun N ↦ by ring
    simpa only [add_zero] using tendsto_const_nhds.add htail'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim
    ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ (hbounds N hN).1)
    ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ (hbounds N hN).2)

private lemma irrational_natCast_div {α : ℝ} (hα : Irrational α) {m : ℕ} (hm : 0 < m) :
    Irrational ((m : ℝ) / α) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hα0 : α ≠ 0 := hα.ne_zero
  rw [irrational_iff_ne_rational]
  rintro a b hb hEq
  have hb0 : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have ha0 : (a : ℝ) ≠ 0 := by
    intro ha
    rw [ha, zero_div] at hEq
    exact absurd hEq (div_ne_zero hm0 hα0)
  have hα_rat : α = (((m : ℤ) * b : ℤ) / a : ℚ) := by
    push_cast
    have h1 : (m : ℝ) * (b : ℝ) = (a : ℝ) * α := by
      have : (m : ℝ) / α = (a : ℝ) / (b : ℝ) := hEq
      field_simp at this ⊢
      linarith
    field_simp
    linarith
  exact hα.ne_rat (((m : ℤ) * b : ℤ) / a : ℚ) hα_rat

/-- For irrational `α > 5`, the target set `irrationalTargetSet α` is locally intersective by
equidistribution of `(n ↦ n * (m / α))` modulo `1` on `[1 / 2 - 1 / (2 * α), 1 / 2 + 1 / (2 * α)]`.
-/
theorem isLocallyIntersective_irrationalTargetSet {α : ℝ} (hα : Irrational α) (h5 : 5 < α) :
    IsLocallyIntersective (irrationalTargetSet α) := by
  rw [isLocallyIntersective_iff]
  intro m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα_pos : 0 < α := by linarith
  have hirr : Irrational ((m : ℝ) / α) := irrational_natCast_div hα hm
  have hequi : Real.IsEquidistributedModOne (fun q : ℕ ↦ (q : ℝ) * ((m : ℝ) / α)) :=
    (Real.isEquidistributedModOne_nat_mul_iff ((m : ℝ) / α)).mpr hirr
  rw [Real.isEquidistributedModOne_def] at hequi
  let a : ℝ := 1 / 2 - 1 / (2 * α)
  let b : ℝ := 1 / 2 + 1 / (2 * α)
  have ha0 : 0 ≤ a := by
    have h10 : 1 / (2 * α) < 1 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp only [a]
    linarith
  have hab : a < b := by
    dsimp only [a, b]
    have : 0 < 1 / (2 * α) := by positivity
    linarith
  have hb1 : b ≤ 1 := by
    have h10 : 1 / (2 * α) < 1 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp only [b]
    linarith
  have hlim := hequi a b ha0 hab hb1
  have hba_eq : b - a = 1 / α := by
    dsimp only [a, b]
    ring
  rw [hba_eq] at hlim
  let Q : ℕ := Nat.ceil (α / (m : ℝ)) + 1
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop,
      1 / (2 * α) <
        (((Finset.Icc 1 N).filter fun q : ℕ ↦
          a ≤ Int.fract ((q : ℝ) * ((m : ℝ) / α)) ∧
            Int.fract ((q : ℝ) * ((m : ℝ) / α)) ≤ b).card : ℝ) / (N : ℝ) := by
    have hlt : 1 / (2 * α) < 1 / α := by
      rw [div_lt_div_iff₀ (by positivity) hα_pos]
      linarith
    exact hlim.eventually (lt_mem_nhds hlt)
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, ((Q : ℝ) + 1) / (N : ℝ) < 1 / (2 * α) := by
    have hlimQ : Filter.Tendsto (fun N : ℕ ↦ ((Q : ℝ) + 1) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat ((Q : ℝ) + 1)
    exact hlimQ.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * α)))
  obtain ⟨N, hN_pos, hN1, hN2⟩ := ((Filter.eventually_gt_atTop 0).and (hev1.and hev2)).exists
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let S : Finset ℕ := (Finset.Icc 1 N).filter fun q : ℕ ↦
    a ≤ Int.fract ((q : ℝ) * ((m : ℝ) / α)) ∧ Int.fract ((q : ℝ) * ((m : ℝ) / α)) ≤ b
  have hQ_lt_card : Q < S.card := by
    have h1 : ((Q : ℝ) + 1) / (N : ℝ) < (S.card : ℝ) / (N : ℝ) := hN2.trans hN1
    have h2 : (Q : ℝ) + 1 < (S.card : ℝ) := (div_lt_div_iff_of_pos_right hN_real).mp h1
    have h3 : (Q : ℝ) < (S.card : ℝ) := by linarith
    exact Nat.cast_lt.mp h3
  have hex_gt : ∃ q ∈ S, Q < q := by
    by_contra hnot
    push Not at hnot
    have hsub : S ⊆ Finset.Icc 1 Q := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1, hnot q hq⟩
    have hle : S.card ≤ Q := by
      calc S.card ≤ (Finset.Icc 1 Q).card := Finset.card_le_card hsub
        _ = Q := by rw [Nat.card_Icc]; omega
    omega
  obtain ⟨q, hqS, hq_gt⟩ := hex_gt
  rw [Finset.mem_filter, Finset.mem_Icc] at hqS
  rcases hqS with ⟨⟨hq1, _⟩, ha_le, hb_le⟩
  have hq_gt_real : α / (m : ℝ) < (q : ℝ) := by
    have hceil : α / (m : ℝ) ≤ (Nat.ceil (α / (m : ℝ)) : ℝ) := Nat.le_ceil _
    have hQ_real : (Nat.ceil (α / (m : ℝ)) : ℝ) + 1 ≤ (Q : ℝ) := by
      dsimp only [Q]
      push_cast
      exact le_rfl
    have hq_real : (Q : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hq_gt
    linarith
  have hmul_gt : 1 < (q : ℝ) * ((m : ℝ) / α) := by
    have h1 : α < (q : ℝ) * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hq_gt_real
    have h2 : α * 1 < α * ((q : ℝ) * ((m : ℝ) / α)) := by
      calc α * 1 = α := mul_one α
        _ < (q : ℝ) * (m : ℝ) := h1
        _ = α * ((q : ℝ) * ((m : ℝ) / α)) := by field_simp
    exact lt_of_mul_lt_mul_left h2 hα_pos.le
  let kZ : ℤ := ⌊(q : ℝ) * ((m : ℝ) / α)⌋
  have hkZ_pos : 1 ≤ kZ := Int.le_floor.mpr (by exact_mod_cast hmul_gt.le)
  let k : ℕ := kZ.toNat
  have hk_pos : 0 < k := Int.lt_toNat.mpr (by omega)
  have hk_cast : (k : ℝ) = (kZ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ kZ)
  have hfract_eq :
      Int.fract ((q : ℝ) * ((m : ℝ) / α)) = (q : ℝ) * ((m : ℝ) / α) - (k : ℝ) := by
    rw [Int.fract, hk_cast]
  have habs_fract :
      |((q : ℝ) * ((m : ℝ) / α) - (k : ℝ)) - 1 / 2| ≤ 1 / (2 * α) := by
    rw [← hfract_eq, abs_le]
    dsimp only [a, b] at ha_le hb_le
    constructor <;> linarith
  have habs_target : |(((m * q : ℕ) : ℤ) : ℝ) - ((k : ℝ) + 1 / 2) * α| < 1 := by
    have heq : (((m * q : ℕ) : ℤ) : ℝ) - ((k : ℝ) + 1 / 2) * α =
        α * (((q : ℝ) * ((m : ℝ) / α) - (k : ℝ)) - 1 / 2) := by
      push_cast
      field_simp
      ring
    rw [heq, abs_mul, abs_of_pos hα_pos]
    have hle : α * |((q : ℝ) * ((m : ℝ) / α) - (k : ℝ)) - 1 / 2| ≤ α * (1 / (2 * α)) :=
      mul_le_mul_of_nonneg_left habs_fract hα_pos.le
    have hhalf : α * (1 / (2 * α)) = 1 / 2 := by field_simp
    linarith
  refine ⟨((m * q : ℕ) : ℤ), ?_, ?_, ?_⟩
  · rw [mem_irrationalTargetSet_iff]
    exact ⟨by exact_mod_cast Nat.mul_pos hm hq1, k, hk_pos, habs_target⟩
  · exact_mod_cast (Nat.mul_pos hm hq1).ne'
  · exact ⟨(q : ℤ), by push_cast; ring⟩

/-- For `5 < α`, `irrationalTargetSet α` is not intersective. -/
theorem not_isIntersective_irrationalTargetSet {α : ℝ} (h5 : 5 < α) :
    ¬ IsIntersective (irrationalTargetSet α) := by
  rw [isIntersective_iff]
  intro h
  have hdens := (hasNaturalDensity_irrationalBeattySet h5).upperNaturalDensity_eq
  have h0 := h (irrationalBeattySet α) (isNatDiffFree_irrationalBeattySet h5)
  have hα_pos : 0 < α := by linarith
  have hpos : 0 < 1 / α := by positivity
  linarith

/-- Concrete witness separating local intersectivity from intersectivity (via `α = 6 * √2`). -/
theorem exists_locallyIntersective_not_intersective :
    ∃ X : Set ℤ, IsLocallyIntersective X ∧ ¬ IsIntersective X := by
  let α : ℝ := 6 * Real.sqrt 2
  have hα : Irrational α := irrational_sqrt_two.natCast_mul (by norm_num : 6 ≠ 0)
  have h5 : 5 < α := by
    have hsq : (25 : ℝ) < α ^ 2 := by
      dsimp only [α]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hnn : 0 ≤ α := by positivity
    nlinarith
  exact ⟨irrationalTargetSet α,
    isLocallyIntersective_irrationalTargetSet hα h5,
    not_isIntersective_irrationalTargetSet h5⟩

/-- The set of factorials `{n! : n ≥ 1}` viewed as a subset of `ℤ`. -/
def factorialDiffSet : Set ℤ :=
  {z : ℤ | ∃ n : ℕ, 0 < n ∧ z = (n.factorial : ℤ)}

/-- Definitional unfolding of `factorialDiffSet`. -/
theorem factorialDiffSet_def :
    factorialDiffSet = {z : ℤ | ∃ n : ℕ, 0 < n ∧ z = (n.factorial : ℤ)} := by
  rfl

/-- Membership characterization for `factorialDiffSet`. -/
theorem mem_factorialDiffSet_iff (z : ℤ) :
    z ∈ factorialDiffSet ↔ ∃ n : ℕ, 0 < n ∧ z = (n.factorial : ℤ) :=
  Iff.rfl

/-- The set of factorials `factorialDiffSet` is locally intersective. -/
theorem isLocallyIntersective_factorialDiffSet : IsLocallyIntersective factorialDiffSet := by
  rw [isLocallyIntersective_iff]
  intro m hm
  refine ⟨(m.factorial : ℤ), (mem_factorialDiffSet_iff _).mpr ⟨m, hm, rfl⟩, ?_, ?_⟩
  · exact_mod_cast (Nat.factorial_pos m).ne'
  · exact_mod_cast Nat.dvd_factorial hm le_rfl

end ConverseCounterexamples

section ModularAvoidance

/-- The set `X_m ⊆ ZMod m` of residue classes modulo `m` intersecting `X`. -/
def modClassImage (X : Set ℤ) (m : ℕ) : Set (ZMod m) :=
  ((↑) : ℤ → ZMod m) '' X

/-- Definitional unfolding of `modClassImage`. -/
theorem modClassImage_def (X : Set ℤ) (m : ℕ) :
    modClassImage X m = ((↑) : ℤ → ZMod m) '' X := by
  rfl

/-- Elementwise membership characterization for `modClassImage`. -/
theorem mem_modClassImage_iff (X : Set ℤ) (m : ℕ) (r : ZMod m) :
    r ∈ modClassImage X m ↔ ∃ z ∈ X, (z : ZMod m) = r :=
  Iff.rfl

/-- Modular avoidance extremal count `d_X(m)`: maximum size of `A ⊆ ZMod m` with
`(A - A) ∩ X_m = ∅` (unguarded version using all elements of `X`, including `0`). -/
noncomputable def localAvoidanceMax (X : Set ℤ) (m : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (ZMod m),
    (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImage X m) ∧ A.card = k}

/-- Definitional unfolding of `localAvoidanceMax`. -/
theorem localAvoidanceMax_def (X : Set ℤ) (m : ℕ) :
    localAvoidanceMax X m =
      sSup {k : ℕ | ∃ A : Finset (ZMod m),
        (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImage X m) ∧ A.card = k} := by
  rfl

private lemma localAvoidanceMax_set_nonempty (X : Set ℤ) (m : ℕ) :
    {k : ℕ | ∃ A : Finset (ZMod m),
      (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImage X m) ∧ A.card = k}.Nonempty :=
  ⟨0, ∅, fun _ ha ↦ absurd ha (Finset.notMem_empty _), rfl⟩

private lemma localAvoidanceMax_set_bddAbove (X : Set ℤ) {m : ℕ} (hm : 0 < m) :
    BddAbove {k : ℕ | ∃ A : Finset (ZMod m),
      (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImage X m) ∧ A.card = k} := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨m, ?_⟩
  rintro k ⟨A, _, rfl⟩
  exact (Finset.card_le_univ A).trans_eq (ZMod.card m)

private lemma exists_localAvoidanceMax (X : Set ℤ) {m : ℕ} (hm : 0 < m) :
    ∃ A : Finset (ZMod m),
      (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImage X m) ∧ A.card = localAvoidanceMax X m := by
  rw [localAvoidanceMax_def]
  exact Nat.sSup_mem (localAvoidanceMax_set_nonempty X m) (localAvoidanceMax_set_bddAbove X hm)

/-- Trivial upper bound `localAvoidanceMax X m ≤ m` for `0 < m`. -/
theorem localAvoidanceMax_le (X : Set ℤ) (m : ℕ) (hm : 0 < m) :
    localAvoidanceMax X m ≤ m := by
  obtain ⟨A, _, hcard⟩ := exists_localAvoidanceMax X hm
  have : NeZero m := ⟨hm.ne'⟩
  rw [← hcard]
  exact (Finset.card_le_univ A).trans_eq (ZMod.card m)

private lemma upperNaturalDensity_periodic_ge (m : ℕ) (hm : 0 < m) (A : Finset (ZMod m)) :
    (A.card : ℝ) / (m : ℝ) ≤
      Dynamics.upperNaturalDensity {n : ℕ | 0 < n ∧ (n : ZMod m) ∈ A} := by
  have : NeZero m := ⟨hm.ne'⟩
  let B : Set ℕ := {n : ℕ | 0 < n ∧ (n : ZMod m) ∈ A}
  refine Dynamics.le_upperNaturalDensity_of_le_liminf_subseq_Icc
    (seq := fun q : ℕ ↦ q * m) ?_ ?_
  · exact Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun q hq ↦
      hq.trans (Nat.le_mul_of_pos_right q hm)⟩
  · refine Filter.le_liminf_of_le
      (Dynamics.isCoboundedUnder_ge_prefixCardIcc_div_comp B (fun q ↦ q * m)) ?_
    refine (Filter.eventually_ge_atTop 1).mono fun q hq ↦ ?_
    let g : ℕ × ZMod m → ℕ := fun p ↦ p.1 * m + (if p.2.val = 0 then m else p.2.val)
    let S : Finset ℕ := (Finset.range q ×ˢ A).image g
    have hg_inj : Set.InjOn g ((Finset.range q ×ˢ A : Finset (ℕ × ZMod m)) : Set (ℕ × ZMod m)) := by
      rintro ⟨j₁, a₁⟩ h₁ ⟨j₂, a₂⟩ h₂ hEq
      dsimp only [g] at hEq
      have ha₁_lt : a₁.val < m := ZMod.val_lt a₁
      have ha₂_lt : a₂.val < m := ZMod.val_lt a₂
      let r₁ : ℕ := if a₁.val = 0 then m else a₁.val
      let r₂ : ℕ := if a₂.val = 0 then m else a₂.val
      have hr₁ : 1 ≤ r₁ ∧ r₁ ≤ m := by
        dsimp only [r₁]
        split_ifs <;> omega
      have hr₂ : 1 ≤ r₂ ∧ r₂ ≤ m := by
        dsimp only [r₂]
        split_ifs <;> omega
      have hdiv_eq : j₁ * m + (r₁ - 1) = j₂ * m + (r₂ - 1) := by omega
      have hj_eq : j₁ = j₂ := by
        have h1 : (j₁ * m + (r₁ - 1)) / m = j₁ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
        have h2 : (j₂ * m + (r₂ - 1)) / m = j₂ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
        rw [← h1, hdiv_eq, h2]
      rw [hj_eq] at hdiv_eq
      have hr_eq : r₁ = r₂ := by omega
      have hval_eq : a₁.val = a₂.val := by
        dsimp only [r₁, r₂] at hr_eq
        split_ifs at hr_eq <;> omega
      have ha_eq : a₁ = a₂ := ZMod.val_injective m hval_eq
      exact Prod.ext hj_eq ha_eq
    have hS_sub : (S : Set ℕ) ⊆ B ∩ Set.Icc 1 (q * m) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨⟨j, a⟩, hja, rfl⟩ := hx
      rw [Finset.mem_product, Finset.mem_range] at hja
      rcases hja with ⟨hj, haA⟩
      have ha_lt : a.val < m := ZMod.val_lt a
      have hr_bounds : 1 ≤ (if a.val = 0 then m else a.val) ∧
          (if a.val = 0 then m else a.val) ≤ m := by
        split_ifs <;> omega
      have hle_qm : g (j, a) ≤ q * m := by
        dsimp only [g]
        have h1 : (j + 1) * m ≤ q * m := Nat.mul_le_mul_right m hj
        have h2 : j * m + m = (j + 1) * m := by ring
        omega
      have hpos_g : 0 < g (j, a) := by
        dsimp only [g]
        omega
      have hmod_g : (g (j, a) : ZMod m) = a := by
        dsimp only [g]
        push_cast
        have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
        split_ifs with h0
        · rw [hm0, mul_zero, zero_add]
          have hval : (a.val : ZMod m) = a := ZMod.natCast_zmod_val a
          rw [← hval, h0, Nat.cast_zero]
        · rw [hm0, mul_zero, zero_add]
          exact ZMod.natCast_zmod_val a
      refine ⟨⟨hpos_g, ?_⟩, ⟨hpos_g, hle_qm⟩⟩
      rw [hmod_g]
      exact haA
    have hcard_le : q * A.card ≤ Dynamics.prefixCardIcc B (q * m) := by
      rw [Dynamics.prefixCardIcc_def]
      calc q * A.card
          = (Finset.range q ×ˢ A).card := by rw [Finset.card_product, Finset.card_range]
        _ = S.card := (Finset.card_image_of_injOn hg_inj).symm
        _ = (S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
        _ ≤ (B ∩ Set.Icc 1 (q * m)).ncard :=
            Set.ncard_le_ncard hS_sub ((Set.finite_Icc 1 (q * m)).subset Set.inter_subset_right)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hcast : ((q * A.card : ℕ) : ℝ) ≤ (Dynamics.prefixCardIcc B (q * m) : ℝ) := by
      exact_mod_cast hcard_le
    calc (A.card : ℝ) / (m : ℝ)
        = ((q * A.card : ℕ) : ℝ) / ((q * m : ℕ) : ℝ) := by
            push_cast
            field_simp
      _ ≤ (Dynamics.prefixCardIcc B (q * m) : ℝ) / ((q * m : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hcast (by positivity)

/-- Lower bound `d_X(m) / m ≤ μ(X)` for every `X ⊆ ℤ` and `0 < m`. -/
theorem localAvoidanceMax_div_le_intersectivityMeasure (X : Set ℤ) (m : ℕ) (hm : 0 < m) :
    (localAvoidanceMax X m : ℝ) / (m : ℝ) ≤ intersectivityMeasure X := by
  obtain ⟨A, hAfree, hAcard⟩ := exists_localAvoidanceMax X hm
  let B : Set ℕ := {n : ℕ | 0 < n ∧ (n : ZMod m) ∈ A}
  have hBfree : IsNatDiffFree X B := by
    rw [isNatDiffFree_iff]
    refine ⟨fun _ hn ↦ hn.1, fun a ha b hb _ hx ↦ ?_⟩
    have hmem : (a : ZMod m) - (b : ZMod m) ∈ modClassImage X m := by
      refine ⟨(a : ℤ) - (b : ℤ), hx, ?_⟩
      push_cast
      rfl
    exact hAfree (a : ZMod m) ha.2 (b : ZMod m) hb.2 hmem
  have hdens := upperNaturalDensity_periodic_ge m hm A
  rw [hAcard] at hdens
  exact hdens.trans (upperNaturalDensity_le_intersectivityMeasure hBfree)

/-- Repaired modular image excluding `0` before reduction modulo `m`. -/
def modClassImageNonzero (X : Set ℤ) (m : ℕ) : Set (ZMod m) :=
  ((↑) : ℤ → ZMod m) '' (X \ {0})

/-- Definitional unfolding of `modClassImageNonzero`. -/
theorem modClassImageNonzero_def (X : Set ℤ) (m : ℕ) :
    modClassImageNonzero X m = ((↑) : ℤ → ZMod m) '' (X \ {0}) := by
  rfl

/-- Elementwise membership characterization for `modClassImageNonzero`. -/
theorem mem_modClassImageNonzero_iff (X : Set ℤ) (m : ℕ) (r : ZMod m) :
    r ∈ modClassImageNonzero X m ↔ ∃ z ∈ X, z ≠ 0 ∧ (z : ZMod m) = r := by
  rw [modClassImageNonzero_def]
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, ⟨hzX, hz0⟩, rfl⟩
    exact ⟨z, hzX, hz0, rfl⟩
  · rintro ⟨z, hzX, hz0, rfl⟩
    exact ⟨z, ⟨hzX, hz0⟩, rfl⟩

/-- Repaired modular avoidance count `d_{X \ {0}}(m)` excluding `0` before reducing modulo `m`. -/
noncomputable def localAvoidanceMaxRepaired (X : Set ℤ) (m : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset (ZMod m),
    (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImageNonzero X m) ∧ A.card = k}

/-- Definitional unfolding of `localAvoidanceMaxRepaired`. -/
theorem localAvoidanceMaxRepaired_def (X : Set ℤ) (m : ℕ) :
    localAvoidanceMaxRepaired X m =
      sSup {k : ℕ | ∃ A : Finset (ZMod m),
        (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImageNonzero X m) ∧ A.card = k} := by
  rfl

private lemma localAvoidanceMaxRepaired_eq_sdiff_zero (X : Set ℤ) (m : ℕ) :
    localAvoidanceMaxRepaired X m = localAvoidanceMax (X \ {0}) m := by
  rw [localAvoidanceMaxRepaired_def, localAvoidanceMax_def]
  rfl

/-- When `0 ∉ X`, `localAvoidanceMaxRepaired X m` agrees with `localAvoidanceMax X m`. -/
theorem localAvoidanceMaxRepaired_eq_of_zero_notMem {X : Set ℤ} (h0 : (0 : ℤ) ∉ X) (m : ℕ) :
    localAvoidanceMaxRepaired X m = localAvoidanceMax X m := by
  rw [localAvoidanceMaxRepaired_eq_sdiff_zero, Set.sdiff_singleton_eq_self h0]

/-- Lower bound `localAvoidanceMaxRepaired X m / m ≤ μ(X)` for every `X ⊆ ℤ` and `0 < m`. -/
theorem localAvoidanceMaxRepaired_div_le_intersectivityMeasure (X : Set ℤ) (m : ℕ) (hm : 0 < m) :
    (localAvoidanceMaxRepaired X m : ℝ) / (m : ℝ) ≤ intersectivityMeasure X := by
  rw [localAvoidanceMaxRepaired_eq_sdiff_zero, ← intersectivityMeasure_sdiff_zero X]
  exact localAvoidanceMax_div_le_intersectivityMeasure (X \ {0}) m hm

/-- Repaired equivalence with local intersectivity: `X` is locally intersective iff
`localAvoidanceMaxRepaired X m = 0` for all `m > 0`. -/
theorem isLocallyIntersective_iff_forall_localAvoidanceMaxRepaired_eq_zero (X : Set ℤ) :
    IsLocallyIntersective X ↔ ∀ m : ℕ, 0 < m → localAvoidanceMaxRepaired X m = 0 := by
  rw [isLocallyIntersective_iff]
  constructor
  · intro hX m hm
    obtain ⟨z, hzX, hz0, hmz⟩ := hX m hm
    have h0mem : (0 : ZMod m) ∈ modClassImageNonzero X m := by
      rw [mem_modClassImageNonzero_iff]
      exact ⟨z, hzX, hz0, (ZMod.intCast_zmod_eq_zero_iff_dvd z m).mpr hmz⟩
    rw [localAvoidanceMaxRepaired_eq_sdiff_zero, localAvoidanceMax_def]
    apply le_antisymm _ (Nat.zero_le _)
    refine csSup_le (localAvoidanceMax_set_nonempty (X \ {0}) m) ?_
    rintro k ⟨A, hAfree, rfl⟩
    have hAempty : A = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hsub : a - a ∈ modClassImageNonzero X m := by
        rw [sub_self]
        exact h0mem
      exact hAfree a ha a ha hsub
    rw [hAempty, Finset.card_empty]
  · intro h m hm
    have h0mem : (0 : ZMod m) ∈ modClassImageNonzero X m := by
      by_contra hnot
      have h1_mem : (1 : ℕ) ∈ {k : ℕ | ∃ A : Finset (ZMod m),
          (∀ a ∈ A, ∀ b ∈ A, a - b ∉ modClassImageNonzero X m) ∧ A.card = k} := by
        refine ⟨{0}, fun a ha b hb ↦ ?_, Finset.card_singleton 0⟩
        rw [Finset.mem_singleton] at ha hb
        subst ha hb
        rw [sub_self]
        exact hnot
      have hbdd := localAvoidanceMax_set_bddAbove (X \ {0}) hm
      have hle : 1 ≤ localAvoidanceMaxRepaired X m := by
        rw [localAvoidanceMaxRepaired_eq_sdiff_zero, localAvoidanceMax_def]
        exact le_csSup hbdd h1_mem
      have heq0 := h m hm
      omega
    rw [mem_modClassImageNonzero_iff] at h0mem
    obtain ⟨z, hzX, hz0, hzmod⟩ := h0mem
    exact ⟨z, hzX, hz0, (ZMod.intCast_zmod_eq_zero_iff_dvd z m).mp hzmod⟩

/-- The full supremum lower bound `⨆ m : ℕ+, localAvoidanceMaxRepaired X m / m ≤ μ(X)` holds for
every `X ⊆ ℤ`. -/
theorem iSup_localAvoidanceMaxRepaired_div_le_intersectivityMeasure (X : Set ℤ) :
    (⨆ m : ℕ+, (localAvoidanceMaxRepaired X m : ℝ) / (m : ℝ)) ≤ intersectivityMeasure X :=
  ciSup_le fun m ↦ localAvoidanceMaxRepaired_div_le_intersectivityMeasure X m m.pos

end ModularAvoidance

section PolynomialConjecture

/-- The integer polynomial image `h(ℤ) = {h(n) : n ∈ ℤ}`. -/
def polyImageInt (h : Polynomial ℤ) : Set ℤ :=
  Set.range (fun n : ℤ ↦ h.eval n)

/-- Definitional unfolding of `polyImageInt`. -/
theorem polyImageInt_def (h : Polynomial ℤ) :
    polyImageInt h = Set.range (fun n : ℤ ↦ h.eval n) := by
  rfl

/-- Elementwise membership characterization for `polyImageInt`. -/
theorem mem_polyImageInt_iff (h : Polynomial ℤ) (z : ℤ) :
    z ∈ polyImageInt h ↔ ∃ n : ℤ, h.eval n = z :=
  Iff.rfl

/-- The prime polynomial image `h(ℙ) = {h(p) : p prime}`. -/
def polyImagePrime (h : Polynomial ℤ) : Set ℤ :=
  {z : ℤ | ∃ p : ℕ, p.Prime ∧ z = h.eval (p : ℤ)}

/-- Definitional unfolding of `polyImagePrime`. -/
theorem polyImagePrime_def (h : Polynomial ℤ) :
    polyImagePrime h = {z : ℤ | ∃ p : ℕ, p.Prime ∧ z = h.eval (p : ℤ)} := by
  rfl

/-- Elementwise membership characterization for `polyImagePrime`. -/
theorem mem_polyImagePrime_iff (h : Polynomial ℤ) (z : ℤ) :
    z ∈ polyImagePrime h ↔ ∃ p : ℕ, p.Prime ∧ z = h.eval (p : ℤ) :=
  Iff.rfl

/-- Unguarded literal statement of the local avoidance conjecture using `localAvoidanceMax`
(without excluding `0` before reduction modulo `m`). -/
def LocalAvoidanceConjectureUnguarded : Prop :=
  ∀ h : Polynomial ℤ, h ≠ 0 → ∀ X ∈ ({polyImageInt h, polyImagePrime h} : Set (Set ℤ)),
    intersectivityMeasure X = ⨆ m : ℕ+, (localAvoidanceMax X m : ℝ) / (m : ℝ)

/-- Definitional unfolding of `LocalAvoidanceConjectureUnguarded`. -/
theorem localAvoidanceConjectureUnguarded_def :
    LocalAvoidanceConjectureUnguarded =
      (∀ h : Polynomial ℤ, h ≠ 0 → ∀ X ∈ ({polyImageInt h, polyImagePrime h} : Set (Set ℤ)),
        intersectivityMeasure X = ⨆ m : ℕ+, (localAvoidanceMax X m : ℝ) / (m : ℝ)) := by
  rfl

/-- Repaired local avoidance conjecture using `localAvoidanceMaxRepaired` (excluding `0` before
reduction modulo `m`). -/
def LocalAvoidanceConjecture : Prop :=
  ∀ h : Polynomial ℤ, h ≠ 0 → ∀ X ∈ ({polyImageInt h, polyImagePrime h} : Set (Set ℤ)),
    intersectivityMeasure X = ⨆ m : ℕ+, (localAvoidanceMaxRepaired X m : ℝ) / (m : ℝ)

/-- Definitional unfolding of `LocalAvoidanceConjecture`. -/
theorem localAvoidanceConjecture_def :
    LocalAvoidanceConjecture =
      (∀ h : Polynomial ℤ, h ≠ 0 → ∀ X ∈ ({polyImageInt h, polyImagePrime h} : Set (Set ℤ)),
        intersectivityMeasure X = ⨆ m : ℕ+, (localAvoidanceMaxRepaired X m : ℝ) / (m : ℝ)) := by
  rfl

/-- For `h(x) = x - 2` and `X = h(ℙ) = ℙ - 2`, `0 ∈ X` forces `localAvoidanceMax X m = 0` for
every `m : ℕ`. -/
theorem localAvoidanceMax_primeSubTwo_eq_zero (m : ℕ) :
    localAvoidanceMax (polyImagePrime (Polynomial.X - 2)) m = 0 := by
  have h0mem : (0 : ℤ) ∈ polyImagePrime (Polynomial.X - 2) := by
    rw [mem_polyImagePrime_iff]
    refine ⟨2, Nat.prime_two, ?_⟩
    simp
  have h0mod : (0 : ZMod m) ∈ modClassImage (polyImagePrime (Polynomial.X - 2)) m := by
    rw [mem_modClassImage_iff]
    exact ⟨0, h0mem, Int.cast_zero⟩
  rw [localAvoidanceMax_def]
  apply le_antisymm _ (Nat.zero_le _)
  refine csSup_le (localAvoidanceMax_set_nonempty (polyImagePrime (Polynomial.X - 2)) m) ?_
  rintro k ⟨A, hAfree, rfl⟩
  have hAempty : A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hsub : a - a ∈ modClassImage (polyImagePrime (Polynomial.X - 2)) m := by
      rw [sub_self]
      exact h0mod
    exact hAfree a ha a ha hsub
  rw [hAempty, Finset.card_empty]

private lemma primeSubTwo_not_dvd_two_or_four {z : ℤ}
    (hz : z ∈ polyImagePrime (Polynomial.X - 2)) (hz0 : z ≠ 0) :
    ¬ (2 : ℤ) ∣ z ∧ ¬ (4 : ℤ) ∣ z := by
  rw [mem_polyImagePrime_iff] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  have heval : (Polynomial.X - 2 : Polynomial ℤ).eval (p : ℤ) = (p : ℤ) - 2 := by simp
  rw [heval] at hz0 ⊢
  have hp2 : p ≠ 2 := by
    intro hpEq
    subst hpEq
    exact hz0 rfl
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact absurd rfl hp2
  · have hz_odd : ((p : ℤ) - 2) % 2 = 1 := by omega
    refine ⟨?_, ?_⟩
    · intro hdvd
      have : ((p : ℤ) - 2) % 2 = 0 := Int.emod_eq_zero_of_dvd hdvd
      omega
    · intro hdvd
      have : ((p : ℤ) - 2) % 2 = 0 :=
        Int.emod_eq_zero_of_dvd (dvd_trans (by decide : (2 : ℤ) ∣ 4) hdvd)
      omega

/-- The set `ℙ - 2` (`polyImagePrime (Polynomial.X - 2)`) is not locally intersective. -/
theorem not_isLocallyIntersective_primeSubTwo :
    ¬ IsLocallyIntersective (polyImagePrime (Polynomial.X - 2)) := by
  rw [isLocallyIntersective_iff]
  intro h
  obtain ⟨z, hz, hz0, hdvd⟩ := h 2 (by decide)
  exact (primeSubTwo_not_dvd_two_or_four hz hz0).1 hdvd

/-- The intersectivity measure of `ℙ - 2` satisfies `1 / 4 ≤ μ(ℙ - 2)`. -/
theorem quarter_le_intersectivityMeasure_primeSubTwo :
    (1 : ℝ) / 4 ≤ intersectivityMeasure (polyImagePrime (Polynomial.X - 2)) := by
  simpa using inv_le_intersectivityMeasure_of_not_dvd (m := 4) (by decide)
    fun z hz hz0 ↦ (primeSubTwo_not_dvd_two_or_four hz hz0).2

/-- Disproof of the unguarded local avoidance conjecture via `h(x) = x - 2` and `X = h(ℙ)`:
all unguarded modular avoidance counts vanish while `1 / 4 ≤ μ(ℙ - 2)`. -/
theorem not_localAvoidanceConjectureUnguarded : ¬ LocalAvoidanceConjectureUnguarded := by
  intro hconj
  have hne : (Polynomial.X - 2 : Polynomial ℤ) ≠ 0 := Polynomial.X_sub_C_ne_zero 2
  have hmem : polyImagePrime (Polynomial.X - 2) ∈
      ({polyImageInt (Polynomial.X - 2), polyImagePrime (Polynomial.X - 2)} : Set (Set ℤ)) :=
    Or.inr rfl
  have heq := hconj (Polynomial.X - 2) hne (polyImagePrime (Polynomial.X - 2)) hmem
  have hiSup0 : (⨆ m : ℕ+, (localAvoidanceMax (polyImagePrime (Polynomial.X - 2)) m : ℝ) /
      (m : ℝ)) = 0 := by
    have hfun : (fun m : ℕ+ ↦
        (localAvoidanceMax (polyImagePrime (Polynomial.X - 2)) m : ℝ) / (m : ℝ)) =
        fun _ ↦ 0 := by
      ext m
      rw [localAvoidanceMax_primeSubTwo_eq_zero m, Nat.cast_zero, zero_div]
    rw [hfun, ciSup_const]
  rw [hiSup0] at heq
  have hq := quarter_le_intersectivityMeasure_primeSubTwo
  linarith

end PolynomialConjecture

section SquareShiftThree

/-- The shifted square set `S + 3` contains nonzero multiples of `2`, `3`, and `4`. -/
theorem posSquareSet_add_three_intersects_two_three_four :
    (∃ z ∈ shiftSet posSquareSet 3, z ≠ 0 ∧ (2 : ℤ) ∣ z) ∧
    (∃ z ∈ shiftSet posSquareSet 3, z ≠ 0 ∧ (3 : ℤ) ∣ z) ∧
    (∃ z ∈ shiftSet posSquareSet 3, z ≠ 0 ∧ (4 : ℤ) ∣ z) := by
  refine ⟨⟨4, ?_, by decide, by decide⟩, ⟨12, ?_, by decide, by decide⟩,
      ⟨4, ?_, by decide, by decide⟩⟩ <;>
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff]
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

/-- The shifted square set `S + 3` has intersectivity measure at least `1 / 4`, exhibited by
`A = {n ∈ ℕ : n > 0 ∧ (n ≡ 1 or 3 (mod 8))}`. -/
theorem quarter_le_intersectivityMeasure_posSquareSet_add_three :
    (1 : ℝ) / 4 ≤ intersectivityMeasure (shiftSet posSquareSet 3) := by
  let A_nat : Set ℕ := {n : ℕ | 0 < n ∧ (n % 8 = 1 ∨ n % 8 = 3)}
  have hfree : IsNatDiffFree (shiftSet posSquareSet 3) A_nat := by
    rw [isNatDiffFree_iff]
    refine ⟨fun _ hn ↦ hn.1, fun a ha b hb _ hmem ↦ ?_⟩
    rw [mem_shiftSet_sub_iff, mem_posSquareSet_iff] at hmem
    obtain ⟨n, _, hn_eq⟩ := hmem
    have hdiff_mod : ((a : ℤ) - (b : ℤ)) % 8 = 0 ∨ ((a : ℤ) - (b : ℤ)) % 8 = 2 ∨
        ((a : ℤ) - (b : ℤ)) % 8 = 6 := by
      rcases ha.2 with ha1 | ha3 <;> rcases hb.2 with hb1 | hb3 <;> omega
    have hsq_mod : ((n : ℤ) ^ 2 + 3) % 8 = 3 ∨ ((n : ℤ) ^ 2 + 3) % 8 = 4 ∨
        ((n : ℤ) ^ 2 + 3) % 8 = 7 := by
      let q : ℤ := (n : ℤ) / 8
      let r : ℤ := (n : ℤ) % 8
      have hdiv : (n : ℤ) = 8 * q + r := by omega
      have hsq : (n : ℤ) ^ 2 + 3 = 8 * (8 * q ^ 2 + 2 * q * r) + (r ^ 2 + 3) := by
        rw [hdiv]
        ring
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
      rw [hsq]
      rcases hr with h | h | h | h | h | h | h | h <;> rw [h] <;> omega
    have heq : (a : ℤ) - (b : ℤ) = (n : ℤ) ^ 2 + 3 := by omega
    rw [heq] at hdiff_mod
    rcases hdiff_mod with h0 | h2 | h6 <;> rcases hsq_mod with h3 | h4 | h7 <;> omega
  have hA_eq : A_nat = {n : ℕ | 0 < n ∧ (n : ZMod 8) ∈ ({1, 3} : Finset (ZMod 8))} := by
    ext n
    have h1 : (n : ZMod 8) = 1 ↔ n % 8 = 1 := by
      rw [show (1 : ZMod 8) = ((1 : ℕ) : ZMod 8) by rfl, ZMod.natCast_eq_natCast_iff']
    have h3 : (n : ZMod 8) = 3 ↔ n % 8 = 3 := by
      rw [show (3 : ZMod 8) = ((3 : ℕ) : ZMod 8) by rfl, ZMod.natCast_eq_natCast_iff']
    change (0 < n ∧ (n % 8 = 1 ∨ n % 8 = 3)) ↔
      (0 < n ∧ (n : ZMod 8) ∈ ({1, 3} : Finset (ZMod 8)))
    rw [Finset.mem_insert, Finset.mem_singleton, h1, h3]
  have hcard : (({1, 3} : Finset (ZMod 8)).card : ℝ) / ((8 : ℕ) : ℝ) = (1 : ℝ) / 4 := by
    have h13 : (1 : ZMod 8) ≠ 3 := by decide
    rw [Finset.card_pair h13]
    norm_num
  have hdens := upperNaturalDensity_periodic_ge 8 (by decide) ({1, 3} : Finset (ZMod 8))
  rw [← hA_eq, hcard] at hdens
  exact hdens.trans (upperNaturalDensity_le_intersectivityMeasure hfree)

end SquareShiftThree

end ForbiddenDifferences
