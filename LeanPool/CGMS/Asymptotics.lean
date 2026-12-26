/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.FiniteRamsey.RamseyNumber
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.CGMS.Main.Theorem
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Asymptotic consequences for the diagonal Ramsey numbers

This file packages the diagonal two-colour Ramsey sequence `k ↦ R(k, k)` and its root sequence
`R(k, k) ^ (1/k)`, together with reusable lemmas that turn an eventual bound `R(k, k) ≤ c ^ k` into
the bound `limsup R(k, k) ^ (1/k) ≤ c`. The Lean development adds these sequence and limsup
formulations for the classical bound `c = 4` and the exponential improvement
`c = 4 - 1/2000` of Theorem 1.1 (`ramsey_diagonal_exp_improvement`).

The two off-diagonal corollaries use Lawrence C. Paulson's `Closer_10_1` from the
Archive of Formal Proofs. His variant of Theorem 10.1 has an additive `+3` in the exponent.
The Lean corollaries discharge the Isabelle size conditions on a fixed range of clique sizes
and, more generally, uniformly for the density bounded away from zero.

## Main declarations

* `CGMS.rootSequence`: the `n`th-root sequence `n ↦ a n ^ (1/n)` of a real sequence `a`.
* `CGMS.diagonalRamseyRootSequence`: the root sequence `k ↦ R(k, k) ^ (1/k)`.
* `CGMS.limsup_diagonalRamseyRootSequence_le_of_eventually_le_pow`: an eventual bound
  `R(k, k) ≤ c ^ k` gives `limsup R(k, k) ^ (1/k) ≤ c`.
* `CGMS.limsup_diagonalRamseyRootSequence_le_four`: the classical bound `limsup ≤ 4`.
* `CGMS.limsup_diagonalRamseyRootSequence_le_cgms`: `limsup R(k, k) ^ (1/k) ≤ 4 - 1/2000`.
* `CGMS.ramseyNumber_le_exp_closer`: Paulson's bound eventually in `k` for `k/100 < l`
  and `4 l ≤ k`.
* `CGMS.ramseyNumber_le_exp_closer_of_ge`: Paulson's bound eventually in `l` for
  `γ₀ ≤ l/(k+l) ≤ 1/5` at a fixed `γ₀ > 0`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
* [Paulson, the Isabelle theory `Closer_To_Diagonal`](
  https://isa-afp.org/browser_info/current/AFP/Diagonal_Ramsey/Closer_To_Diagonal.html)
-/

public section

/-!
### Root-sequence asymptotics

Reusable lemmas for sequences of the form `a n ^ (1 / n)`, stated over `ℝ`.
These are intentionally independent of Ramsey theory so that later asymptotic
bounds can reuse them directly.
-/

section RootSequence

namespace CGMS

open Filter
open scoped Topology

/-- The real `n`th-root sequence associated to `a`. At `n = 0` this uses
mathlib's `rpow` convention; all asymptotic lemmas below work eventually on
positive indices. -/
@[expose] noncomputable def rootSequence (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (a n) ^ ((n : ℝ)⁻¹)

/-- The `n`th-root sequence of `m ↦ c ^ m` is `c` at every positive index `n`. -/
@[simp]
theorem rootSequence_pow {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : n ≠ 0) :
    rootSequence (fun m : ℕ => c ^ m) n = c := by
  simp only [rootSequence]
  exact Real.pow_rpow_inv_natCast hc hn

/-- Taking positive-index roots preserves a lower exponential bound. -/
theorem le_rootSequence_of_pow_le {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {n : ℕ} (hn : n ≠ 0) (hpow : c ^ n ≤ a n) :
    c ≤ rootSequence a n := by
  rw [← rootSequence_pow hc hn]
  unfold rootSequence
  exact Real.rpow_le_rpow (pow_nonneg hc n) hpow (by positivity)

/-- Taking positive-index roots preserves an upper exponential bound. -/
theorem rootSequence_le_of_le_pow {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {n : ℕ} (hn : n ≠ 0) (ha : 0 ≤ a n) (hpow : a n ≤ c ^ n) :
    rootSequence a n ≤ c := by
  rw [← rootSequence_pow hc hn]
  unfold rootSequence
  exact Real.rpow_le_rpow ha hpow (by positivity)

/-- Taking positive-index roots preserves an eventual comparison between
nonnegative sequences. -/
theorem eventually_rootSequence_le_of_eventually_le
    {a b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    (hab : ∀ᶠ n in atTop, b n ≤ a n) :
    ∀ᶠ n in atTop, rootSequence b n ≤ rootSequence a n := by
  filter_upwards [hb, hab, eventually_ge_atTop 1] with n hbn hba hn
  unfold rootSequence
  exact Real.rpow_le_rpow hbn hba (by positivity)

/-- An eventual upper exponential bound gives an upper bound on the limsup of
an associated root sequence. -/
theorem limsup_rootSequence_le_of_eventually_le_pow {a : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hcob : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) (rootSequence a))
    (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (hpow : ∀ᶠ n in atTop, a n ≤ c ^ n) :
    limsup (rootSequence a) atTop ≤ c := by
  apply Filter.limsup_le_of_le hcob
  filter_upwards [ha, hpow, eventually_ge_atTop 1] with n hnNonneg hnPow hn
  exact rootSequence_le_of_le_pow hc (Nat.ne_of_gt hn) hnNonneg hnPow

end CGMS

end RootSequence

/-!
### Diagonal Ramsey asymptotics

This file packages the diagonal two-colour Ramsey sequence `k ↦ R(k, k)`, its root sequence
`R(k, k)^(1/k)`, and the elementary facts needed to turn an eventual bound `R(k, k) ≤ c^k` into
`limsup R(k, k)^(1/k) ≤ c`.
-/

section Diagonal

namespace CGMS

open SimpleGraph

open Filter

/-- The diagonal Ramsey sequence `k ↦ R(k,k)`, coerced to `ℝ`. -/
@[expose] noncomputable def diagonalRamseySequence (k : ℕ) : ℝ :=
  ramseyNumber ![k, k]

/-- The associated root sequence `R(k,k)^(1/k)`. -/
@[expose] noncomputable def diagonalRamseyRootSequence (k : ℕ) : ℝ :=
  rootSequence diagonalRamseySequence k

/-- `diagonalRamseySequence k` is `R(k, k)`, by definition. -/
@[simp]
theorem diagonalRamseySequence_apply (k : ℕ) :
    diagonalRamseySequence k = ramseyNumber ![k, k] :=
  rfl

/-- `diagonalRamseyRootSequence k` is `R(k, k) ^ (1/k)`, by definition. -/
@[simp]
theorem diagonalRamseyRootSequence_apply (k : ℕ) :
    diagonalRamseyRootSequence k =
      ((ramseyNumber ![k, k] : ℝ) ^ ((k : ℝ)⁻¹)) :=
  rfl

/-- The Erdős–Szekeres binomial upper bound `R(k, k) ≤ C(2k - 2, k - 1)`, coerced to `ℝ`. -/
theorem diagonalRamseySequence_le_choose (k : ℕ) :
    diagonalRamseySequence k ≤ ((2 * k - 2).choose (k - 1) : ℝ) := by
  rw [diagonalRamseySequence_apply]
  have h := ramseyNumber_le_binomialBound k k
  rw [ramseyBinomialBound, Combinatorics.Ramsey.binomialBound, ← two_mul] at h
  exact_mod_cast h

/-- A coarse pointwise upper bound sufficient for the classical asymptotic
upper estimate. -/
theorem ramseyNumber_diagonal_le_four_pow (k : ℕ) :
    ramseyNumber ![k, k] ≤ 4 ^ k := by
  calc
    ramseyNumber ![k, k]
        ≤ (2 * k - 2).choose (k - 1) := by
          have h := ramseyNumber_le_binomialBound k k
          rwa [ramseyBinomialBound, Combinatorics.Ramsey.binomialBound, ← two_mul] at h
    _ ≤ 2 ^ (2 * k - 2) := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ (2 * k) := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)
    _ = 4 ^ k := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, pow_mul]

/-- Real-valued form of the pointwise `4^k` diagonal Ramsey upper bound. -/
theorem diagonalRamseySequence_le_four_pow (k : ℕ) :
    diagonalRamseySequence k ≤ (4 : ℝ) ^ k := by
  rw [diagonalRamseySequence_apply]
  exact_mod_cast ramseyNumber_diagonal_le_four_pow k

/-- The diagonal Ramsey root sequence is eventually bounded above by `4`. -/
theorem eventually_diagonalRamseyRootSequence_le_four :
    ∀ᶠ k : ℕ in atTop, diagonalRamseyRootSequence k ≤ 4 := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hnonneg : 0 ≤ diagonalRamseySequence k := by
    rw [diagonalRamseySequence_apply]
    exact_mod_cast Nat.zero_le (ramseyNumber ![k, k])
  simpa [diagonalRamseyRootSequence] using
    rootSequence_le_of_le_pow (a := diagonalRamseySequence)
      (c := (4 : ℝ)) (by norm_num) hk0 hnonneg (diagonalRamseySequence_le_four_pow k)

/-- The diagonal Ramsey root sequence is pointwise nonnegative. -/
theorem diagonalRamseyRootSequence_nonneg (k : ℕ) :
    0 ≤ diagonalRamseyRootSequence k := by
  unfold diagonalRamseyRootSequence rootSequence diagonalRamseySequence
  positivity

/-- Coboundedness required by real-valued `limsup`. -/
theorem diagonalRamseyRootSequence_isCoboundedUnder_le :
    (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) diagonalRamseyRootSequence := by
  have hbounded :
      (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) diagonalRamseyRootSequence :=
    Filter.isBoundedUnder_of_eventually_ge <|
      Eventually.of_forall diagonalRamseyRootSequence_nonneg
  exact hbounded.isCoboundedUnder_le

/-- Any eventual exponential upper bound for the diagonal Ramsey numbers gives
an immediate upper bound on the limsup of the diagonal root sequence. -/
theorem limsup_diagonalRamseyRootSequence_le_of_eventually_le_pow {c : ℝ}
    (hc : 0 ≤ c)
    (hpow : ∀ᶠ k in atTop, diagonalRamseySequence k ≤ c ^ k) :
    limsup diagonalRamseyRootSequence atTop ≤ c := by
  have hnonneg : ∀ᶠ k in atTop, 0 ≤ diagonalRamseySequence k := by
    filter_upwards [] with k
    rw [diagonalRamseySequence_apply]
    exact_mod_cast Nat.zero_le (ramseyNumber ![k, k])
  exact limsup_rootSequence_le_of_eventually_le_pow
      (a := diagonalRamseySequence) hc
      diagonalRamseyRootSequence_isCoboundedUnder_le hnonneg hpow

/-- The classical asymptotic upper bound `limsup_k R(k,k)^(1/k) ≤ 4`, from the Erdős–Szekeres
binomial bound. -/
theorem limsup_diagonalRamseyRootSequence_le_four :
    limsup diagonalRamseyRootSequence atTop ≤ 4 := by
  apply limsup_diagonalRamseyRootSequence_le_of_eventually_le_pow (c := (4 : ℝ)) (by norm_num)
  exact Eventually.of_forall diagonalRamseySequence_le_four_pow

end CGMS

end Diagonal

/-!
### Standard corollaries of existing results

Short corollaries that combine results already in the library.
-/

section StandardCorollaries

namespace CGMS

open SimpleGraph

open Filter Topology

/-! ### 1. The CGMS limsup bound -/

/-- **`limsup R(k,k)^(1/k) ≤ 4 - 1/2000`**, from `ramsey_diagonal_exp_improvement`. -/
theorem limsup_diagonalRamseyRootSequence_le_cgms :
    limsup diagonalRamseyRootSequence atTop ≤ 4 - 1 / 2000 := by
  apply limsup_diagonalRamseyRootSequence_le_of_eventually_le_pow (by norm_num)
  obtain ⟨N, hN⟩ := ramsey_diagonal_exp_improvement
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [diagonalRamseySequence_apply]
  exact hN k hk

/-! ### 2. Corollaries of Paulson's close-to-diagonal bound -/

/-- **Fixed-range corollary of Paulson's `Closer_10_1`.** For all sufficiently large `k` and all
`l` with `k/100 < l` and `4 l ≤ k`, the bound is
`R(k,l) ≤ exp(-(l/(k+l))/40 · k + 3) · C(k+l, l)`. -/
theorem ramseyNumber_le_exp_closer : ∃ K0 : ℕ, ∀ k l : ℕ, K0 ≤ k → (k : ℝ) / 100 < l → 4 * l ≤ k →
    (ramseyNumber ![k, l] : ℝ) ≤
      Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 40) * k + 3) * ((k + l).choose l : ℝ) := by
  obtain ⟨K0, hK⟩ := closer101_of
  refine ⟨max K0 1, fun k l hk hl hl4 => ?_⟩
  obtain ⟨hk0, hk1⟩ := max_le_iff.1 hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlpos : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
  have hγpos : 0 < (l : ℝ) / ((k : ℝ) + l) := by positivity
  have hγ15 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5 := by
    have : 4 * (l : ℝ) ≤ k := by exact_mod_cast hl4
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h := closer101_unconditional l k basisHalf hγpos hγ15 (by rw [basisHalf_p0Min]; norm_num)
  have hok : okFun101 basisHalf ((l : ℝ) / ((k : ℝ) + l)) k = 3 := by
    unfold okFun101
    have hceil : Nat.ceil (((l : ℝ) / ((k : ℝ) + l)) / (1 - (l : ℝ) / ((k : ℝ) + l)) * k) = l := by
      have h3 : 1 - (l : ℝ) / ((k : ℝ) + l) = k / ((k : ℝ) + l) := by
        field_simp
        ring
      refine (congrArg Nat.ceil (?_ : _ = (l : ℝ))).trans (Nat.ceil_natCast _)
      rw [h3]
      field_simp
    rw [hceil, ite_eq_left (hK k l hk0 hl hl4)]
  rwa [hok] at h

/-- **Uniform-density corollary of Paulson's `Closer_10_1`.** For every `γ₀ > 0` there is `L`
such that for all `l ≥ L` and all `k` with `γ₀ ≤ γ ≤ 1/5` and `γ = l/(k+l)`,
the bound is `R(k,l) ≤ exp(-γk/40 + 3) · C(k+l,l)`. -/
theorem ramseyNumber_le_exp_closer_of_ge {γ₀ : ℝ} (hγ₀ : 0 < γ₀) : ∃ L : ℕ, ∀ k l : ℕ, L ≤ l →
    γ₀ ≤ (l : ℝ) / ((k : ℝ) + l) → (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5 →
    (ramseyNumber ![k, l] : ℝ) ≤
      Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 40) * k + 3) * ((k + l).choose l : ℝ) := by
  obtain ⟨L, hL⟩ := closer101_of_ge hγ₀
  refine ⟨max L 1, fun k l hl hγ hγ15 => ?_⟩
  obtain ⟨hlL, hl1⟩ := max_le_iff.1 hl
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
  have hγpos : 0 < (l : ℝ) / ((k : ℝ) + l) := hγ₀.trans_le hγ
  have hkpos : (0 : ℝ) < k := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hγ15; linarith
  have h := closer101_unconditional l k basisHalf hγpos hγ15 (by rw [basisHalf_p0Min]; norm_num)
  have hok : okFun101 basisHalf ((l : ℝ) / ((k : ℝ) + l)) k = 3 := by
    unfold okFun101
    have hceil : Nat.ceil (((l : ℝ) / ((k : ℝ) + l)) / (1 - (l : ℝ) / ((k : ℝ) + l)) * k) = l := by
      have h3 : 1 - (l : ℝ) / ((k : ℝ) + l) = k / ((k : ℝ) + l) := by
        field_simp
        ring
      refine (congrArg Nat.ceil (?_ : _ = (l : ℝ))).trans (Nat.ceil_natCast _)
      rw [h3]
      field_simp
    rw [hceil, ite_eq_left (hL k l hlL hγ hγ15)]
  rwa [hok] at h

end CGMS

end StandardCorollaries
