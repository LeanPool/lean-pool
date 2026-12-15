/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.Erdos36LowerBound.Defs
public import LeanPool.Erdos36LowerBound.Embedding
public import LeanPool.Erdos36LowerBound.Regime1
public import LeanPool.Erdos36LowerBound.Regime2
public import LeanPool.Erdos36LowerBound.Regime3
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# A finite lower bound for Erdős’s minimum-overlap problem

Source: doi:10.5281/zenodo.24859697, url:https://github.com/hhmm-umr/erdos-36-lower-bound/tree/f6e6945ff01d8a3170f05c0c16c5d9737f861df8
Authors: Nakamoto Umaru
Status: verified
Main declarations: `minOverlap_lower_bound`, `Erdos36.erdos_36_lower_liminf`,
  `Erdos36.erdos_36_lower_exists`
Tags: Erdős problems, extremal combinatorics, Chebyshev polynomials, formal certificates
MSC: 05D99, 11B75, 42A05
-/

/-!
## Proof overview

We prove that for every integer $N \ge 1$ and every balanced partition
$A \sqcup B = \{1, \dots, 2N\}$ with $|A| = |B| = N$,
$$\frac{\mathrm{MaxOverlap}(A, B)}{N} \ge \frac{38058}{100000} = 0.380580,$$
whence $\liminf_{N \to \infty} M(N) / N \ge 0.380580$, strictly improving upon
White (2022, $0.379005$), Kim–Pilanci (2026, $0.37912$), and Price (2026, $0.38055470$).

The proof reduces to $\mu_f \ge 0$ by discrete reflection symmetry and partitions
$\mu_f \in [0, 1/2]$ into three contiguous rational regimes:
- **Regime I** ($\mu_f \in [0, 81/25000]$): pure-rational $40 \times 40$ Chebyshev operator
  certificate with Fejér–Riesz sum-of-squares positivity, exact $L^2$-square $B$-completion,
  and strictly diagonally dominant Cholesky remainder (`Erdos36LowerBound.Regime1`).
- **Regime II** ($\mu_f \in [81/25000, 11/50]$): three trigonometric dual-weight certificates
  verified via 36-bit fixed-point Taylor enclosures and a second-order linear envelope
  (`Erdos36LowerBound.Regime2`).
- **Regime III** ($\mu_f \in [11/50, 1/2]$): Moser's variance inequality
  (`Erdos36LowerBound.Regime3`).
-/

@[expose] public section

private lemma partition_lower_bound_nonneg {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) (hmu0 : 0 ≤ Erdos36.muF N A) :
    (38058 : ℝ) / 100000 ≤ (Erdos36.MaxOverlap A B : ℝ) / (N : ℝ) := by
  rcases le_total (Erdos36.muF N A) (81 / 25000) with h1 | h1
  · exact Erdos36.Regime1.regime1_lower_bound hN hdisj hunion hcard hmu0 h1
  · rcases le_total (Erdos36.muF N A) (11 / 50) with h2 | h2
    · exact Erdos36.Regime2.regime2_lower_bound hN hdisj hunion hcard h1 h2
    · exact Erdos36.regime3_lower_bound hN hdisj hunion hcard h2

private lemma partition_lower_bound {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    (38058 : ℝ) / 100000 ≤ (Erdos36.MaxOverlap A B : ℝ) / (N : ℝ) := by
  rcases le_total 0 (Erdos36.muF N A) with hpos | hneg
  · exact partition_lower_bound_nonneg hN hdisj hunion hcard hpos
  · obtain ⟨hdisj', hunion', hcard'⟩ := Erdos36.reflect_partition hdisj hunion hcard
    have hmu' : 0 ≤ Erdos36.muF N (Erdos36.reflectSet N A) := by
      rw [Erdos36.muF_reflect hN hunion]
      linarith
    have hlb := partition_lower_bound_nonneg hN hdisj' hunion' hcard' hmu'
    rwa [Erdos36.maxOverlap_reflect] at hlb

/-- **Finite-$N$ Minimum Overlap Lower Bound**: for every $N \ge 1$,
$M(N) / N \ge 38058 / 100000 = 0.380580$. -/
theorem minOverlap_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    (38058 : ℝ) / 100000 ≤ Erdos36.MinOverlapQuotient N := by
  unfold Erdos36.MinOverlapQuotient
  obtain ⟨A, B, hdisj, hunion, hcard, hEq⟩ := Erdos36.exists_partition_achieving_M N
  rw [← hEq]
  exact partition_lower_bound hN hdisj hunion hcard

namespace Erdos36

/-- **Asymptotic Minimum Overlap Lower Bound**:
$\liminf_{N \to \infty} M(N) / N \ge 38058 / 100000 = 0.380580$. -/
theorem erdos_36_lower_liminf :
    (38058 : ℝ) / 100000 ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient := by
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≥ ·) Erdos36.MinOverlapQuotient := by
    refine Filter.IsCoboundedUnder.of_frequently_le (a := 1) ?_
    refine Filter.Eventually.frequently ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    unfold Erdos36.MinOverlapQuotient
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hMle : (Erdos36.M N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Erdos36.M_le_self N
    exact (div_le_one hNpos).mpr hMle
  refine Filter.le_liminf_of_le hcobdd ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  exact minOverlap_lower_bound N hN

/-- Upstream `FormalConjectures/ErdosProblems/36.lean` lower-bound variant theorem:
witnesses $c = 38058 / 100000 > 0.379005$ with
$c \le \liminf_{N \to \infty} M(N) / N$. -/
theorem erdos_36.variants.lower :
    ∃ (c : ℝ), 0.379005 < c ∧ c ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient ∧
      c = Erdos36.certifiedLowerBound :=
  ⟨(38058 : ℝ) / 100000, by norm_num, erdos_36_lower_liminf, rfl⟩

/-- Explicit witness of strict improvement over Liam Price's $0.38055470$ lower bound. -/
theorem erdos_36_lower_exists :
    ∃ (c : ℝ), 0.38055470 < c ∧ c ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient :=
  ⟨(38058 : ℝ) / 100000, by norm_num, erdos_36_lower_liminf⟩

end Erdos36
