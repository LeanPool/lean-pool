/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Positivity

/-! # Uniformizing finitely many weighted power bounds

Source: manuscript §2.4, lines 269–280; PROOF_ROUTE Section 2, items 4–5.
The parameter and input radii, constants and exponents may initially depend on the corner.
The common bounds retain the supplied functions, including their parameter dependence.
-/

@[expose] public section

noncomputable section
open Set
namespace Hilbert16

/-- Finitely many local weighted bounds admit common positive radii and a common exponent.

Source: §2.4, finite uniformity step after regular section transport.
Proof: take finite minima of parameter radii, input radii and exponents and a finite maximum
of constants. Halve the input minimum after intersecting with `(0,epsilon)` and `(0,1)`;
halve the exponent minimum after intersecting with `(0,1)`. On this input interval,
`t^eta_i ≤ t^eta` because `eta ≤ eta_i`. The closed parameter ball inclusions and
transitivity of the two inequalities give the common estimate. No regularity or sign
assumption on the bounded function is needed. The index type is nonempty, as is the
host's corner set even in its smallest case.
-/
theorem finiteWeightedBounds {ι Q : Type*} [Finite ι] [Nonempty ι]
    [PseudoMetricSpace Q] (q : Q) (radius epsilon : ℝ)
    (hradius : 0 < radius) (hepsilon : 0 < epsilon)
    (r₀ t₀ C₀ eta₀ : ι → ℝ) (weight : ι → Q → ℝ → ℝ)
    (hpos : ∀ i, 0 < r₀ i ∧ 0 < t₀ i ∧ 0 < C₀ i ∧ 0 < eta₀ i)
    (hbound : ∀ i, ∀ p ∈ Metric.closedBall q (r₀ i), ∀ t ∈ Ioo 0 (t₀ i),
      weight i p t ≤ C₀ i * t ^ eta₀ i) :
    ∃ r tStar C eta : ℝ,
      0 < r ∧ r ≤ radius ∧ (∀ i, r ≤ r₀ i) ∧
      0 < tStar ∧ tStar < epsilon ∧ tStar < 1 ∧ (∀ i, tStar ≤ t₀ i) ∧
      0 < C ∧ 0 < eta ∧ eta < 1 ∧ (∀ i, eta ≤ eta₀ i) ∧
      ∀ i, ∀ p ∈ Metric.closedBall q r, ∀ t ∈ Ioo 0 tStar,
        weight i p t ≤ C * t ^ eta := by
  classical
  let := Fintype.ofFinite ι
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let rmin := Finset.univ.inf' hne r₀
  let tmin := Finset.univ.inf' hne t₀
  let emin := Finset.univ.inf' hne eta₀
  let C := Finset.univ.sup' hne C₀
  have hrmin : 0 < rmin := by
    simpa only [rmin, Finset.lt_inf'_iff, Finset.mem_univ, true_implies] using
      fun i ↦ (hpos i).1
  have htmin : 0 < tmin := by
    simpa only [tmin, Finset.lt_inf'_iff, Finset.mem_univ, true_implies] using
      fun i ↦ (hpos i).2.1
  have hemin : 0 < emin := by
    simpa only [emin, Finset.lt_inf'_iff, Finset.mem_univ, true_implies] using
      fun i ↦ (hpos i).2.2.2
  have hrle (i : ι) : rmin ≤ r₀ i := Finset.inf'_le _ (Finset.mem_univ i)
  have htle (i : ι) : tmin ≤ t₀ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hele (i : ι) : emin ≤ eta₀ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hCle (i : ι) : C₀ i ≤ C := Finset.le_sup' _ (Finset.mem_univ i)
  have hC : 0 < C := (hpos (Classical.arbitrary ι)).2.2.1.trans_le (hCle _)
  let r := min radius rmin
  let tStar := min epsilon (min 1 tmin) / 2
  let eta := min 1 emin / 2
  have htbase : 0 < min epsilon (min 1 tmin) := by positivity
  have hebase : 0 < min 1 emin := by positivity
  have htlt : tStar < min epsilon (min 1 tmin) := half_lt_self htbase
  have helt : eta < min 1 emin := half_lt_self hebase
  have htr : ∀ i, r ≤ r₀ i := fun i ↦ (min_le_right _ _).trans (hrle i)
  have htt : ∀ i, tStar ≤ t₀ i := fun i ↦
    htlt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (htle i)))
  have het : ∀ i, eta ≤ eta₀ i := fun i ↦
    helt.le.trans ((min_le_right _ _).trans (hele i))
  have htone : tStar < 1 :=
    htlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨r, tStar, C, eta, lt_min hradius hrmin, min_le_left _ _, htr,
    half_pos htbase, htlt.trans_le (min_le_left _ _), htone, htt, hC,
    half_pos hebase, helt.trans_le (min_le_left _ _), het, ?_⟩
  intro i p hp t ht
  calc
    weight i p t ≤ C₀ i * t ^ eta₀ i :=
      hbound i p (Metric.closedBall_subset_closedBall (htr i) hp) t
        ⟨ht.1, ht.2.trans_le (htt i)⟩
    _ ≤ C₀ i * t ^ eta := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans htone).le (het i))
      (hpos i).2.2.1.le
    _ ≤ C * t ^ eta := mul_le_mul_of_nonneg_right (hCle i) (Real.rpow_nonneg ht.1.le _)

end Hilbert16
