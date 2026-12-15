/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib at the initial release.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/Analytic/FareyArcs/Basic.lean
-/

public import LeanPool.ForbiddenDifferences.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Farey Major/Minor Arc Dissection and Linear Exponential Sum Bounds

This module develops the Farey major/minor arc dissection of $[0, 1)$ together with the
basic spacing, disjointness, Dirichlet rational-approximation, and linear exponential-sum
bounds built on `PaperLib.NumberTheory.Analytic.FareyArcs.Defs`:

- Individual Farey major arcs `CircleMethod.majorArc`, major-arc unions
  `CircleMethod.majorArcUnion`, and minor-arc complements `CircleMethod.minorArcs`, together
  with interval characterizations (`CircleMethod.majorArc_eq_Icc`,
  `CircleMethod.majorArc_one_one_eq_union`), measurability, partitioning of $[0, 1)$, and
  non-vacuity witnesses (`CircleMethod.zero_mem_majorArcUnion`,
  `CircleMethod.half_mem_minorArcs_one`).
- Farey spacing (`CircleMethod.inv_mul_le_distInt_div_sub_div`), pairwise disjointness of
  reduced major arcs (`CircleMethod.disjoint_majorArc`), and Dirichlet rational approximation
  on minor arcs (`CircleMethod.exists_rat_approx_of_mem_minorArcs`).
- Linear geometric and logarithmic exponential-sum bounds
  (`CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one`,
  `CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap`,
  `CircleMethod.norm_sum_Icc_log_mul_stdExp_le`).

## Main declarations

- `CircleMethod.majorArc`, `CircleMethod.majorArcUnion`, `CircleMethod.minorArcs`: individual
  Farey major arcs, reduced major-arc unions, and minor-arc complements in $[0, 1)$.
- `CircleMethod.majorArc_eq_Icc`, `CircleMethod.majorArc_one_one_eq_union`: explicit interval
  descriptions of interior and wrap-around major arcs.
- `CircleMethod.zero_mem_majorArcUnion`, `CircleMethod.half_mem_minorArcs_one`: non-vacuity
  witnesses for major and minor arcs.
- `CircleMethod.inv_mul_le_distInt_div_sub_div`, `CircleMethod.disjoint_majorArc`,
  `CircleMethod.exists_rat_approx_of_mem_minorArcs`: Farey spacing, major-arc disjointness,
  and Dirichlet rational approximation on minor arcs.
- `CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one`,
  `CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap`,
  `CircleMethod.norm_sum_Icc_log_mul_stdExp_le`: linear geometric-progression and logarithmic
  partial-summation exponential-sum bounds.
-/

public section

namespace CircleMethod

/-! ### Farey major and minor arcs -/

/-- Individual Farey major arc $\mathfrak{M}(q, a; K) = \{\alpha \in [0, 1) :
\|\alpha - a/q\| \le (q K)^{-1}\}$. -/
def majorArc (q a : ℕ) (K : ℝ) : Set ℝ :=
  {α : ℝ | α ∈ Set.Ico (0 : ℝ) 1 ∧ Real.distInt (α - (a : ℝ) / q) ≤ 1 / ((q : ℝ) * K)}

/-- Definitional equality for `CircleMethod.majorArc`. -/
theorem majorArc_def (q a : ℕ) (K : ℝ) :
    majorArc q a K =
      {α : ℝ | α ∈ Set.Ico (0 : ℝ) 1 ∧ Real.distInt (α - (a : ℝ) / q) ≤ 1 / ((q : ℝ) * K)} := by
  rfl

/-- Membership characterization for an individual Farey major arc `CircleMethod.majorArc`. -/
@[simp, grind =]
theorem mem_majorArc_iff {q a : ℕ} {K α : ℝ} :
    α ∈ majorArc q a K ↔
      α ∈ Set.Ico 0 1 ∧ Real.distInt (α - (a : ℝ) / q) ≤ 1 / ((q : ℝ) * K) := by rfl

/-- Every individual major arc lies in $[0, 1)$. -/
theorem majorArc_subset_Ico (q a : ℕ) (K : ℝ) : majorArc q a K ⊆ Set.Ico 0 1 := fun _ h ↦ h.1

/-- Measurability of each individual major arc `CircleMethod.majorArc`. -/
theorem measurableSet_majorArc (q a : ℕ) (K : ℝ) : MeasurableSet (majorArc q a K) := by
  have hcont : Continuous fun α : ℝ ↦ Real.distInt (α - (a : ℝ) / q) := by fun_prop
  exact measurableSet_Ico.inter (hcont.measurable measurableSet_Iic)

/-- For $q \ge 2$, $1 \le a < q$, and $K \ge 2$, the major arc $\mathfrak{M}(q, a; K)$ is the
closed interval $[a/q - (q K)^{-1}, a/q + (q K)^{-1}]$ inside $(0, 1)$. -/
theorem majorArc_eq_Icc {q a : ℕ} {K : ℝ} (hq : 2 ≤ q) (ha : 1 ≤ a) (haq : a < q)
    (hK : 2 ≤ K) :
    majorArc q a K =
      Set.Icc ((a : ℝ) / q - 1 / ((q : ℝ) * K)) ((a : ℝ) / q + 1 / ((q : ℝ) * K)) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hrad_le : 1 / ((q : ℝ) * K) ≤ 1 / (2 * (q : ℝ)) :=
    (one_div_le_one_div (by positivity) (by positivity)).mpr (by nlinarith)
  have ha1 : (1 : ℝ) / q ≤ (a : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha) hq_pos.le
  have ha2 : (a : ℝ) / q ≤ 1 - 1 / (q : ℝ) := by
    have hleR : (a : ℝ) + 1 ≤ q := by exact_mod_cast (show a + 1 ≤ q from haq)
    rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hq_pos.le
  have h1q : 1 / (2 * (q : ℝ)) < 1 / (q : ℝ) :=
    (one_div_lt_one_div (mul_pos two_pos hq_pos) hq_pos).mpr (by linarith)
  ext α
  rw [mem_majorArc_iff, Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hα0, hα1⟩, hdist⟩
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (α - (a : ℝ) / q)
    rw [hm] at hdist
    have habs := abs_le.mp (hdist.trans hrad_le)
    have hm0 : m = 0 := by
      by_contra hm_ne
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · linarith [show (m : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hlt]
      · linarith [show (1 : ℝ) ≤ m by exact_mod_cast hgt]
    subst hm0
    simp only [Int.cast_zero, sub_zero, abs_le] at hdist
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨by linarith, by linarith⟩, (Real.distInt_le_abs_sub_int _ 0).trans ?_⟩
    rw [Int.cast_zero, sub_zero, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- For $K > 2$, the major arc $\mathfrak{M}(1, 1; K)$ around $1 \equiv 0 \pmod 1$ splits in
$[0, 1)$ into $[0, K^{-1}] \cup [1 - K^{-1}, 1)$. -/
theorem majorArc_one_one_eq_union {K : ℝ} (hK : 2 < K) :
    majorArc 1 1 K = Set.Icc 0 (1 / K) ∪ Set.Ico (1 - 1 / K) 1 := by
  have hK_half : 1 / K < 1 / 2 := (one_div_lt_one_div (by linarith) two_pos).mpr hK
  ext α
  rw [mem_majorArc_iff, Set.mem_Ico, Set.mem_union, Set.mem_Icc, Set.mem_Ico]
  simp only [Nat.cast_one, div_one, one_mul]
  constructor
  · rintro ⟨⟨hα0, hα1⟩, hdist⟩
    rw [Real.distInt_sub_one α] at hdist
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq α
    rw [hm] at hdist
    have hlt := abs_lt.mp (hdist.trans_lt hK_half)
    have hm01 : m = 0 ∨ m = 1 := by
      have h1 : (0 : ℤ) ≤ m := by
        by_contra! hc
        linarith [show (m : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hc]
      have h2 : m ≤ 1 := by
        by_contra! hc
        linarith [show (2 : ℝ) ≤ m by exact_mod_cast hc]
      omega
    rcases hm01 with rfl | rfl
    · simp only [Int.cast_zero, sub_zero, abs_of_nonneg hα0] at hdist
      exact Or.inl ⟨hα0, hdist⟩
    · rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith)] at hdist
      exact Or.inr ⟨by linarith, hα1⟩
  · rintro (⟨hα0, hαK⟩ | ⟨hαK, hα1⟩)
    · refine ⟨⟨hα0, by linarith⟩, ?_⟩
      rw [Real.distInt_sub_one α]
      refine (Real.distInt_le_abs_sub_int α 0).trans ?_
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hα0]
      exact hαK
    · refine ⟨⟨by linarith, hα1⟩, (Real.distInt_le_abs_sub_int (α - 1) 0).trans ?_⟩
      rw [Int.cast_zero, sub_zero, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith

/-- Union $\mathfrak{M}(Q, K) = \bigcup_{1 \le q \le Q} \bigcup_{\gcd(a, q) = 1}
\mathfrak{M}(q, a; K)$ of reduced Farey major arcs up to denominator $Q$. -/
def majorArcUnion (Q : ℕ) (K : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), majorArc q a K

/-- Definitional equality for `CircleMethod.majorArcUnion`. -/
theorem majorArcUnion_def (Q : ℕ) (K : ℝ) :
    majorArcUnion Q K =
      ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        majorArc q a K := by rfl

/-- Membership characterization for `CircleMethod.majorArcUnion`. -/
theorem mem_majorArcUnion_iff {Q : ℕ} {K α : ℝ} :
    α ∈ majorArcUnion Q K ↔
      ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.Icc 1 q, Nat.Coprime a q ∧ α ∈ majorArc q a K := by
  simp only [majorArcUnion_def, Set.mem_iUnion, Finset.mem_filter, exists_prop]
  exact ⟨fun ⟨q, hq, a, ⟨ha, hcop⟩, hα⟩ ↦ ⟨q, hq, a, ha, hcop, hα⟩,
    fun ⟨q, hq, a, ha, hcop, hα⟩ ↦ ⟨q, hq, a, ⟨ha, hcop⟩, hα⟩⟩

/-- The major-arc union lies in $[0, 1)$. -/
theorem majorArcUnion_subset_Ico (Q : ℕ) (K : ℝ) : majorArcUnion Q K ⊆ Set.Ico 0 1 := by
  intro α hα
  rcases mem_majorArcUnion_iff.mp hα with ⟨q, _, a, _, _, hmem⟩
  exact majorArc_subset_Ico q a K hmem

/-- Inclusion of an individual reduced major arc into `CircleMethod.majorArcUnion`. -/
theorem subset_majorArcUnion {Q q a : ℕ} {K : ℝ} (hq : q ∈ Finset.Icc 1 Q)
    (ha : a ∈ Finset.Icc 1 q) (hcop : Nat.Coprime a q) :
    majorArc q a K ⊆ majorArcUnion Q K :=
  fun _ hα ↦ mem_majorArcUnion_iff.mpr ⟨q, hq, a, ha, hcop, hα⟩

/-- Measurability of `CircleMethod.majorArcUnion`. -/
theorem measurableSet_majorArcUnion (Q : ℕ) (K : ℝ) : MeasurableSet (majorArcUnion Q K) :=
  Finset.measurableSet_biUnion _ fun q _ ↦
    Finset.measurableSet_biUnion _ fun a _ ↦ measurableSet_majorArc q a K

/-- Minor-arc complement $\mathfrak{m}(Q, K) = [0, 1) \setminus \mathfrak{M}(Q, K)$. -/
def minorArcs (Q : ℕ) (K : ℝ) : Set ℝ :=
  Set.Ico 0 1 \ majorArcUnion Q K

/-- Definitional equality for `CircleMethod.minorArcs`. -/
theorem minorArcs_def (Q : ℕ) (K : ℝ) : minorArcs Q K = Set.Ico 0 1 \ majorArcUnion Q K := by rfl

/-- Membership characterization for the minor-arc complement `CircleMethod.minorArcs`. -/
@[simp, grind =]
theorem mem_minorArcs_iff {Q : ℕ} {K α : ℝ} :
    α ∈ minorArcs Q K ↔ α ∈ Set.Ico 0 1 ∧ α ∉ majorArcUnion Q K := by rfl

/-- Minor arcs form a subset of $[0, 1)$. -/
theorem minorArcs_subset_Ico (Q : ℕ) (K : ℝ) : minorArcs Q K ⊆ Set.Ico 0 1 := Set.sdiff_subset

/-- Major and minor arcs are disjoint. -/
theorem disjoint_majorArcUnion_minorArcs (Q : ℕ) (K : ℝ) :
    Disjoint (majorArcUnion Q K) (minorArcs Q K) := disjoint_sdiff_self_right

/-- Major and minor arcs partition $[0, 1)$. -/
theorem majorArcUnion_union_minorArcs (Q : ℕ) (K : ℝ) :
    majorArcUnion Q K ∪ minorArcs Q K = Set.Ico 0 1 :=
  Set.union_sdiff_cancel' (fun _ h ↦ h) (majorArcUnion_subset_Ico Q K)

/-- Measurability of `CircleMethod.minorArcs`. -/
theorem measurableSet_minorArcs (Q : ℕ) (K : ℝ) : MeasurableSet (minorArcs Q K) :=
  measurableSet_Ico.diff (measurableSet_majorArcUnion Q K)

/-- Non-vacuity witness: $0 \in \mathfrak{M}(Q, K)$ whenever $Q \ge 1$ and $K > 0$. -/
theorem zero_mem_majorArcUnion {Q : ℕ} (hQ : 1 ≤ Q) {K : ℝ} (hK : 0 < K) :
    (0 : ℝ) ∈ majorArcUnion Q K := by
  refine subset_majorArcUnion (Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩)
    (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) (Nat.coprime_one_left 1) ?_
  rw [mem_majorArc_iff]
  refine ⟨⟨le_rfl, zero_lt_one⟩, ?_⟩
  simp only [Nat.cast_one, div_one, zero_sub, Real.distInt_neg, Real.distInt_one, one_mul]
  exact (one_div_pos.mpr hK).le

/-- Non-vacuity witness: $1/2 \in \mathfrak{m}(1, K)$ whenever $K > 2$. -/
theorem half_mem_minorArcs_one {K : ℝ} (hK : 2 < K) : (1 / 2 : ℝ) ∈ minorArcs 1 K := by
  rw [mem_minorArcs_iff]
  refine ⟨by norm_num, ?_⟩
  rw [mem_majorArcUnion_iff]
  rintro ⟨q, hq, a, ha, _, hmem⟩
  rw [Finset.mem_Icc] at hq ha
  obtain rfl : q = 1 := le_antisymm hq.2 hq.1
  obtain rfl : a = 1 := le_antisymm ha.2 ha.1
  rw [mem_majorArc_iff] at hmem
  have hdist : Real.distInt ((1 / 2 : ℝ) - (1 : ℕ) / (1 : ℕ)) = 1 / 2 := by
    simp only [Nat.cast_one, div_one]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring, Real.distInt_neg, Real.distInt_def]
    have hr : round (1 / 2 : ℝ) = 1 := by simp [one_div, round_two_inv]
    rw [hr]
    norm_num
  have hlt : 1 / ((1 : ℕ) * K) < 1 / 2 := by
    simp only [Nat.cast_one, one_mul]
    exact (one_div_lt_one_div (by linarith) two_pos).mpr hK
  linarith [hmem.2]

/-! ### Farey spacing, major-arc disjointness, and minor-arc Dirichlet approximation -/

/-- Distinct reduced fractions $a/q$ and $a'/q'$ in $(0, 1]$ satisfy the Farey spacing bound
$\|a/q - a'/q'\| \ge (q q')^{-1}$. -/
theorem inv_mul_le_distInt_div_sub_div {q q' a a' : ℕ}
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (ha : 1 ≤ a) (haq : a ≤ q)
    (ha' : 1 ≤ a') (ha'q' : a' ≤ q')
    (hcop : Nat.Coprime a q) (hcop' : Nat.Coprime a' q')
    (hne : (q, a) ≠ (q', a')) :
    1 / ((q : ℝ) * q') ≤ Real.distInt ((a : ℝ) / q - (a' : ℝ) / q') := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'
  have hqq'_pos : (0 : ℝ) < (q : ℝ) * q' := mul_pos hq_pos hq'_pos
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((a : ℝ) / q - (a' : ℝ) / q')
  rw [hm]
  set N : ℤ := (a : ℤ) * q' - (a' : ℤ) * q - m * q * q'
  have hfrac : (a : ℝ) / q - (a' : ℝ) / q' - m = (N : ℝ) / ((q : ℝ) * q') := by
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hq'_ne : (q' : ℝ) ≠ 0 := hq'_pos.ne'
    dsimp [N]
    field_simp
    push_cast
    ring
  rw [hfrac, abs_div, abs_of_pos hqq'_pos]
  refine div_le_div_of_nonneg_right ?_ hqq'_pos.le
  have hN_ne : N ≠ 0 := by
    intro hN0
    have heq : (a : ℤ) * q' - (a' : ℤ) * q = m * q * q' := by dsimp [N] at hN0; linarith
    have hq_dvd : q ∣ q' := by
      have hdvdZ : (q : ℤ) ∣ ((a * q' : ℕ) : ℤ) := ⟨(a' : ℤ) + m * q', by push_cast; linarith⟩
      exact hcop.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp hdvdZ)
    have hq'_dvd : q' ∣ q := by
      have hdvdZ : (q' : ℤ) ∣ ((a' * q : ℕ) : ℤ) := ⟨(a : ℤ) - m * q, by push_cast; linarith⟩
      exact hcop'.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp hdvdZ)
    obtain rfl : q = q' := Nat.dvd_antisymm hq_dvd hq'_dvd
    have hqZ_ne : (q : ℤ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hdiff : (a : ℤ) - a' = m * q := mul_right_cancel₀ hqZ_ne (by linarith)
    have habs_lt : |(a : ℤ) - a'| < q := by
      rw [abs_lt]
      exact ⟨by linarith [show (1 : ℤ) ≤ a by exact_mod_cast ha,
          show (a' : ℤ) ≤ q by exact_mod_cast ha'q'],
        by linarith [show (a : ℤ) ≤ q by exact_mod_cast haq,
          show (1 : ℤ) ≤ a' by exact_mod_cast ha']⟩
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hm1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
      have hge : (q : ℤ) ≤ |(a : ℤ) - a'| := by
        rw [hdiff, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
        nlinarith
      linarith
    rw [hm0, zero_mul] at hdiff
    exact hne (Prod.ext rfl (Int.ofNat.inj (sub_eq_zero.mp hdiff)))
  exact_mod_cast Int.one_le_abs hN_ne

/-- Pairwise disjointness of individual reduced major arcs $\mathfrak{M}(q, a; K)$ for
$1 \le q, q' \le Q$ whenever $K > 2Q$. -/
theorem disjoint_majorArc {Q q q' a a' : ℕ} {K : ℝ}
    (hq : q ∈ Finset.Icc 1 Q) (hq' : q' ∈ Finset.Icc 1 Q)
    (ha : a ∈ Finset.Icc 1 q) (ha' : a' ∈ Finset.Icc 1 q')
    (hcop : Nat.Coprime a q) (hcop' : Nat.Coprime a' q')
    (hK : 2 * (Q : ℝ) < K) (hne : (q, a) ≠ (q', a')) :
    Disjoint (majorArc q a K) (majorArc q' a' K) := by
  rw [Finset.mem_Icc] at hq hq' ha ha'
  rw [Set.disjoint_left]
  intro α hα hα'
  rw [mem_majorArc_iff] at hα hα'
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.1
  have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'.1
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (hq.1.trans hq.2)
  have hK_pos : 0 < K := by linarith
  have hspac := inv_mul_le_distInt_div_sub_div hq.1 hq'.1 ha.1 ha.2 ha'.1 ha'.2 hcop hcop' hne
  have htri : Real.distInt ((a : ℝ) / q - (a' : ℝ) / q') ≤
      1 / ((q : ℝ) * K) + 1 / ((q' : ℝ) * K) := by
    calc Real.distInt ((a : ℝ) / q - (a' : ℝ) / q')
        ≤ Real.distInt ((a : ℝ) / q - α) + Real.distInt (α - (a' : ℝ) / q') :=
          Real.distInt_sub_le _ α _
      _ = Real.distInt (α - (a : ℝ) / q) + Real.distInt (α - (a' : ℝ) / q') := by
          rw [Real.distInt_sub_comm]
      _ ≤ 1 / ((q : ℝ) * K) + 1 / ((q' : ℝ) * K) := add_le_add hα.2 hα'.2
  have hsum_lt : 1 / ((q : ℝ) * K) + 1 / ((q' : ℝ) * K) < 1 / ((q : ℝ) * q') := by
    have hcomb : 1 / ((q : ℝ) * K) + 1 / ((q' : ℝ) * K) =
        ((q : ℝ) + q') / ((q : ℝ) * q' * K) := by field_simp; ring
    have hsum_le : (q : ℝ) + q' < K := by
      linarith [show (q : ℝ) ≤ Q by exact_mod_cast hq.2,
        show (q' : ℝ) ≤ Q by exact_mod_cast hq'.2]
    rw [hcomb, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_lt_mul_of_pos_left hsum_le (mul_pos hq_pos hq'_pos)]
  linarith

/-- On the minor arcs $\mathfrak{m}(Q, K)$ with $Q \ge 1$ and $K > 2Q$, Dirichlet's approximation
theorem produces a reduced rational $a/q$ with $Q < q \le K$ and
$|\alpha - a/q| \le (q K)^{-1}$. -/
theorem exists_rat_approx_of_mem_minorArcs {Q : ℕ} {K α : ℝ}
    (hQ : 1 ≤ Q) (hK : 2 * (Q : ℝ) < K) (hα : α ∈ minorArcs Q K) :
    ∃ (q : ℕ) (a : ℤ), IsCoprime a (q : ℤ) ∧ Q < q ∧ (q : ℝ) ≤ K ∧
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K) := by
  have hQ_cast : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hK_gt2 : 2 < K := by linarith
  set n : ℕ := ⌊K⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr (by linarith)
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn_pos
  set q : ℕ := r.den
  set a : ℤ := r.num
  have hq_pos : 1 ≤ q := r.pos
  have hq_cast_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hcop : IsCoprime a (q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q ▸ r.reduced)
  have hqK : (q : ℝ) ≤ K := (Nat.cast_le.mpr hr_den).trans (Nat.floor_le (by linarith))
  have happrox : |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K) := by
    have hr_eq : (r : ℝ) = (a : ℝ) / q := by exact_mod_cast Rat.num_div_den r |>.symm
    rw [← hr_eq]
    refine hr_approx.trans (one_div_le_one_div_of_le (mul_pos hq_cast_pos (by linarith)) ?_)
    nlinarith [(Nat.lt_floor_add_one K).le]
  refine ⟨q, a, hcop, ?_, hqK, happrox⟩
  by_contra! hqQ
  rw [mem_minorArcs_iff] at hα
  apply hα.2
  have hq_posZ : (0 : ℤ) < q := by exact_mod_cast hq_pos
  set a_int : ℤ := (a - 1) % (q : ℤ) + 1
  have ha_lo : 1 ≤ a_int := by linarith [Int.emod_nonneg (a - 1) hq_posZ.ne']
  have ha_hi : a_int ≤ q := by
    have := Int.emod_lt_of_pos (a - 1) hq_posZ
    omega
  set a' : ℕ := a_int.toNat
  have ha'_eq : (a' : ℤ) = a_int := Int.toNat_of_nonneg (by omega)
  have ha'_mem : a' ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  set k : ℤ := (a - 1) / (q : ℤ)
  have ha_decomp : a = (a' : ℤ) + k * q := by
    have hdiv := Int.mul_ediv_add_emod (a - 1) (q : ℤ)
    rw [ha'_eq]
    dsimp [a_int, k]
    linarith
  have hcop' : Nat.Coprime a' q := by
    rw [← Nat.isCoprime_iff_coprime]
    rcases hcop with ⟨u, v, huv⟩
    exact ⟨u, v + u * k, by linear_combination huv - u * ha_decomp⟩
  refine subset_majorArcUnion (Finset.mem_Icc.mpr ⟨hq_pos, hqQ⟩) ha'_mem hcop' ?_
  rw [mem_majorArc_iff]
  refine ⟨hα.1, ?_⟩
  have hshift : α - (a' : ℝ) / q = (α - (a : ℝ) / q) + k := by
    have hq_ne : (q : ℝ) ≠ 0 := hq_cast_pos.ne'
    have haR : (a : ℝ) = (a' : ℝ) + k * q := by exact_mod_cast ha_decomp
    rw [haR]
    field_simp
    ring
  rw [hshift, Real.distInt_add_intCast]
  exact (Real.distInt_le_abs_sub_int _ 0).trans (by simpa using happrox)

/-! ### Linear geometric and logarithmic exponential sum bounds -/

/-- Lower bound $|e(\beta) - 1| \ge 4\|\beta\|$ by concavity of $\sin(\pi t)$ on $[0, 1/2]$. -/
theorem four_mul_distInt_le_norm_stdExp_sub_one (β : ℝ) :
    4 * Real.distInt β ≤ ‖stdExp β - 1‖ := by
  set δ : ℝ := β - round β
  have hdist : Real.distInt β = |δ| := Real.distInt_def β
  have hδ_half : |δ| ≤ 1 / 2 := hdist ▸ Real.distInt_le_half β
  have hexp : stdExp β = Complex.exp (Complex.I * ((2 * Real.pi * δ : ℝ) : ℂ)) := by
    rw [← stdExp_sub_intCast β (round β), stdExp_def]
    dsimp [δ]
    push_cast
    ring_nf
  rw [hdist, hexp, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * δ) / 2 = Real.pi * δ by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * |δ|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · have h1 : 0 ≤ Real.sin (Real.pi * δ) := by rwa [abs_of_nonneg hδ0] at hsin_nonneg
      rw [abs_of_nonneg hδ0, abs_of_nonneg h1]
    · have h1 : 0 ≤ Real.sin (Real.pi * (-δ)) := by rwa [abs_of_neg hδ0] at hsin_nonneg
      have hneg : Real.sin (Real.pi * δ) = -Real.sin (Real.pi * (-δ)) := by
        rw [← Real.sin_neg]
        ring_nf
      rw [abs_of_neg hδ0, hneg, abs_neg, abs_of_nonneg h1]
  rw [hsin_abs]
  have hmul := Real.mul_le_sin (x := Real.pi * |δ|) (by positivity) (by nlinarith [Real.pi_pos])
  rw [show 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| by field_simp [Real.pi_ne_zero]] at hmul
  linarith

private lemma sum_Ioc_add_nat_stdExp (A : ℤ) (N : ℕ) (β : ℝ) :
    ∑ k ∈ Finset.Ioc A (A + N), stdExp (k * β) =
      stdExp ((A + 1 : ℤ) * β) * ∑ j ∈ Finset.range N, stdExp β ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hins : Finset.Ioc A (A + ↑(N + 1)) = insert (A + ↑N + 1) (Finset.Ioc A (A + ↑N)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : A + (N : ℤ) + 1 ∉ Finset.Ioc A (A + ↑N) := by simp only [Finset.mem_Ioc]; omega
    rw [hins, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ, mul_add, add_comm]
    congr 1
    rw [show ((A + (N : ℤ) + 1 : ℤ) : ℝ) * β = ((A + 1 : ℤ) : ℝ) * β + (N : ℝ) * β by
      push_cast; ring, stdExp_add, stdExp_nat_mul]

/-- Pointwise geometric-progression bound $\bigl|\sum_{k = A + 1}^{B} e(k\beta)\bigr| \le
\kappa(B - A, \beta)$ for integers $A \le B$. -/
theorem norm_sum_Ioc_stdExp_le_expSumCap {A B : ℤ} (hAB : A ≤ B) (β : ℝ) :
    ‖∑ k ∈ Finset.Ioc A B, stdExp (k * β)‖ ≤ Real.expSumCap ((B - A : ℤ) : ℝ) β := by
  set N : ℕ := (B - A).toNat
  have hN_cast : (N : ℤ) = B - A := Int.toNat_of_nonneg (sub_nonneg.mpr hAB)
  have hB : B = A + N := by omega
  have htriv : ‖∑ k ∈ Finset.Ioc A B, stdExp (k * β)‖ ≤ ((B - A : ℤ) : ℝ) := by
    calc ‖∑ k ∈ Finset.Ioc A B, stdExp (k * β)‖
        ≤ ∑ k ∈ Finset.Ioc A B, ‖stdExp (k * β)‖ := norm_sum_le _ _
      _ = ((Finset.Ioc A B).card : ℝ) := by simp
      _ = ((B - A : ℤ) : ℝ) := by rw [Int.card_Ioc]; exact_mod_cast hN_cast
  by_cases h0 : Real.distInt β = 0
  · rwa [Real.expSumCap_of_distInt_eq_zero h0]
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h0)
    rw [Real.expSumCap_of_distInt_pos hpos]
    refine le_min htriv ?_
    have h4 := four_mul_distInt_le_norm_stdExp_sub_one β
    have hne1 : stdExp β ≠ 1 := fun heq ↦ by rw [heq, sub_self, norm_zero] at h4; linarith
    rw [hB, sum_Ioc_add_nat_stdExp, geom_sum_eq hne1, norm_mul, norm_stdExp, one_mul, norm_div]
    have hnum : ‖stdExp β ^ N - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num [norm_pow])
    have hstep1 : ‖stdExp β ^ N - 1‖ / ‖stdExp β - 1‖ ≤ 2 / (4 * Real.distInt β) :=
      div_le_div₀ zero_le_two hnum (by positivity) h4
    have hstep2 : 2 / (4 * Real.distInt β) ≤ (Real.distInt β)⁻¹ := by
      have hinv_pos : 0 < (Real.distInt β)⁻¹ := inv_pos.mpr hpos
      rw [show 2 / (4 * Real.distInt β) = (1 / 2) * (Real.distInt β)⁻¹ by field_simp; ring]
      linarith
    exact hstep1.trans hstep2

private lemma sum_Ico_log_succ_sub (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) = Real.log k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 1 + m := Nat.le_add_right 1 m
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, Finset.sum_Ico_succ_top h1, ih h1]
    ring

/-- Partial-summation bound $\bigl|\sum_{1 \le k \le K} (\log k)\,e(k\beta)\bigr| \le
(\log K)\,\kappa(K, \beta)$ for $K \ge 1$. -/
theorem norm_sum_Icc_log_mul_stdExp_le {K : ℝ} (hK : 1 ≤ K) (β : ℝ) :
    ‖∑ k ∈ Finset.Icc 1 ⌊K⌋₊, (Real.log k : ℂ) * stdExp (k * β)‖ ≤
      Real.log K * Real.expSumCap K β := by
  set M : ℕ := ⌊K⌋₊
  have hM : 1 ≤ M := Nat.floor_pos.mpr hK
  have hMK : (M : ℝ) ≤ K := Nat.floor_le (zero_le_one.trans hK)
  have hrewrite :
      ∑ k ∈ Finset.Icc 1 M, (Real.log k : ℂ) * stdExp (k * β) =
        ∑ j ∈ Finset.Ico 1 M,
          ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc (j + 1) M, stdExp (k * β) := by
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        (Real.log k : ℂ) * stdExp (k * β) =
          ∑ j ∈ Finset.Ico 1 M,
            if j < k then
              ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) * stdExp (k * β)
            else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Ico 1 M).filter (· < k) = Finset.Ico 1 k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfilt, ← Finset.sum_mul, ← Complex.ofReal_sum, sum_Ico_log_succ_sub k hk.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 M).filter (j < ·) = Finset.Icc (j + 1) M := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Finset.mul_sum]
  rw [hrewrite]
  have hinner : ∀ j ∈ Finset.Ico 1 M,
      ‖∑ k ∈ Finset.Icc (j + 1) M, stdExp (k * β)‖ ≤ Real.expSumCap K β := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hbij : ∑ k ∈ Finset.Icc (j + 1) M, stdExp (k * β) =
        ∑ z ∈ Finset.Ioc (j : ℤ) (M : ℤ), stdExp (z * β) := by
      refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ioc]; omega
      · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
      · intro z hz
        rw [Set.mem_image]
        rw [Finset.mem_coe, Finset.mem_Ioc] at hz
        exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
      · intro k _; simp
    rw [hbij]
    refine (norm_sum_Ioc_stdExp_le_expSumCap (by omega) β).trans
      (Real.expSumCap_mono_left ?_ β)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    linarith
  calc ‖∑ j ∈ Finset.Ico 1 M,
          ((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc (j + 1) M, stdExp (k * β)‖
      ≤ ∑ j ∈ Finset.Ico 1 M,
          ‖((Real.log ((j + 1 : ℕ) : ℝ) - Real.log j : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc (j + 1) M, stdExp (k * β)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico 1 M,
          (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) * Real.expSumCap K β := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hdiff_nonneg : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log j :=
          sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hj.1) (by exact_mod_cast Nat.le_succ j))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nonneg]
        exact mul_le_mul_of_nonneg_left (hinner j (Finset.mem_Ico.mpr hj)) hdiff_nonneg
    _ = Real.log M * Real.expSumCap K β := by
        rw [← Finset.sum_mul, sum_Ico_log_succ_sub M hM]
    _ ≤ Real.log K * Real.expSumCap K β :=
        mul_le_mul_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hM) hMK)
          (Real.expSumCap_nonneg (zero_le_one.trans hK) β)

end CircleMethod
