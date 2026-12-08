/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib at the initial release.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Dynamics/LinearDynamics/UpperDensity/Basic.lean
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Prefix Counting and Upper Natural Density Foundations

Decidability-free prefix counting functions (`Dynamics.prefixCard` on `[0, n)` and
`Dynamics.prefixCardIcc` on `[1, N]`) and upper natural density (`Dynamics.upperNaturalDensity`) on
`Set ℕ`: unit-interval bounds, `Filter.IsBoundedUnder`/`Filter.IsCoboundedUnder` guards on `ℝ`,
convention equivalence, finite perturbations, asymptotic/subsequence bounds, and attainment.

## Main declarations

- `Dynamics.prefixCard`, `Dynamics.prefixCardIcc`, `Dynamics.upperNaturalDensity` (with `_def`,
  `_zero`, `_empty`, `_univ`, `_le`, `_mono`, `_eq_card_filter`, complementation, subadditivity).
- `Dynamics.prefixCardIcc_div_{nonneg,le_one}`, `Dynamics.prefixCard_div_{nonneg,le_one}`,
  `Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one`,
  `Dynamics.upperNaturalDensity_eq_limsup_prefixCard`, and explicit `isBoundedUnder_*` /
  `isCoboundedUnder_*` guards for `Filter.limsup` and subsequence `Filter.liminf` on `ℝ`.
- `Dynamics.upperNaturalDensity_{nonneg,le_one,empty,univ,mono,eq_zero_of_finite,diff_finite,
  union_finite}`, `Dynamics.infinite_of_upperNaturalDensity_pos`.
- `Dynamics.upperNaturalDensity_le_of_eventually_le_{limsup,const_Icc,const}`,
  `Dynamics.le_upperNaturalDensity_of_le_liminf_subseq{_Icc,}`,
  `Dynamics.exists_strictMono_pos_tendsto_upperNaturalDensity{_Icc,_both,}`,
  `Dynamics.le_upperNaturalDensity_of_{eventually_le,tendsto_subseq_eventually,
  tendsto_subseq_eventually_Icc}`.
-/

@[expose] public section

namespace Dynamics

section PrefixCard

/-- The number of elements of $A \subseteq \mathbb{N}$ strictly below $n$, defined without
decidability assumptions as $(A \cap [0, n)).\mathrm{ncard}$. -/
noncomputable def prefixCard (A : Set ℕ) (n : ℕ) : ℕ :=
  (A ∩ Set.Iio n).ncard

/-- Unfolding equation for `prefixCard` as the cardinality `(A ∩ Set.Iio n).ncard`. -/
lemma prefixCard_def (A : Set ℕ) (n : ℕ) :
    prefixCard A n = (A ∩ Set.Iio n).ncard :=
  rfl

/-- The zero-based prefix count `prefixCard A 0` vanishes for every $A \subseteq \mathbb{N}$. -/
@[simp, grind =]
lemma prefixCard_zero (A : Set ℕ) : prefixCard A 0 = 0 := by
  simp [prefixCard_def]

/-- When membership in $A$ is decidable, `prefixCard A n` coincides with the cardinality of
`(Finset.range n).filter (· ∈ A)`. -/
lemma prefixCard_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    prefixCard A n = ((Finset.range n).filter (· ∈ A)).card := by
  have hset : A ∩ Set.Iio n = (((Finset.range n).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext k
    simp [and_comm]
  rw [prefixCard_def, hset, Set.ncard_coe_finset]

/-- The empty set has zero-based prefix count $0$ up to every $n \in \mathbb{N}$. -/
@[simp]
lemma prefixCard_empty (n : ℕ) : prefixCard ∅ n = 0 := by
  simp [prefixCard_def]

/-- The full set $\mathbb{N}$ has zero-based prefix count $n$ up to $n \in \mathbb{N}$. -/
@[simp]
lemma prefixCard_univ (n : ℕ) : prefixCard Set.univ n = n := by
  rw [prefixCard_def, Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

/-- The zero-based prefix count $|A \cap [0, n)|$ never exceeds $n$. -/
lemma prefixCard_le (A : Set ℕ) (n : ℕ) : prefixCard A n ≤ n := by
  calc prefixCard A n = (A ∩ Set.Iio n).ncard := rfl
    _ ≤ (Set.Iio n).ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Iio n)
    _ = prefixCard Set.univ n := by rw [prefixCard_def, Set.univ_inter]
    _ = n := prefixCard_univ n

/-- Monotonicity of `prefixCard` under set inclusion $A \subseteq B$. -/
lemma prefixCard_mono {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    prefixCard A n ≤ prefixCard B n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    ((Set.finite_Iio n).subset Set.inter_subset_right)

/-- Complementary subsets partition the initial segment $[0, n)$, so their prefix counts sum to
$n$. -/
lemma prefixCard_add_prefixCard_compl (A : Set ℕ) (n : ℕ) :
    prefixCard A n + prefixCard Aᶜ n = n := by
  have hdisj : Disjoint (A ∩ Set.Iio n) (Aᶜ ∩ Set.Iio n) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  have hunion : (A ∩ Set.Iio n) ∪ (Aᶜ ∩ Set.Iio n) = Set.Iio n := by
    rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
  rw [prefixCard_def, prefixCard_def, ← Set.ncard_union_eq hdisj
    ((Set.finite_Iio n).subset Set.inter_subset_right)
    ((Set.finite_Iio n).subset Set.inter_subset_right), hunion,
    ← Set.univ_inter (Set.Iio n), ← prefixCard_def, prefixCard_univ]

/-- Finite-union subadditivity for `prefixCard`. -/
lemma prefixCard_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set ℕ) (n : ℕ) :
    prefixCard (⋃ i ∈ s, f i) n ≤ ∑ i ∈ s, prefixCard (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, f i) ∩ Set.Iio n =
        (f a ∩ Set.Iio n) ∪ ((⋃ i ∈ s, f i) ∩ Set.Iio n) := by
      ext k
      simp [or_and_right]
    rw [Finset.sum_insert ha]
    calc prefixCard (⋃ i ∈ insert a s, f i) n
        = ((f a ∩ Set.Iio n) ∪ ((⋃ i ∈ s, f i) ∩ Set.Iio n)).ncard := by
          rw [prefixCard_def, heq]
      _ ≤ prefixCard (f a) n + prefixCard (⋃ i ∈ s, f i) n := Set.ncard_union_le _ _
      _ ≤ prefixCard (f a) n + ∑ i ∈ s, prefixCard (f i) n := Nat.add_le_add_left ih _

/-- The number of elements of $A \subseteq \mathbb{N}$ in the closed interval $\{1, \dots, N\}$,
defined without decidability assumptions as $(A \cap [1, N]).\mathrm{ncard}$. -/
noncomputable def prefixCardIcc (A : Set ℕ) (N : ℕ) : ℕ :=
  (A ∩ Set.Icc 1 N).ncard

/-- Unfolding equation for `prefixCardIcc` as the cardinality `(A ∩ Set.Icc 1 N).ncard`. -/
lemma prefixCardIcc_def (A : Set ℕ) (N : ℕ) :
    prefixCardIcc A N = (A ∩ Set.Icc 1 N).ncard :=
  rfl

/-- The one-based prefix count `prefixCardIcc A 0` vanishes since $\{1, \dots, 0\} = \emptyset$. -/
@[simp, grind =]
lemma prefixCardIcc_zero (A : Set ℕ) : prefixCardIcc A 0 = 0 := by
  simp [prefixCardIcc_def]

/-- When membership in $A$ is decidable, `prefixCardIcc A N` coincides with the cardinality of
`((Finset.Icc 1 N).filter (· ∈ A))`. -/
lemma prefixCardIcc_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (N : ℕ) :
    prefixCardIcc A N = ((Finset.Icc 1 N).filter (· ∈ A)).card := by
  have hset : A ∩ Set.Icc 1 N = (((Finset.Icc 1 N).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    tauto
  rw [prefixCardIcc_def, hset, Set.ncard_coe_finset]

/-- The empty set has one-based prefix count $0$ up to every $N \in \mathbb{N}$. -/
@[simp]
lemma prefixCardIcc_empty (N : ℕ) : prefixCardIcc ∅ N = 0 := by
  simp [prefixCardIcc_def]

/-- The full set $\mathbb{N}$ has one-based prefix count $N$ on $\{1, \dots, N\}$. -/
@[simp]
lemma prefixCardIcc_univ (N : ℕ) : prefixCardIcc Set.univ N = N := by
  rw [prefixCardIcc_def, Set.univ_inter, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- The one-based prefix count $|A \cap \{1, \dots, N\}|$ never exceeds $N$. -/
lemma prefixCardIcc_le (A : Set ℕ) (N : ℕ) : prefixCardIcc A N ≤ N := by
  calc prefixCardIcc A N = (A ∩ Set.Icc 1 N).ncard := rfl
    _ ≤ (Set.Icc 1 N).ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 N)
    _ = prefixCardIcc Set.univ N := by rw [prefixCardIcc_def, Set.univ_inter]
    _ = N := prefixCardIcc_univ N

/-- Monotonicity of `prefixCardIcc` under set inclusion $A \subseteq B$. -/
lemma prefixCardIcc_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) :
    prefixCardIcc A N ≤ prefixCardIcc B N :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    ((Set.finite_Icc 1 N).subset Set.inter_subset_right)

end PrefixCard

section UpperNaturalDensityBasic

/-- The upper natural density
$\overline{d}(A) = \limsup_{N \to \infty} |A \cap \{1, \dots, N\}| / N$ of a subset
$A \subseteq \mathbb{N}$. -/
noncomputable def upperNaturalDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop

/-- Unfolding equation expressing `upperNaturalDensity A` as the `Filter.limsup` of
`(prefixCardIcc A N : ℝ) / (N : ℝ)` along `Filter.atTop`. -/
lemma upperNaturalDensity_def (A : Set ℕ) :
    upperNaturalDensity A =
      Filter.limsup (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) Filter.atTop :=
  rfl

/-- Every one-based prefix ratio $|A \cap \{1, \dots, N\}| / N$ is nonnegative (including at
$N = 0$, where $0 / 0 = 0$). -/
theorem prefixCardIcc_div_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ (prefixCardIcc A N : ℝ) / (N : ℝ) := by
  positivity

/-- Every one-based prefix ratio $|A \cap \{1, \dots, N\}| / N$ is at most $1$ (including at
$N = 0$, where $0 / 0 = 0 \le 1$). -/
theorem prefixCardIcc_div_le_one (A : Set ℕ) (N : ℕ) :
    (prefixCardIcc A N : ℝ) / (N : ℝ) ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [← div_self hpos.ne']
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (prefixCardIcc_le A N)) hpos.le

/-- Every zero-based prefix ratio $|A \cap [0, n)| / n$ is nonnegative (including at $n = 0$,
where $0 / 0 = 0$). -/
theorem prefixCard_div_nonneg (A : Set ℕ) (n : ℕ) :
    0 ≤ (prefixCard A n : ℝ) / (n : ℝ) := by
  positivity

/-- Every zero-based prefix ratio $|A \cap [0, n)| / n$ is at most $1$ (including at $n = 0$,
where $0 / 0 = 0 \le 1$). -/
theorem prefixCard_div_le_one (A : Set ℕ) (n : ℕ) :
    (prefixCard A n : ℝ) / (n : ℝ) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [← div_self hpos.ne']
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (prefixCard_le A n)) hpos.le

/-- Explicit upper-boundedness guard for `Filter.limsup` of `(prefixCardIcc A N : ℝ) / (N : ℝ)` on
conditionally complete `ℝ`. -/
theorem isBoundedUnder_prefixCardIcc_div (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, prefixCardIcc_div_le_one A⟩

/-- Explicit coboundedness guard for `Filter.limsup` of `(prefixCardIcc A N : ℝ) / (N : ℝ)` on
conditionally complete `ℝ`. -/
theorem isCoboundedUnder_prefixCardIcc_div (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (prefixCardIcc_div_nonneg A)

/-- Explicit upper-boundedness guard for `Filter.limsup` of `(prefixCard A n : ℝ) / (n : ℝ)` on
conditionally complete `ℝ`. -/
theorem isBoundedUnder_prefixCard_div (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) :=
  Filter.isBoundedUnder_of ⟨1, prefixCard_div_le_one A⟩

/-- Explicit coboundedness guard for `Filter.limsup` of `(prefixCard A n : ℝ) / (n : ℝ)` on
conditionally complete `ℝ`. -/
theorem isCoboundedUnder_prefixCard_div (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (prefixCard_div_nonneg A)

private lemma limsup_div_le_of_le_add_const {a b : ℕ → ℕ} {c : ℕ}
    (ha : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)))
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)))
    (hle : ∀ n : ℕ, a n ≤ b n + c) :
    Filter.limsup (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) Filter.atTop := by
  have herr : Filter.Tendsto (fun n : ℕ ↦ (c : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
  calc Filter.limsup (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) Filter.atTop
      ≤ Filter.limsup
          ((fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) + (fun n : ℕ ↦ (c : ℝ) / (n : ℝ)))
          Filter.atTop :=
        Filter.limsup_le_limsup
          (Filter.Eventually.of_forall fun n ↦ by
            change (a n : ℝ) / (n : ℝ) ≤ (b n : ℝ) / (n : ℝ) + (c : ℝ) / (n : ℝ)
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hle n) (Nat.cast_nonneg n))
          ha (Filter.isBoundedUnder_le_add hb herr.isBoundedUnder_le)
    _ ≤ Filter.limsup (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) Filter.atTop +
          Filter.limsup (fun n : ℕ ↦ (c : ℝ) / (n : ℝ)) Filter.atTop :=
        limsup_add_le
          (Filter.isBoundedUnder_of ⟨0, fun _ ↦ by positivity⟩)
          hb (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ by positivity)
          herr.isBoundedUnder_le
    _ = Filter.limsup (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) Filter.atTop := by
        rw [herr.limsup_eq, add_zero]

private lemma prefixCard_le_prefixCardIcc_add_one (A : Set ℕ) (N : ℕ) :
    prefixCard A N ≤ prefixCardIcc A N + 1 := by
  have hsub : A ∩ Set.Iio N ⊆ (A ∩ Set.Icc 1 N) ∪ {0} := fun k ⟨hkA, hkN⟩ ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Or.inr rfl
    · exact Or.inl ⟨hkA, Nat.pos_of_ne_zero hk0, hkN.le⟩
  calc prefixCard A N = (A ∩ Set.Iio N).ncard := rfl
    _ ≤ ((A ∩ Set.Icc 1 N) ∪ {0}).ncard :=
        Set.ncard_le_ncard hsub
          (((Set.finite_Icc 1 N).subset Set.inter_subset_right).union (Set.finite_singleton 0))
    _ ≤ (A ∩ Set.Icc 1 N).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
    _ = prefixCardIcc A N + 1 := by rw [prefixCardIcc_def, Set.ncard_singleton]

private lemma prefixCardIcc_le_prefixCard_add_one (A : Set ℕ) (N : ℕ) :
    prefixCardIcc A N ≤ prefixCard A N + 1 := by
  have hsub : A ∩ Set.Icc 1 N ⊆ (A ∩ Set.Iio N) ∪ {N} := fun k ⟨hkA, _, hkN⟩ ↦ by
    rcases eq_or_lt_of_le hkN with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨hkA, hlt⟩
  calc prefixCardIcc A N = (A ∩ Set.Icc 1 N).ncard := rfl
    _ ≤ ((A ∩ Set.Iio N) ∪ {N}).ncard :=
        Set.ncard_le_ncard hsub
          (((Set.finite_Iio N).subset Set.inter_subset_right).union (Set.finite_singleton N))
    _ ≤ (A ∩ Set.Iio N).ncard + ({N} : Set ℕ).ncard := Set.ncard_union_le _ _
    _ = prefixCard A N + 1 := by rw [prefixCard_def, Set.ncard_singleton]

/-- The zero-based and one-based prefix counts differ by at most $1$ at every $N \in \mathbb{N}$:
$\bigl||A \cap [0, N)| - |A \cap \{1, \dots, N\}|\bigr| \le 1$. -/
theorem abs_prefixCard_sub_prefixCardIcc_le_one (A : Set ℕ) (N : ℕ) :
    |(prefixCard A N : ℝ) - (prefixCardIcc A N : ℝ)| ≤ 1 := by
  have h1 : (prefixCard A N : ℝ) ≤ (prefixCardIcc A N : ℝ) + 1 := by
    exact_mod_cast prefixCard_le_prefixCardIcc_add_one A N
  have h2 : (prefixCardIcc A N : ℝ) ≤ (prefixCard A N : ℝ) + 1 := by
    exact_mod_cast prefixCardIcc_le_prefixCard_add_one A N
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Upper natural density computed on $\{1, \dots, N\}$ coincides with the upper limit of
$|A \cap [0, n)| / n$ as $n \to \infty$. -/
theorem upperNaturalDensity_eq_limsup_prefixCard (A : Set ℕ) :
    upperNaturalDensity A =
      Filter.limsup (fun n : ℕ ↦ (prefixCard A n : ℝ) / (n : ℝ)) Filter.atTop :=
  le_antisymm
    (limsup_div_le_of_le_add_const (isCoboundedUnder_prefixCardIcc_div A)
      (isBoundedUnder_prefixCard_div A) (prefixCardIcc_le_prefixCard_add_one A))
    (limsup_div_le_of_le_add_const (isCoboundedUnder_prefixCard_div A)
      (isBoundedUnder_prefixCardIcc_div A) (prefixCard_le_prefixCardIcc_add_one A))

/-- Upper natural density is nonnegative for every $A \subseteq \mathbb{N}$. -/
theorem upperNaturalDensity_nonneg (A : Set ℕ) : 0 ≤ upperNaturalDensity A :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall (prefixCardIcc_div_nonneg A))
    (isBoundedUnder_prefixCardIcc_div A)

/-- Upper natural density is at most $1$ for every $A \subseteq \mathbb{N}$. -/
theorem upperNaturalDensity_le_one (A : Set ℕ) : upperNaturalDensity A ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_prefixCardIcc_div A)
    (Filter.Eventually.of_forall (prefixCardIcc_div_le_one A))

/-- The empty set has upper natural density $0$. -/
@[simp]
theorem upperNaturalDensity_empty : upperNaturalDensity ∅ = 0 := by
  simp [upperNaturalDensity_def]

/-- The full set $\mathbb{N}$ has upper natural density $1$. -/
@[simp]
theorem upperNaturalDensity_univ : upperNaturalDensity Set.univ = 1 := by
  rw [upperNaturalDensity_def]
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (prefixCardIcc Set.univ N : ℝ) / (N : ℝ) = 1 := by
    refine (Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_
    have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [prefixCardIcc_univ, div_self hpos.ne']
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- Monotonicity of upper natural density under set inclusion. -/
theorem upperNaturalDensity_mono {A B : Set ℕ} (h : A ⊆ B) :
    upperNaturalDensity A ≤ upperNaturalDensity B := by
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun N ↦ ?_)
    (isCoboundedUnder_prefixCardIcc_div A) (isBoundedUnder_prefixCardIcc_div B)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (prefixCardIcc_mono h N)) (Nat.cast_nonneg N)

/-- Every finite subset of $\mathbb{N}$ has upper natural density $0$. -/
theorem upperNaturalDensity_eq_zero_of_finite {A : Set ℕ} (hA : A.Finite) :
    upperNaturalDensity A = 0 := by
  have hlim : Filter.Tendsto (fun N : ℕ ↦ (prefixCardIcc A N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (prefixCardIcc_div_nonneg A) (fun N ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (A.ncard : ℝ))
    have hle : prefixCardIcc A N ≤ A.ncard := Set.ncard_le_ncard Set.inter_subset_left hA
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg N)
  exact hlim.limsup_eq

/-- Removing a finite subset leaves upper natural density unchanged. -/
theorem upperNaturalDensity_diff_finite (A : Set ℕ) {F : Set ℕ} (hF : F.Finite) :
    upperNaturalDensity (A \ F) = upperNaturalDensity A := by
  refine le_antisymm (upperNaturalDensity_mono Set.sdiff_subset) ?_
  rw [upperNaturalDensity_eq_limsup_prefixCard, upperNaturalDensity_eq_limsup_prefixCard]
  refine limsup_div_le_of_le_add_const (c := F.ncard) (isCoboundedUnder_prefixCard_div A)
    (isBoundedUnder_prefixCard_div (A \ F)) fun n ↦ ?_
  have hsub : A ∩ Set.Iio n ⊆ ((A \ F) ∩ Set.Iio n) ∪ F := fun k ⟨hkA, hkn⟩ ↦ by
    by_cases hkF : k ∈ F
    · exact Or.inr hkF
    · exact Or.inl ⟨⟨hkA, hkF⟩, hkn⟩
  calc prefixCard A n = (A ∩ Set.Iio n).ncard := rfl
    _ ≤ (((A \ F) ∩ Set.Iio n) ∪ F).ncard :=
        Set.ncard_le_ncard hsub (((Set.finite_Iio n).subset Set.inter_subset_right).union hF)
    _ ≤ ((A \ F) ∩ Set.Iio n).ncard + F.ncard := Set.ncard_union_le _ _
    _ = prefixCard (A \ F) n + F.ncard := rfl

/-- Taking the union with a finite subset leaves upper natural density unchanged. -/
theorem upperNaturalDensity_union_finite (A : Set ℕ) {F : Set ℕ} (hF : F.Finite) :
    upperNaturalDensity (A ∪ F) = upperNaturalDensity A := by
  rw [← upperNaturalDensity_diff_finite (A ∪ F) hF, Set.union_sdiff_right,
    upperNaturalDensity_diff_finite A hF]

/-- Every subset $A \subseteq \mathbb{N}$ with positive upper natural density is infinite. -/
theorem infinite_of_upperNaturalDensity_pos {A : Set ℕ} (hA : 0 < upperNaturalDensity A) :
    A.Infinite := fun hfin ↦ hA.ne' (upperNaturalDensity_eq_zero_of_finite hfin)

end UpperNaturalDensityBasic

section SubsequenceAndComparison

/-- Asymptotic upper-bound comparison for `upperNaturalDensity`: if $u : \mathbb{N} \to \mathbb{R}$
is bounded above along `Filter.atTop` with $\limsup_{N \to \infty} u_N \le c$ and
$|A \cap \{1, \dots, N\}| / N \le u_N$ eventually, then $\overline{d}(A) \le c$. -/
theorem upperNaturalDensity_le_of_eventually_le_limsup {A : Set ℕ} {u : ℕ → ℝ} {c : ℝ}
    (hu : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hlim : Filter.limsup u Filter.atTop ≤ c)
    (hle : ∀ᶠ N : ℕ in Filter.atTop, (prefixCardIcc A N : ℝ) / (N : ℝ) ≤ u N) :
    upperNaturalDensity A ≤ c :=
  (Filter.limsup_le_limsup hle (isCoboundedUnder_prefixCardIcc_div A) hu).trans hlim

/-- If $|A \cap \{1, \dots, N\}| / N \le c$ for all sufficiently large $N$, then
$\overline{d}(A) \le c$. -/
theorem upperNaturalDensity_le_of_eventually_le_const_Icc {A : Set ℕ} {c : ℝ}
    (hle : ∀ᶠ N : ℕ in Filter.atTop, (prefixCardIcc A N : ℝ) / (N : ℝ) ≤ c) :
    upperNaturalDensity A ≤ c :=
  Filter.limsup_le_of_le (isCoboundedUnder_prefixCardIcc_div A) hle

/-- If $|A \cap [0, n)| / n \le c$ for all sufficiently large $n$, then
$\overline{d}(A) \le c$. -/
theorem upperNaturalDensity_le_of_eventually_le_const {A : Set ℕ} {c : ℝ}
    (hle : ∀ᶠ n : ℕ in Filter.atTop, (prefixCard A n : ℝ) / (n : ℝ) ≤ c) :
    upperNaturalDensity A ≤ c := by
  rw [upperNaturalDensity_eq_limsup_prefixCard]
  exact Filter.limsup_le_of_le (isCoboundedUnder_prefixCard_div A) hle

/-- Explicit lower-boundedness guard for `Filter.liminf` of a subsequence of one-based prefix
ratios `(prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ)` on conditionally complete `ℝ`. -/
theorem isBoundedUnder_ge_prefixCardIcc_div_comp (A : Set ℕ) (seq : ℕ → ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, fun k ↦ prefixCardIcc_div_nonneg A (seq k)⟩

/-- Explicit coboundedness guard for `Filter.liminf` of a subsequence of one-based prefix ratios
`(prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ)` on conditionally complete `ℝ`. -/
theorem isCoboundedUnder_ge_prefixCardIcc_div_comp (A : Set ℕ) (seq : ℕ → ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop fun k ↦ prefixCardIcc_div_le_one A (seq k)

/-- Explicit lower-boundedness guard for `Filter.liminf` of a subsequence of zero-based prefix
ratios `(prefixCard A (seq k) : ℝ) / (seq k : ℝ)` on conditionally complete `ℝ`. -/
theorem isBoundedUnder_ge_prefixCard_div_comp (A : Set ℕ) (seq : ℕ → ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ (prefixCard A (seq k) : ℝ) / (seq k : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, fun k ↦ prefixCard_div_nonneg A (seq k)⟩

/-- Explicit coboundedness guard for `Filter.liminf` of a subsequence of zero-based prefix ratios
`(prefixCard A (seq k) : ℝ) / (seq k : ℝ)` on conditionally complete `ℝ`. -/
theorem isCoboundedUnder_ge_prefixCard_div_comp (A : Set ℕ) (seq : ℕ → ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k ↦ (prefixCard A (seq k) : ℝ) / (seq k : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop fun k ↦ prefixCard_div_le_one A (seq k)

/-- Subsequence lower-limit bound for `upperNaturalDensity` via `prefixCardIcc`: if `seq k → +∞`
(so `0 < seq k` eventually) and
$c \le \liminf_{k \to \infty} |A \cap \{1, \dots, \mathrm{seq}_k\}| / \mathrm{seq}_k$, then
$c \le \overline{d}(A)$. -/
theorem le_upperNaturalDensity_of_le_liminf_subseq_Icc {A : Set ℕ} {seq : ℕ → ℕ} {c : ℝ}
    (hseq : Filter.Tendsto seq Filter.atTop Filter.atTop)
    (hc : c ≤ Filter.liminf
      (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ)) Filter.atTop) :
    c ≤ upperNaturalDensity A := by
  let u : ℕ → ℝ := fun N ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)
  calc c ≤ Filter.liminf (u ∘ seq) Filter.atTop := hc
    _ ≤ Filter.limsup (u ∘ seq) Filter.atTop :=
        Filter.liminf_le_limsup
          (hseq.isBoundedUnder_comp (isBoundedUnder_prefixCardIcc_div A))
          (isBoundedUnder_ge_prefixCardIcc_div_comp A seq)
    _ ≤ Filter.limsup u Filter.atTop :=
        hseq.limsup_comp_le_limsup
          (Filter.isCoboundedUnder_le_of_le (Filter.map seq Filter.atTop)
            (prefixCardIcc_div_nonneg A))
          (isBoundedUnder_prefixCardIcc_div A)
    _ = upperNaturalDensity A := rfl

/-- Subsequence lower-limit bound for `upperNaturalDensity` via `prefixCard`: if `seq k → +∞`
(so `0 < seq k` eventually) and
$c \le \liminf_{k \to \infty} |A \cap [0, \mathrm{seq}_k)| / \mathrm{seq}_k$, then
$c \le \overline{d}(A)$. -/
theorem le_upperNaturalDensity_of_le_liminf_subseq {A : Set ℕ} {seq : ℕ → ℕ} {c : ℝ}
    (hseq : Filter.Tendsto seq Filter.atTop Filter.atTop)
    (hc : c ≤ Filter.liminf
      (fun k ↦ (prefixCard A (seq k) : ℝ) / (seq k : ℝ)) Filter.atTop) :
    c ≤ upperNaturalDensity A := by
  let u : ℕ → ℝ := fun n ↦ (prefixCard A n : ℝ) / (n : ℝ)
  calc c ≤ Filter.liminf (u ∘ seq) Filter.atTop := hc
    _ ≤ Filter.limsup (u ∘ seq) Filter.atTop :=
        Filter.liminf_le_limsup
          (hseq.isBoundedUnder_comp (isBoundedUnder_prefixCard_div A))
          (isBoundedUnder_ge_prefixCard_div_comp A seq)
    _ ≤ Filter.limsup u Filter.atTop :=
        hseq.limsup_comp_le_limsup
          (Filter.isCoboundedUnder_le_of_le (Filter.map seq Filter.atTop)
            (prefixCard_div_nonneg A))
          (isBoundedUnder_prefixCard_div A)
    _ = upperNaturalDensity A := (upperNaturalDensity_eq_limsup_prefixCard A).symm

private lemma exists_strictMono_pos_tendsto_limsup {u : ℕ → ℝ}
    (hc : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u)
    (hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ u (seq k)) Filter.atTop
        (nhds (Filter.limsup u Filter.atTop)) := by
  let d : ℝ := Filter.limsup u Filter.atTop
  have hfreq : ∀ k : ℕ, ∃ᶠ N : ℕ in Filter.atTop,
      0 < N ∧ |u N - d| < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hf1 : ∃ᶠ N : ℕ in Filter.atTop, d - 1 / ((k : ℝ) + 1) < u N :=
      Filter.frequently_lt_of_lt_limsup hc (sub_lt_self d hpos)
    have he1 : ∀ᶠ N : ℕ in Filter.atTop, u N < d + 1 / ((k : ℝ) + 1) :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right d hpos) hb
    have he2 : ∀ᶠ N : ℕ in Filter.atTop, 0 < N := Filter.eventually_gt_atTop 0
    exact (hf1.and_eventually (he1.and he2)).mono fun N ⟨h1, h2, h3⟩ ↦
      ⟨h3, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨seq, hmono, hspec⟩ := Filter.extraction_forall_of_frequently hfreq
  refine ⟨seq, hmono, fun k ↦ (hspec k).1, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hev := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  refine hev.mono fun k hk ↦ ?_
  rw [Real.dist_eq]
  exact (hspec k).2.trans hk

/-- Every $A \subseteq \mathbb{N}$ admits a strictly increasing sequence $(N_k)_{k \in \mathbb{N}}$
of positive integers along which $|A \cap \{1, \dots, N_k\}| / N_k \to \overline{d}(A)$. -/
theorem exists_strictMono_pos_tendsto_upperNaturalDensity_Icc (A : Set ℕ) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds (upperNaturalDensity A)) :=
  exists_strictMono_pos_tendsto_limsup (isCoboundedUnder_prefixCardIcc_div A)
    (isBoundedUnder_prefixCardIcc_div A)

/-- Every $A \subseteq \mathbb{N}$ admits a single strictly increasing sequence
$(N_k)_{k \in \mathbb{N}}$ of positive integers along which both $|A \cap \{1, \dots, N_k\}| / N_k$
and $|A \cap [0, N_k)| / N_k$ converge to $\overline{d}(A)$. -/
theorem exists_strictMono_pos_tendsto_upperNaturalDensity_both (A : Set ℕ) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds (upperNaturalDensity A)) ∧
      Filter.Tendsto (fun k ↦ (prefixCard A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds (upperNaturalDensity A)) := by
  obtain ⟨seq, hmono, hpos, hlimIcc⟩ := exists_strictMono_pos_tendsto_upperNaturalDensity_Icc A
  refine ⟨seq, hmono, hpos, hlimIcc, ?_⟩
  let diff : ℕ → ℝ :=
    fun k ↦ ((prefixCard A (seq k) : ℝ) - (prefixCardIcc A (seq k) : ℝ)) / (seq k : ℝ)
  have hdiff : Filter.Tendsto diff Filter.atTop (nhds 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hev := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hmono.tendsto_atTop).eventually (gt_mem_nhds hε)
    refine hev.mono fun k hk ↦ ?_
    dsimp only [diff, Function.comp_def] at hk ⊢
    have hdenom : |(seq k : ℝ)| = (seq k : ℝ) := abs_of_nonneg (Nat.cast_nonneg (seq k))
    rw [Real.dist_eq, sub_zero, abs_div, hdenom]
    exact (div_le_div_of_nonneg_right (abs_prefixCard_sub_prefixCardIcc_le_one A (seq k))
      (Nat.cast_nonneg (seq k))).trans_lt hk
  have hsum : Filter.Tendsto
      (fun k ↦ (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ) + diff k)
      Filter.atTop (nhds (upperNaturalDensity A)) := by
    simpa only [add_zero] using hlimIcc.add hdiff
  refine hsum.congr fun k ↦ ?_
  dsimp only [diff]
  rw [← add_div, add_sub_cancel]

/-- Every $A \subseteq \mathbb{N}$ admits a strictly increasing sequence $(n_k)_{k \in \mathbb{N}}$
of positive integers along which $|A \cap [0, n_k)| / n_k \to \overline{d}(A)$. -/
theorem exists_strictMono_pos_tendsto_upperNaturalDensity (A : Set ℕ) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ (∀ k, 0 < seq k) ∧
      Filter.Tendsto (fun k ↦ (prefixCard A (seq k) : ℝ) / (seq k : ℝ))
        Filter.atTop (nhds (upperNaturalDensity A)) := by
  obtain ⟨seq, hmono, hpos, _, hlim⟩ := exists_strictMono_pos_tendsto_upperNaturalDensity_both A
  exact ⟨seq, hmono, hpos, hlim⟩

/-- Subsequence comparison bound for `upperNaturalDensity` via `prefixCard`: if along a sequence
`seq` tending to `+∞`, the prefix ratios of `B` converge to `d` and satisfy
`c * (prefixCard B (seq k) / seq k) - err k ≤ prefixCard A (seq k) / seq k` eventually for an error
`err k → 0`, then `c * d ≤ upperNaturalDensity A`. -/
theorem le_upperNaturalDensity_of_tendsto_subseq_eventually {A B : Set ℕ} {seq : ℕ → ℕ}
    {c d : ℝ} {err : ℕ → ℝ} (hseq : Filter.Tendsto seq Filter.atTop Filter.atTop)
    (hB : Filter.Tendsto (fun k ↦ (prefixCard B (seq k) : ℝ) / (seq k : ℝ))
      Filter.atTop (nhds d))
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hle : ∀ᶠ k : ℕ in Filter.atTop,
      c * ((prefixCard B (seq k) : ℝ) / (seq k : ℝ)) - err k ≤
        (prefixCard A (seq k) : ℝ) / (seq k : ℝ)) :
    c * d ≤ upperNaturalDensity A := by
  let lhs : ℕ → ℝ := fun k ↦ c * ((prefixCard B (seq k) : ℝ) / (seq k : ℝ)) - err k
  let u : ℕ → ℝ := fun n ↦ (prefixCard A n : ℝ) / (n : ℝ)
  have hlim : Filter.Tendsto lhs Filter.atTop (nhds (c * d)) := by
    simpa only [sub_zero] using (hB.const_mul c).sub herr
  calc c * d = Filter.limsup lhs Filter.atTop := hlim.limsup_eq.symm
    _ ≤ Filter.limsup (u ∘ seq) Filter.atTop :=
        Filter.limsup_le_limsup hle hlim.isCoboundedUnder_le
          (hseq.isBoundedUnder_comp (isBoundedUnder_prefixCard_div A))
    _ ≤ Filter.limsup u Filter.atTop :=
        hseq.limsup_comp_le_limsup
          (Filter.isCoboundedUnder_le_of_le (Filter.map seq Filter.atTop) fun _ ↦ by positivity)
          (isBoundedUnder_prefixCard_div A)
    _ = upperNaturalDensity A := (upperNaturalDensity_eq_limsup_prefixCard A).symm

/-- Eventual prefix-ratio comparison bound for `upperNaturalDensity`: if
`c * (prefixCard B n / n) - err n ≤ prefixCard A n / n` eventually for `err n → 0`, then
`c * upperNaturalDensity B ≤ upperNaturalDensity A`. -/
theorem le_upperNaturalDensity_of_eventually_le {A B : Set ℕ} {c : ℝ} {err : ℕ → ℝ}
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hle : ∀ᶠ n : ℕ in Filter.atTop,
      c * ((prefixCard B n : ℝ) / (n : ℝ)) - err n ≤ (prefixCard A n : ℝ) / (n : ℝ)) :
    c * upperNaturalDensity B ≤ upperNaturalDensity A := by
  obtain ⟨seq, hmono, _, hlimB⟩ := exists_strictMono_pos_tendsto_upperNaturalDensity B
  exact le_upperNaturalDensity_of_tendsto_subseq_eventually hmono.tendsto_atTop hlimB
    (herr.comp hmono.tendsto_atTop) (hmono.tendsto_atTop.eventually hle)

/-- Subsequence comparison bound for `upperNaturalDensity` via `prefixCardIcc`: if along a sequence
`seq` tending to `+∞`, the `[1, seq k]` prefix ratios of `B` converge to `d` and satisfy
`c * (prefixCardIcc B (seq k) / seq k) - err k ≤ prefixCardIcc A (seq k) / seq k` eventually for an
error `err k → 0`, then `c * d ≤ upperNaturalDensity A`. -/
theorem le_upperNaturalDensity_of_tendsto_subseq_eventually_Icc {A B : Set ℕ} {seq : ℕ → ℕ}
    {c d : ℝ} {err : ℕ → ℝ} (hseq : Filter.Tendsto seq Filter.atTop Filter.atTop)
    (hB : Filter.Tendsto (fun k ↦ (prefixCardIcc B (seq k) : ℝ) / (seq k : ℝ))
      Filter.atTop (nhds d))
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hle : ∀ᶠ k : ℕ in Filter.atTop,
      c * ((prefixCardIcc B (seq k) : ℝ) / (seq k : ℝ)) - err k ≤
        (prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ)) :
    c * d ≤ upperNaturalDensity A := by
  let lhs : ℕ → ℝ := fun k ↦ c * ((prefixCardIcc B (seq k) : ℝ) / (seq k : ℝ)) - err k
  let u : ℕ → ℝ := fun N ↦ (prefixCardIcc A N : ℝ) / (N : ℝ)
  have hlim : Filter.Tendsto lhs Filter.atTop (nhds (c * d)) := by
    simpa only [sub_zero] using (hB.const_mul c).sub herr
  calc c * d = Filter.limsup lhs Filter.atTop := hlim.limsup_eq.symm
    _ ≤ Filter.limsup (u ∘ seq) Filter.atTop :=
        Filter.limsup_le_limsup hle hlim.isCoboundedUnder_le
          (hseq.isBoundedUnder_comp (isBoundedUnder_prefixCardIcc_div A))
    _ ≤ Filter.limsup u Filter.atTop :=
        hseq.limsup_comp_le_limsup
          (Filter.isCoboundedUnder_le_of_le (Filter.map seq Filter.atTop) fun _ ↦ by positivity)
          (isBoundedUnder_prefixCardIcc_div A)
    _ = upperNaturalDensity A := rfl

end SubsequenceAndComparison

end Dynamics
