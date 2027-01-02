/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# The monotone rearrangement on the line, for infinite measures

The one-dimensional transport problem with a convex cost, for transport *maps* between measures
on `ℝ` of possibly infinite mass. Let `μ` be σ-finite on `ℝ`, `T₀` a monotone map and `T` a
measurable map with the same image measure `T_# μ = T₀_# μ = ν`, and `c` convex with `c ≥ 0` and
`c 0 = 0`. Then

`∫ c(x - T₀ x) μ(dx) ≤ ∫ c(x - T x) μ(dx)`,

in `[0, ∞]`, as soon as the upper tails of `μ` and `ν` are finite wherever some mass lies below
them (`μ [s, ∞) = ∞ → μ (-∞, s) = 0`, and the same for `ν`). If moreover `c` is strictly convex,
`μ` is diffuse and the common cost is finite, then `T = T₀` `μ`-almost everywhere. This covers the
radial parts of Lévy measures: infinite near `0`, finite tails.

## The proof

* **Hinges** (`lintegral_ofReal_sub_le_of_comonotone`, `lintegral_ofReal_sub_le_of_comonotone'`).
  By the layer cake through upper level sets (`lintegral_ofReal_sub_eq_lintegral_measure_lt_le`),
  `∫ (a - b)⁺ dμ = ∫ μ ({s ≤ a} \ {s ≤ b}) ds`. A set `B` of the same mass as a set `B₀` nested
  with `{s ≤ a}` removes at least as much (`measure_sdiff_le_measure_sdiff_of_nested`), with no
  finiteness of `μ`: this is the Fréchet–Hoeffding bound, for maps and infinite measures.
* **A convex cost is a mixture of hinges** (`ConvexOn.exists_measure_hinge`):
  `c z = ∫ (z - k)⁺ m₊(dk) + ∫ (-z - k)⁺ m₋(dk)`, `m₊` and `m₋` the Stieltjes measures of the right
  derivatives of `c` on `[0, ∞)` and of `c(-·)` on `[0, ∞)`
  (`ConvexOn.exists_measure_ofReal_eq_lintegral_ofReal_sub`, through the fundamental theorem of
  calculus for right derivatives). Tonelli gives the inequality
  (`lintegral_ofReal_comp_sub_le_of_monotone`).
* **Uniqueness** (`ae_eq_of_lintegral_ofReal_comp_sub_le`). For a strictly convex `c`, `m₊` and `m₋`
  charge every open interval of `[0, ∞)`. Equal finite costs force equal hinge costs at
  `m₊`- and `m₋`-almost every threshold, hence (the equality cases
  `measure_sdiff_eq_zero_or_of_nested`, `ae_measure_sdiff_eq_zero_or_of_lintegral_ofReal_sub_le`)
  at almost every level `s` a set `{s ≤ T}` nested up to null sets with a countable dense family of
  half-lines; such a set is `{s ≤ T₀}` up to a null set (`measure_sdiff_eq_zero_of_ae_nested_Ici`,
  where diffuseness enters). The layer cake then gives `∫ |T - T₀| dμ = 0`.
* **Families** (`lintegral_lintegral_ofReal_comp_sub_le_of_monotone`,
  `ae_ae_eq_of_lintegral_lintegral_ofReal_comp_sub_le`): the same, fibre by fibre, for an s-finite
  kernel of source measures and jointly measurable families of maps.

## Differences from the classical statement

* Tau Ceti proves optimality of the quantile plan for probability measures and power or
  hinge costs (`TauCeti.lintegral_edist_rpow_quantileCoupling_le` and
  `TauCeti.lintegral_ofReal_sub_sub_quantileCoupling_le`). Its Brenier and Gangbo–McCann
  theorems give map uniqueness under stronger finite-mass source and cost assumptions.
  Here a globally monotone transport map is given, the measures and costs may be infinite,
  and finite-cost uniqueness among maps holds for strictly convex nonnegative displacement
  costs vanishing at zero under the stated tail and diffuseness hypotheses.
* `T₀` need only be monotone (not a bijection), `ν` need not be diffuse, and the inequality needs
  neither diffuseness nor strict convexity. The tail hypothesis cannot be dropped: for two copies
  of Lebesgue measure on `ℝ`, every translation is monotone and pushes one onto the other.

## References

* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics 58, AMS (2003),
  doi:10.1090/gsm/058, §2.2 (the monotone rearrangement, for probability measures).
* F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Springer (2015),
  doi:10.1007/978-3-319-20828-2, Theorem 2.9 (strictly convex displacement costs for
  probability measures).
* S. Cambanis, G. Simons and W. Stout, *Inequalities for `E k(X, Y)` when the marginals are fixed*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 36 (1976), 285–294, doi:10.1007/BF00532695
  (Theorem 2 for fixed-marginal bounds and Section 4 for convex displacement costs).
-/

@[expose] public section

open Set Filter Function
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-! ### The positive part of a difference, through upper level sets -/

/-- **The positive part of a difference, level by level, through upper level sets.**
`∫ (g - f)⁺ dμ = ∫ μ {f < s ≤ g} ds`. -/
theorem lintegral_ofReal_sub_eq_lintegral_measure_lt_le [SFinite μ] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (g x - f x) ∂μ = ∫⁻ s, μ {x | f x < s ∧ s ≤ g x} := by
  set F : Set (α × ℝ) := {q | f q.1 < q.2 ∧ q.2 ≤ g q.1}
  have hF : MeasurableSet F :=
    (measurableSet_lt (hf.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hg.comp measurable_fst))
  calc ∫⁻ x, ENNReal.ofReal (g x - f x) ∂μ = ∫⁻ x, volume (Prod.mk x ⁻¹' F) ∂μ := by
        refine lintegral_congr fun x => ?_
        have : Prod.mk x ⁻¹' F = Ioc (f x) (g x) := by ext s; simp [F]
        rw [this, Real.volume_Ioc]
    _ = μ.prod volume F := (Measure.prod_apply hF).symm
    _ = ∫⁻ s, μ {x | f x < s ∧ s ≤ g x} := Measure.prod_apply_symm hF

/-! ### Sets nested with a given set -/

/-- A set `B₀` nested with `A` removes from `A` no more mass than any set `B` of the same mass:
`μ (A \ B₀) ≤ μ (A \ B)`, provided `B₀` has finite mass unless its complement is null. -/
theorem measure_sdiff_le_measure_sdiff_of_nested {A B B₀ : Set α} (hB₀ : MeasurableSet B₀)
    (hBB₀ : μ B = μ B₀) (hnest : A ⊆ B₀ ∨ B₀ ⊆ A) (htop : μ B₀ = ∞ → μ B₀ᶜ = 0) :
    μ (A \ B₀) ≤ μ (A \ B) := by
  rcases hnest with h | h
  · rw [measure_mono_null (show A \ B₀ ⊆ ∅ from fun x hx => hx.2 (h hx.1)) measure_empty]
    exact zero_le
  · by_cases hB₀top : μ B₀ = ∞
    · rw [measure_mono_null (show A \ B₀ ⊆ B₀ᶜ from fun x hx => hx.2) (htop hB₀top)]
      exact zero_le
    · rw [measure_sdiff h hB₀.nullMeasurableSet hB₀top, ← hBB₀]
      exact le_measure_sdiff

/-- The mirror form: a set `A` nested with `B₀` loses no more mass to `B₀` than to any set `B` of
the same mass, `μ (B₀ \ A) ≤ μ (B \ A)`, provided `A` has finite mass unless its complement is
null. -/
theorem measure_sdiff_le_measure_sdiff_of_nested' {A B B₀ : Set α} (hA : MeasurableSet A)
    (hBB₀ : μ B = μ B₀) (hnest : A ⊆ B₀ ∨ B₀ ⊆ A) (htop : μ A = ∞ → μ Aᶜ = 0) :
    μ (B₀ \ A) ≤ μ (B \ A) := by
  rcases hnest with h | h
  · by_cases hAtop : μ A = ∞
    · rw [measure_mono_null (show B₀ \ A ⊆ Aᶜ from fun x hx => hx.2) (htop hAtop)]
      exact zero_le
    · rw [measure_sdiff h hA.nullMeasurableSet hAtop, ← hBB₀]
      exact le_measure_sdiff
  · rw [measure_mono_null (show B₀ \ A ⊆ ∅ from fun x hx => hx.2 (h hx.1)) measure_empty]
    exact zero_le

/-- Two functions with `a x < a y → b₀ x ≤ b₀ y` have nested upper level sets at every level. -/
theorem setOf_le_nested_of_comonotone {a b₀ : α → ℝ} (hco : ∀ x y, a x < a y → b₀ x ≤ b₀ y)
    (s : ℝ) : {x | s ≤ a x} ⊆ {x | s ≤ b₀ x} ∨ {x | s ≤ b₀ x} ⊆ {x | s ≤ a x} := by
  by_contra h
  simp only [not_or, not_subset, mem_ofPred_eq, not_le] at h
  obtain ⟨⟨x, hxa, hxb⟩, ⟨y, hyb, hya⟩⟩ := h
  exact absurd (hco y x (hya.trans_le hxa)) (not_le.2 (hxb.trans_le hyb))

/-! ### Hinge costs -/

/-- **The comonotone function minimises the hinge cost `(a - b)⁺`.** Let `b` and `b₀` have the
same upper tails under `μ`, and `b₀` be comonotone with `a`. Then `∫ (a - b₀)⁺ ≤ ∫ (a - b)⁺`,
provided `μ {s ≤ b₀}` is finite whenever `μ {b₀ < s}` is not zero. No finiteness of `μ` is
needed. -/
theorem lintegral_ofReal_sub_le_of_comonotone [SFinite μ] {a b b₀ : α → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hb₀ : Measurable b₀) (hlaw : ∀ s, μ {x | s ≤ b x} = μ {x | s ≤ b₀ x})
    (hco : ∀ x y, a x < a y → b₀ x ≤ b₀ y)
    (htop : ∀ s, μ {x | s ≤ b₀ x} = ∞ → μ {x | b₀ x < s} = 0) :
    ∫⁻ x, ENNReal.ofReal (a x - b₀ x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (a x - b x) ∂μ := by
  rw [lintegral_ofReal_sub_eq_lintegral_measure_lt_le hb₀ ha,
    lintegral_ofReal_sub_eq_lintegral_measure_lt_le hb ha]
  refine lintegral_mono fun s => ?_
  have e : ∀ c : α → ℝ, {x | c x < s ∧ s ≤ a x} = {x | s ≤ a x} \ {x | s ≤ c x} := fun c => by
    ext x
    simp [and_comm]
  have hc : {x | s ≤ b₀ x}ᶜ = {x | b₀ x < s} := by
    ext x
    simp
  rw [e, e]
  exact measure_sdiff_le_measure_sdiff_of_nested (measurableSet_le measurable_const hb₀)
    (hlaw s) (setOf_le_nested_of_comonotone hco s) fun h => hc ▸ htop s h

/-- **The comonotone function minimises the hinge cost `(b - a)⁺`**, the mirror of
`lintegral_ofReal_sub_le_of_comonotone`, provided `μ {s ≤ a}` is finite whenever `μ {a < s}` is
not zero. -/
theorem lintegral_ofReal_sub_le_of_comonotone' [SFinite μ] {a b b₀ : α → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hb₀ : Measurable b₀) (hlaw : ∀ s, μ {x | s ≤ b x} = μ {x | s ≤ b₀ x})
    (hco : ∀ x y, a x < a y → b₀ x ≤ b₀ y)
    (htop : ∀ s, μ {x | s ≤ a x} = ∞ → μ {x | a x < s} = 0) :
    ∫⁻ x, ENNReal.ofReal (b₀ x - a x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (b x - a x) ∂μ := by
  rw [lintegral_ofReal_sub_eq_lintegral_measure_lt_le ha hb₀,
    lintegral_ofReal_sub_eq_lintegral_measure_lt_le ha hb]
  refine lintegral_mono fun s => ?_
  have e : ∀ c : α → ℝ, {x | a x < s ∧ s ≤ c x} = {x | s ≤ c x} \ {x | s ≤ a x} := fun c => by
    ext x
    simp [and_comm]
  have hc : {x | s ≤ a x}ᶜ = {x | a x < s} := by
    ext x
    simp
  rw [e, e]
  exact measure_sdiff_le_measure_sdiff_of_nested' (measurableSet_le measurable_const ha)
    (hlaw s) (setOf_le_nested_of_comonotone hco s) fun h => hc ▸ htop s h

/-! ### The equality cases -/

/-- **The equality case of `measure_sdiff_le_measure_sdiff_of_nested`.** If `B` removes from `A`
no more than the nested set `B₀` of the same mass, and that is finite, then `A` and `B` are nested
up to null sets. -/
theorem measure_sdiff_eq_zero_or_of_nested {A B B₀ : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hB₀ : MeasurableSet B₀) (hBB₀ : μ B = μ B₀)
    (hnest : A ⊆ B₀ ∨ B₀ ⊆ A) (htop : μ B₀ = ∞ → μ B₀ᶜ = 0) (hle : μ (A \ B) ≤ μ (A \ B₀))
    (hfin : μ (A \ B₀) ≠ ∞) : μ (A \ B) = 0 ∨ μ (B \ A) = 0 := by
  rcases hnest with h | h
  · left
    exact nonpos_iff_eq_zero.1 (hle.trans (measure_mono_null
      (show A \ B₀ ⊆ ∅ from fun x hx => hx.2 (h hx.1)) measure_empty).le)
  by_cases hB₀top : μ B₀ = ∞
  · left
    exact nonpos_iff_eq_zero.1 (hle.trans (measure_mono_null
      (show A \ B₀ ⊆ B₀ᶜ from fun x hx => hx.2) (htop hB₀top)).le)
  right
  have hd : μ (A \ B₀) = μ A - μ B₀ := measure_sdiff h hB₀.nullMeasurableSet hB₀top
  have hAfin : μ A ≠ ∞ := by
    have e := measure_sdiff_add_inter (μ := μ) A hB₀
    rw [← e]
    exact ENNReal.add_ne_top.2 ⟨hfin, ne_top_of_le_ne_top hB₀top (measure_mono inter_subset_right)⟩
  have e1 := measure_inter_add_sdiff (μ := μ) A hB
  have key : μ B₀ ≤ μ (B ∩ A) := by
    have hle' : μ A + μ B₀ ≤ μ A + μ (A ∩ B) :=
      calc μ A + μ B₀ = μ (A ∩ B) + μ (A \ B) + μ B₀ := by rw [e1]
        _ ≤ μ (A ∩ B) + (μ A - μ B₀) + μ B₀ := by rw [← hd]; gcongr
        _ = μ A + μ (A ∩ B) := by
          rw [add_assoc, tsub_add_cancel_of_le (measure_mono h), add_comm]
    rw [inter_comm]
    exact ENNReal.le_of_add_le_add_left hAfin hle'
  have e2 := measure_inter_add_sdiff (μ := μ) B hA
  have hfinBA : μ (B ∩ A) ≠ ∞ := ne_top_of_le_ne_top hAfin (measure_mono inter_subset_right)
  have : μ (B ∩ A) + μ (B \ A) ≤ μ (B ∩ A) + 0 := by rw [e2, add_zero, hBB₀]; exact key
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfinBA this)

/-- **The equality case of `measure_sdiff_le_measure_sdiff_of_nested'`.** -/
theorem measure_sdiff_eq_zero_or_of_nested' {A B B₀ : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hBB₀ : μ B = μ B₀) (hnest : A ⊆ B₀ ∨ B₀ ⊆ A)
    (htop : μ A = ∞ → μ Aᶜ = 0) (hle : μ (B \ A) ≤ μ (B₀ \ A)) (hfin : μ (B₀ \ A) ≠ ∞) :
    μ (B \ A) = 0 ∨ μ (A \ B) = 0 := by
  rcases hnest with h | h
  swap
  · left
    exact nonpos_iff_eq_zero.1 (hle.trans (measure_mono_null
      (show B₀ \ A ⊆ ∅ from fun x hx => hx.2 (h hx.1)) measure_empty).le)
  by_cases hAtop : μ A = ∞
  · left
    exact measure_mono_null (show B \ A ⊆ Aᶜ from fun x hx => hx.2) (htop hAtop)
  right
  have hd : μ (B₀ \ A) = μ B₀ - μ A := measure_sdiff h hA.nullMeasurableSet hAtop
  have hB₀fin : μ B₀ ≠ ∞ := by
    have e := measure_sdiff_add_inter (μ := μ) B₀ hA
    rw [← e]
    exact ENNReal.add_ne_top.2 ⟨hfin, ne_top_of_le_ne_top hAtop (measure_mono inter_subset_right)⟩
  have e1 := measure_inter_add_sdiff (μ := μ) B hA
  have key : μ A ≤ μ (A ∩ B) := by
    have hle' : μ B₀ + μ A ≤ μ B₀ + μ (B ∩ A) :=
      calc μ B₀ + μ A = μ (B ∩ A) + μ (B \ A) + μ A := by rw [e1, hBB₀]
        _ ≤ μ (B ∩ A) + (μ B₀ - μ A) + μ A := by rw [← hd]; gcongr
        _ = μ B₀ + μ (B ∩ A) := by
          rw [add_assoc, tsub_add_cancel_of_le (measure_mono h), add_comm]
    rw [inter_comm]
    exact ENNReal.le_of_add_le_add_left hB₀fin hle'
  have e2 := measure_inter_add_sdiff (μ := μ) A hB
  have hfinAB : μ (A ∩ B) ≠ ∞ := ne_top_of_le_ne_top hAtop (measure_mono inter_subset_left)
  have : μ (A ∩ B) + μ (A \ B) ≤ μ (A ∩ B) + 0 := by rw [e2, add_zero]; exact key
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfinAB this)

/-- The measure of `{s ≤ a} \ {s ≤ c}` is measurable in the level `s`. -/
theorem measurable_measure_setOf_le_sdiff [SFinite μ] {a c : α → ℝ} (ha : Measurable a)
    (hc : Measurable c) : Measurable fun s => μ ({x | s ≤ a x} \ {x | s ≤ c x}) := by
  have hS : MeasurableSet {q : α × ℝ | c q.1 < q.2 ∧ q.2 ≤ a q.1} :=
    (measurableSet_lt (hc.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (ha.comp measurable_fst))
  convert measurable_measure_prodMk_right (μ := μ) hS using 2 with s
  congr 1
  ext x
  simp [and_comm]

/-- **The equality case of the hinge inequality.** If `b` does as well as the comonotone `b₀`
for the hinge cost `(a - b)⁺`, and that cost is finite, then at almost every level `s` the upper
level sets of `a` and `b` are nested up to `μ`-null sets. -/
theorem ae_measure_sdiff_eq_zero_or_of_lintegral_ofReal_sub_le [SFinite μ] {a b b₀ : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hb₀ : Measurable b₀)
    (hlaw : ∀ s, μ {x | s ≤ b x} = μ {x | s ≤ b₀ x}) (hco : ∀ x y, a x < a y → b₀ x ≤ b₀ y)
    (htop : ∀ s, μ {x | s ≤ b₀ x} = ∞ → μ {x | b₀ x < s} = 0)
    (hle : ∫⁻ x, ENNReal.ofReal (a x - b x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (a x - b₀ x) ∂μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (a x - b₀ x) ∂μ ≠ ∞) :
    ∀ᵐ s, μ ({x | s ≤ a x} \ {x | s ≤ b x}) = 0 ∨ μ ({x | s ≤ b x} \ {x | s ≤ a x}) = 0 := by
  have e : ∀ c : α → ℝ, ∀ s, {x | c x < s ∧ s ≤ a x} = {x | s ≤ a x} \ {x | s ≤ c x} :=
    fun c s => by ext x; simp [and_comm]
  have hc : ∀ s, {x | s ≤ b₀ x}ᶜ = {x | b₀ x < s} := fun s => by ext x; simp
  rw [lintegral_ofReal_sub_eq_lintegral_measure_lt_le hb ha,
    lintegral_ofReal_sub_eq_lintegral_measure_lt_le hb₀ ha] at hle
  rw [lintegral_ofReal_sub_eq_lintegral_measure_lt_le hb₀ ha] at hfin
  simp_rw [e] at hle hfin
  have hpt : ∀ s, μ ({x | s ≤ a x} \ {x | s ≤ b₀ x}) ≤ μ ({x | s ≤ a x} \ {x | s ≤ b x}) :=
    fun s => measure_sdiff_le_measure_sdiff_of_nested (measurableSet_le measurable_const hb₀)
      (hlaw s) (setOf_le_nested_of_comonotone hco s) fun h => hc s ▸ htop s h
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hpt) hfin
    (measurable_measure_setOf_le_sdiff ha hb).aemeasurable hle
  filter_upwards [hae, ae_lt_top (measurable_measure_setOf_le_sdiff ha hb₀) hfin] with s h1 h2
  exact measure_sdiff_eq_zero_or_of_nested (measurableSet_le measurable_const ha)
    (measurableSet_le measurable_const hb) (measurableSet_le measurable_const hb₀) (hlaw s)
    (setOf_le_nested_of_comonotone hco s) (fun h => hc s ▸ htop s h) h1.symm.le h2.ne

/-- **The equality case of the mirror hinge inequality.** -/
theorem ae_measure_sdiff_eq_zero_or_of_lintegral_ofReal_sub_le' [SFinite μ] {a b b₀ : α → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hb₀ : Measurable b₀)
    (hlaw : ∀ s, μ {x | s ≤ b x} = μ {x | s ≤ b₀ x}) (hco : ∀ x y, a x < a y → b₀ x ≤ b₀ y)
    (htop : ∀ s, μ {x | s ≤ a x} = ∞ → μ {x | a x < s} = 0)
    (hle : ∫⁻ x, ENNReal.ofReal (b x - a x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (b₀ x - a x) ∂μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (b₀ x - a x) ∂μ ≠ ∞) :
    ∀ᵐ s, μ ({x | s ≤ b x} \ {x | s ≤ a x}) = 0 ∨ μ ({x | s ≤ a x} \ {x | s ≤ b x}) = 0 := by
  have e : ∀ c : α → ℝ, ∀ s, {x | a x < s ∧ s ≤ c x} = {x | s ≤ c x} \ {x | s ≤ a x} :=
    fun c s => by ext x; simp [and_comm]
  have hc : ∀ s, {x | s ≤ a x}ᶜ = {x | a x < s} := fun s => by ext x; simp
  rw [lintegral_ofReal_sub_eq_lintegral_measure_lt_le ha hb,
    lintegral_ofReal_sub_eq_lintegral_measure_lt_le ha hb₀] at hle
  rw [lintegral_ofReal_sub_eq_lintegral_measure_lt_le ha hb₀] at hfin
  simp_rw [e] at hle hfin
  have hpt : ∀ s, μ ({x | s ≤ b₀ x} \ {x | s ≤ a x}) ≤ μ ({x | s ≤ b x} \ {x | s ≤ a x}) :=
    fun s => measure_sdiff_le_measure_sdiff_of_nested' (measurableSet_le measurable_const ha)
      (hlaw s) (setOf_le_nested_of_comonotone hco s) fun h => hc s ▸ htop s h
  have hae := ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hpt) hfin
    (measurable_measure_setOf_le_sdiff hb ha).aemeasurable hle
  filter_upwards [hae, ae_lt_top (measurable_measure_setOf_le_sdiff hb₀ ha) hfin] with s h1 h2
  exact measure_sdiff_eq_zero_or_of_nested' (measurableSet_le measurable_const ha)
    (measurableSet_le measurable_const hb) (hlaw s) (setOf_le_nested_of_comonotone hco s)
    (fun h => hc s ▸ htop s h) h1.symm.le h2.ne

/-! ### Convex functions as mixtures of hinges -/

/-- The right derivative of a function convex on `ℝ` is monotone. -/
theorem _root_.ConvexOn.monotone_derivWithin_Ioi {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) :
    Monotone fun x => derivWithin g (Ioi x) x := by
  have := hg.monotoneOn_rightDeriv
  rwa [interior_univ, monotoneOn_univ] at this

/-- **A convex function vanishing on `(-∞, 0]` is a mixture of hinges.** If `g` is convex on `ℝ`
and `g = 0` on `(-∞, 0]`, there is a σ-finite measure `m` (the Stieltjes measure of the right
derivative of `g`) with `g z = ∫ (z - k)⁺ m(dk)` for every `z`. If `g` is strictly convex on
`[0, ∞)`, then `m` charges every open interval of `[0, ∞)`. -/
theorem _root_.ConvexOn.exists_measure_ofReal_eq_lintegral_ofReal_sub {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) (hg0 : ∀ z ≤ 0, g z = 0) :
    ∃ m : Measure ℝ, SFinite m ∧ (∀ z, ENNReal.ofReal (g z) = ∫⁻ k, ENNReal.ofReal (z - k) ∂m) ∧
      (StrictConvexOn ℝ (Ici 0) g → ∀ a b, 0 ≤ a → a < b → 0 < m (Ioo a b)) := by
  set f : ℝ → ℝ := fun x => derivWithin g (Ioi x) x with hfdef
  have hf : Monotone f := hg.monotone_derivWithin_Ioi
  set F : StieltjesFunction ℝ := hf.stieltjesFunction with hFdef
  have hFf : ∀ x, F x = rightLim f x := fun x => rfl
  have hdiff : ∀ x, HasDerivWithinAt g (f x) (Ioi x) x := fun x =>
    hg.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have hcont : Continuous g := continuousOn_univ.1 (hg.continuousOn isOpen_univ)
  -- the right derivative vanishes on `(-∞, 0)`
  have hf0 : ∀ x < 0, f x = 0 := by
    intro x hx
    have h1 : g =ᶠ[𝓝[Ioi x] x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hx] with y hy using hg0 y hy.2.le
    change derivWithin g (Ioi x) x = 0
    rw [h1.derivWithin_eq (hg0 x hx.le)]
    simp
  have hF0 : ∀ x < 0, F x = 0 := by
    intro x hx
    rw [hFf]
    refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy using (hf0 y hy.2).symm
  have hFnn : ∀ x, 0 ≤ F x := by
    intro x
    rcases lt_or_ge x 0 with hx | hx
    · exact (hF0 x hx).ge
    · exact (hF0 (-1) (by norm_num)).symm.le.trans (F.mono (by linarith))
  have hFbot : Tendsto F atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun x hx => (hF0 x hx).symm)
  set m : Measure ℝ := F.measure
  have hmI : ∀ t, m (Iic t) = ENNReal.ofReal (F t) := fun t => by
    rw [F.measure_Iic hFbot t, sub_zero]
  refine ⟨m, inferInstance, fun z => ?_, fun hstrict a b ha hab => ?_⟩
  · -- the hinge mixture is `∫_{(-∞, z]} F`
    set S : Set (ℝ × ℝ) := {q | q.1 ≤ q.2 ∧ q.2 ≤ z}
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hA : ∫⁻ k, ENNReal.ofReal (z - k) ∂m = ∫⁻ t in Iic z, ENNReal.ofReal (F t) := by
      calc ∫⁻ k, ENNReal.ofReal (z - k) ∂m = ∫⁻ k, volume (Prod.mk k ⁻¹' S) ∂m := by
            refine lintegral_congr fun k => ?_
            have : Prod.mk k ⁻¹' S = Icc k z := by ext t; simp [S]
            rw [this, Real.volume_Icc]
        _ = m.prod volume S := (Measure.prod_apply hS).symm
        _ = ∫⁻ t, m ((fun k => (k, t)) ⁻¹' S) := Measure.prod_apply_symm hS
        _ = ∫⁻ t, (Iic z).indicator (fun t => ENNReal.ofReal (F t)) t := by
            refine lintegral_congr fun t => ?_
            by_cases ht : t ≤ z
            · have : (fun k => (k, t)) ⁻¹' S = Iic t := by ext k; simp [S, ht]
              rw [this, hmI, indicator_of_mem (show t ∈ Iic z from ht)]
            · have : (fun k => (k, t)) ⁻¹' S = ∅ := by ext k; simp [S, ht]
              rw [this, measure_empty, indicator_of_notMem (show t ∉ Iic z from ht)]
        _ = ∫⁻ t in Iic z, ENNReal.ofReal (F t) := lintegral_indicator measurableSet_Iic _
    rw [hA]
    rcases lt_or_ge z 0 with hz | hz
    · rw [hg0 z hz.le, ENNReal.ofReal_zero, setLIntegral_congr_fun measurableSet_Iic
        (g := fun _ => 0) fun t ht => by rw [hF0 t (lt_of_le_of_lt ht hz), ENNReal.ofReal_zero],
        lintegral_zero]
    · have hsplit : Iic z = Iic (-1) ∪ Ioc (-1) z := (Iic_union_Ioc_eq_Iic (by linarith)).symm
      have h1 : ∫⁻ t in Iic (-1), ENNReal.ofReal (F t) = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0) fun t ht => by
          rw [hF0 t (lt_of_le_of_lt ht (by norm_num)), ENNReal.ofReal_zero], lintegral_zero]
      have hint : IntegrableOn F (Ioc (-1) z) := (F.mono.intervalIntegrable (a := -1) (b := z)).1
      have h2 : ∫⁻ t in Ioc (-1) z, ENNReal.ofReal (F t) =
          ENNReal.ofReal (∫ t in (-1)..z, F t) := by
        rw [intervalIntegral.integral_of_le (by linarith),
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => hFnn t)]
      have hfF : ∫ t in (-1)..z, F t = ∫ t in (-1)..z, f t := by
        refine intervalIntegral.integral_congr_ae ?_
        have hnull : volume {x | ¬ContinuousAt f x} = 0 :=
          hf.countable_not_continuousAt.measure_zero _
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx _
        simp only [not_not] at hx
        rw [hFf]
        exact rightLim_eq_of_tendsto (hx.tendsto.mono_left nhdsWithin_le_nhds)
      have hftc : ∫ t in (-1)..z, f t = g z - g (-1) :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by linarith)
          hcont.continuousOn (fun x _ => hdiff x) (hf.intervalIntegrable)
      rw [hsplit, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl), h1, zero_add, h2,
        hfF, hftc, hg0 (-1) (by norm_num), sub_zero]
  · -- strict convexity: `m` charges `(a, b)`
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    obtain ⟨d, hcd, hdb⟩ := exists_between hcb
    have hc0 : (0 : ℝ) ≤ c := ha.trans hac.le
    have hd0 : (0 : ℝ) ≤ d := hc0.trans hcd.le
    have e1 : F a ≤ f c := by rw [hFf]; exact hf.rightLim_le hac
    have e2 : f c < slope g c d :=
      hstrict.rightDeriv_lt_slope hc0 hd0 hcd (hdiff c).differentiableWithinAt
    have e3 : slope g c d ≤ derivWithin g (Iio d) d :=
      hg.slope_le_leftDeriv (mem_univ _) (mem_univ _) hcd
        (hg.differentiableWithinAt_Iio_of_mem_interior (by simp))
    have e4 : derivWithin g (Iio d) d ≤ f d :=
      hg.leftDeriv_le_rightDeriv_of_mem_interior (by simp)
    have e5 : f d ≤ F d := by rw [hFf]; exact hf.le_rightLim le_rfl
    have e6 : F d ≤ leftLim F b := F.mono.le_leftLim hdb
    rw [F.measure_Ioo, ENNReal.ofReal_pos]
    linarith

/-- A convex function `c ≥ 0` with `c 0 = 0` is monotone on `[0, ∞)`. -/
theorem _root_.ConvexOn.monotoneOn_Ici_zero_of_nonneg {c : ℝ → ℝ} (hc : ConvexOn ℝ univ c)
    (hc0 : c 0 = 0) (hcnn : ∀ z, 0 ≤ c z) : MonotoneOn c (Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · exact le_rfl
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hx0
  · rw [hc0]
    exact hcnn y
  · refine hc.le_right_of_left_le (mem_univ 0) (mem_univ y) ?_ (by rw [hc0]; exact hcnn x)
    rw [openSegment_eq_Ioo (hx0.trans hxy)]
    exact ⟨hx0, hxy⟩

/-- The part `z ↦ c (max z 0)` of a convex function `c ≥ 0` with `c 0 = 0` on `[0, ∞)` is convex,
and vanishes on `(-∞, 0]`; it is strictly convex on `[0, ∞)` if `c` is strictly convex. -/
theorem _root_.ConvexOn.convexOn_comp_max_zero {c : ℝ → ℝ} (hc : ConvexOn ℝ univ c) (hc0 : c 0 = 0)
    (hcnn : ∀ z, 0 ≤ c z) : ConvexOn ℝ univ (fun z => c (max z 0)) := by
  have him : (fun z : ℝ => max z 0) '' univ = Ici 0 := by
    ext y
    simp only [image_univ, mem_range, mem_Ici]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ le_max_right z 0, fun hy => ⟨y, max_eq_left hy⟩⟩
  have hmax : ConvexOn ℝ univ (fun z : ℝ => max z 0) :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  exact (hc.subset (subset_univ _) (him ▸ convex_Ici 0)).comp hmax
    (him ▸ hc.monotoneOn_Ici_zero_of_nonneg hc0 hcnn)

/-- **A convex cost is a mixture of hinges on each side of `0`.** If `c` is convex on `ℝ`,
`c ≥ 0` and `c 0 = 0`, there are σ-finite measures `mp` and `mn` with
`c z = ∫ (z - k)⁺ mp(dk) + ∫ (-z - k)⁺ mn(dk)` for every `z`; if `c` is strictly convex, both
charge every open interval of `[0, ∞)`. -/
theorem _root_.ConvexOn.exists_measure_hinge {c : ℝ → ℝ} (hc : ConvexOn ℝ univ c) (hc0 : c 0 = 0)
    (hcnn : ∀ z, 0 ≤ c z) :
    ∃ mp mn : Measure ℝ, SFinite mp ∧ SFinite mn ∧
      (∀ z, ENNReal.ofReal (c z) =
        ∫⁻ k, ENNReal.ofReal (z - k) ∂mp + ∫⁻ k, ENNReal.ofReal (-z - k) ∂mn) ∧
      (StrictConvexOn ℝ univ c → ∀ a b, 0 ≤ a → a < b → 0 < mp (Ioo a b) ∧ 0 < mn (Ioo a b)) := by
  set c' : ℝ → ℝ := fun z => c (-z)
  have hc' : ConvexOn ℝ univ c' := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := hc.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    simp only [smul_eq_mul, c'] at this ⊢
    rwa [show -(a * x + b * y) = a * -x + b * -y by ring]
  have hc'0 : c' 0 = 0 := by simp [c', hc0]
  have hc'nn : ∀ z, 0 ≤ c' z := fun z => hcnn _
  obtain ⟨mp, hmp, hrepp, hposp⟩ :=
    (hc.convexOn_comp_max_zero hc0 hcnn).exists_measure_ofReal_eq_lintegral_ofReal_sub
    (fun z hz => by simp [max_eq_right hz, hc0])
  obtain ⟨mn, hmn, hrepn, hposn⟩ :=
    (hc'.convexOn_comp_max_zero hc'0 hc'nn).exists_measure_ofReal_eq_lintegral_ofReal_sub
    (fun z hz => by simp [max_eq_right hz, hc'0])
  refine ⟨mp, mn, hmp, hmn, fun z => ?_, fun hstrict a b ha hab => ⟨hposp ?_ a b ha hab,
    hposn ?_ a b ha hab⟩⟩
  · rw [← hrepp, ← hrepn, ← ENNReal.ofReal_add (hcnn _) (hc'nn _)]
    congr 1
    rcases le_total 0 z with hz | hz
    · simp [c', max_eq_left hz, max_eq_right (neg_nonpos.2 hz), hc0]
    · simp [c', max_eq_right hz, max_eq_left (neg_nonneg.2 hz), hc0]
  · refine (hstrict.subset (subset_univ _) (convex_Ici 0)).congr fun z hz => ?_
    simp [max_eq_left (show (0 : ℝ) ≤ z from hz)]
  · have h' : StrictConvexOn ℝ (Ici 0) c' := by
      refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
      have := hstrict.2 (mem_univ (-x)) (mem_univ (-y)) (neg_injective.ne hxy) ha hb hab
      simp only [smul_eq_mul, c'] at this ⊢
      rwa [show -(a * x + b * y) = a * -x + b * -y by ring]
    exact h'.congr fun z hz => by simp [c', max_eq_left (show (0 : ℝ) ≤ z from hz)]

/-! ### The fibre problem on the line: the monotone map is optimal -/

section Line

variable {μ : Measure ℝ}

/-- **The cost of a map as a mixture of hinge costs.** If `c z = ∫ (z - k)⁺ mp(dk) +
∫ (-z - k)⁺ mn(dk)`, then `∫ c(x - T x) μ(dx)` is the `mp`-mixture of the hinge costs
`∫ (x - k - T x)⁺ μ(dx)` plus the `mn`-mixture of the hinge costs `∫ (T x - x - k)⁺ μ(dx)`. -/
theorem lintegral_ofReal_comp_sub_eq_lintegral_hinge [SFinite μ] {c : ℝ → ℝ} {mp mn : Measure ℝ}
    [SFinite mp] [SFinite mn]
    (hrep : ∀ z, ENNReal.ofReal (c z) =
      ∫⁻ k, ENNReal.ofReal (z - k) ∂mp + ∫⁻ k, ENNReal.ofReal (-z - k) ∂mn)
    {T : ℝ → ℝ} (hT : Measurable T) :
    ∫⁻ x, ENNReal.ofReal (c (x - T x)) ∂μ =
      ∫⁻ k, ∫⁻ x, ENNReal.ofReal ((x - k) - T x) ∂μ ∂mp +
        ∫⁻ k, ∫⁻ x, ENNReal.ofReal (T x - (x + k)) ∂μ ∂mn := by
  have h1 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1 - T q.1 - q.2) := by fun_prop
  have h2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (-(q.1 - T q.1) - q.2) := by fun_prop
  simp_rw [hrep]
  rw [lintegral_add_left h1.lintegral_prod_right']
  congr 1
  · rw [lintegral_lintegral_swap h1.aemeasurable]
    refine lintegral_congr fun k => lintegral_congr fun x => ?_
    ring_nf
  · rw [lintegral_lintegral_swap h2.aemeasurable]
    refine lintegral_congr fun k => lintegral_congr fun x => ?_
    ring_nf

/-- The upper tails of a map, `μ {s ≤ T x} = (T_# μ) [s, ∞)`. -/
theorem measure_setOf_le_eq_map_Ici {T : ℝ → ℝ} (hT : Measurable T) (s : ℝ) :
    μ {x | s ≤ T x} = μ.map T (Ici s) := by
  rw [Measure.map_apply hT measurableSet_Ici]
  rfl

/-- Equal image measures give equal masses to the upper level sets. -/
private theorem measure_setOf_le_eq_of_map_eq {T₀ T : ℝ → ℝ} (hT₀ : Measurable T₀)
    (hT : Measurable T) (hlaw : μ.map T = μ.map T₀) (s : ℝ) :
    μ {x | s ≤ T x} = μ {x | s ≤ T₀ x} := by
  rw [measure_setOf_le_eq_map_Ici hT, measure_setOf_le_eq_map_Ici hT₀, hlaw]

/-- The tail hypothesis on `T₀_# μ`, read through the upper level sets of `T₀`. -/
private theorem measure_setOf_lt_eq_zero_of_map {T₀ : ℝ → ℝ} (hT₀ : Measurable T₀)
    (hν : ∀ s, μ.map T₀ (Ici s) = ∞ → μ.map T₀ (Iio s) = 0) (s : ℝ)
    (hs : μ {x | s ≤ T₀ x} = ∞) : μ {x | T₀ x < s} = 0 := by
  rw [measure_setOf_le_eq_map_Ici hT₀] at hs
  have := hν s hs
  rwa [Measure.map_apply hT₀ measurableSet_Iio] at this

/-- The tail hypothesis on `μ`, read through the upper level sets of `x ↦ x + k`. -/
private theorem measure_setOf_add_lt_eq_zero (hμ : ∀ s, μ (Ici s) = ∞ → μ (Iio s) = 0)
    (k s : ℝ) (hs : μ {x : ℝ | s ≤ x + k} = ∞) : μ {x : ℝ | x + k < s} = 0 := by
  have e1 : {x : ℝ | s ≤ x + k} = Ici (s - k) := by ext x; simp
  have e2 : {x : ℝ | x + k < s} = Iio (s - k) := by ext x; simp [lt_sub_iff_add_lt]
  rw [e1] at hs
  rw [e2]
  exact hμ _ hs

/-- **The monotone rearrangement is optimal, for infinite measures** (the one-dimensional
transport problem with a convex cost). Let `μ` be a σ-finite measure on `ℝ`, `T₀` a monotone map
and `T` a measurable map with the same image `T_# μ = T₀_# μ = ν`, and `c` convex with `c ≥ 0`
and `c 0 = 0`. If the upper tails `μ [s, ∞)` and `ν [s, ∞)` are finite except where the measure
below `s` vanishes, then `∫ c(x - T₀ x) μ(dx) ≤ ∫ c(x - T x) μ(dx)`. The masses may be infinite,
and the costs too. -/
theorem lintegral_ofReal_comp_sub_le_of_monotone [SFinite μ] {c : ℝ → ℝ} (hc : ConvexOn ℝ univ c)
    (hc0 : c 0 = 0) (hcnn : ∀ z, 0 ≤ c z) {T₀ T : ℝ → ℝ} (hT₀ : Monotone T₀) (hT : Measurable T)
    (hlaw : μ.map T = μ.map T₀) (hμ : ∀ s, μ (Ici s) = ∞ → μ (Iio s) = 0)
    (hν : ∀ s, μ.map T₀ (Ici s) = ∞ → μ.map T₀ (Iio s) = 0) :
    ∫⁻ x, ENNReal.ofReal (c (x - T₀ x)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (c (x - T x)) ∂μ := by
  obtain ⟨mp, mn, hmp, hmn, hrep, -⟩ := hc.exists_measure_hinge hc0 hcnn
  have hT₀m := hT₀.measurable
  have hlaw' := measure_setOf_le_eq_of_map_eq hT₀m hT hlaw
  rw [lintegral_ofReal_comp_sub_eq_lintegral_hinge hrep hT₀m,
    lintegral_ofReal_comp_sub_eq_lintegral_hinge hrep hT]
  exact add_le_add (lintegral_mono fun k => lintegral_ofReal_sub_le_of_comonotone (by fun_prop) hT
      hT₀m hlaw' (fun x y h => hT₀ (by linarith)) (measure_setOf_lt_eq_zero_of_map hT₀m hν))
    (lintegral_mono fun k => lintegral_ofReal_sub_le_of_comonotone' (by fun_prop) hT hT₀m hlaw'
      (fun x y h => hT₀ (by linarith)) (measure_setOf_add_lt_eq_zero hμ k))

/-- A set of finite mass `M` that is nested with `C` up to null sets is contained in `C` up to a
null set if `M ≤ μ C`, and contains `C` up to a null set if `μ C ≤ M`. -/
theorem measure_sdiff_eq_zero_of_le_of_ae_nested {X C : Set ℝ} (hX : MeasurableSet X)
    (hC : MeasurableSet C) {M : ℝ≥0∞} (hM : M ≠ ∞) (hXM : μ X = M)
    (halt : μ (C \ X) = 0 ∨ μ (X \ C) = 0) :
    (M ≤ μ C → μ (X \ C) = 0) ∧ (μ C ≤ M → μ (C \ X) = 0) := by
  have e1 := measure_inter_add_sdiff (μ := μ) C hX
  have e2 := measure_inter_add_sdiff (μ := μ) X hC
  have hfin : μ (X ∩ C) ≠ ∞ := ne_top_of_le_ne_top (hXM ▸ hM) (measure_mono inter_subset_left)
  refine ⟨fun hle => halt.elim (fun h => ?_) id, fun hle => halt.elim id fun h => ?_⟩
  · rw [h, add_zero, inter_comm] at e1
    have : μ (X ∩ C) + μ (X \ C) ≤ μ (X ∩ C) + 0 := by rw [e2, hXM, add_zero, e1]; exact hle
    exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfin this)
  · rw [h, add_zero, hXM] at e2
    rw [inter_comm] at e1
    have : μ (X ∩ C) + μ (C \ X) ≤ μ (X ∩ C) + 0 := by rw [e1, add_zero, e2]; exact hle
    exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left hfin this)

/-- **A set nested with a dense family of half-lines is determined by its mass.** Let `μ` be a
diffuse measure on `ℝ`, `B₀` an upper set and `B` a measurable set with the same mass and the
same complementary mass. If `B` is nested up to null sets with every half-line `[u i, ∞)` of a
countable dense family, then `B = B₀` up to null sets. -/
theorem measure_sdiff_eq_zero_of_ae_nested_Ici [NullSingletonClass μ] {B B₀ : Set ℝ}
    (hB : MeasurableSet B) (hB₀ : MeasurableSet B₀) (hBB₀ : μ B = μ B₀) (hBc : μ Bᶜ = μ B₀ᶜ)
    (hup : IsUpperSet B₀)
    (htop : μ B₀ = ∞ → μ B₀ᶜ = 0) {ι : Type*} [Countable ι] (u : ι → ℝ)
    (hu : ∀ x y, x < y → ∃ i, x < u i ∧ u i < y)
    (halt : ∀ i, μ (Ici (u i) \ B) = 0 ∨ μ (B \ Ici (u i)) = 0) :
    μ (B \ B₀) = 0 ∧ μ (B₀ \ B) = 0 := by
  by_cases hM : μ B₀ = ∞
  · have h0 := htop hM
    exact ⟨measure_mono_null (fun x hx => hx.2) h0,
      measure_mono_null (fun x hx => hx.2) (hBc ▸ h0)⟩
  have hB₀alt : ∀ i, μ (Ici (u i) \ B₀) = 0 ∨ μ (B₀ \ Ici (u i)) = 0 := fun i => by
    rcases hup.total (IsUpperSet.Ici (u i)) with h | h
    · exact Or.inr (measure_mono_null (show B₀ \ Ici (u i) ⊆ ∅ from fun x hx => hx.2 (h hx.1))
        measure_empty)
    · exact Or.inl (measure_mono_null (show Ici (u i) \ B₀ ⊆ ∅ from fun x hx => hx.2 (h hx.1))
        measure_empty)
  set M := μ B₀
  have hB' := fun i => measure_sdiff_eq_zero_of_le_of_ae_nested hB measurableSet_Ici hM hBB₀
    (halt i)
  have hB₀' := fun i => measure_sdiff_eq_zero_of_le_of_ae_nested hB₀ measurableSet_Ici hM rfl
    (hB₀alt i)
  set S : Set ℝ := {x | ∀ i, (M ≤ μ (Ici (u i)) → u i ≤ x) ∧ (μ (Ici (u i)) ≤ M → x < u i)}
  have hS : S.Subsingleton := by
    intro x hx y hy
    by_contra hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · obtain ⟨i, hxi, hiy⟩ := hu x y h
      have h1 : ¬M ≤ μ (Ici (u i)) := fun h' => absurd ((hx i).1 h') (not_le.2 hxi)
      exact absurd ((hy i).2 (not_le.1 h1).le) (not_lt.2 hiy.le)
    · obtain ⟨i, hyi, hix⟩ := hu y x h
      have h1 : ¬M ≤ μ (Ici (u i)) := fun h' => absurd ((hy i).1 h') (not_le.2 hyi)
      exact absurd ((hx i).2 (not_le.1 h1).le) (not_lt.2 hix.le)
  set N : ι → Set ℝ := fun i =>
    {x | M ≤ μ (Ici (u i)) ∧ x ∈ (B \ Ici (u i)) ∪ (B₀ \ Ici (u i))} ∪
      {x | μ (Ici (u i)) ≤ M ∧ x ∈ (Ici (u i) \ B) ∪ (Ici (u i) \ B₀)}
  have hN : ∀ i, μ (N i) = 0 := fun i => by
    refine measure_union_null ?_ ?_
    · by_cases h : M ≤ μ (Ici (u i))
      · exact measure_mono_null (fun x hx => hx.2)
          (measure_union_null ((hB' i).1 h) ((hB₀' i).1 h))
      · exact measure_mono_null (fun x hx => absurd hx.1 h) measure_empty
    · by_cases h : μ (Ici (u i)) ≤ M
      · exact measure_mono_null (fun x hx => hx.2)
          (measure_union_null ((hB' i).2 h) ((hB₀' i).2 h))
      · exact measure_mono_null (fun x hx => absurd hx.1 h) measure_empty
  have hnull : μ (S ∪ ⋃ i, N i) = 0 :=
    measure_union_null (hS.measure_zero μ) (measure_iUnion_null hN)
  have hsub : ∀ {X Y : Set ℝ}, (X = B ∧ Y = B₀ ∨ X = B₀ ∧ Y = B) → X \ Y ⊆ S ∪ ⋃ i, N i := by
    intro X Y hXY x hx
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    right
    simp only [S, mem_ofPred_eq, not_forall, not_and_or] at hxS
    obtain ⟨i, hi⟩ := hxS
    refine mem_iUnion.2 ⟨i, ?_⟩
    rcases hi with ⟨hle, hlt⟩ | ⟨hle, hge⟩
    · refine Or.inl ⟨hle, ?_⟩
      have hxu : x ∉ Ici (u i) := fun h => hlt h
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hx.1, hxu⟩
      · exact Or.inr ⟨hx.1, hxu⟩
    · refine Or.inr ⟨hle, ?_⟩
      have hxu : x ∈ Ici (u i) := not_lt.1 hge
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hxu, hx.2⟩
      · exact Or.inl ⟨hxu, hx.2⟩
  exact ⟨measure_mono_null (hsub (Or.inl ⟨rfl, rfl⟩)) hnull,
    measure_mono_null (hsub (Or.inr ⟨rfl, rfl⟩)) hnull⟩

/-- **The monotone rearrangement is the unique optimal map, for infinite measures.** In the
setting of `lintegral_ofReal_comp_sub_le_of_monotone`, let `μ` be diffuse and `c` strictly
convex. If the measurable map `T` with `T_# μ = T₀_# μ` costs no more than the monotone map `T₀`,
and that cost is finite, then `T = T₀` `μ`-almost everywhere. -/
theorem ae_eq_of_lintegral_ofReal_comp_sub_le [SFinite μ] [NullSingletonClass μ] {c : ℝ → ℝ}
    (hc : StrictConvexOn ℝ univ c) (hc0 : c 0 = 0) (hcnn : ∀ z, 0 ≤ c z) {T₀ T : ℝ → ℝ}
    (hT₀ : Monotone T₀) (hT : Measurable T) (hlaw : μ.map T = μ.map T₀)
    (hμ : ∀ s, μ (Ici s) = ∞ → μ (Iio s) = 0)
    (hν : ∀ s, μ.map T₀ (Ici s) = ∞ → μ.map T₀ (Iio s) = 0)
    (hle : ∫⁻ x, ENNReal.ofReal (c (x - T x)) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (c (x - T₀ x)) ∂μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (c (x - T₀ x)) ∂μ ≠ ∞) : T =ᵐ[μ] T₀ := by
  obtain ⟨mp, mn, hmp, hmn, hrep, hpos⟩ := hc.convexOn.exists_measure_hinge hc0 hcnn
  specialize hpos hc
  have hT₀m := hT₀.measurable
  have hlaw' := measure_setOf_le_eq_of_map_eq hT₀m hT hlaw
  have htop₀ := measure_setOf_lt_eq_zero_of_map hT₀m hν
  have hcoP : ∀ k, ∀ x y : ℝ, x - k < y - k → T₀ x ≤ T₀ y := fun k x y h => hT₀ (by linarith)
  have hcoN : ∀ k, ∀ x y : ℝ, x + k < y + k → T₀ x ≤ T₀ y := fun k x y h => hT₀ (by linarith)
  have htopN := measure_setOf_add_lt_eq_zero hμ
  -- the hinge costs
  set Hp : (ℝ → ℝ) → ℝ → ℝ≥0∞ := fun S k => ∫⁻ x, ENNReal.ofReal ((x - k) - S x) ∂μ
  set Hn : (ℝ → ℝ) → ℝ → ℝ≥0∞ := fun S k => ∫⁻ x, ENNReal.ofReal (S x - (x + k)) ∂μ
  have hHpm : ∀ S : ℝ → ℝ, Measurable S → Measurable (Hp S) := fun S hS =>
    (by fun_prop : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal ((q.1 - q.2) - S q.1)).lintegral_prod_left'
  have hHnm : ∀ S : ℝ → ℝ, Measurable S → Measurable (Hn S) := fun S hS =>
    (by fun_prop : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (S q.1 - (q.1 + q.2))).lintegral_prod_left'
  have hp_le : ∀ k, Hp T₀ k ≤ Hp T k := fun k =>
    lintegral_ofReal_sub_le_of_comonotone (by fun_prop) hT hT₀m hlaw' (hcoP k) htop₀
  have hn_le : ∀ k, Hn T₀ k ≤ Hn T k := fun k =>
    lintegral_ofReal_sub_le_of_comonotone' (by fun_prop) hT hT₀m hlaw' (hcoN k) (htopN k)
  rw [lintegral_ofReal_comp_sub_eq_lintegral_hinge hrep hT,
    lintegral_ofReal_comp_sub_eq_lintegral_hinge hrep hT₀m] at hle
  rw [lintegral_ofReal_comp_sub_eq_lintegral_hinge hrep hT₀m] at hfin
  change ∫⁻ k, Hp T k ∂mp + ∫⁻ k, Hn T k ∂mn ≤ ∫⁻ k, Hp T₀ k ∂mp + ∫⁻ k, Hn T₀ k ∂mn at hle
  change ∫⁻ k, Hp T₀ k ∂mp + ∫⁻ k, Hn T₀ k ∂mn ≠ ∞ at hfin
  have hPfin : ∫⁻ k, Hp T₀ k ∂mp ≠ ∞ := ne_top_of_le_ne_top hfin le_self_add
  have hNfin : ∫⁻ k, Hn T₀ k ∂mn ≠ ∞ := ne_top_of_le_ne_top hfin le_add_self
  have hP : ∫⁻ k, Hp T k ∂mp ≤ ∫⁻ k, Hp T₀ k ∂mp := by
    have hN : ∫⁻ k, Hn T k ∂mn ≠ ∞ := ne_top_of_le_ne_top hfin (le_add_self.trans hle)
    exact ENNReal.le_of_add_le_add_right hN (hle.trans (add_le_add le_rfl (lintegral_mono hn_le)))
  have hN : ∫⁻ k, Hn T k ∂mn ≤ ∫⁻ k, Hn T₀ k ∂mn := by
    have hP' : ∫⁻ k, Hp T k ∂mp ≠ ∞ := ne_top_of_le_ne_top hfin (le_self_add.trans hle)
    exact ENNReal.le_of_add_le_add_left hP' (hle.trans (add_le_add (lintegral_mono hp_le) le_rfl))
  have hGp : ∀ᵐ k ∂mp, Hp T₀ k = Hp T k ∧ Hp T₀ k < ∞ :=
    (ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hp_le) hPfin (hHpm T hT).aemeasurable hP).and
      (ae_lt_top (hHpm T₀ hT₀m) hPfin)
  have hGn : ∀ᵐ k ∂mn, Hn T₀ k = Hn T k ∧ Hn T₀ k < ∞ :=
    (ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hn_le) hNfin (hHnm T hT).aemeasurable hN).and
      (ae_lt_top (hHnm T₀ hT₀m) hNfin)
  -- countably many good thresholds, dense in `[0, ∞)`
  have hex : ∀ (m : Measure ℝ) (P : ℝ → Prop), (∀ᵐ k ∂m, P k) →
      (∀ a b : ℝ, 0 ≤ a → a < b → 0 < m (Ioo a b)) →
      ∀ i : {pq : ℚ × ℚ // 0 ≤ pq.1 ∧ pq.1 < pq.2}, ∃ k, k ∈ Ioo (i.val.1 : ℝ) i.val.2 ∧ P k := by
    intro m P hP hm i
    by_contra h
    push Not at h
    have h0 : m (Ioo (i.val.1 : ℝ) i.val.2) = 0 :=
      measure_mono_null (fun k hk => h k hk) (ae_iff.1 hP)
    exact (hm _ _ (by exact_mod_cast i.property.1) (by exact_mod_cast i.property.2)).ne' h0
  choose kp hkp using hex mp _ hGp fun a b ha hab => (hpos a b ha hab).1
  choose kn hkn using hex mn _ hGn fun a b ha hab => (hpos a b ha hab).2
  -- at almost every level, the upper level sets are nested with a dense family of half-lines
  have hsp := fun i => ae_measure_sdiff_eq_zero_or_of_lintegral_ofReal_sub_le
    (a := fun x : ℝ => x - kp i) (by fun_prop) hT hT₀m hlaw' (hcoP (kp i)) htop₀
    (hkp i).2.1.symm.le (hkp i).2.2.ne
  have hsn := fun i => ae_measure_sdiff_eq_zero_or_of_lintegral_ofReal_sub_le'
    (a := fun x : ℝ => x + kn i) (by fun_prop) hT hT₀m hlaw' (hcoN (kn i)) (htopN (kn i))
    (hkn i).2.1.symm.le (hkn i).2.2.ne
  have hsd : ∀ᵐ s, μ ({x | s ≤ T x} \ {x | s ≤ T₀ x}) = 0 ∧
      μ ({x | s ≤ T₀ x} \ {x | s ≤ T x}) = 0 := by
    filter_upwards [ae_all_iff.2 hsp, ae_all_iff.2 hsn] with s h1 h2
    have hBc : μ {x | s ≤ T x}ᶜ = μ {x | s ≤ T₀ x}ᶜ := by
      have e : ∀ S : ℝ → ℝ, {x | s ≤ S x}ᶜ = S ⁻¹' Iio s := fun S => by ext x; simp
      rw [e, e, ← Measure.map_apply hT measurableSet_Iio,
        ← Measure.map_apply hT₀m measurableSet_Iio, hlaw]
    have hc : {x | s ≤ T₀ x}ᶜ = {x | T₀ x < s} := by ext x; simp
    refine measure_sdiff_eq_zero_of_ae_nested_Ici (measurableSet_le measurable_const hT)
      (measurableSet_le measurable_const hT₀m) (hlaw' s) hBc
      (fun x y hxy hx => le_trans hx (hT₀ hxy)) (fun h => hc ▸ htop₀ s h)
      (Sum.elim (fun i => s + kp i) fun i => s - kn i) ?_ ?_
    · intro x y hxy
      rcases lt_or_ge s y with hsy | hys
      · have hlt : max x s - s < y - s := by
          have : max x s < y := max_lt hxy hsy
          linarith
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
        have hp0 : (0 : ℝ) ≤ p := by
          have : (0 : ℝ) ≤ max x s - s := by linarith [le_max_right x s]
          linarith
        have hk := (hkp ⟨(p, q), by exact_mod_cast hp0, by exact_mod_cast hq1⟩).1
        refine ⟨Sum.inl ⟨(p, q), by exact_mod_cast hp0, by exact_mod_cast hq1⟩, ?_, ?_⟩
        · simp only [Sum.elim_inl]
          linarith [le_max_left x s, hk.1]
        · simp only [Sum.elim_inl]
          linarith [hk.2]
      · have hlt : s - y < s - x := by linarith
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
        have hp0 : (0 : ℝ) ≤ p := by linarith
        have hk := (hkn ⟨(p, q), by exact_mod_cast hp0, by exact_mod_cast hq1⟩).1
        refine ⟨Sum.inr ⟨(p, q), by exact_mod_cast hp0, by exact_mod_cast hq1⟩, ?_, ?_⟩
        · simp only [Sum.elim_inr]
          linarith [hk.2]
        · simp only [Sum.elim_inr]
          linarith [hk.1]
    · rintro (i | i)
      · have e : {x : ℝ | s ≤ x - kp i} = Ici (s + kp i) := by ext x; simp [le_sub_iff_add_le]
        have := h1 i
        rw [e] at this
        exact this
      · have e : {x : ℝ | s ≤ x + kn i} = Ici (s - kn i) := by ext x; simp
        have := h2 i
        rw [e] at this
        exact this.symm
  -- conclusion through the layer cake
  have e : ∀ S S' : ℝ → ℝ, ∀ s, {x | S' x < s ∧ s ≤ S x} = {x | s ≤ S x} \ {x | s ≤ S' x} :=
    fun S S' s => by ext x; simp [and_comm]
  have h1 : ∫⁻ x, ENNReal.ofReal (T x - T₀ x) ∂μ = 0 := by
    rw [lintegral_ofReal_sub_eq_lintegral_measure_lt_le hT₀m hT]
    simp_rw [e]
    exact (lintegral_congr_ae (hsd.mono fun s hs => hs.1)).trans lintegral_zero
  have h2 : ∫⁻ x, ENNReal.ofReal (T₀ x - T x) ∂μ = 0 := by
    rw [lintegral_ofReal_sub_eq_lintegral_measure_lt_le hT hT₀m]
    simp_rw [e]
    exact (lintegral_congr_ae (hsd.mono fun s hs => hs.2)).trans lintegral_zero
  rw [lintegral_eq_zero_iff (by fun_prop)] at h1 h2
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, tsub_le_iff_right, zero_add] at hx1 hx2
  exact le_antisymm hx1 hx2

end Line

/-! ### Families of fibre problems -/

section Family

open ProbabilityTheory

variable {P : Type*} {mP : MeasurableSpace P} {κ : Measure P} {μ : Kernel P ℝ} [IsSFiniteKernel μ]

/-- A function convex on `ℝ` is measurable. -/
theorem _root_.ConvexOn.measurable_of_univ {c : ℝ → ℝ} (hc : ConvexOn ℝ univ c) :
    Measurable c :=
  (continuousOn_univ.1 (hc.continuousOn isOpen_univ)).measurable

/-- **The monotone rearrangement is optimal fibre by fibre.** For a family of fibre problems
indexed by `p` (a time, a direction or an outcome, say), with source measures `μ p` (an s-finite
kernel) and a measure `κ` on the indices, a family `T₀` of monotone maps minimises the integrated
cost `∫ ∫ c(x - T p x) μ p (dx) κ(dp)` among the jointly measurable families `T` with the same
image measures, under the tail hypotheses of `lintegral_ofReal_comp_sub_le_of_monotone` at
`κ`-almost every index. -/
theorem lintegral_lintegral_ofReal_comp_sub_le_of_monotone {c : ℝ → ℝ} (hc : ConvexOn ℝ univ c)
    (hc0 : c 0 = 0) (hcnn : ∀ z, 0 ≤ c z) {T₀ T : P → ℝ → ℝ} (hT₀ : ∀ p, Monotone (T₀ p))
    (hT : Measurable (uncurry T)) (hlaw : ∀ᵐ p ∂κ, (μ p).map (T p) = (μ p).map (T₀ p))
    (hμ : ∀ᵐ p ∂κ, ∀ s, μ p (Ici s) = ∞ → μ p (Iio s) = 0)
    (hν : ∀ᵐ p ∂κ, ∀ s, (μ p).map (T₀ p) (Ici s) = ∞ → (μ p).map (T₀ p) (Iio s) = 0) :
    ∫⁻ p, ∫⁻ x, ENNReal.ofReal (c (x - T₀ p x)) ∂μ p ∂κ ≤
      ∫⁻ p, ∫⁻ x, ENNReal.ofReal (c (x - T p x)) ∂μ p ∂κ := by
  refine lintegral_mono_ae ?_
  filter_upwards [hlaw, hμ, hν] with p h1 h2 h3
  exact lintegral_ofReal_comp_sub_le_of_monotone hc hc0 hcnn (hT₀ p) hT.of_uncurry_left h1 h2 h3

/-- **The monotone rearrangement is the unique optimal family.** In the setting of
`lintegral_lintegral_ofReal_comp_sub_le_of_monotone`, with `c` strictly convex and `μ p` diffuse
at almost every index: a family `T` that costs no more than `T₀`, at a finite cost, agrees with
`T₀` `μ p`-almost everywhere, at `κ`-almost every index `p`. -/
theorem ae_ae_eq_of_lintegral_lintegral_ofReal_comp_sub_le {c : ℝ → ℝ}
    (hc : StrictConvexOn ℝ univ c) (hc0 : c 0 = 0) (hcnn : ∀ z, 0 ≤ c z) {T₀ T : P → ℝ → ℝ}
    (hT₀ : ∀ p, Monotone (T₀ p)) (hT₀m : Measurable (uncurry T₀)) (hT : Measurable (uncurry T))
    (hlaw : ∀ᵐ p ∂κ, (μ p).map (T p) = (μ p).map (T₀ p))
    (hμ : ∀ᵐ p ∂κ, ∀ s, μ p (Ici s) = ∞ → μ p (Iio s) = 0)
    (hν : ∀ᵐ p ∂κ, ∀ s, (μ p).map (T₀ p) (Ici s) = ∞ → (μ p).map (T₀ p) (Iio s) = 0)
    (hdiff : ∀ᵐ p ∂κ, ∀ x, μ p {x} = 0)
    (hle : ∫⁻ p, ∫⁻ x, ENNReal.ofReal (c (x - T p x)) ∂μ p ∂κ ≤
      ∫⁻ p, ∫⁻ x, ENNReal.ofReal (c (x - T₀ p x)) ∂μ p ∂κ)
    (hfin : ∫⁻ p, ∫⁻ x, ENNReal.ofReal (c (x - T₀ p x)) ∂μ p ∂κ ≠ ∞) :
    ∀ᵐ p ∂κ, T p =ᵐ[μ p] T₀ p := by
  have hcm := hc.convexOn.measurable_of_univ
  have hm : ∀ S : P → ℝ → ℝ, Measurable (uncurry S) →
      Measurable fun p => ∫⁻ x, ENNReal.ofReal (c (x - S p x)) ∂μ p := fun S hS =>
    Measurable.lintegral_kernel_prod_right'
      (f := fun q : P × ℝ => ENNReal.ofReal (c (q.2 - S q.1 q.2)))
      (ENNReal.measurable_ofReal.comp (hcm.comp (measurable_snd.sub hS)))
  have hpt : ∀ᵐ p ∂κ, ∫⁻ x, ENNReal.ofReal (c (x - T₀ p x)) ∂μ p ≤
      ∫⁻ x, ENNReal.ofReal (c (x - T p x)) ∂μ p := by
    filter_upwards [hlaw, hμ, hν] with p h1 h2 h3
    exact lintegral_ofReal_comp_sub_le_of_monotone hc.convexOn hc0 hcnn (hT₀ p) hT.of_uncurry_left
      h1 h2 h3
  have hae := ae_eq_of_ae_le_of_lintegral_le hpt hfin (hm T hT).aemeasurable hle
  filter_upwards [hae, ae_lt_top (hm T₀ hT₀m) hfin, hlaw, hμ, hν, hdiff] with p h1 h2 h3 h4 h5 h6
  have : NullSingletonClass (μ p) := ⟨h6⟩
  exact ae_eq_of_lintegral_ofReal_comp_sub_le hc hc0 hcnn (hT₀ p) hT.of_uncurry_left h3 h4 h5
    h1.symm.le h2.ne

end Family

end MeasureTheory
