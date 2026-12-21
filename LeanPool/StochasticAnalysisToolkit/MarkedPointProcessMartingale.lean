/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessPredictable
public import Mathlib.Probability.Martingale.Basic

/-!
# The compensated counting process of a marked point process is a martingale

Let `T₀ ≤ T₁ ≤ ⋯` be points in `[0, ∞]`, strictly increasing while finite, with marks `Zₙ`,
histories `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`, counting measure `ξ = ∑ₙ δ_{(Tₙ₊₁, Zₙ₊₁)} 1{Tₙ₊₁ < ∞}`,
natural filtration `𝓕_t = σ(Y₀) ∨ σ(ξ|_{[0, t] × E})` and Jacod's compensator `ν`.

This file shows that the history `Yₖ` is observable at time `t` on the event
`{Tₖ ≤ t, Tₖ < ∞}`. The counting and compensator processes are therefore adapted to the natural
filtration. The predictable-projection identity in Jacod's Theorem 2.1 gives an unstopped
martingale `M_t = ξ([0, t] × A) - ν([0, t] × A)` when `E ξ([0, t] × A) < ∞` for every finite
time `t`.

For adaptedness, `hinc` requires `Tₖ < Tₖ₊₁` or `Tₖ₊₁ = ∞` for every outcome and index.

## Main results

* `measurableSet_mppFiltration_le_ne_top`: `{Tₖ ≤ r < ∞}` is in `𝓕_t` for `r ≤ t`.
* `measurableSet_mppHist_mem`: `{Tₖ ≤ t, Tₖ < ∞, Yₖ ∈ C}` is in `𝓕_t`.
* `measurableSet_inter_mppStratum`: the converse of the fixed-time trace inclusion
  `mppFiltration_le_comapOn`. On `{Tₖ ≤ t < Tₖ₊₁}`, sets of the form `{Yₖ ∈ C}` are observable
  in `𝓕_t`.
* `adapted_mppCounting`, `adapted_mppCompensator`: `ξ([0, t] × A)` and `ν([0, t] × A)` are
  adapted to the natural filtration.
* `lintegral_mppCounting_Iic_eq`: `E ξ([0, t] × A) = E ν([0, t] × A)`.
* `martingale_mppCounting_sub_mppCompensator`: `ξ([0, t] × A) - ν([0, t] × A)` is a martingale.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (Lemma 3.3, Theorem 2.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Counting lemmas -/

/-- For a downward closed set `S ⊆ ℕ`, `n + 1 ≤ #S` iff `n ∈ S`. -/
theorem natCast_add_one_le_tsum_indicator_iff {S : Set ℕ}
    (hS : ∀ i j, i ≤ j → j ∈ S → i ∈ S) (n : ℕ) :
    (n : ℝ≥0∞) + 1 ≤ ∑' j, S.indicator 1 j ↔ n ∈ S := by
  constructor
  · intro h
    by_contra hn
    have hzero : ∀ j ∉ Finset.range n, S.indicator (1 : ℕ → ℝ≥0∞) j = 0 := by
      intro j hj
      rw [Finset.mem_range, not_lt] at hj
      exact indicator_of_notMem (fun hj' => hn (hS n j hj hj')) _
    rw [tsum_eq_sum hzero] at h
    have hle : ∑ j ∈ Finset.range n, S.indicator (1 : ℕ → ℝ≥0∞) j ≤ n := by
      calc ∑ j ∈ Finset.range n, S.indicator (1 : ℕ → ℝ≥0∞) j
          ≤ ∑ j ∈ Finset.range n, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => by
            unfold indicator
            split_ifs <;> simp
        _ = n := by simp
    exact (ENNReal.lt_add_right (ENNReal.natCast_ne_top n) one_ne_zero).not_ge (h.trans hle)
  · intro hn
    calc (n : ℝ≥0∞) + 1 = ∑ j ∈ Finset.range (n + 1), S.indicator (1 : ℕ → ℝ≥0∞) j := by
          rw [Finset.sum_congr rfl fun j hj => indicator_of_mem
            (hS j n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hn) (1 : ℕ → ℝ≥0∞)]
          simp
      _ ≤ ∑' j, S.indicator 1 j := sum_le_tsum _

/-- A sum with two distinct terms equal to `1` is at least `2`. -/
theorem two_le_tsum_of_ne {f : ℕ → ℝ≥0∞} {i j : ℕ} (hij : i ≠ j) (hi : f i = 1) (hj : f j = 1) :
    2 ≤ ∑' k, f k := by
  calc (2 : ℝ≥0∞) = ∑ k ∈ {i, j}, f k := by
        rw [Finset.sum_pair hij, hi, hj, one_add_one_eq_two]
    _ ≤ ∑' k, f k := sum_le_tsum _

/-! ### Trace σ-algebras -/

section Trace

variable {Ω : Type*}

theorem le_comapOn_id (m : MeasurableSpace Ω) (D : Set Ω) : m ≤ @comapOn Ω Ω m id D :=
  fun F hF => ⟨F, hF, rfl⟩

theorem comapOn_mono {β : Type*} [MeasurableSpace β] (Y : Ω → β) {D D' : Set Ω}
    (h : D' ⊆ D) : comapOn Y D ≤ comapOn Y D' := by
  rintro F ⟨C, hC, hFC⟩
  refine ⟨C, hC, ?_⟩
  rw [← inter_eq_right.2 h, ← inter_assoc, hFC, inter_assoc]

theorem measurableSet_inter_of_comapOn_id {m : MeasurableSpace Ω} {D F : Set Ω}
    (hD : MeasurableSet[m] D) (hF : MeasurableSet[@comapOn Ω Ω m id D] F) :
    MeasurableSet[m] (F ∩ D) := by
  obtain ⟨C, hC, h⟩ := hF
  rw [h, preimage_id]
  exact hC.inter hD

theorem measurable_indicator_of_comapOn_id {m : MeasurableSpace Ω} {D : Set Ω}
    (hD : MeasurableSet[m] D) {f : Ω → ℝ≥0∞} (hf : Measurable[@comapOn Ω Ω m id D] f) :
    Measurable[m] (D.indicator f) := by
  intro U hU
  rw [indicator_preimage]
  refine (measurableSet_inter_of_comapOn_id hD (hf hU)).union ?_
  exact ((@measurable_const ℝ≥0∞ Ω _ m 0) hU).diff hD

end Trace

/-! ### Adaptedness -/

section MPP

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E}

/-- On increasing outcomes, `ξ([0, r] × E) ≥ n + 1` iff `Tₙ₊₁ ≤ r` and `Tₙ₊₁ < ∞`. -/
theorem natCast_add_one_le_mppCounting_iff {ω : Ω} (hω : ω ∈ mppIncreasing T) (n : ℕ)
    (r : ℝ≥0∞) :
    (n : ℝ≥0∞) + 1 ≤ mppCounting T Z ω (Iic r ×ˢ univ) ↔ T (n + 1) ω ≤ r ∧ T (n + 1) ω ≠ ⊤ := by
  rw [mppCounting_apply ω (measurableSet_Iic.prod MeasurableSet.univ)]
  have : (fun j => ((Iic r ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ)).indicator (1 : ℝ≥0∞ × E → ℝ≥0∞)
      (mppNext T Z j ω)) = {j | T (j + 1) ω ≤ r ∧ T (j + 1) ω ≠ ⊤}.indicator 1 := by
    funext j
    simp only [indicator_apply, mem_inter_iff, mem_prod, mem_Iic, mem_Iio, mem_univ, and_true,
      mppNext, mem_ofPred_eq, lt_top_iff_ne_top, Pi.one_apply]
  rw [this, natCast_add_one_le_tsum_indicator_iff]
  · rfl
  · rintro i j hij ⟨h1, h2⟩
    have hm := monotone_of_mem_mppIncreasing hω (Nat.succ_le_succ hij)
    exact ⟨hm.trans h1, ne_top_of_le_ne_top h2 hm⟩

variable (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
include hT hZ

/-- `ξ` restricted to `[0, t] × E` is `𝓕_t`-measurable. -/
theorem measurable_mppCounting_restrict (t : ℝ≥0∞) :
    Measurable[mppFiltration hT hZ t] fun ω => (mppCounting T Z ω).restrict (Iic t ×ˢ univ) :=
  measurable_iff_comap_le.2 le_sup_right

/-- `ξ(B ∩ [0, t] × E)` is `𝓕_t`-measurable. -/
theorem measurable_mppCounting_inter (t : ℝ≥0∞) {B : Set (ℝ≥0∞ × E)} (hB : MeasurableSet B) :
    Measurable[mppFiltration hT hZ t] fun ω => mppCounting T Z ω (B ∩ (Iic t ×ˢ univ)) := by
  have h := (Measure.measurable_coe hB).comp (measurable_mppCounting_restrict hT hZ t)
  simpa only [Function.comp_def, Measure.restrict_apply hB] using h

/-- The initial history `Y₀` is `𝓕_t`-measurable. -/
theorem measurable_mppHist_zero (t : ℝ≥0∞) :
    Measurable[mppFiltration hT hZ t] (mppHist T Z 0) := by
  have h : Measurable[mppFiltration hT hZ 0] (mppHist T Z 0) :=
    measurable_iff_comap_le.2 le_sup_left
  exact h.mono ((mppFiltration hT hZ).mono zero_le) le_rfl

/-- **The counting process is adapted.** `ξ([0, t] × A)` is `𝓕_t`-measurable. -/
theorem measurable_mppCounting_Iic (t : ℝ≥0∞) {A : Set E} (hA : MeasurableSet A) :
    Measurable[mppFiltration hT hZ t] fun ω => mppCounting T Z ω (Iic t ×ˢ A) := by
  have h := measurable_mppCounting_inter hT hZ t (MeasurableSet.univ.prod hA)
  simpa only [prod_inter_prod, univ_inter, inter_univ] using h

/-- **The counting process is adapted** to the natural filtration. -/
theorem adapted_mppCounting {A : Set E} (hA : MeasurableSet A) :
    Adapted (mppFiltration hT hZ) fun t ω => mppCounting T Z ω (Iic t ×ˢ A) :=
  fun t => measurable_mppCounting_Iic hT hZ t hA

variable (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
include hinc

/-- `{Tₖ ≤ r, Tₖ < ∞}` is in `𝓕_t` for `r ≤ t`. -/
theorem measurableSet_mppFiltration_le_ne_top (k : ℕ) {r t : ℝ≥0∞} (hrt : r ≤ t) :
    MeasurableSet[mppFiltration hT hZ t] {ω | T k ω ≤ r ∧ T k ω ≠ ⊤} := by
  rcases k with _ | n
  · have h0 : Measurable[mppFiltration hT hZ t] (T 0) := by
      have h := (measurable_fst.comp (measurable_pi_apply (0 : Fin 1))).comp
        (measurable_mppHist_zero hT hZ t)
      exact h
    exact (h0 measurableSet_Iic).inter (h0 (measurableSet_singleton ⊤).compl)
  · have h := measurable_mppCounting_inter hT hZ r (MeasurableSet.univ (α := ℝ≥0∞ × E))
    have : {ω | T (n + 1) ω ≤ r ∧ T (n + 1) ω ≠ ⊤} =
        (fun ω => mppCounting T Z ω (univ ∩ (Iic r ×ˢ univ))) ⁻¹' Ici ((n : ℝ≥0∞) + 1) := by
      ext ω
      simp only [univ_inter, mem_preimage, mem_Ici, mem_ofPred_eq]
      exact (natCast_add_one_le_mppCounting_iff (hinc ω) n r).symm
    rw [this]
    exact (mppFiltration hT hZ).mono hrt _ (h measurableSet_Ici)

/-- `min Tₖ t` is `𝓕_t`-measurable. -/
theorem measurable_min_mppFiltration (k : ℕ) (t : ℝ≥0∞) :
    Measurable[mppFiltration hT hZ t] fun ω => min (T k ω) t := by
  refine measurable_of_Iic fun s => ?_
  by_cases hst : t ≤ s
  · have : (fun ω => min (T k ω) t) ⁻¹' Iic s = univ :=
      eq_univ_of_forall fun ω => (min_le_right _ _).trans hst
    rw [this]
    exact MeasurableSet.univ
  · rw [not_le] at hst
    have : (fun ω => min (T k ω) t) ⁻¹' Iic s = {ω | T k ω ≤ s ∧ T k ω ≠ ⊤} := by
      ext ω
      simp only [mem_preimage, mem_Iic, min_le_iff, not_le.2 hst, or_false, mem_ofPred_eq]
      exact ⟨fun h => ⟨h, ne_top_of_le_ne_top (hst.trans_le le_top).ne h⟩, fun h => h.1⟩
    rw [this]
    exact measurableSet_mppFiltration_le_ne_top hT hZ hinc k hst.le

/-- On `{Tₙ₊₁ ≤ t < ∞}`, the point `Tₙ₊₁` agrees with an `𝓕_t`-measurable function. -/
theorem measurable_comapOn_mppFiltration_succ_T (n : ℕ) (t : ℝ≥0∞) :
    Measurable[@comapOn Ω Ω (mppFiltration hT hZ t) id
      {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤}] (T (n + 1)) := by
  refine measurable_of_Iic fun s => ⟨{ω | T (n + 1) ω ≤ min s t ∧ T (n + 1) ω ≠ ⊤},
    measurableSet_mppFiltration_le_ne_top hT hZ hinc (n + 1) (min_le_right _ _), ?_⟩
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, id, le_min_iff]
  tauto

/-- On `{Tₙ₊₁ ≤ t < ∞}`, the mark `Zₙ₊₁` agrees with an `𝓕_t`-measurable function: it is
the mark of the unique point of `ξ` in a small interval `(a, b ∧ t]` with rational ends. -/
theorem measurable_comapOn_mppFiltration_succ_Z (n : ℕ) (t : ℝ≥0∞) :
    Measurable[@comapOn Ω Ω (mppFiltration hT hZ t) id
      {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤}] (Z (n + 1)) := by
  intro C hC
  set q : ℚ → ℝ≥0∞ := fun p => ((Real.toNNReal p : ℝ≥0) : ℝ≥0∞) with hq
  set I : ℚ → ℚ → Set ℝ≥0∞ := fun a b => Ioc (q a) (min (q b) t) with hI
  have hIm : ∀ a b, ∀ {B : Set E}, MeasurableSet B → MeasurableSet (I a b ×ˢ B) :=
    fun a b _ hB => measurableSet_Ioc.prod hB
  refine ⟨⋃ a : ℚ, ⋃ b : ℚ, ({ω | T (n + 1) ω ∈ I a b} ∩
      {ω | mppCounting T Z ω (I a b ×ˢ univ) = 1}) ∩
      {ω | mppCounting T Z ω (I a b ×ˢ C) = 1}, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
    have hIt : I a b ×ˢ (univ : Set E) ⊆ Iic t ×ˢ univ :=
      prod_mono (fun x hx => hx.2.trans (min_le_right _ _)) subset_rfl
    have hcount : ∀ {B : Set E}, MeasurableSet B →
        Measurable[mppFiltration hT hZ t] fun ω => mppCounting T Z ω (I a b ×ˢ B) := by
      intro B hB
      have h := measurable_mppCounting_inter hT hZ t (hIm a b hB)
      have heq : (I a b ×ˢ B) ∩ (Iic t ×ˢ univ) = I a b ×ˢ B :=
        inter_eq_left.2 ((prod_mono subset_rfl (subset_univ B)).trans hIt)
      simpa only [heq] using h
    have hTI : {ω | T (n + 1) ω ∈ I a b} = {ω | T (n + 1) ω ≤ min (q b) t ∧ T (n + 1) ω ≠ ⊤} \
        {ω | T (n + 1) ω ≤ min (q a) t ∧ T (n + 1) ω ≠ ⊤} := by
      ext ω
      change (q a < T (n + 1) ω ∧ T (n + 1) ω ≤ min (q b) t) ↔
        ((T (n + 1) ω ≤ min (q b) t ∧ T (n + 1) ω ≠ ⊤) ∧
          ¬(T (n + 1) ω ≤ min (q a) t ∧ T (n + 1) ω ≠ ⊤))
      constructor
      · rintro ⟨h1, h2⟩
        have hne : T (n + 1) ω ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.coe_ne_top (h2.trans (min_le_left _ _))
        exact ⟨⟨h2, hne⟩, fun h => absurd h1 (not_lt.2 (h.1.trans (min_le_left _ _)))⟩
      · rintro ⟨⟨h2, hne⟩, h5⟩
        exact ⟨lt_of_not_ge fun h6 => h5 ⟨le_min h6 (h2.trans (min_le_right _ _)), hne⟩, h2⟩
    rw [hTI]
    exact (((measurableSet_mppFiltration_le_ne_top hT hZ hinc (n + 1) (min_le_right _ _)).diff
      (measurableSet_mppFiltration_le_ne_top hT hZ hinc (n + 1) (min_le_right _ _))).inter
      (hcount MeasurableSet.univ (measurableSet_singleton 1))).inter
      (hcount hC (measurableSet_singleton 1))
  · ext ω
    simp only [mem_inter_iff, mem_preimage, id, mem_ofPred_eq, mem_iUnion]
    have hω : ω ∈ mppIncreasing T := hinc ω
    have hm := monotone_of_mem_mppIncreasing hω
    constructor
    · rintro ⟨hZC, hTt, hTtop⟩
      refine ⟨?_, hTt, hTtop⟩
      have hlt1 : T n ω < T (n + 1) ω := (hω n).resolve_right hTtop
      have hlt2 : T (n + 1) ω < T (n + 1 + 1) ω :=
        (hω (n + 1)).elim id fun h => h ▸ lt_top_iff_ne_top.2 hTtop
      obtain ⟨a, -, ha1, ha2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt1
      obtain ⟨b, -, hb1, hb2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt2
      have hmem : T (n + 1) ω ∈ I a b := ⟨ha2, le_min hb1.le hTt⟩
      have hother : ∀ j ≠ n, T (j + 1) ω ∉ I a b := by
        intro j hj hjI
        rcases lt_or_gt_of_ne hj with h | h
        · exact lt_asymm (hjI.1.trans_le (hm (show j + 1 ≤ n by omega))) ha1
        · exact absurd (hb2.trans_le (hm (show n + 1 + 1 ≤ j + 1 by omega)))
            (not_lt.2 (hjI.2.trans (min_le_left _ _)))
      have hcount : ∀ B : Set E, MeasurableSet B → Z (n + 1) ω ∈ B →
          mppCounting T Z ω (I a b ×ˢ B) = 1 := by
        intro B hB hZB
        rw [mppCounting_apply ω (hIm a b hB), tsum_eq_single n]
        · rw [indicator_of_mem]
          · rfl
          · exact ⟨⟨hmem, hZB⟩, lt_top_iff_ne_top.2 hTtop, trivial⟩
        · intro j hj
          exact indicator_of_notMem
            (fun h : mppNext T Z j ω ∈ (I a b ×ˢ B) ∩ (Iio ⊤ ×ˢ univ) => hother j hj h.1.1) _
      exact ⟨a, b, ⟨hmem, hcount univ MeasurableSet.univ trivial⟩, hcount C hC hZC⟩
    · rintro ⟨⟨a, b, ⟨hmem, h1⟩, h2⟩, hTt, hTtop⟩
      refine ⟨?_, hTt, hTtop⟩
      by_contra hZC
      rw [mppCounting_apply ω (hIm a b hC)] at h2
      obtain ⟨j, hj⟩ : ∃ j, ((I a b ×ˢ C) ∩ (Iio ⊤ ×ˢ univ)).indicator
          (1 : ℝ≥0∞ × E → ℝ≥0∞) (mppNext T Z j ω) ≠ 0 := by
        by_contra hcon
        simp only [ne_eq, not_exists, not_not] at hcon
        rw [tsum_congr hcon, tsum_zero] at h2
        exact zero_ne_one h2
      have hjmem : mppNext T Z j ω ∈ (I a b ×ˢ C) ∩ (Iio ⊤ ×ˢ univ) := by
        by_contra h
        exact hj (indicator_of_notMem h _)
      have hjn : j ≠ n := by
        rintro rfl
        exact hZC hjmem.1.2
      rw [mppCounting_apply ω (hIm a b MeasurableSet.univ)] at h1
      have hj1 : ((I a b ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ)).indicator (1 : ℝ≥0∞ × E → ℝ≥0∞)
          (mppNext T Z j ω) = 1 :=
        indicator_of_mem (⟨⟨hjmem.1.1, trivial⟩, hjmem.2⟩ :
          mppNext T Z j ω ∈ (I a b ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ)) _
      have hn1 : ((I a b ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ)).indicator (1 : ℝ≥0∞ × E → ℝ≥0∞)
          (mppNext T Z n ω) = 1 :=
        indicator_of_mem (⟨⟨hmem, trivial⟩, lt_top_iff_ne_top.2 hTtop, trivial⟩ :
          mppNext T Z n ω ∈ (I a b ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ)) _
      have h2le := two_le_tsum_of_ne
        (f := fun j => ((I a b ×ˢ univ) ∩ (Iio ⊤ ×ˢ univ)).indicator (1 : ℝ≥0∞ × E → ℝ≥0∞)
          (mppNext T Z j ω)) hjn hj1 hn1
      rw [h1] at h2le
      exact absurd h2le (by norm_num)

/-- On `{Tₖ ≤ t < ∞}`, the history `Yₖ` agrees with an `𝓕_t`-measurable function. -/
theorem measurable_comapOn_mppFiltration_mppHist (k : ℕ) (t : ℝ≥0∞) :
    Measurable[@comapOn Ω Ω (mppFiltration hT hZ t) id {ω | T k ω ≤ t ∧ T k ω ≠ ⊤}]
      (mppHist T Z k) := by
  refine @Measurable.of_eval Ω _ _
    (@comapOn Ω Ω (mppFiltration hT hZ t) id {ω | T k ω ≤ t ∧ T k ω ≠ ⊤}) _ _ fun i => ?_
  have hsub : ∀ j : ℕ, j ≤ k →
      {ω | T k ω ≤ t ∧ T k ω ≠ ⊤} ⊆ {ω | T j ω ≤ t ∧ T j ω ≠ ⊤} := by
    rintro j hj ω ⟨h1, h2⟩
    have := monotone_of_mem_mppIncreasing (hinc ω) hj
    exact ⟨this.trans h1, ne_top_of_le_ne_top h2 this⟩
  obtain ⟨j, hj⟩ := i
  have hle : j ≤ k := Nat.lt_succ_iff.1 hj
  rcases j with _ | n
  · have h0 := measurable_mppHist_zero hT hZ t
    have hmono := le_comapOn_id (mppFiltration hT hZ t) {ω | T k ω ≤ t ∧ T k ω ≠ ⊤}
    exact (((measurable_fst.comp (measurable_pi_apply 0)).comp h0).mono hmono le_rfl).prodMk
      (((measurable_snd.comp (measurable_pi_apply 0)).comp h0).mono hmono le_rfl)
  · have hmono := @comapOn_mono Ω Ω (mppFiltration hT hZ t) id _ _ (hsub (n + 1) hle)
    exact ((measurable_comapOn_mppFiltration_succ_T hT hZ hinc n t).mono hmono le_rfl).prodMk
      ((measurable_comapOn_mppFiltration_succ_Z hT hZ hinc n t).mono hmono le_rfl)

/-- A history event restricted to `{Tₖ ≤ t, Tₖ < ∞}` is observable at time `t`. -/
theorem measurableSet_mppHist_mem (k : ℕ) (t : ℝ≥0∞)
    {C : Set (Fin (k + 1) → ℝ≥0∞ × E)} (hC : MeasurableSet C) :
    MeasurableSet[mppFiltration hT hZ t] {ω | T k ω ≤ t ∧ T k ω ≠ ⊤ ∧ mppHist T Z k ω ∈ C} := by
  have h := measurableSet_inter_of_comapOn_id
    (measurableSet_mppFiltration_le_ne_top hT hZ hinc k le_rfl)
    (measurable_comapOn_mppFiltration_mppHist hT hZ hinc k t hC)
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  tauto

/-- `{t < Tₖ}` is in `𝓕_t`. -/
theorem measurableSet_lt_mppFiltration (k : ℕ) (t : ℝ≥0∞) :
    MeasurableSet[mppFiltration hT hZ t] {ω | t < T k ω} := by
  by_cases ht : t = ⊤
  · have : {ω | t < T k ω} = ∅ := by
      ext ω
      simp [ht]
    rw [this]
    exact @MeasurableSet.empty Ω (mppFiltration hT hZ t)
  · have : {ω | t < T k ω} = {ω | T k ω ≤ t ∧ T k ω ≠ ⊤}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, not_and, not_not]
      refine ⟨fun h h' => absurd h (not_lt.2 h'), fun h => lt_of_not_ge fun h' => ht ?_⟩
      rw [h h'] at h'
      exact top_le_iff.1 h'
    rw [this]
    exact (measurableSet_mppFiltration_le_ne_top hT hZ hinc k le_rfl).compl

/-- Converse to the fixed-time trace inclusion `mppFiltration_le_comapOn`. On the event
`{Tₖ ≤ t < Tₖ₊₁}`, every set `{Yₖ ∈ C}` is observable at time `t`: the traces of `𝓕_t` and of
`σ(Yₖ)` on this event coincide. -/
theorem measurableSet_inter_mppStratum (k : ℕ) (t : ℝ≥0∞) {F : Set Ω}
    (hF : MeasurableSet[comapOn (mppHist T Z k) (mppStratum T k t)] F) :
    MeasurableSet[mppFiltration hT hZ t] (F ∩ mppStratum T k t) := by
  obtain ⟨C, hC, hFC⟩ := hF
  rw [hFC]
  rcases k with _ | n
  · have : mppHist T Z 0 ⁻¹' C ∩ mppStratum T 0 t =
        mppHist T Z 0 ⁻¹' C ∩ {ω | t < T (0 + 1) ω} := by
      ext ω
      simp only [mppStratum, mem_inter_iff, mem_preimage, mem_ofPred_eq, true_or, true_and]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hinc ω, h.2⟩⟩
    rw [this]
    exact (measurable_mppHist_zero hT hZ t hC).inter
      (measurableSet_lt_mppFiltration hT hZ hinc _ t)
  · have : mppHist T Z (n + 1) ⁻¹' C ∩ mppStratum T (n + 1) t =
        {ω | T (n + 1) ω ≤ t ∧ T (n + 1) ω ≠ ⊤ ∧ mppHist T Z (n + 1) ω ∈ C} ∩
          {ω | t < T (n + 1 + 1) ω} := by
      ext ω
      simp only [mppStratum, mem_inter_iff, mem_preimage, mem_ofPred_eq, Nat.add_one_ne_zero,
        false_or]
      constructor
      · rintro ⟨hC', -, hle, hlt⟩
        exact ⟨⟨hle, ne_top_of_lt (hle.trans_lt hlt), hC'⟩, hlt⟩
      · rintro ⟨⟨hle, -, hC'⟩, hlt⟩
        exact ⟨hC', hinc ω, hle, hlt⟩
    rw [this]
    exact (measurableSet_mppHist_mem hT hZ hinc (n + 1) t hC).inter
      (measurableSet_lt_mppFiltration hT hZ hinc _ t)

end MPP

/-! ### Adaptedness of the compensator -/

section Compensator

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}

/-- `ν([0, t] × A) = ∑ₙ L_{Gₙ(Yₙ)}((Tₙ, Tₙ₊₁ ∧ t] × A)`. -/
theorem mppCompensator_Iic_prod (P : Measure Ω) [IsFiniteMeasure P] (ω : Ω) (t : ℝ≥0∞)
    {A : Set E} (hA : MeasurableSet A) :
    mppCompensator T Z P ω (Iic t ×ˢ A) = ∑' n, markedHazard (condDistrib (mppNext T Z n)
      (mppHist T Z n) P (mppHist T Z n ω)) (Ioc (T n ω) (min (T (n + 1) ω) t) ×ˢ A) := by
  rw [mppCompensator, Measure.sum_apply _ (measurableSet_Iic.prod hA)]
  refine tsum_congr fun n => ?_
  rw [Measure.restrict_apply (measurableSet_Iic.prod hA)]
  congr 1
  ext ⟨s, z⟩
  simp only [mem_inter_iff, mem_prod, mem_Iic, mem_Ioc, mem_univ, and_true, le_min_iff]
  tauto

/-- `ν` puts no mass at time `0`. -/
theorem mppCompensator_Iic_zero (P : Measure Ω) [IsFiniteMeasure P] (ω : Ω) {A : Set E}
    (hA : MeasurableSet A) : mppCompensator T Z P ω (Iic 0 ×ˢ A) = 0 := by
  rw [mppCompensator_Iic_prod P ω 0 hA]
  refine tsum_eq_zero_iff.2 fun n => ?_
  rw [Ioc_eq_empty (not_lt.2 ((min_le_right _ _).trans zero_le)), empty_prod, measure_empty]

omit [StandardBorelSpace E] [Nonempty E] in
/-- On increasing outcomes, `ξ` puts no mass at time `0`. -/
theorem mppCounting_Iic_zero {ω : Ω} (hω : ω ∈ mppIncreasing T) {A : Set E}
    (hA : MeasurableSet A) : mppCounting T Z ω (Iic 0 ×ˢ A) = 0 := by
  rw [mppCounting_apply ω (measurableSet_Iic.prod hA)]
  refine tsum_eq_zero_iff.2 fun n => indicator_of_notMem (fun h => ?_) _
  have h0 : T (n + 1) ω ≤ 0 := h.1.1
  have htop : T (n + 1) ω ≠ ⊤ := lt_top_iff_ne_top.1 h.2.1
  exact absurd (zero_le.trans_lt ((hω n).resolve_right htop)) (not_lt.2 h0)

omit [StandardBorelSpace E] [Nonempty E] in
/-- The hazard mass `(y, a, b) ↦ L_{κ(y)}((a, b] × A)` is measurable. -/
theorem measurable_markedHazard_Ioc_prod {H : Type*} [MeasurableSpace H]
    (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ] {A : Set E} (hA : MeasurableSet A) :
    Measurable fun x : (H × ℝ≥0∞) × ℝ≥0∞ => markedHazard (κ x.1.1) (Ioc x.1.2 x.2 ×ˢ A) := by
  have h := measurable_lintegral_markedHazard (κ.comap Prod.fst measurable_fst)
    (τ := Prod.snd) measurable_snd (h := fun x => A.indicator 1 x.2.2)
    ((measurable_one.indicator hA).comp (measurable_snd.comp measurable_snd))
  convert h using 1
  funext x
  rw [Kernel.comap_apply, ← lintegral_indicator_one (measurableSet_Ioc.prod hA)]
  congr 1
  funext q
  by_cases h1 : q.1 ∈ Ioc x.1.2 x.2 <;> by_cases h2 : q.2 ∈ A <;>
    simp [mem_prod, h1, h2]

variable (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
  (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
include hT hZ hinc

/-- The hazard mass `L_{Gₖ(Yₖ)}((Tₖ, Tₖ₊₁ ∧ t] × A)` is `𝓕_t`-measurable. -/
theorem measurable_markedHazard_mppHist_Ioc_min (P : Measure Ω) [IsFiniteMeasure P] (k : ℕ)
    (t : ℝ≥0∞) {A : Set E} (hA : MeasurableSet A) :
    Measurable[mppFiltration hT hZ t] fun ω =>
      markedHazard (condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω))
        (Ioc (T k ω) (min (T (k + 1) ω) t) ×ˢ A) := by
  set D : Set Ω := {ω | T k ω ≤ t ∧ T k ω ≠ ⊤} with hD
  have hDm : MeasurableSet[mppFiltration hT hZ t] D :=
    measurableSet_mppFiltration_le_ne_top hT hZ hinc k le_rfl
  have hind : (fun ω => markedHazard (condDistrib (mppNext T Z k) (mppHist T Z k) P
      (mppHist T Z k ω)) (Ioc (T k ω) (min (T (k + 1) ω) t) ×ˢ A)) =
      D.indicator fun ω => markedHazard (condDistrib (mppNext T Z k) (mppHist T Z k) P
        (mppHist T Z k ω)) (Ioc (T k ω) (min (T (k + 1) ω) t) ×ˢ A) := by
    funext ω
    by_cases hω : ω ∈ D
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω, Ioc_eq_empty, empty_prod, measure_empty]
      intro hlt
      exact hω ⟨hlt.le.trans (min_le_right _ _),
        (hlt.trans_le ((min_le_right _ _).trans le_top)).ne⟩
  rw [hind]
  refine measurable_indicator_of_comapOn_id hDm ?_
  have hY := measurable_comapOn_mppFiltration_mppHist hT hZ hinc k t
  have hTk : Measurable[@comapOn Ω Ω (mppFiltration hT hZ t) id D] (T k) := by
    have h := (measurable_fst.comp (measurable_pi_apply (Fin.last k))).comp hY
    exact h
  have hmin := (measurable_min_mppFiltration hT hZ hinc (k + 1) t).mono
    (le_comapOn_id (mppFiltration hT hZ t) D) le_rfl
  have hG := measurable_markedHazard_Ioc_prod (condDistrib (mppNext T Z k) (mppHist T Z k) P) hA
  have hcomp := hG.comp ((hY.prodMk hTk).prodMk hmin)
  exact hcomp

/-- **The compensator is adapted.** `ν([0, t] × A)` is `𝓕_t`-measurable. -/
theorem measurable_mppCompensator_Iic (P : Measure Ω) [IsFiniteMeasure P] (t : ℝ≥0∞)
    {A : Set E} (hA : MeasurableSet A) :
    Measurable[mppFiltration hT hZ t] fun ω => mppCompensator T Z P ω (Iic t ×ˢ A) := by
  have hfun : (fun ω => mppCompensator T Z P ω (Iic t ×ˢ A)) = fun ω => ∑' n,
      markedHazard (condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω))
        (Ioc (T n ω) (min (T (n + 1) ω) t) ×ˢ A) :=
    funext fun ω => mppCompensator_Iic_prod P ω t hA
  rw [hfun]
  let _ : MeasurableSpace Ω := mppFiltration hT hZ t
  exact Measurable.tsum fun k => measurable_markedHazard_mppHist_Ioc_min hT hZ hinc P k t hA

/-- **The compensator is adapted** to the natural filtration. -/
theorem adapted_mppCompensator (P : Measure Ω) [IsFiniteMeasure P] {A : Set E}
    (hA : MeasurableSet A) :
    Adapted (mppFiltration hT hZ) fun t ω => mppCompensator T Z P ω (Iic t ×ˢ A) :=
  fun t => measurable_mppCompensator_Iic hT hZ hinc P t hA

end Compensator

/-! ### The martingale -/

section Martingale

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞}
  {Z : ℕ → Ω → E}

/-- `μ([0, u] × A) = μ([0, s] × A) + μ((s, u] × A)` for `s ≤ u`. -/
theorem measure_Iic_prod_eq_add (μ : Measure (ℝ≥0∞ × E)) {s u : ℝ≥0∞} (hsu : s ≤ u)
    {A : Set E} (hA : MeasurableSet A) :
    μ (Iic u ×ˢ A) = μ (Iic s ×ˢ A) + μ (Ioc s u ×ˢ A) := by
  rw [← measure_union ((Iic_disjoint_Ioc le_rfl).set_prod_left A A)
    (measurableSet_Ioc.prod hA), ← union_prod, Iic_union_Ioc_eq_Iic hsu]

/-- The natural filtration of a marked point process, indexed by finite times. -/
noncomputable def mppFiltrationNNReal (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) : Filtration ℝ≥0 mΩ where
  seq t := mppFiltration hT hZ t
  mono' _ _ h := (mppFiltration hT hZ).mono (ENNReal.coe_le_coe.2 h)
  le' t := (mppFiltration hT hZ).le t

/-- **Equal means.** `E ξ([0, t] × A) = E ν([0, t] × A)` (both possibly infinite). -/
theorem lintegral_mppCounting_Iic_eq [StandardBorelSpace E] [Nonempty E] {P : Measure Ω}
    [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤) (t : ℝ≥0∞) {A : Set E}
    (hA : MeasurableSet A) :
    ∫⁻ ω, mppCounting T Z ω (Iic t ×ˢ A) ∂P = ∫⁻ ω, mppCompensator T Z P ω (Iic t ×ˢ A) ∂P := by
  have key := setLIntegral_mppCounting_eq_setLIntegral_mppCompensator hT hZ hmono (s := 0)
    (u := t) MeasurableSet.univ hA
  rw [Measure.restrict_univ] at key
  calc ∫⁻ ω, mppCounting T Z ω (Iic t ×ˢ A) ∂P
      = ∫⁻ ω, mppCounting T Z ω (Ioc 0 t ×ˢ A) ∂P := by
        refine lintegral_congr_ae (hmono.mono fun ω hω => ?_)
        dsimp only
        rw [measure_Iic_prod_eq_add _ zero_le hA, mppCounting_Iic_zero hω hA, zero_add]
    _ = ∫⁻ ω, mppCompensator T Z P ω (Ioc 0 t ×ˢ A) ∂P := key
    _ = ∫⁻ ω, mppCompensator T Z P ω (Iic t ×ˢ A) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [measure_Iic_prod_eq_add _ zero_le hA, mppCompensator_Iic_zero P ω hA, zero_add]

/-- Adapted random measure masses with finite expectations and equal expected increments on
events in the past give a compensated martingale. The time horizon can depend on the outcome,
as it does when the processes are stopped. -/
theorem martingale_toReal_sub_of_setLIntegral_Ioc_eq {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ}
    {X V : Ω → Measure (ℝ≥0∞ × E)} {time : ℝ≥0 → Ω → ℝ≥0∞}
    (hmono : ∀ ω, Monotone fun t => time t ω) {A : Set E} (hA : MeasurableSet A)
    (hXm : ∀ t, Measurable[𝓕 t] fun ω => X ω (Iic (time t ω) ×ˢ A))
    (hVm : ∀ t, Measurable[𝓕 t] fun ω => V ω (Iic (time t ω) ×ˢ A))
    (hXfin : ∀ t, ∫⁻ ω, X ω (Iic (time t ω) ×ˢ A) ∂P ≠ ∞)
    (hVfin : ∀ t, ∫⁻ ω, V ω (Iic (time t ω) ×ˢ A) ∂P ≠ ∞)
    (hstep : ∀ i j, i ≤ j → ∀ s : Set Ω, MeasurableSet[𝓕 i] s →
      ∫⁻ ω in s, X ω (Ioc (time i ω) (time j ω) ×ˢ A) ∂P =
        ∫⁻ ω in s, V ω (Ioc (time i ω) (time j ω) ×ˢ A) ∂P) :
    Martingale (fun t ω => (X ω (Iic (time t ω) ×ˢ A)).toReal -
      (V ω (Iic (time t ω) ×ˢ A)).toReal) 𝓕 P := by
  let mass (M : Ω → Measure (ℝ≥0∞ × E)) (t : ℝ≥0) (ω : Ω) := M ω (Iic (time t ω) ×ˢ A)
  let increment (M : Ω → Measure (ℝ≥0∞ × E)) (i j : ℝ≥0) (ω : Ω) :=
    M ω (Ioc (time i ω) (time j ω) ×ˢ A)
  have hXm' : ∀ t, Measurable (mass X t) := fun t => (hXm t).mono (𝓕.le t) le_rfl
  have hVm' : ∀ t, Measurable (mass V t) := fun t => (hVm t).mono (𝓕.le t) le_rfl
  have hXI : ∀ t, Integrable (fun ω => (mass X t ω).toReal) P := fun t =>
    integrable_toReal_of_lintegral_ne_top (hXm' t).aemeasurable (hXfin t)
  have hVI : ∀ t, Integrable (fun ω => (mass V t ω).toReal) P := fun t =>
    integrable_toReal_of_lintegral_ne_top (hVm' t).aemeasurable (hVfin t)
  have hMm : ∀ t, StronglyMeasurable[𝓕 t] fun ω => (mass X t ω).toReal - (mass V t ω).toReal :=
    fun t => ((hXm t).ennreal_toReal.sub (hVm t).ennreal_toReal).stronglyMeasurable
  have hset (s : Set Ω) (f : Ω → ℝ≥0∞) (hf : Measurable f) (hfin : ∫⁻ ω, f ω ∂P ≠ ∞) :
      ∫ ω in s, (f ω).toReal ∂P = (∫⁻ ω in s, f ω ∂P).toReal :=
    integral_toReal hf.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hf hfin))
  refine ⟨hMm, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le i) ((hXI j).sub (hVI j))
    (fun s _ _ => ((hXI i).sub (hVI i)).integrableOn) (fun s hs _ => ?_)
    (hMm i).aestronglyMeasurable).symm
  change (∫ ω in s, (mass X i ω).toReal - (mass V i ω).toReal ∂P) =
    ∫ ω in s, (mass X j ω).toReal - (mass V j ω).toReal ∂P
  rw [integral_sub (hXI i).integrableOn (hVI i).integrableOn,
    integral_sub (hXI j).integrableOn (hVI j).integrableOn, hset s _ (hXm' i) (hXfin i),
    hset s _ (hVm' i) (hVfin i), hset s _ (hXm' j) (hXfin j), hset s _ (hVm' j) (hVfin j)]
  have hadd (M : Ω → Measure (ℝ≥0∞ × E)) (hm : Measurable (mass M i)) :
      ∫⁻ ω in s, mass M j ω ∂P =
        ∫⁻ ω in s, mass M i ω ∂P + ∫⁻ ω in s, increment M i j ω ∂P := by
    rw [← lintegral_add_left hm]
    exact lintegral_congr fun ω => measure_Iic_prod_eq_add (M ω) (hmono ω hij) hA
  have hfinX := ne_top_of_le_ne_top (hXfin j) (setLIntegral_le_lintegral s (mass X j))
  have hfinV := ne_top_of_le_ne_top (hVfin j) (setLIntegral_le_lintegral s (mass V j))
  rw [hadd X (hXm' i)] at hfinX ⊢
  rw [hadd V (hVm' i)] at hfinV ⊢
  have hstep' : ∫⁻ ω in s, increment X i j ω ∂P = ∫⁻ ω in s, increment V i j ω ∂P :=
    hstep i j hij s hs
  rw [hstep'] at hfinX ⊢
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 hfinX).1 (ENNReal.add_ne_top.1 hfinX).2,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 hfinV).1 (ENNReal.add_ne_top.1 hfinV).2]
  ring

/-- The unstopped counting martingale is a finite-expectation corollary of the
predictable-projection identity in Jacod 1975, Theorem 2.1. Assume, for every outcome and index,
that the next time is strictly later or is infinity. Let `A` be a measurable set of marks with
`E ξ([0, t] × A) < ∞` for every finite `t`. Then
`M_t = ξ([0, t] × A) - ν([0, t] × A)`, `t ∈ [0, ∞)`, is a martingale with respect to the
natural filtration. -/
theorem martingale_mppCounting_sub_mppCompensator [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} [IsFiniteMeasure P] (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {A : Set E} (hA : MeasurableSet A)
    (hint : ∀ t : ℝ≥0, ∫⁻ ω, mppCounting T Z ω (Iic (t : ℝ≥0∞) ×ˢ A) ∂P ≠ ∞) :
    Martingale (fun (t : ℝ≥0) ω => (mppCounting T Z ω (Iic (t : ℝ≥0∞) ×ˢ A)).toReal -
      (mppCompensator T Z P ω (Iic (t : ℝ≥0∞) ×ˢ A)).toReal) (mppFiltrationNNReal hT hZ) P := by
  have hmono : ∀ᵐ ω ∂P, ∀ n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤ := ae_of_all _ hinc
  refine martingale_toReal_sub_of_setLIntegral_Ioc_eq
    (time := fun t _ => (t : ℝ≥0∞)) (fun _ _ _ h => ENNReal.coe_le_coe.2 h) hA
    (fun t => measurable_mppCounting_Iic hT hZ t hA)
    (fun t => measurable_mppCompensator_Iic hT hZ hinc P t hA) hint ?_ ?_
  · intro t
    rw [← lintegral_mppCounting_Iic_eq hT hZ hmono _ hA]
    exact hint t
  · intro i j _ s hs
    exact setLIntegral_mppCounting_eq_setLIntegral_mppCompensator hT hZ hmono hs hA

end Martingale

end ProbabilityTheory.MarkedPointProcess
