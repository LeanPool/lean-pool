/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls

/-!
# Quantiles and disjoint annuli

Quantile bounds select levels and points for the iteration. The increments
telescope over the dyadic scales, whose replacement annuli are disjoint.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section AnnularQuantiles

/-- A `δ`-quantile of a measurable `f` on a set `S` of finite positive measure. -/
theorem WU2_quantile {n : ℕ} {S : Set (Fin n → ℝ)} (hSf : volume S ≠ ⊤)
    (hS0 : 0 < volume.real S) {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ a : ℝ, volume.real ({y | a < f y} ∩ S) ≤ δ * volume.real S ∧
      δ * volume.real S ≤ volume.real ({y | a ≤ f y} ∩ S) := by
  set μ := volume.restrict S with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hSf
  set s : ℝ → Set (Fin n → ℝ) := fun t => {y | t < f y} with hs
  have hsm : ∀ t, MeasurableSet (s t) := fun t => measurableSet_lt measurable_const hf
  have hanti : Antitone s := fun t t' htt' y hy => lt_of_le_of_lt htt' hy
  set c := δ * volume.real S with hc
  have hc0 : 0 < c := mul_pos hδ0 hS0
  have hcS : c < volume.real S := by
    rw [hc]
    nlinarith
  set c' := ENNReal.ofReal c with hc'
  have hc'0 : 0 < c' := ENNReal.ofReal_pos.2 hc0
  have hc'S : c' < μ Set.univ := by
    rw [Measure.restrict_apply_univ, hc', ← ENNReal.ofReal_toReal hSf]
    have e : (volume S).toReal = volume.real S := (measureReal_def _ _).symm
    rw [e]
    exact (ENNReal.ofReal_lt_ofReal_iff hS0).2 hcS
  set T := {t : ℝ | μ (s t) ≤ c'} with hT
  have hT1 : Tendsto (μ ∘ s) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (fun t => (hsm t).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have he : (⋂ t, s t) = ∅ := by
      ext y
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨f y, fun h => lt_irrefl (f y) h⟩
    rwa [he, measure_empty] at h
  have hT2 : Tendsto (μ ∘ s) atBot (𝓝 (μ Set.univ)) := by
    have h := tendsto_measure_iUnion_atBot (μ := μ) hanti
    have he : (⋃ t, s t) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨f y - 1, by change f y - 1 < f y; linarith⟩
    rwa [he] at h
  obtain ⟨t₁, ht₁⟩ := (hT1.eventually (gt_mem_nhds hc'0)).exists
  obtain ⟨t₀, ht₀⟩ := (hT2.eventually (lt_mem_nhds hc'S)).exists
  have hTne : T.Nonempty := ⟨t₁, le_of_lt ht₁⟩
  have hTb : BddBelow T := ⟨t₀, fun t ht => by
    by_contra hlt
    have := hanti (le_of_lt (not_le.1 hlt))
    exact absurd (lt_of_lt_of_le ht₀ ((measure_mono this).trans ht)) (lt_irrefl _)⟩
  set a := sInf T with ha
  -- `μ {a < f} ≤ c'`
  have hup : ∀ ε : ℝ, 0 < ε → μ (s (a + ε)) ≤ c' := fun ε hε => by
    obtain ⟨t, htT, hta⟩ := exists_lt_of_csInf_lt hTne (by linarith : a < a + ε)
    exact (measure_mono (hanti hta.le)).trans htT
  have h1 : μ (s a) ≤ c' := by
    have hmono : Monotone (fun k : ℕ => s (a + 1 / ((k : ℝ) + 1))) := fun k l hkl =>
      hanti (by
        have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have : ((k : ℝ) + 1) ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkl
        have := one_div_le_one_div_of_le (by positivity) this
        linarith)
    have hU : (⋃ k : ℕ, s (a + 1 / ((k : ℝ) + 1))) = s a := by
      ext y
      simp only [Set.mem_iUnion, hs, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk⟩
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · intro hy
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith : 0 < f y - a)
        exact ⟨k, by linarith⟩
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hU] at h
    exact le_of_tendsto' h fun k => hup _ (by positivity)
  -- `μ {a ≤ f} ≥ c'`
  have hdown : ∀ ε : ℝ, 0 < ε → c' < μ (s (a - ε)) := fun ε hε => by
    by_contra hle
    have := csInf_le hTb (show a - ε ∈ T from not_lt.1 hle)
    linarith
  have h2 : c' ≤ μ {y | a ≤ f y} := by
    have hanti' : Antitone (fun k : ℕ => s (a - 1 / ((k : ℝ) + 1))) := fun k l hkl =>
      hanti (by
        have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have : ((k : ℝ) + 1) ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkl
        have := one_div_le_one_div_of_le (by positivity) this
        linarith)
    have hI : (⋂ k : ℕ, s (a - 1 / ((k : ℝ) + 1))) = {y | a ≤ f y} := by
      ext y
      simp only [Set.mem_iInter, hs, Set.mem_ofPred_eq]
      constructor
      · intro hy
        by_contra hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by linarith [not_le.1 hlt] : 0 < a - f y)
        linarith [hy k]
      · intro hy k
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    have h := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hsm _).nullMeasurableSet) hanti'
      ⟨0, measure_ne_top _ _⟩
    rw [hI] at h
    exact ge_of_tendsto' h fun k => (hdown _ (by positivity)).le
  refine ⟨a, ?_, ?_⟩
  · have e : volume ({y | a < f y} ∩ S) = μ (s a) := (Measure.restrict_apply (hsm a)).symm
    rw [measureReal_def, e]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal hc0.le] at this
  · have e : volume ({y | a ≤ f y} ∩ S) = μ {y | a ≤ f y} :=
      (Measure.restrict_apply (measurableSet_le measurable_const hf)).symm
    rw [measureReal_def, e]
    have := ENNReal.toReal_mono (measure_ne_top _ _) h2
    rwa [ENNReal.toReal_ofReal hc0.le] at this

/-- The essential infimum lies below `c` when `{f ≤ c}` has positive measure. -/
theorem WU2_essInf_le_of_meas {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {c : ℝ} (h : μ {y | f y ≤ c} ≠ 0) : essInf (fun y => (f y : EReal)) μ ≤ (c : EReal) := by
  by_contra hc
  have hae := ae_lt_of_lt_essInf (not_le.1 hc)
  apply h
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with y hy
  simp only [not_le]
  exact EReal.coe_lt_coe_iff.1 hy

/-- Shifting by a real constant commutes with the essential infimum. -/
theorem WU2_essInf_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) (M : ℝ) :
    essInf (fun y => ((f y - M : ℝ) : EReal)) μ = essInf (fun y => (f y : EReal)) μ - M := by
  let g : EReal ≃o EReal :=
    { toFun := fun z => z - (M : EReal)
      invFun := fun z => z + (M : EReal)
      left_inv := fun z => EReal.sub_add_cancel
      right_inv := fun z => EReal.add_sub_cancel_right
      map_rel_iff' := fun {z z'} => by
        constructor
        · intro h
          have h' : z - (M : EReal) ≤ z' - (M : EReal) := h
          have := add_le_add h' (le_refl (M : EReal))
          rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at this
        · intro h
          exact EReal.sub_le_sub h le_rfl }
  have key := OrderIso.essInf_apply (fun y => (f y : EReal)) μ g
  have e : ∀ z, g z = z - (M : EReal) := fun z => rfl
  simp only [e] at key
  rw [key]
  rfl

/-- At a point of an open set `S` where `f` is continuous, `f` is at least its essential
infimum over `S`. -/
theorem WU2_le_of_essInf {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsOpen S) {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f S) {m : ℝ}
    (hm : essInf (fun y => (f y : EReal)) (volume.restrict S) = (m : EReal)) :
    ∀ y ∈ S, m ≤ f y := by
  intro y hy
  by_contra hlt
  have hlt' : f y < m := not_le.1 hlt
  have hae : ∀ᵐ z ∂(volume.restrict S), m ≤ f z := by
    filter_upwards [ae_essInf_le (μ := volume.restrict S) (f := fun z => (f z : EReal))]
      with z hz
    rw [hm] at hz
    exact EReal.coe_le_coe_iff.1 hz
  have hnhds : {z | f z < m} ∩ S ∈ 𝓝 y :=
    Filter.inter_mem ((hf.continuousAt (hS.mem_nhds hy)).preimage_mem_nhds
      (Iio_mem_nhds hlt')) (hS.mem_nhds hy)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hzero : volume.restrict S (Metric.ball y ε) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with z hz hzb
    have : f z < m := (hball hzb).1
    linarith
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.2 (fun z hz => (hball hz).2)] at hzero
  exact (Metric.measure_ball_pos volume y hε).ne' hzero

/-- Below a `δ`-quantile with `δ < 1` the sublevel set has positive measure. -/
theorem WU2_quantile_pos {n : ℕ} {S : Set (Fin n → ℝ)} (hS0 : 0 < volume.real S) {f : (Fin n →
    ℝ) → ℝ} (hf : Measurable f) {δ a : ℝ} (hδ1 : δ < 1)
    (ha : volume.real ({y | a < f y} ∩ S) ≤ δ * volume.real S) :
    volume.restrict S {y | f y ≤ a} ≠ 0 := by
  intro h0
  rw [Measure.restrict_apply (measurableSet_le hf measurable_const)] at h0
  have h1 := measure_inter_add_sdiff (μ := volume) S
    (measurableSet_lt measurable_const hf : MeasurableSet {y | a < f y})
  have e : S \ {y | a < f y} = {y | f y ≤ a} ∩ S := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_lt]
    exact and_comm
  rw [e, h0, add_zero, Set.inter_comm] at h1
  have h2 : volume.real ({y | a < f y} ∩ S) = volume.real S := by
    rw [measureReal_def, measureReal_def, h1]
  rw [h2] at ha
  nlinarith

/-- A point of `S` where `g ≤ a`, when `{f ≤ a}` has positive measure in `S` and `f = g` a.e.
in `S`. -/
theorem WU2_exists_point {n : ℕ} {S : Set (Fin n → ℝ)} (hSm : MeasurableSet S)
    {f g : (Fin n → ℝ) → ℝ} {a : ℝ} (hpos : volume.restrict S {y | f y ≤ a} ≠ 0)
    (hfg : ∀ᵐ y ∂(volume.restrict S), f y = g y) : ∃ y ∈ S, g y ≤ a := by
  by_contra hne
  push Not at hne
  apply hpos
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hfg, ae_restrict_mem hSm] with y h1 h2 h3
  have h3' : f y ≤ a := h3
  rw [h1] at h3'
  exact absurd h3' (not_le.2 (hne y h2))

theorem WU2_structureOn_le {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ Λ' : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hΛ : Λ ≤ Λ')
    (hb : Positive.StructureOn Q p ν Λ b) : Positive.StructureOn Q p ν Λ' b := by
  refine ⟨hb.1, hb.2.1, ?_⟩
  filter_upwards [hb.2.2] with x hx ξ
  exact ⟨(hx ξ).1, (hx ξ).2.trans (mul_le_mul_of_nonneg_right hΛ
    (Real.rpow_nonneg (PLaplace.len_nonneg _) _))⟩

/-- Telescoping the level increments. -/
theorem WU2_telescope {a e X : ℕ → ℝ} {C₁ : ℝ} :
    ∀ N : ℕ, 1 ≤ N → (∀ j, 1 ≤ j → j + 1 ≤ N → a (j + 1) - a j ≤ C₁ * X j + (e j - e (j - 1)) / 2) →
      a N - a 1 ≤ C₁ * ∑ j ∈ Finset.Ico 1 N, X j + (e (N - 1) - e 0) / 2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    intro hs
    have h1 := ih fun j hj hjN => hs j hj (by omega)
    have h2 := hs N hN le_rfl
    rw [Finset.sum_Ico_succ_top hN]
    have e1 : N + 1 - 1 = N := by omega
    rw [e1]
    nlinarith

/-- Dyadic radii: the collar `13ρ/8 ≤ |y - x| ≤ 15ρ/8`, `ρ = R/2^{j+1}`, misses every annulus
`R/2^i < |y - x| < 3(R/2^i)/2`. -/
theorem WU2_collar_annulus {R L : ℝ} (hR : 0 < R) {i j : ℕ}
    (h1 : 13 * (R / 2 ^ (j + 1)) / 8 ≤ L) (h2 : L ≤ 15 * (R / 2 ^ (j + 1)) / 8)
    (h3 : R / 2 ^ i < L) (h4 : L < 3 * (R / 2 ^ i) / 2) : False := by
  have hj : R / 2 ^ (j + 1) = R / 2 ^ j / 2 := by rw [pow_succ]; ring
  rcases le_or_gt i j with hij | hij
  · have : R / 2 ^ j ≤ R / 2 ^ i :=
      div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) hij)
    have : 0 < R / 2 ^ j := by positivity
    rw [hj] at h2
    linarith
  · have : R / 2 ^ i ≤ R / 2 ^ (j + 1) :=
      div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) hij)
    have : 0 < R / 2 ^ (j + 1) := by positivity
    linarith

/-- The union of the dyadic annuli `R/2^i < |y - x| < 3(R/2^i)/2`, `2 ≤ i ≤ N`. -/
theorem WU2_annuli {n : ℕ} (x : Fin n → ℝ) {R : ℝ} (hR : 0 < R) (N : ℕ) :
    ∃ U : TopologicalSpace.Opens (Fin n → ℝ),
      IsCompact (closure (U : Set (Fin n → ℝ))) ∧
      closure (U : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ 3 * R / 8} ∧
      (∀ i, 2 ≤ i → i ≤ N → ∀ y, R / 2 ^ i < len (y - x) → len (y - x) < 3 * (R / 2 ^ i) / 2 →
        y ∈ (U : Set (Fin n → ℝ))) ∧
      (∀ y ∈ (U : Set (Fin n → ℝ)), ∃ i, 2 ≤ i ∧ i ≤ N ∧ R / 2 ^ i < len (y - x) ∧
        len (y - x) < 3 * (R / 2 ^ i) / 2) := by
  set A : ℕ → Set (Fin n → ℝ) := fun i =>
    {y | R / 2 ^ i < len (y - x)} ∩ {y | len (y - x) < 3 * (R / 2 ^ i) / 2} with hA
  have hAo : ∀ i, IsOpen (A i) := fun i =>
    (isOpen_lt continuous_const (PLaplace.continuous_len_sub x)).inter
      (isOpen_lt (PLaplace.continuous_len_sub x) continuous_const)
  set U : TopologicalSpace.Opens (Fin n → ℝ) :=
    ⟨⋃ i ∈ Finset.Icc 2 N, A i, isOpen_biUnion fun i _ => hAo i⟩ with hU
  have hmem : ∀ y, y ∈ (U : Set (Fin n → ℝ)) ↔ ∃ i, 2 ≤ i ∧ i ≤ N ∧ R / 2 ^ i < len (y - x) ∧
      len (y - x) < 3 * (R / 2 ^ i) / 2 := by
    intro y
    change y ∈ ⋃ i ∈ Finset.Icc 2 N, A i ↔ _
    simp only [Set.mem_iUnion, Finset.mem_Icc, hA, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨i, h1, h2, h3, h4⟩
    · rintro ⟨i, h1, h2, h3, h4⟩
      exact ⟨i, ⟨h1, h2⟩, h3, h4⟩
  have hsub : (U : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ 3 * R / 8} := fun y hy => by
    obtain ⟨i, h1, -, -, h4⟩ := (hmem y).1 hy
    have : R / 2 ^ i ≤ R / 2 ^ 2 :=
      div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) h1)
    change len (y - x) ≤ 3 * R / 8
    have e : R / 2 ^ 2 = R / 4 := by norm_num
    rw [e] at this
    linarith
  have hcl : closure (U : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ 3 * R / 8} :=
    closure_minimal hsub (isClosed_le (PLaplace.continuous_len_sub x) continuous_const)
  exact ⟨U, (PLaplace.isCompact_euclidClosedBall x _).of_isClosed_subset isClosed_closure hcl, hcl,
    fun i h1 h2 y h3 h4 => (hmem y).2 ⟨i, h1, h2, h3, h4⟩, fun y hy => (hmem y).1 hy⟩

end AnnularQuantiles

end PLaplace

end
