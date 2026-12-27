/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/PointProcess/ClarkOcone/ShiftedDerivative.lean
-/

public import LeanPool.PoissonClarkOcone.PointRemoval


/-!
# Conditional Expectation of Shifted Capped Malliavin Derivatives

Proves the Mecke shift invariance of conditional Malliavin derivatives on finite-measure rectangles
(`condExp_shifted_capped_ae_eq_zero`) and deduces atomless-time `L¹` Malliavin uniqueness on any
finite-measure rectangle `Ioc 0 S ×ˢ A` (`ae_eq_zero_of_supported_finite_mark`).

## Main declarations

* `TauCeti.Probability.ClarkOcone.condExp_shifted_capped_ae_eq_zero`:
  vanishing conditional derivative for both the capped shifted and capped unshifted functionals
  `1_{μ((0, p₁) × A) ≤ M} F(μ + δ_p)` and `1_{μ((0, p₁) × A) ≤ M} F(μ)` at future times
  `q ∈ (p₁, S] × A`.
* `TauCeti.Probability.ClarkOcone.ae_eq_zero_of_supported_finite_mark`:
  atomless-time `L¹` Malliavin uniqueness for functionals supported on `Ioc 0 S ×ˢ A` with
  `μ_y A < ∞`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace TauCeti.Probability.ClarkOcone

/-! ### Shifted Capped Conditional Malliavin Derivatives -/

section ShiftedDerivative

section CappedAuxiliary

variable {Y : Type*} [MeasurableSpace Y] {μ_t : Measure ℝ} {μ_y : Measure Y} {S r : ℝ} {A : Set Y}

/-- The functional `G` capped to the configurations with at most `M` points in `(0, p₁) × A`. -/
private def capFun (A : Set Y) (M : ℕ) (G : Measure (ℝ × Y) → ℝ) (p : ℝ × Y)
    (μ : Measure (ℝ × Y)) : ℝ :=
  if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then G μ else 0

/-- The shifted functional `μ ↦ G (μ + δ_p)` capped to the configurations with at most `M` points
in `(0, p₁) × A`. -/
private def capShift (A : Set Y) (M : ℕ) (G : Measure (ℝ × Y) → ℝ) (p : ℝ × Y)
    (μ : Measure (ℝ × Y)) : ℝ :=
  if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then G (μ + Measure.dirac p) else 0

/-- Adding a point at a time `q₁ ≥ t` does not change the count on `(0, t) × A`. -/
private lemma add_dirac_Ioo_prod_apply (hA : MeasurableSet A) {t : ℝ} {q : ℝ × Y} (h : t ≤ q.1)
    (μ : Measure (ℝ × Y)) :
    (μ + Measure.dirac q) (Ioo 0 t ×ˢ A) = μ (Ioo 0 t ×ˢ A) := by
  have hnot : q ∉ Ioo 0 t ×ˢ A := fun hq ↦ (hq.1.2.trans_le h).false
  rw [add_apply, Measure.dirac_apply' _ (measurableSet_Ioo.prod hA),
    indicator_of_notMem hnot, add_zero]

/-- Restricting to times before `r ≥ t` does not change the count on `(0, t) × A`. -/
private lemma restrict_Iio_Ioo_prod_apply (hA : MeasurableSet A) {t : ℝ} (h : t ≤ r)
    (μ : Measure (ℝ × Y)) :
    (μ.restrict (Iio r ×ˢ univ)) (Ioo 0 t ×ˢ A) = μ (Ioo 0 t ×ˢ A) := by
  have hsub : Ioo 0 t ×ˢ A ⊆ Iio r ×ˢ univ :=
    Set.prod_mono (fun _ hx ↦ hx.2.trans_le h) (subset_univ A)
  rw [Measure.restrict_apply (measurableSet_Ioo.prod hA), inter_eq_left.mpr hsub]

/-- A shifted capped functional is the capped functional evaluated at the shifted configuration. -/
private lemma capFun_add_dirac (hA : MeasurableSet A) (M : ℕ) (G : Measure (ℝ × Y) → ℝ)
    (p : ℝ × Y) (μ : Measure (ℝ × Y)) :
    capFun A M G p (μ + Measure.dirac p) = capShift A M G p μ := by
  simp only [capFun, capShift, add_dirac_Ioo_prod_apply hA le_rfl]

/-- Joint measurability of the capped functional, for a family of functionals. -/
private lemma measurable_capFun {α : Type*} [MeasurableSpace α] (hA : MeasurableSet A) (M : ℕ)
    {G : α → Measure (ℝ × Y) → ℝ} (hG : Measurable fun w : α × Measure (ℝ × Y) ↦ G w.1 w.2)
    {a : α → ℝ × Y} (ha : Measurable a) :
    Measurable fun w : α × Measure (ℝ × Y) ↦ capFun A M (G w.1) (a w.1) w.2 :=
  Measurable.ite ((measurableSet_Ioo_measure_le hA (M : ℝ≥0∞)).preimage
    ((ha.comp measurable_fst).prodMk measurable_snd)) hG measurable_const

/-- Joint measurability of the shifted capped functional, for a family of functionals. -/
private lemma measurable_capShift {α : Type*} [MeasurableSpace α] (hA : MeasurableSet A) (M : ℕ)
    {G : α → Measure (ℝ × Y) → ℝ} (hG : Measurable fun w : α × Measure (ℝ × Y) ↦ G w.1 w.2)
    {a : α → ℝ × Y} (ha : Measurable a) :
    Measurable fun w : α × Measure (ℝ × Y) ↦ capShift A M (G w.1) (a w.1) w.2 :=
  Measurable.ite ((measurableSet_Ioo_measure_le hA (M : ℝ≥0∞)).preimage
    ((ha.comp measurable_fst).prodMk measurable_snd))
    (hG.comp (measurable_fst.prodMk (measurable_snd.add
      (Measure.measurable_dirac.comp (ha.comp measurable_fst))))) measurable_const

/-- Capping a functional does not increase its absolute value. -/
private lemma abs_capFun_le (M : ℕ) (G : Measure (ℝ × Y) → ℝ) (p : ℝ × Y) (μ : Measure (ℝ × Y)) :
    |capFun A M G p μ| ≤ |G μ| := by
  unfold capFun
  split_ifs <;> simp

/-- A capped functional is the restriction of the functional to an event. -/
private lemma capFun_eq_indicator (M : ℕ) (G : Measure (ℝ × Y) → ℝ) (p : ℝ × Y) :
    capFun A M G p =
      {μ : Measure (ℝ × Y) | μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator G := by
  ext μ
  by_cases h : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) <;> simp [capFun, h]

/-- The event of having at most `M` points in `(0, t) × A` belongs to the strict past of
`r ≥ t`. -/
private lemma measurableSet_cap_productLeftHistory (hA : MeasurableSet A) (M : ℕ) {t : ℝ}
    (h : t ≤ r) : MeasurableSet[productLeftHistory Y r]
      {μ : Measure (ℝ × Y) | μ (Ioo 0 t ×ˢ A) ≤ (M : ℝ≥0∞)} := by
  rw [productLeftHistory_eq_comap_restrict_Iio r]
  refine ⟨{μ : Measure (ℝ × Y) | μ (Ioo 0 t ×ˢ A) ≤ (M : ℝ≥0∞)}, measurableSet_le
    (Measure.measurable_coe (measurableSet_Ioo.prod hA)) measurable_const, ?_⟩
  ext μ
  simp only [mem_preimage, mem_ofPred_eq, restrict_Iio_Ioo_prod_apply hA h]

/-- A capped functional is integrable when the functional is. -/
private lemma integrable_capFun {P : Measure (Measure (ℝ × Y))} (hA : MeasurableSet A) (M : ℕ)
    {G : Measure (ℝ × Y) → ℝ} (hG : Integrable G P) (p : ℝ × Y) :
    Integrable (capFun A M G p) P := by
  rw [capFun_eq_indicator]
  exact hG.indicator (measurableSet_le (Measure.measurable_coe (measurableSet_Ioo.prod hA))
    measurable_const)

/-- The rectangle `(0, S] × A` has finite intensity. -/
private lemma prod_Ioc_prod_lt_top [SigmaFinite μ_y] (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hμ_yA : μ_y A < ∞) : (μ_t.prod μ_y) (Ioc 0 S ×ˢ A) < ∞ := by
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top hμ_t hμ_yA

variable [SigmaFinite μ_t] [SigmaFinite μ_y]

/-- An integrable functional has finite absolute integral, bounded by some natural number. -/
private lemma exists_nat_lintegral_abs_le {P : Measure (Measure (ℝ × Y))}
    {G : Measure (ℝ × Y) → ℝ} (hG : Integrable G P) :
    ∃ N : ℕ, ∫⁻ μ, ENNReal.ofReal |G μ| ∂P ≤ (N : ℝ≥0∞) := by
  have hlt : ∫⁻ μ, ENNReal.ofReal |G μ| ∂P < ∞ := by
    have h2 := hG.2
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] at h2
    exact h2
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
  exact ⟨N, hN.le⟩

variable [NullSingletonClass μ_t]

/-- If `g (p, ν)` is dominated by `G ν` for the points `p ∈ (0, S] × A` with at most `M` earlier
points and vanishes at the other points, then the expected sum of `g` over the points is at most
`(M + 1) E[G]`. -/
private lemma lintegral_lintegral_early_le (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M : ℕ)
    {G : Measure (ℝ × Y) → ℝ≥0∞} (hG : Measurable G) {g : (ℝ × Y) × Measure (ℝ × Y) → ℝ≥0∞}
    (hle : ∀ p ν, g (p, ν) ≤ (Ioc 0 S ×ˢ A).indicator (fun p ↦ {q : (ℝ × Y) × Measure (ℝ × Y) |
      q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) * G ν) p) :
    ∫⁻ ν, ∫⁻ p, g (p, ν) ∂ν ∂(μ_t.prod μ_y).poissonLaw ≤
      ((M : ℝ≥0∞) + 1) * ∫⁻ ν, G ν ∂(μ_t.prod μ_y).poissonLaw := by
  rw [← lintegral_const_mul _ hG]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA] with ν ⟨hsimp, hint, hfin⟩
  calc ∫⁻ p, g (p, ν) ∂ν
      ≤ ∫⁻ p in Ioc 0 S ×ˢ A, {q : (ℝ × Y) × Measure (ℝ × Y) |
          q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) * G ν ∂ν := by
        rw [← lintegral_indicator (measurableSet_Ioc.prod hA)]
        exact lintegral_mono fun p ↦ hle p ν
    _ = (∫⁻ p in Ioc 0 S ×ˢ A, {q : (ℝ × Y) × Measure (ℝ × Y) |
          q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)}.indicator 1 (p, ν) ∂ν) * G ν :=
        lintegral_mul_const _ ((measurable_one.indicator
          (measurableSet_Ioo_measure_le hA (M : ℝ≥0∞))).comp
            (measurable_id.prodMk measurable_const))
    _ ≤ ((M : ℝ≥0∞) + 1) * G ν :=
        mul_le_mul_of_nonneg_right (lintegral_early_atoms_le hS hA M hsimp hint hfin) bot_le

/-- Mecke bound: integrating the shifted capped functional over the shift point `p ∈ (0, S] × A`
costs at most a factor `M + 1`. -/
private lemma setLIntegral_abs_capShift_le (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M : ℕ)
    {G : Measure (ℝ × Y) → ℝ} (hG : Measurable G) :
    ∫⁻ p in Ioc 0 S ×ˢ A, ∫⁻ μ, ENNReal.ofReal |capShift A M G p μ| ∂(μ_t.prod μ_y).poissonLaw
      ∂(μ_t.prod μ_y) ≤
      ((M : ℝ≥0∞) + 1) * ∫⁻ ν, ENNReal.ofReal |G ν| ∂(μ_t.prod μ_y).poissonLaw := by
  have hB : MeasurableSet (Ioc 0 S ×ˢ A) := measurableSet_Ioc.prod hA
  let g : (ℝ × Y) × Measure (ℝ × Y) → ℝ≥0∞ :=
    (Prod.fst ⁻¹' (Ioc 0 S ×ˢ A)).indicator fun w ↦ ENNReal.ofReal |capFun A M G w.1 w.2|
  have hg : Measurable g :=
    (measurable_capFun hA M (G := fun _ ↦ G) (hG.comp measurable_snd)
      measurable_id).norm.ennreal_ofReal.indicator (measurable_fst hB)
  have h_mecke := (isPoissonRandomMeasure_poissonLaw (μ_t.prod μ_y)).lintegral_mecke hg
  simp only [id_eq] at h_mecke
  have h_eq : ∫⁻ p in Ioc 0 S ×ˢ A, ∫⁻ μ, ENNReal.ofReal |capShift A M G p μ|
        ∂(μ_t.prod μ_y).poissonLaw ∂(μ_t.prod μ_y) =
      ∫⁻ p, ∫⁻ μ, g (p, μ + Measure.dirac p) ∂(μ_t.prod μ_y).poissonLaw ∂(μ_t.prod μ_y) := by
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ Ioc 0 S ×ˢ A <;>
      simp only [g, indicator, mem_preimage, hp, ite_true, ite_false, lintegral_zero,
        capFun_add_dirac hA]
  rw [h_eq, ← h_mecke]
  refine lintegral_lintegral_early_le hS hμ_t hA hμ_yA M hG.norm.ennreal_ofReal fun p ν ↦ ?_
  by_cases hp : p ∈ Ioc 0 S ×ˢ A <;> by_cases hM : ν (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) <;>
    simp [g, hp, hM, capFun]

/-- For almost every shift point `p`, the shifted capped functional is integrable. -/
private lemma ae_integrable_capShift (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M : ℕ) {G : Measure (ℝ × Y) → ℝ}
    (hG : Measurable G) (hG_int : Integrable G (μ_t.prod μ_y).poissonLaw) :
    ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (capShift A M G p) (μ_t.prod μ_y).poissonLaw := by
  have hm : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦ capShift A M G w.1 w.2 :=
    measurable_capShift hA M (G := fun _ ↦ G) (hG.comp measurable_snd) measurable_id
  obtain ⟨N, hN⟩ := exists_nat_lintegral_abs_le hG_int
  have hlt : ∫⁻ p in Ioc 0 S ×ˢ A, ∫⁻ μ, ENNReal.ofReal |capShift A M G p μ|
      ∂(μ_t.prod μ_y).poissonLaw ∂(μ_t.prod μ_y) < ∞ :=
    (setLIntegral_abs_capShift_le hS hμ_t hA hμ_yA M hG).trans_lt
      (ENNReal.mul_lt_top (by finiteness) (hN.trans_lt (ENNReal.natCast_lt_top N)))
  filter_upwards [ae_lt_top hm.norm.ennreal_ofReal.lintegral_prod_right' hlt.ne] with p hp
  refine ⟨(hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using hp

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- Events of the strict past of `r` only see the configuration before `r`. -/
private lemma restrict_Iio_mem_iff {E : Set (Measure (ℝ × Y))}
    (hE : MeasurableSet[productLeftHistory Y r] E) (μ : Measure (ℝ × Y)) :
    μ.restrict (Iio r ×ˢ univ) ∈ E ↔ μ ∈ E := by
  rw [productLeftHistory_eq_comap_restrict_Iio r] at hE
  obtain ⟨E', _, rfl⟩ := hE
  simp only [mem_preimage, Measure.restrict_restrict_of_subset Subset.rfl]

/-- Almost surely there is no point at a given time. -/
private lemma ae_singleton_prod_eq_zero (A : Set Y) (t : ℝ) :
    ∀ᵐ μ ∂(μ_t.prod μ_y).poissonLaw, μ ({t} ×ˢ A) = 0 :=
  (isPoissonRandomMeasure_poissonLaw (μ_t.prod μ_y)).ae_eq_zero
    (by rw [Measure.prod_prod, measure_singleton, zero_mul])

/-- Almost surely, removing the point at time `p₁` from `μ + δ_p` gives back `μ`. -/
private lemma ae_removePointOn_add_dirac (hμ_t : μ_t (Ioc 0 S) < ∞) (hA : MeasurableSet A)
    (hμ_yA : μ_y A < ∞) (hrS : r ≤ S) {p : ℝ × Y} (hp : p ∈ Ioo 0 r ×ˢ A) :
    ∀ᵐ μ ∂(μ_t.prod μ_y).poissonLaw, removePointOn r A p.1 (μ + Measure.dirac p) = μ := by
  filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA,
    ae_singleton_prod_eq_zero A p.1] with μ ⟨_, hint_B, hfin_B⟩ hpt0
  have hsub_r : Ioo 0 r ×ˢ A ⊆ Ioc 0 S ×ˢ A :=
    Set.prod_mono (fun _ hx ↦ ⟨hx.1, hx.2.le.trans hrS⟩) Subset.rfl
  have hfin_r : μ (Ioo 0 r ×ˢ A) < ∞ := (measure_mono hsub_r).trans_lt hfin_B
  refine removePointOn_add_dirac hA hp hfin_r ?_ hpt0
  rw [Measure.isIntegerValued_def]
  intro s hs hlt
  have hev : (μ.restrict (Ioo 0 r ×ˢ A)).map Prod.fst s =
      ((μ.restrict (Ioc 0 S ×ˢ A)).map Prod.fst) (s ∩ Ioo 0 r) := by
    rw [Measure.map_apply measurable_fst hs,
      Measure.map_apply measurable_fst (hs.inter measurableSet_Ioo),
      Measure.restrict_apply (measurable_fst hs),
      Measure.restrict_apply (measurable_fst (hs.inter measurableSet_Ioo))]
    congr 1; ext ⟨t, y⟩
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioo, mem_Ioc]
    exact ⟨fun ⟨hx, ⟨ht0, htr⟩, hy⟩ ↦ ⟨⟨hx, ht0, htr⟩, ⟨ht0, htr.le.trans hrS⟩, hy⟩,
      fun ⟨⟨hx, _, htr⟩, ⟨ht0, _⟩, hy⟩ ↦ ⟨hx, ⟨ht0, htr⟩, hy⟩⟩
  rw [hev] at hlt ⊢
  exact hint_B.exists_eq_natCast (hs.inter measurableSet_Ioo) hlt

/-- The pairs `(p, ν)` such that `p ∈ U`, `ν` has at most `M` points in `(0, p₁) × A`, and `ν`
without its point at time `p₁` belongs to `E`. -/
private def removalSet (r : ℝ) (A : Set Y) (M : ℕ) (U : Set (ℝ × Y))
    (E : Set (Measure (ℝ × Y))) : Set ((ℝ × Y) × Measure (ℝ × Y)) :=
  {w | w.1 ∈ U ∧ w.2 (Ioo 0 w.1.1 ×ˢ A) ≤ (M : ℝ≥0∞) ∧ removePointOn r A w.1.1 w.2 ∈ E}

/-- The number of points `p` of `ν` with `(p, ν) ∈ removalSet r A M U E`, truncated at `M + 1`. -/
private def removalCount (r : ℝ) (A : Set Y) (M : ℕ) (U : Set (ℝ × Y))
    (E : Set (Measure (ℝ × Y))) (ν : Measure (ℝ × Y)) : ℝ :=
  min ((M : ℝ) + 1) ({ν : Measure (ℝ × Y) | ν U < ∞}.indicator
    (fun ν ↦ ∫⁻ p in U, (removalSet r A M U E).indicator 1 (p, ν) ∂ν) ν).toReal

section Removal

variable {U : Set (ℝ × Y)} {E : Set (Measure (ℝ × Y))}

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- `removalSet` is measurable. -/
private lemma measurableSet_removalSet (hA : MeasurableSet A) (M : ℕ) (hU : MeasurableSet U)
    (hE : MeasurableSet E) : MeasurableSet (removalSet r A M U E) :=
  (measurable_fst hU).inter ((measurableSet_Ioo_measure_le hA (M : ℝ≥0∞)).inter
    (hE.preimage ((measurable_removePointOn r hA).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- For points before `r`, membership in `removalSet` only depends on `ν` before `r`. -/
private lemma restrict_Iio_mem_removalSet_iff (hA : MeasurableSet A) (M : ℕ)
    (hUr : U ⊆ Iio r ×ˢ univ) (hE : MeasurableSet[productLeftHistory Y r] E) (p : ℝ × Y)
    (ν : Measure (ℝ × Y)) :
    (p, ν.restrict (Iio r ×ˢ univ)) ∈ removalSet r A M U E ↔ (p, ν) ∈ removalSet r A M U E := by
  simp only [removalSet, mem_ofPred_eq]
  refine and_congr_right fun hp ↦ ?_
  rw [restrict_Iio_Ioo_prod_apply hA (hUr hp).1.le, ← removePointOn_restrict_Iio hA,
    restrict_Iio_mem_iff hE]

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- `removalCount` is measurable with respect to the strict past of `r`. -/
private lemma measurable_removalCount (hA : MeasurableSet A) (M : ℕ) (hU : MeasurableSet U)
    (hUr : U ⊆ Iio r ×ˢ univ) (hE : MeasurableSet[productLeftHistory Y r] E) :
    Measurable[productLeftHistory Y r] (removalCount r A M U E) := by
  have hm : Measurable (removalCount r A M U E) :=
    measurable_const.min (Measure.measurable_indicator_lt_top_setLIntegral hU
      (measurable_one.indicator (measurableSet_removalSet hA M hU
        (productLeftHistory_le r E hE)))).ennreal_toReal
  have hcomp_eq : removalCount r A M U E =
      removalCount r A M U E ∘ fun ν : Measure (ℝ × Y) ↦ ν.restrict (Iio r ×ˢ univ) := by
    funext ν
    have hres : (ν.restrict (Iio r ×ˢ univ)).restrict U = ν.restrict U :=
      Measure.restrict_restrict_of_subset hUr
    have hfin_eq : (ν.restrict (Iio r ×ˢ univ)) U = ν U := by
      rw [← Measure.restrict_apply_univ, hres, Measure.restrict_apply_univ]
    have hind (p : ℝ × Y) : (removalSet r A M U E).indicator
          (1 : (ℝ × Y) × Measure (ℝ × Y) → ℝ≥0∞) (p, ν.restrict (Iio r ×ˢ univ)) =
          (removalSet r A M U E).indicator 1 (p, ν) :=
      indicator_eq_indicator (restrict_Iio_mem_removalSet_iff hA M hUr hE p ν) rfl
    have hiff : ν ∈ {ν : Measure (ℝ × Y) | ν U < ∞} ↔
        ν.restrict (Iio r ×ˢ univ) ∈ {ν : Measure (ℝ × Y) | ν U < ∞} := by
      simp only [mem_ofPred_eq, hfin_eq]
    unfold removalCount
    rw [Function.comp_apply, indicator_eq_indicator hiff ?_]
    simp only [hres, hind]
  rw [productLeftHistory_eq_comap_restrict_Iio r, hcomp_eq]
  exact hm.comp (comap_measurable _)

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- `removalCount` takes values in `[0, M + 1]`. -/
private lemma abs_removalCount_le (M : ℕ) (ν : Measure (ℝ × Y)) :
    |removalCount r A M U E ν| ≤ (M : ℝ) + 1 := by
  have h0 : 0 ≤ removalCount r A M U E ν := le_min (by positivity) ENNReal.toReal_nonneg
  rw [abs_of_nonneg h0]
  exact min_le_left _ _

/-- Almost surely, summing `G ν` over the points `p` of `ν` with `(p, ν) ∈ removalSet r A M U E`
gives `removalCount r A M U E ν * G ν`. -/
private lemma ae_integral_removalSet_eq (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M : ℕ) (hU : MeasurableSet U)
    (hUB : U ⊆ Ioc 0 S ×ˢ A) (hE : MeasurableSet E) (G : Measure (ℝ × Y) → ℝ) :
    (fun ν ↦ ∫ p, (removalSet r A M U E).indicator (fun w ↦ G w.2) (p, ν) ∂ν)
      =ᵐ[(μ_t.prod μ_y).poissonLaw] fun ν ↦ removalCount r A M U E ν * G ν := by
  filter_upwards [ae_restrict_Ioc_distinct_times_and_sum hμ_t hA hμ_yA] with ν ⟨hsimp, hint, hfin⟩
  let W : Set (ℝ × Y) := {p | (p, ν) ∈ removalSet r A M U E}
  have hW : MeasurableSet W :=
    (measurableSet_removalSet hA M hU hE).preimage (measurable_id.prodMk measurable_const)
  have hWU : W ⊆ U := fun p hp ↦ hp.1
  have hcount : ∫⁻ p in U, (removalSet r A M U E).indicator 1 (p, ν) ∂ν = ν W := by
    change ∫⁻ p in U, W.indicator 1 p ∂ν = ν W
    rw [lintegral_indicator_one hW, Measure.restrict_apply hW, inter_eq_left.mpr hWU]
  have hle : ν W ≤ (M : ℝ≥0∞) + 1 := by
    rw [← hcount]
    refine le_trans ?_ (lintegral_early_atoms_le hS hA M hsimp hint hfin)
    have hsub : removalSet r A M U E ⊆
        {q : (ℝ × Y) × Measure (ℝ × Y) | q.2 (Ioo 0 q.1.1 ×ˢ A) ≤ (M : ℝ≥0∞)} :=
      fun w hw ↦ hw.2.1
    exact (lintegral_mono_set hUB).trans (lintegral_mono fun p ↦
      indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) (p, ν))
  have hNeq : removalCount r A M U E ν = ν.real W := by
    have hνU : ν U < ∞ := (measure_mono hUB).trans_lt hfin
    unfold removalCount
    rw [indicator_of_mem (show ν ∈ {ν : Measure (ℝ × Y) | ν U < ∞} from hνU), hcount]
    refine min_eq_right ((ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_natCast,
      ENNReal.toReal_one]
  change ∫ p, W.indicator (fun _ ↦ G ν) p ∂ν = _
  rw [integral_indicator_const _ hW, hNeq, smul_eq_mul]

/-- After adding a point `p ∈ U`, the integrand on `removalSet` is the shifted capped functional
on the event `E`. -/
private lemma integral_removalSet_add_dirac (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M : ℕ) (hrS : r ≤ S)
    (hUr : U ⊆ Ioo 0 r ×ˢ A) (hE : MeasurableSet E) (G : Measure (ℝ × Y) → ℝ) (p : ℝ × Y) :
    ∫ μ, (removalSet r A M U E).indicator (fun w ↦ G w.2) (p, μ + Measure.dirac p)
        ∂(μ_t.prod μ_y).poissonLaw =
      U.indicator (fun p ↦ ∫ μ in E, capShift A M G p μ ∂(μ_t.prod μ_y).poissonLaw) p := by
  by_cases hpU : p ∈ U
  · rw [indicator_of_mem hpU, ← integral_indicator hE]
    refine integral_congr_ae
      ((ae_removePointOn_add_dirac hμ_t hA hμ_yA hrS (hUr hpU)).mono fun μ hrm ↦ ?_)
    by_cases hM : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) <;> by_cases hμE : μ ∈ E <;>
      simp [removalSet, indicator, capShift, hrm, add_dirac_Ioo_prod_apply hA le_rfl, hpU, hM, hμE]
  · simp [removalSet, hpU]

/-- The integrand on `removalSet`, evaluated after adding the point, is jointly integrable. -/
private lemma integrable_removalSet_add_dirac (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M : ℕ) (hU : MeasurableSet U)
    (hUB : U ⊆ Ioc 0 S ×ˢ A) (hE : MeasurableSet E) {G : Measure (ℝ × Y) → ℝ}
    (hG : Measurable G) (hG_int : Integrable G (μ_t.prod μ_y).poissonLaw) :
    Integrable (fun w : (ℝ × Y) × Measure (ℝ × Y) ↦
      (removalSet r A M U E).indicator (fun w ↦ G w.2) (w.1, w.2 + Measure.dirac w.1))
      ((μ_t.prod μ_y).prod (μ_t.prod μ_y).poissonLaw) := by
  have hm : Measurable fun w : (ℝ × Y) × Measure (ℝ × Y) ↦
      (removalSet r A M U E).indicator (fun w ↦ G w.2) (w.1, w.2 + Measure.dirac w.1) :=
    ((hG.comp measurable_snd).indicator (measurableSet_removalSet hA M hU hE)).comp
      (measurable_fst.prodMk (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_lintegral_abs_le hG_int
  simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs]
  rw [lintegral_prod _ (by simpa only [Real.norm_eq_abs] using
    hm.norm.ennreal_ofReal.aemeasurable)]
  refine lt_of_le_of_lt ?_ ((setLIntegral_abs_capShift_le hS hμ_t hA hμ_yA M hG).trans_lt
    (ENNReal.mul_lt_top (by finiteness) (hN.trans_lt (ENNReal.natCast_lt_top N))))
  rw [← lintegral_indicator (measurableSet_Ioc.prod hA)]
  refine lintegral_mono fun p ↦ ?_
  by_cases hpB : p ∈ Ioc 0 S ×ˢ A
  · rw [indicator_of_mem hpB]
    refine lintegral_mono fun μ ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases hw : (p, μ + Measure.dirac p) ∈ removalSet r A M U E
    · have hM : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) :=
        (add_dirac_Ioo_prod_apply hA le_rfl μ).symm.trans_le hw.2.1
      simp [indicator_of_mem hw, capShift, hM]
    · simp [indicator_of_notMem hw]
  · have hpU : p ∉ U := fun h ↦ hpB (hUB h)
    simp [removalSet, hpU]

/-- If `G` has zero conditional expectation given the strict past of `u ≥ r`, then the shifted
capped functionals have zero integral over the shifts `p ∈ U` before `r` and the events `E` of the
strict past of `r`. -/
private lemma setIntegral_setIntegral_capShift_eq_zero (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M : ℕ) {u : ℝ} (hru : r ≤ u) (hrS : r ≤ S)
    (hU : MeasurableSet U) (hUr : U ⊆ Ioo 0 r ×ˢ A)
    (hE : MeasurableSet[productLeftHistory Y r] E) {G : Measure (ℝ × Y) → ℝ} (hG : Measurable G)
    (hG_int : Integrable G (μ_t.prod μ_y).poissonLaw)
    (hG_ce : (μ_t.prod μ_y).poissonLaw[G | productLeftHistory Y u]
      =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) :
    ∫ p in U, ∫ μ in E, capShift A M G p μ ∂(μ_t.prod μ_y).poissonLaw ∂(μ_t.prod μ_y) = 0 := by
  have hE_amb : MeasurableSet E := productLeftHistory_le r E hE
  have hUB : U ⊆ Ioc 0 S ×ˢ A :=
    hUr.trans (Set.prod_mono (fun _ hx ↦ ⟨hx.1, hx.2.le.trans hrS⟩) Subset.rfl)
  have hm : Measurable ((removalSet r A M U E).indicator fun w ↦ G w.2) :=
    (hG.comp measurable_snd).indicator (measurableSet_removalSet hA M hU hE_amb)
  obtain ⟨_, _, h_mecke⟩ := (isPoissonRandomMeasure_poissonLaw (μ_t.prod μ_y)).integral_mecke hm
    (integrable_removalSet_add_dirac (r := r) hS hμ_t hA hμ_yA M hU hUB hE_amb hG hG_int)
  simp only [id_eq] at h_mecke
  have hN : Measurable[productLeftHistory Y r] (removalCount r A M U E) :=
    measurable_removalCount hA M hU
      (hUr.trans (Set.prod_mono Ioo_subset_Iio_self (subset_univ A))) hE
  have hN_int : Integrable (fun ν ↦ removalCount r A M U E ν * G ν) (μ_t.prod μ_y).poissonLaw := by
    refine (hG_int.norm.const_mul ((M : ℝ) + 1)).mono'
      ((hN.mono (productLeftHistory_le r) le_rfl).mul hG).aestronglyMeasurable
      (ae_of_all _ fun ν ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_removalCount_le M ν) (abs_nonneg _)
  rw [← integral_indicator hU]
  simp_rw [← integral_removalSet_add_dirac hμ_t hA hμ_yA M hrS hUr hE_amb G]
  refine h_mecke.symm.trans ?_
  rw [integral_congr_ae (ae_integral_removalSet_eq hS hμ_t hA hμ_yA M hU hUB hE_amb G),
    ← integral_condExp (productLeftHistory_le u)]
  refine integral_eq_zero_of_ae ((condExp_mul_of_stronglyMeasurable_left
    (hN.mono (productLeftHistory_mono hru) le_rfl).stronglyMeasurable hN_int hG_int).trans
      (hG_ce.mono fun ν hν ↦ by simp [hν]))

/-- If `G` has zero conditional expectation given the strict past of `u ≥ r`, then the capped
functional has zero integral over the events `E` of the strict past of `r ≥ p₁`. -/
private lemma setIntegral_capFun_eq_zero {P : Measure (Measure (ℝ × Y))} [IsFiniteMeasure P]
    (hA : MeasurableSet A) (M : ℕ) {u : ℝ} (hru : r ≤ u) {p : ℝ × Y} (hpr : p.1 ≤ r)
    (hE : MeasurableSet[productLeftHistory Y r] E) {G : Measure (ℝ × Y) → ℝ}
    (hG_int : Integrable G P) (hG_ce : P[G | productLeftHistory Y u] =ᵐ[P] 0) :
    ∫ μ in E, capFun A M G p μ ∂P = 0 := by
  have hC := measurableSet_cap_productLeftHistory hA M hpr
  rw [capFun_eq_indicator, setIntegral_indicator (productLeftHistory_le r _ hC),
    ← setIntegral_condExp (productLeftHistory_le u) hG_int
      (productLeftHistory_mono hru _ (hE.inter hC))]
  exact integral_eq_zero_of_ae (ae_restrict_of_ae hG_ce)

end Removal

section Slices

variable {F : Measure (ℝ × Y) → ℝ} {C D : Set (ℝ × Y)}

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- An integral over a measurable box `(U₁ × U₂) × E` vanishes when the integral over `U₁ × E`
vanishes for almost every second coordinate. -/
private lemma setIntegral_box_eq_zero {Λ₁ Λ₂ : Measure (ℝ × Y)} {P : Measure (Measure (ℝ × Y))}
    [SFinite Λ₁] [SFinite Λ₂] [SFinite P] {f : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) → ℝ}
    (hf : Integrable f ((Λ₁.prod Λ₂).prod P)) (U₁ U₂ : Set (ℝ × Y)) (E : Set (Measure (ℝ × Y)))
    (h : ∀ᵐ q ∂Λ₂, ∫ p in U₁, ∫ μ in E, f ((p, q), μ) ∂P ∂Λ₁ = 0) :
    ∫ z in (U₁ ×ˢ U₂) ×ˢ E, f z ∂((Λ₁.prod Λ₂).prod P) = 0 := by
  have hf' : Integrable f (((Λ₁.restrict U₁).prod (Λ₂.restrict U₂)).prod (P.restrict E)) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact hf.integrableOn
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, integral_prod _ hf',
    integral_prod_symm _ hf'.integral_prod_left]
  exact integral_eq_zero_of_ae (ae_restrict_of_ae h)

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- Joint measurability of the capped derivative in the two points and the configuration. -/
private lemma measurable_capFun_addOneDiff (hA : MeasurableSet A) (M : ℕ) (hFm : Measurable F) :
    Measurable fun z : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) ↦
      capFun A M (addOneDiff F z.1.2) z.1.1 z.2 :=
  measurable_capFun hA M (G := fun pq : (ℝ × Y) × (ℝ × Y) ↦ addOneDiff F pq.2)
    (hFm.addOneDiff.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    measurable_fst

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- Joint measurability of the shifted capped derivative in the two points and the
configuration. -/
private lemma measurable_capShift_addOneDiff (hA : MeasurableSet A) (M : ℕ)
    (hFm : Measurable F) :
    Measurable fun z : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) ↦
      capShift A M (addOneDiff F z.1.2) z.1.1 z.2 :=
  measurable_capShift hA M (G := fun pq : (ℝ × Y) × (ℝ × Y) ↦ addOneDiff F pq.2)
    (hFm.addOneDiff.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    measurable_fst

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- The capped derivative is jointly integrable when the derivatives at the points of `D` have
uniformly bounded `L¹` norm. -/
private lemma integrable_capFun_addOneDiff {Λ₁ Λ : Measure (ℝ × Y)}
    {P : Measure (Measure (ℝ × Y))} [IsFiniteMeasure Λ₁] [IsFiniteMeasure (Λ.restrict D)]
    [SFinite P] (hA : MeasurableSet A) (M N : ℕ) (hFm : Measurable F) (hD : MeasurableSet D)
    (hDN : ∀ q ∈ D, ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂P ≤ (N : ℝ≥0∞)) :
    Integrable (fun z : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) ↦
      capFun A M (addOneDiff F z.1.2) z.1.1 z.2) ((Λ₁.prod (Λ.restrict D)).prod P) := by
  have hm := measurable_capFun_addOneDiff hA M hFm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, ← ofReal_norm]
  rw [lintegral_prod _ hm.norm.ennreal_ofReal.aemeasurable]
  have hle : ∀ᵐ pq ∂(Λ₁.prod (Λ.restrict D)),
      ∫⁻ μ, ENNReal.ofReal ‖capFun A M (addOneDiff F pq.2) pq.1 μ‖ ∂P ≤ (N : ℝ≥0∞) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hD)] with pq hq
    exact (lintegral_mono fun μ ↦ ENNReal.ofReal_le_ofReal (abs_capFun_le M _ _ μ)).trans
      (hDN pq.2 hq)
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_const]
  finiteness

/-- The shifted capped derivative is jointly integrable when the derivatives at the points of `D`
have uniformly bounded `L¹` norm. -/
private lemma integrable_capShift_addOneDiff (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M N : ℕ) (hFm : Measurable F)
    [IsFiniteMeasure ((μ_t.prod μ_y).restrict D)] (hCB : C ⊆ Ioc 0 S ×ˢ A)
    (hD : MeasurableSet D) (hDN : ∀ q ∈ D,
      ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂(μ_t.prod μ_y).poissonLaw ≤ (N : ℝ≥0∞)) :
    Integrable (fun z : ((ℝ × Y) × (ℝ × Y)) × Measure (ℝ × Y) ↦
      capShift A M (addOneDiff F z.1.2) z.1.1 z.2)
      ((((μ_t.prod μ_y).restrict C).prod ((μ_t.prod μ_y).restrict D)).prod
        (μ_t.prod μ_y).poissonLaw) := by
  have hm := measurable_capShift_addOneDiff hA M hFm
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, ← ofReal_norm]
  rw [lintegral_prod _ hm.norm.ennreal_ofReal.aemeasurable,
    lintegral_prod_symm _ hm.norm.ennreal_ofReal.lintegral_prod_right'.aemeasurable]
  have hle : ∀ᵐ q ∂((μ_t.prod μ_y).restrict D), ∫⁻ p in C,
      ∫⁻ μ, ENNReal.ofReal ‖capShift A M (addOneDiff F q) p μ‖ ∂(μ_t.prod μ_y).poissonLaw
        ∂(μ_t.prod μ_y) ≤ ((M : ℝ≥0∞) + 1) * (N : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem hD] with q hq
    exact (lintegral_mono_set hCB).trans ((setLIntegral_abs_capShift_le hS hμ_t hA hμ_yA M
      (hFm.addOneDiff.comp (measurable_const.prodMk measurable_id))).trans
        (mul_le_mul_right (hDN q hq) _))
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_const]
  finiteness

/-- The conclusion for a pair of points `p`, `q` and a time `r`: the shifted and the unshifted
capped derivatives at `q` are integrable with zero conditional expectation given the strict past
of `r`. -/
private def CappedCondExpZero (P : Measure (Measure (ℝ × Y))) (A : Set Y) (M : ℕ)
    (F : Measure (ℝ × Y) → ℝ) (p q : ℝ × Y) (r : ℝ) : Prop :=
  (Integrable (capShift A M (addOneDiff F q) p) P ∧
    P[capShift A M (addOneDiff F q) p | productLeftHistory Y r] =ᵐ[P] 0) ∧
  (Integrable (capFun A M (addOneDiff F q) p) P ∧
    P[capFun A M (addOneDiff F q) p | productLeftHistory Y r] =ᵐ[P] 0)

/-- `CappedCondExpZero` holds for almost all `p ∈ C` before `r` and `q ∈ D` after `r`, when the
derivatives at the points of `D` have uniformly bounded `L¹` norm. -/
private lemma ae_ae_cappedCondExpZero (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M N : ℕ) (hFm : Measurable F)
    (hDF : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (addOneDiff F p) (μ_t.prod μ_y).poissonLaw ∧
      (μ_t.prod μ_y).poissonLaw[addOneDiff F p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] 0)
    (hC : MeasurableSet C) (hCB : C ⊆ Ioc 0 S ×ˢ A) (hCr : C ⊆ Iio r ×ˢ univ)
    (hD : MeasurableSet D) (hDB : D ⊆ Ioc 0 S ×ˢ A) (hDr : D ⊆ Ici r ×ˢ univ)
    (hDN : ∀ q ∈ D,
      ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂(μ_t.prod μ_y).poissonLaw ≤ (N : ℝ≥0∞)) :
    ∀ᵐ p ∂((μ_t.prod μ_y).restrict C), ∀ᵐ q ∂((μ_t.prod μ_y).restrict D),
      CappedCondExpZero (μ_t.prod μ_y).poissonLaw A M F p q r := by
  have hΛB := prod_Ioc_prod_lt_top (S := S) hμ_t hμ_yA
  have : IsFiniteMeasure ((μ_t.prod μ_y).restrict C) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hCB).trans_lt hΛB).ne
  have : IsFiniteMeasure ((μ_t.prod μ_y).restrict D) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hDB).trans_lt hΛB).ne
  have hsh_int := integrable_capShift_addOneDiff hS hμ_t hA hμ_yA M N hFm hCB hD hDN
  have hun_int := integrable_capFun_addOneDiff (Λ₁ := (μ_t.prod μ_y).restrict C)
    (Λ := μ_t.prod μ_y) hA M N hFm hD hDN
  have hDF_D := (ae_restrict_mem hD).and (ae_restrict_of_ae_restrict_of_subset hDB hDF)
  have h_sh := condSliceZero_productLeftHistory _ _ r (measurable_capShift_addOneDiff hA M hFm)
    hsh_int fun U₁ U₂ E hU₁ _ hE ↦ by
      refine setIntegral_box_eq_zero hsh_int U₁ U₂ E (hDF_D.mono fun q ⟨hq, hq_int, hq_ce⟩ ↦ ?_)
      rw [Measure.restrict_restrict hU₁]
      exact setIntegral_setIntegral_capShift_eq_zero hS hμ_t hA hμ_yA M (hDr hq).1
        ((hDr hq).1.trans (hDB hq).1.2) (hU₁.inter hC)
        (fun p hp ↦ ⟨⟨(hCB hp.2).1.1, (hCr hp.2).1⟩, (hCB hp.2).2⟩) hE
        (hFm.addOneDiff.comp (measurable_const.prodMk measurable_id)) hq_int hq_ce
  have h_un := condSliceZero_productLeftHistory _ _ r (measurable_capFun_addOneDiff hA M hFm)
    hun_int fun U₁ U₂ E hU₁ _ hE ↦ by
      refine setIntegral_box_eq_zero hun_int U₁ U₂ E (hDF_D.mono fun q ⟨hq, hq_int, hq_ce⟩ ↦ ?_)
      refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_restrict_mem hC] with p hp
      exact setIntegral_capFun_eq_zero hA M (hDr hq).1 (hCr hp).1.le hE hq_int hq_ce
  filter_upwards [h_sh, h_un] with p hp_sh hp_un
  exact hp_sh.and hp_un

/-- For almost every `p ∈ (0, S] × A` and almost every later `q ∈ (p₁, S] × A`,
`CappedCondExpZero` holds for all rational times between `p₁` and `q₁`. -/
private lemma ae_ae_forall_rat_cappedCondExpZero (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (M : ℕ) (hFm : Measurable F)
    (hDF : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (addOneDiff F p) (μ_t.prod μ_y).poissonLaw ∧
      (μ_t.prod μ_y).poissonLaw[addOneDiff F p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) :
    ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      ∀ᵐ q ∂((μ_t.prod μ_y).restrict (Ioc p.1 S ×ˢ A)),
        ∀ r : ℚ, p.1 < (r : ℝ) → (r : ℝ) ≤ q.1 →
          CappedCondExpZero (μ_t.prod μ_y).poissonLaw A M F p q r := by
  have hB : MeasurableSet (Ioc 0 S ×ˢ A) := measurableSet_Ioc.prod hA
  let D (r : ℚ) (N : ℕ) : Set (ℝ × Y) := Ioc 0 S ×ˢ A ∩ Ici (r : ℝ) ×ˢ univ ∩
    {q | ∫⁻ μ, ENNReal.ofReal |addOneDiff F q μ| ∂(μ_t.prod μ_y).poissonLaw ≤ (N : ℝ≥0∞)}
  have hD (r : ℚ) (N : ℕ) : MeasurableSet (D r N) :=
    (hB.inter (measurableSet_Ici.prod MeasurableSet.univ)).inter
      (measurableSet_le (hFm.addOneDiff.norm.ennreal_ofReal.lintegral_prod_right')
        measurable_const)
  have h_all : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)), ∀ (r : ℚ) (N : ℕ),
      p.1 < (r : ℝ) → ∀ᵐ q ∂((μ_t.prod μ_y).restrict (D r N)),
        CappedCondExpZero (μ_t.prod μ_y).poissonLaw A M F p q r := by
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro N
    have hIio : MeasurableSet (Iio (r : ℝ) ×ˢ (univ : Set Y)) :=
      measurableSet_Iio.prod MeasurableSet.univ
    have hs := ae_ae_cappedCondExpZero hS hμ_t hA hμ_yA M N hFm hDF (r := r) (hIio.inter hB)
      inter_subset_right inter_subset_left (hD r N) (fun _ hq ↦ hq.1.1) (fun _ hq ↦ hq.1.2)
      (fun _ hq ↦ hq.2)
    rw [← Measure.restrict_restrict hIio, ae_restrict_iff' hIio] at hs
    exact hs.mono fun p hp hpr ↦ hp ⟨hpr, mem_univ _⟩
  filter_upwards [ae_restrict_mem hB, h_all] with p hpB hp
  have hsub : Ioc p.1 S ×ˢ A ⊆ Ioc 0 S ×ˢ A :=
    Set.prod_mono (Ioc_subset_Ioc_left hpB.1.1.le) Subset.rfl
  rw [ae_all_iff]; intro r
  by_cases hpr : p.1 < (r : ℝ)
  · have h_all_N : ∀ᵐ q ∂((μ_t.prod μ_y).restrict (Ioc p.1 S ×ˢ A)), ∀ N : ℕ, q ∈ D r N →
        CappedCondExpZero (μ_t.prod μ_y).poissonLaw A M F p q r := by
      rw [ae_all_iff]; intro N
      exact ae_restrict_of_ae ((ae_restrict_iff' (hD r N)).mp (hp r N hpr))
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA), h_all_N,
      ae_restrict_of_ae_restrict_of_subset hsub hDF] with q hq hq_N hq_int _ hrq
    obtain ⟨N, hN⟩ := exists_nat_lintegral_abs_le hq_int.1
    exact hq_N N ⟨⟨hsub hq, hrq, mem_univ _⟩, hN⟩
  · exact ae_of_all _ fun q h_bad ↦ (hpr h_bad).elim

end Slices

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- The strict past of `u` is generated by the pasts at the times `u - 1 / (n + 1)`. -/
private lemma iSup_productHistoryFiltration_sub (u : ℝ) :
    ⨆ n : ℕ, productHistoryFiltration Y (u - 1 / ((n : ℝ) + 1)) = productLeftHistory Y u := by
  refine le_antisymm (iSup_le fun n ↦ productHistoryFiltration_le_productLeftHistory
    (sub_lt_self u (by positivity))) ?_
  rw [productLeftHistory_def]
  refine iSup₂_le fun v (hv : v < u) ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hv)
  exact le_iSup_of_le n ((productHistoryFiltration Y).mono (by linarith))

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- If the conditional expectations of `f` given the strict pasts of all rational times in
`(a, u]` vanish, then so does the one given the strict past of `u` (by Lévy's upward theorem). -/
private lemma condExp_productLeftHistory_eq_zero_of_rat {P : Measure (Measure (ℝ × Y))}
    [IsFiniteMeasure P] {a u : ℝ} (hau : a < u) {f : Measure (ℝ × Y) → ℝ}
    (hf : ∀ r : ℚ, a < (r : ℝ) → (r : ℝ) ≤ u → P[f | productLeftHistory Y (r : ℝ)] =ᵐ[P] 0) :
    P[f | productLeftHistory Y u] =ᵐ[P] 0 := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Measure (ℝ × Y))) :=
    { seq := fun n ↦ productHistoryFiltration Y (u - 1 / ((n : ℝ) + 1))
      mono' := fun a b hab ↦ (productHistoryFiltration Y).mono
        (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) u)
      le' := fun n ↦ (productHistoryFiltration Y).le _ }
  have hℱ_sup : ⨆ n : ℕ, ℱ n = productLeftHistory Y u := iSup_productHistoryFiltration_sub u
  have htend := MeasureTheory.tendsto_ae_condExp (μ := P) (ℱ := ℱ) f
  rw [hℱ_sup] at htend
  have h_ev (n : ℕ) : P[f | ℱ n] =ᵐ[P] 0 := by
    have hsub : u - 1 / ((n : ℝ) + 1) < u := sub_lt_self u (by positivity)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hau hsub)
    have hle : ℱ n ≤ productLeftHistory Y (r : ℝ) :=
      productHistoryFiltration_le_productLeftHistory ((le_max_right _ _).trans_lt hr1)
    exact (condExp_condExp_of_le hle (productLeftHistory_le (r : ℝ))).symm.trans
      ((condExp_congr_ae (hf r ((le_max_left _ _).trans_lt hr1) hr2.le)).trans
        condExp_zero.eventuallyEq)
  filter_upwards [htend, ae_all_iff.mpr h_ev] with μ hμ_tend hμ_0
  exact tendsto_nhds_unique hμ_tend (tendsto_const_nhds.congr fun n ↦ (hμ_0 n).symm)

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- The derivative at a later point `q` commutes with capping. -/
private lemma addOneDiff_capFun (hA : MeasurableSet A) (M : ℕ) (F : Measure (ℝ × Y) → ℝ)
    {p q : ℝ × Y} (hpq : p.1 ≤ q.1) :
    addOneDiff (capFun A M F p) q = capFun A M (addOneDiff F q) p := by
  ext μ
  simp only [addOneDiff_apply, capFun, add_dirac_Ioo_prod_apply hA hpq]
  split_ifs <;> simp

omit [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t] in
/-- The derivative at a later point `q` commutes with shifting and capping. -/
private lemma addOneDiff_capShift (hA : MeasurableSet A) (M : ℕ) (F : Measure (ℝ × Y) → ℝ)
    {p q : ℝ × Y} (hpq : p.1 ≤ q.1) :
    addOneDiff (capShift A M F p) q = capShift A M (addOneDiff F q) p := by
  ext μ
  simp only [addOneDiff_apply, capShift, add_dirac_Ioo_prod_apply hA hpq,
    add_right_comm μ (Measure.dirac q) (Measure.dirac p)]
  split_ifs <;> simp

end CappedAuxiliary

lemma condExp_shifted_capped_ae_eq_zero {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    [NullSingletonClass μ_t] {S : ℝ} (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    {A : Set Y} (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞)
    {F : Measure (ℝ × Y) → ℝ} (hFm : Measurable F)
    (hF_int : Integrable F ((μ_t.prod μ_y).poissonLaw))
    (hDF : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (addOneDiff F p) ((μ_t.prod μ_y).poissonLaw) ∧
      ((μ_t.prod μ_y).poissonLaw)[addOneDiff F p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] 0)
    (M : ℕ) :
    ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0)
        ((μ_t.prod μ_y).poissonLaw) ∧
      Integrable (fun μ ↦ if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F μ else 0)
        ((μ_t.prod μ_y).poissonLaw) ∧
      (∀ᵐ q ∂((μ_t.prod μ_y).restrict (Ioc p.1 S ×ˢ A)),
        Integrable (addOneDiff (fun μ ↦
            if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0) q)
          ((μ_t.prod μ_y).poissonLaw) ∧
        ((μ_t.prod μ_y).poissonLaw)[addOneDiff (fun μ ↦
            if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F (μ + Measure.dirac p) else 0) q |
            productLeftHistory Y q.1] =ᵐ[(μ_t.prod μ_y).poissonLaw] 0 ∧
        Integrable (addOneDiff (fun μ ↦
            if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F μ else 0) q)
          ((μ_t.prod μ_y).poissonLaw) ∧
        ((μ_t.prod μ_y).poissonLaw)[addOneDiff (fun μ ↦
            if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then F μ else 0) q |
            productLeftHistory Y q.1] =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) := by
  filter_upwards [ae_integrable_capShift hS hμ_t hA hμ_yA M hFm hF_int,
    ae_ae_forall_rat_cappedCondExpZero hS hμ_t hA hμ_yA M hFm hDF] with p hp_sh hp_rat
  refine ⟨hp_sh, integrable_capFun hA M hF_int p, ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA), hp_rat] with q hq hqr
  change Integrable (addOneDiff (capShift A M F p) q) (μ_t.prod μ_y).poissonLaw ∧
    (μ_t.prod μ_y).poissonLaw[addOneDiff (capShift A M F p) q | productLeftHistory Y q.1]
      =ᵐ[(μ_t.prod μ_y).poissonLaw] 0 ∧
    Integrable (addOneDiff (capFun A M F p) q) (μ_t.prod μ_y).poissonLaw ∧
    (μ_t.prod μ_y).poissonLaw[addOneDiff (capFun A M F p) q | productLeftHistory Y q.1]
      =ᵐ[(μ_t.prod μ_y).poissonLaw] 0
  rw [addOneDiff_capShift hA M F hq.1.1.le, addOneDiff_capFun hA M F hq.1.1.le]
  obtain ⟨r, hpr, hrq⟩ := exists_rat_btwn hq.1.1
  exact ⟨(hqr r hpr hrq.le).1.1,
    condExp_productLeftHistory_eq_zero_of_rat hq.1.1 fun r hpr hrq ↦ (hqr r hpr hrq).1.2,
    (hqr r hpr hrq.le).2.1,
    condExp_productLeftHistory_eq_zero_of_rat hq.1.1 fun r hpr hrq ↦ (hqr r hpr hrq).2.2⟩

section StepAuxiliary

variable {Y : Type*} [MeasurableSpace Y] {μ_t : Measure ℝ} {μ_y : Measure Y} {S : ℝ} {A : Set Y}
  {F : Measure (ℝ × Y) → ℝ}

/-- If `F` only depends on the points in `(0, S] × A`, so does its capped version. -/
private lemma capFun_restrict_eq (hA : MeasurableSet A) (M : ℕ)
    (hF_supp : ∀ μ, F (μ.restrict (Ioc 0 S ×ˢ A)) = F μ) {p : ℝ × Y} (hp : p.1 ≤ S)
    (μ : Measure (ℝ × Y)) :
    capFun A M F p (μ.restrict (Ioc 0 S ×ˢ A)) = capFun A M F p μ := by
  have hsub : Ioo 0 p.1 ×ˢ A ⊆ Ioc 0 S ×ˢ A :=
    Set.prod_mono (fun _ hx ↦ ⟨hx.1, hx.2.le.trans hp⟩) Subset.rfl
  simp only [capFun, hF_supp μ, Measure.restrict_apply (measurableSet_Ioo.prod hA),
    inter_eq_left.mpr hsub]

/-- If `F` only depends on the points in `(0, S] × A`, so does its shifted capped version, for a
shift point in `(0, S] × A`. -/
private lemma capShift_restrict_eq (hA : MeasurableSet A) (M : ℕ)
    (hF_supp : ∀ μ, F (μ.restrict (Ioc 0 S ×ˢ A)) = F μ) {p : ℝ × Y} (hp : p ∈ Ioc 0 S ×ˢ A)
    (μ : Measure (ℝ × Y)) :
    capShift A M F p (μ.restrict (Ioc 0 S ×ˢ A)) = capShift A M F p μ := by
  classical
  have hsub : Ioo 0 p.1 ×ˢ A ⊆ Ioc 0 S ×ˢ A :=
    Set.prod_mono (fun _ hx ↦ ⟨hx.1, hx.2.le.trans hp.1.2⟩) Subset.rfl
  have hdir : (Measure.dirac p).restrict (Ioc 0 S ×ˢ A) = Measure.dirac p := by
    rw [restrict_dirac' (measurableSet_Ioc.prod hA), ite_eq_left_of_eq_true _ _ (eq_true hp)]
  have hF_eq : F (μ.restrict (Ioc 0 S ×ˢ A) + Measure.dirac p) = F (μ + Measure.dirac p) := by
    rw [← hF_supp (μ + Measure.dirac p), Measure.restrict_add, hdir]
  simp only [capShift, hF_eq, Measure.restrict_apply (measurableSet_Ioo.prod hA),
    inter_eq_left.mpr hsub]

/-- Restriction to `(0, t) × A` is measurable with respect to the strict past of `t`. -/
private lemma measurable_restrict_Ioo_productLeftHistory (hA : MeasurableSet A) (t : ℝ) :
    Measurable[productLeftHistory Y t]
      (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Ioo 0 t ×ˢ A)) := by
  rw [productLeftHistory_eq_comap_restrict_Iio t]
  have hcomp : (fun μ : Measure (ℝ × Y) ↦ μ.restrict (Ioo 0 t ×ˢ A)) =
      (fun ν : Measure (ℝ × Y) ↦ ν.restrict (Ioo 0 t ×ˢ A)) ∘
        fun μ : Measure (ℝ × Y) ↦ μ.restrict (Iio t ×ˢ univ) := by
    funext μ
    exact (Measure.restrict_restrict_of_subset
      (Set.prod_mono Ioo_subset_Iio_self (subset_univ A))).symm
  rw [hcomp]
  exact (Measure.measurable_restrict (measurableSet_Ioo.prod hA)).comp (comap_measurable _)

variable [SigmaFinite μ_t] [SigmaFinite μ_y] [NullSingletonClass μ_t]

/-- Almost surely, restricting to `(0, t] × A` or to `(0, t) × A` gives the same configuration. -/
private lemma ae_restrict_Ioc_eq_restrict_Ioo (A : Set Y) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ μ ∂(μ_t.prod μ_y).poissonLaw,
      μ.restrict (Ioc 0 t ×ˢ A) = μ.restrict (Ioo 0 t ×ˢ A) := by
  filter_upwards [ae_singleton_prod_eq_zero A t] with μ hμ
  rw [← Ioo_union_right ht, union_prod]
  exact Measure.restrict_congr_set (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hμ))

/-- For almost every `p ∈ (0, S] × A`, adding the point `p` to the configuration restricted to
`(0, p₁) × A` does not change `F`, almost surely on the event of at most `M` points there. -/
private lemma ae_ae_capped_step_eq (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) (hFm : Measurable F)
    (hF_supp : ∀ μ, F (μ.restrict (Ioc 0 S ×ˢ A)) = F μ)
    (hF_int : Integrable F (μ_t.prod μ_y).poissonLaw)
    (hDF : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (addOneDiff F p) (μ_t.prod μ_y).poissonLaw ∧
      (μ_t.prod μ_y).poissonLaw[addOneDiff F p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) (M : ℕ) :
    ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)), ∀ᵐ μ ∂(μ_t.prod μ_y).poissonLaw,
      μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) →
        F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) = F (μ.restrict (Ioo 0 p.1 ×ˢ A)) := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hA), hDF,
    condExp_shifted_capped_ae_eq_zero hS hμ_t hA hμ_yA hFm hF_int hDF M] with
    p hpB ⟨hDp_int, hDp_ce⟩ ⟨hp_sh_int, hp_un_int, hq_future⟩
  let P₀ : Measure (Measure (ℝ × Y)) := (μ_t.prod μ_y).poissonLaw
  have hp_Icc : p.1 ∈ Icc 0 S := ⟨hpB.1.1.le, hpB.1.2⟩
  have hF_sh_int : Integrable (capShift A M F p) P₀ := hp_sh_int
  have hF_un_int : Integrable (capFun A M F p) P₀ := hp_un_int
  have hF_sh_m : Measurable (capShift A M F p) :=
    (measurable_capShift hA M (G := fun _ : ℝ × Y ↦ F) (hFm.comp measurable_snd)
      measurable_id).comp (measurable_const.prodMk measurable_id)
  have hF_un_m : Measurable (capFun A M F p) :=
    (measurable_capFun hA M (G := fun _ : ℝ × Y ↦ F) (hFm.comp measurable_snd)
      measurable_id).comp (measurable_const.prodMk measurable_id)
  have hce_sh : P₀[capShift A M F p | productHistoryFiltration Y p.1] =ᵐ[P₀]
      fun μ ↦ capShift A M F p (μ.restrict (Ioc 0 p.1 ×ˢ A)) :=
    condExp_restrict_eq_of_supported hp_Icc hμ_t hA hμ_yA hF_sh_m
      (capShift_restrict_eq hA M hF_supp hpB) hF_sh_int
      (hq_future.mono fun q hq ↦ ⟨hq.1, hq.2.1⟩)
  have hce_un : P₀[capFun A M F p | productHistoryFiltration Y p.1] =ᵐ[P₀]
      fun μ ↦ capFun A M F p (μ.restrict (Ioc 0 p.1 ×ˢ A)) :=
    condExp_restrict_eq_of_supported hp_Icc hμ_t hA hμ_yA hF_un_m
      (capFun_restrict_eq hA M hF_supp hpB.1.2) hF_un_int
      (hq_future.mono fun q hq ↦ ⟨hq.2.2.1, hq.2.2.2⟩)
  let rhs : Measure (ℝ × Y) → ℝ := fun μ ↦
    if μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) then
      F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) - F (μ.restrict (Ioo 0 p.1 ×ˢ A)) else 0
  have hce_diff : P₀[capShift A M F p - capFun A M F p | productHistoryFiltration Y p.1]
      =ᵐ[P₀] rhs := by
    filter_upwards [condExp_sub hF_sh_int hF_un_int (productHistoryFiltration Y p.1),
      hce_sh, hce_un, ae_restrict_Ioc_eq_restrict_Ioo A hpB.1.1] with μ hsub h1 h2 hres
    rw [hsub, Pi.sub_apply, h1, h2, hres]
    simp only [capShift, capFun, rhs, Measure.restrict_apply_self]
    split_ifs <;> ring
  have hm_res := measurable_restrict_Ioo_productLeftHistory hA p.1
  have hrhs_m : Measurable[productLeftHistory Y p.1] rhs :=
    Measurable.ite (measurableSet_cap_productLeftHistory hA M le_rfl)
      ((hFm.comp (hm_res.add measurable_const)).sub (hFm.comp hm_res)) measurable_const
  have hrhs_ce : P₀[capShift A M F p - capFun A M F p | productLeftHistory Y p.1] =ᵐ[P₀] rhs :=
    (condExp_condExp_of_le (productLeftHistory_le_productHistoryFiltration p.1)
      ((productHistoryFiltration Y).le p.1)).symm.trans ((condExp_congr_ae hce_diff).trans
        (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (productLeftHistory_le p.1)
          hrhs_m.stronglyMeasurable (integrable_condExp.congr hce_diff))))
  have hdiff_eq : capShift A M F p - capFun A M F p = capFun A M (addOneDiff F p) p := by
    ext μ
    simp only [Pi.sub_apply, capShift, capFun, addOneDiff_apply]
    split_ifs <;> simp
  rw [hdiff_eq, capFun_eq_indicator] at hrhs_ce
  filter_upwards [hrhs_ce, hDp_ce, condExp_indicator hDp_int
    (measurableSet_cap_productLeftHistory hA M le_rfl)] with μ h1 h2 h3 hM
  rw [h3, indicator_of_mem (by exact hM), h2] at h1
  simp only [Pi.zero_apply, rhs, hM, ite_true] at h1
  exact sub_eq_zero.mp h1.symm

end StepAuxiliary

lemma ae_eq_zero_of_supported_finite_mark {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    [NullSingletonClass μ_t] {S : ℝ} (hS : 0 ≤ S) (hμ_t : μ_t (Ioc 0 S) < ∞)
    {A : Set Y} (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞)
    {F : Measure (ℝ × Y) → ℝ} (hFm : Measurable F)
    (hF_supp : ∀ μ, F (μ.restrict (Ioc 0 S ×ˢ A)) = F μ)
    (hF_int : Integrable F (μ_t.prod μ_y).poissonLaw)
    (hF_mean0 : ∫ μ, F μ ∂(μ_t.prod μ_y).poissonLaw = 0)
    (hDF : ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)),
      Integrable (addOneDiff F p) (μ_t.prod μ_y).poissonLaw ∧
      (μ_t.prod μ_y).poissonLaw[addOneDiff F p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] 0) :
    F =ᵐ[(μ_t.prod μ_y).poissonLaw] 0 := by
  classical
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  let B : Set (ℝ × Y) := Ioc 0 S ×ˢ A
  have hB : MeasurableSet B := measurableSet_Ioc.prod hA
  have hΛB : Λ B < ∞ := by
    dsimp only [Λ, B]; rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hμ_t hμ_yA
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hF0 : F 0 = 0 := by
    have hce0 := condExp_restrict_eq_of_supported (r := 0) ⟨le_rfl, hS⟩ hμ_t hA hμ_yA
      hFm hF_supp hF_int hDF
    have hconst : P₀[F | productHistoryFiltration Y 0] =ᵐ[P₀] fun _ ↦ F 0 :=
      hce0.trans (ae_of_all _ fun μ ↦ by simp)
    have hint_eq : ∫ μ, P₀[F | productHistoryFiltration Y 0] μ ∂P₀ = F 0 := by
      rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul]
    rw [← hint_eq, integral_condExp ((productHistoryFiltration Y).le 0), hF_mean0]
  have h_M := ae_ae_capped_step_eq hS hμ_t hA hμ_yA hFm hF_supp hF_int hDF
  have h_all_M : ∀ᵐ p ∂(Λ.restrict B), ∀ᵐ μ ∂P₀,
      F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) =
        F (μ.restrict (Ioo 0 p.1 ×ˢ A)) := by
    have h1 : ∀ᵐ p ∂(Λ.restrict B), ∀ M : ℕ, ∀ᵐ μ ∂P₀,
        μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) →
          F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) =
            F (μ.restrict (Ioo 0 p.1 ×ˢ A)) := ae_all_iff.mpr h_M
    filter_upwards [ae_restrict_mem hB, h1] with p hpB hpM
    have hpM' : ∀ᵐ μ ∂P₀, ∀ M : ℕ, μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) →
        F (μ.restrict (Ioo 0 p.1 ×ˢ A) + Measure.dirac p) =
          F (μ.restrict (Ioo 0 p.1 ×ˢ A)) := ae_all_iff.mpr hpM
    filter_upwards [hp.ae_lt_top hB hΛB, hpM'] with μ hμB hμM
    have hsub_p : Ioo 0 p.1 ×ˢ A ⊆ B :=
      Set.prod_mono (fun _ (hx : _ ∈ Ioo 0 p.1) ↦ ⟨hx.1, hx.2.le.trans hpB.1.2⟩) Subset.rfl
    have hlt : μ (Ioo 0 p.1 ×ˢ A) < ∞ := (measure_mono hsub_p).trans_lt hμB
    obtain ⟨M, hM⟩ := exists_nat_gt (μ (Ioo 0 p.1 ×ˢ A)).toReal
    have hle : μ (Ioo 0 p.1 ×ˢ A) ≤ (M : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_le_ofReal hM.le).trans (by rw [ENNReal.ofReal_natCast])
    exact hμM M hle
  have hm_res_Ioo := measurable_restrict_Ioo_param hA
  have hm_step : MeasurableSet {q : (ℝ × Y) × Measure (ℝ × Y) |
      F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A) + Measure.dirac q.1) =
        F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A))} :=
    measurableSet_eq_fun
      (hFm.comp (hm_res_Ioo.add (Measure.measurable_dirac.comp measurable_fst)))
      (hFm.comp hm_res_Ioo)
  have hB_fin : IsFiniteMeasure (Λ.restrict B) := isFiniteMeasure_restrict.mpr hΛB.ne
  have hstep_prod : ∀ᵐ q ∂((Λ.restrict B).prod P₀),
      F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A) + Measure.dirac q.1) =
        F (q.2.restrict (Ioo 0 q.1.1 ×ˢ A)) :=
    (Measure.ae_prod_iff_ae_ae hm_step).mpr h_all_M
  exact eq_zero_of_mecke_step_zero hμ_t hA hμ_yA hFm hF_supp hF0 hstep_prod

end ShiftedDerivative

end TauCeti.Probability.ClarkOcone
