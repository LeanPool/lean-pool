/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanov
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Martingale representation for one point (Chou–Meyer)

Let `G` be a finite measure on `[0, ∞] × E` (the law of one point `(T, Z)`) with hazard measure
`L = L_G` (`markedHazard`), and let `h` be bounded and measurable. The tail mean
`m(t) = E[h(T, Z); T > t] / P(T > t)` (`markedTailMean`) is the conditional expectation of
`h(T, Z)` given the history of the one-point process up to time `t`, on `{t < T}`. This file
proves the deterministic identity behind the representation of this martingale as a compensated
integral, when the time marginal of `G` has no atoms at finite times:
`m(t) = m(c) - ∫_{(c, t] × E} (h(s, z) - m(s)) L(ds, dz)` whenever `G((t, ∞] × E) > 0`.
Pathwise, this gives `M_t = m(c) + ∫_{(c, t] × E} W d(δ_{(T, Z)} - L(· ∩ {s ≤ T}))` with
`W(s, z) = h(s, z) - m(s)`, which is the representation of the one-point martingale.

The proof pushes the time marginal forward by its distribution function onto Lebesgue measure,
which turns `∫_{(c, v]} S(s)⁻² dG` into an elementary integral (`S(s) = G((s, ∞] × E)`).

## Main results

* `setLIntegral_inv_sq_measure_Ioi_add`: for an atomless finite measure `μ` on `[0, ∞]`,
  `∫_{(c, v]} μ((s, ∞])⁻² μ(ds) + μ((c, ∞])⁻¹ = μ((v, ∞])⁻¹`.
* `setLIntegral_markedHazard_tailMean_add`: the identity in `[0, ∞]`,
  `∫_{(c, t] × E} N/S dL + N(c)/S(c) = ∫_{(c, t] × E} h dL + N(t)/S(t)` for `h ≥ 0`.
* `markedTailMean_eq_sub_setIntegral`: **the deterministic one-jump identity**
  `m(t) = m(c) - ∫_{(c, t] × E} (h - m) dL`.
* `markedTailMean_representation`, `ae_markedTailMean_representation`: the pathwise
  representation of the one-point martingale.
* `measurable_markedTailMean_kernel`, `measurable_markedTailMean_kernel_uncurry`: measurability
  of the tail mean of a kernel in the parameter (and in time).

## References

* C. S. Chou, P.-A. Meyer, *Sur la représentation des martingales comme intégrales stochastiques
  dans les processus ponctuels*, Séminaire de Probabilités IX, Lecture Notes in Math. 465 (1975),
  226–236, doi:10.1007/BFb0102993.
* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

section Pushforward

variable {ν : Measure ℝ≥0∞} [IsFiniteMeasure ν]

/-- **Probability integral transform.** A finite measure `ν` on `[0, ∞]` without atoms is pushed
by its distribution function `F(u) = ν([0, u))` to Lebesgue measure on `[0, ν([0, ∞]))`. -/
theorem map_measure_Iio_toReal (hatom : ∀ t, ν {t} = 0) :
    ν.map (fun s => (ν (Iio s)).toReal) = volume.restrict (Ico 0 (ν univ).toReal) := by
  have hF : Measurable fun s : ℝ≥0∞ => (ν (Iio s)).toReal :=
    ENNReal.measurable_toReal.comp
      (Monotone.measurable fun a b h => measure_mono (Iio_subset_Iio h))
  have hopen : ∀ t < (⊤ : ℝ≥0∞), ν (Iio t) < ⊤ → ∃ v, t < v ∧ ν (Iio v) < ⊤ :=
    fun t ht _ => ⟨⊤, ht, measure_lt_top _ _⟩
  have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) (ν univ).toReal)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  refine (ext_of_generate_finite _ (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ))
    isPiSystem_Iio ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    rw [Measure.map_apply hF measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
    rcases le_or_gt x 0 with hx | hx
    · have h1 : (fun s => (ν (Iio s)).toReal) ⁻¹' Iio x = ∅ := by
        ext s
        simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
        exact hx.trans ENNReal.toReal_nonneg
      have h2 : Iio x ∩ Ico 0 (ν univ).toReal = ∅ := by
        ext s
        simp only [mem_inter_iff, mem_Iio, mem_Ico, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -⟩
        exact absurd (h1.trans_le hx) (not_lt.2 h2)
      rw [h1, h2, measure_empty, measure_empty]
    · have h1 : (fun s => (ν (Iio s)).toReal) ⁻¹' Iio x = {u | ν (Iio u) < ENNReal.ofReal x} := by
        ext s
        simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
        rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hx.le]
      have h2 : Iio x ∩ Ico 0 (ν univ).toReal = Ico 0 (min x (ν univ).toReal) := by
        ext s
        simp only [mem_inter_iff, mem_Iio, mem_Ico, lt_min_iff]
        tauto
      rw [h1, measure_setOf_measure_Iio_lt hatom hopen, h2, Real.volume_Ico, sub_zero,
        ENNReal.ofReal_min, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Pushforward


section Survival

variable {μ : Measure ℝ≥0∞} [IsFiniteMeasure μ]

/-- `∫₀^M ((b + M - x)²)⁻¹ dx = b⁻¹ - (b + M)⁻¹` for `b > 0`, `M ≥ 0`. -/
theorem integral_Ico_inv_sq_sub (b M : ℝ) (hb : 0 < b) (hM : 0 ≤ M) :
    ∫ x in Ico 0 M, ((b + M - x) ^ 2)⁻¹ = b⁻¹ - (b + M)⁻¹ := by
  have hpos : ∀ x ∈ uIcc 0 M, b + M - x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hM] at hx
    linarith [hx.2]
  have hderiv : ∀ x ∈ uIcc 0 M, HasDerivAt (fun y => (b + M - y)⁻¹) ((b + M - x) ^ 2)⁻¹ x := by
    intro x hx
    have h := ((hasDerivAt_id x).const_sub (b + M)).inv (hpos x hx)
    refine h.congr_deriv ?_
    simp
  have hcont : ContinuousOn (fun x => ((b + M - x) ^ 2)⁻¹) (uIcc 0 M) :=
    ((continuous_const.sub continuous_id).pow 2).continuousOn.inv₀ fun x hx =>
      pow_ne_zero 2 (hpos x hx)
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hM,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp only [sub_zero, add_sub_cancel_right]

/-- **The reciprocal of an atomless survival function.** If the finite measure `μ` on `[0, ∞]` has
no atoms at finite times, `S(s) = μ((s, ∞])`, `c ≤ v < ∞` and `S(v) > 0`, then
`∫_{(c, v]} S(s)⁻² μ(ds) + S(c)⁻¹ = S(v)⁻¹`, that is `d(1/S) = -dS/S²`. -/
theorem setLIntegral_inv_sq_measure_Ioi_add (hatom : ∀ t ≠ ⊤, μ {t} = 0) {c v : ℝ≥0∞}
    (hcv : c ≤ v) (hv : v ≠ ⊤) (hS : μ (Ioi v) ≠ 0) :
    ∫⁻ s in Ioc c v, (μ (Ioi s))⁻¹ ^ 2 ∂μ + (μ (Ioi c))⁻¹ = (μ (Ioi v))⁻¹ := by
  set ν := μ.restrict (Ioc c v) with hνdef
  have hνatom : ∀ t, ν {t} = 0 := by
    intro t
    rw [hνdef, Measure.restrict_apply (measurableSet_singleton t)]
    by_cases ht : t = ⊤
    · subst ht
      have : ({⊤} : Set ℝ≥0∞) ∩ Ioc c v = ∅ := by
        ext s
        simp only [mem_inter_iff, mem_singleton_iff, mem_Ioc, mem_empty_iff_false, iff_false,
          not_and]
        rintro rfl -
        exact fun h => hv (top_le_iff.1 h)
      rw [this, measure_empty]
    · exact measure_mono_null inter_subset_left (hatom t ht)
  set B := μ (Ioi v) with hB
  set M := μ (Ioc c v) with hM
  have hνuniv : ν univ = M := by rw [hνdef, Measure.restrict_apply_univ]
  have hBpos : 0 < B.toReal := ENNReal.toReal_pos hS (measure_ne_top _ _)
  have hMnn : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  -- `S(s) = B + M - F(s)` on `(c, v]`
  have hsplit : ∀ s, s ≤ v → μ (Ioi s) = μ (Ioc s v) + B := by
    intro s hs
    rw [hB, ← measure_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hs]
  have hS_eq : ∀ s ∈ Ioc c v,
      (μ (Ioi s)).toReal = B.toReal + M.toReal - (ν (Iio s)).toReal := by
    intro s hs
    have h1 : M = ν (Iio s) + μ (Ioc s v) := by
      rw [← hνuniv, ← measure_add_measure_compl (measurableSet_Iio (a := s)), compl_Iio,
        ← Ioi_union_left, measure_union (disjoint_singleton_right.2 (lt_irrefl s))
          (measurableSet_singleton s), hνatom, add_zero, hνdef,
        Measure.restrict_apply measurableSet_Ioi]
      congr 2
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs.1.trans h.1, h.2⟩⟩
    rw [hsplit s hs.2, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  set φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (((B.toReal + M.toReal - x) ^ 2)⁻¹) with hφ
  have hφm : Measurable φ := ENNReal.measurable_ofReal.comp
    (((measurable_const.sub measurable_id).pow_const 2).inv)
  have hF : Measurable fun s : ℝ≥0∞ => (ν (Iio s)).toReal :=
    ENNReal.measurable_toReal.comp
      (Monotone.measurable fun a b h => measure_mono (Iio_subset_Iio h))
  have hinv : ∀ y : ℝ≥0∞, y ≠ 0 → y ≠ ⊤ → y⁻¹ ^ 2 = ENNReal.ofReal ((y.toReal ^ 2)⁻¹) := by
    intro y h0 htop
    rw [← inv_pow, ENNReal.ofReal_pow (inv_nonneg.2 ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]
  have h1 : ∫⁻ s in Ioc c v, (μ (Ioi s))⁻¹ ^ 2 ∂μ = ∫⁻ s, φ (ν (Iio s)).toReal ∂ν := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hne : μ (Ioi s) ≠ 0 := by
      rw [hsplit s hs.2]
      exact fun h => hS (add_eq_zero.1 h).2
    rw [hinv _ hne (measure_ne_top _ _), hS_eq s hs]
  have h2 : ∫⁻ s, φ (ν (Iio s)).toReal ∂ν =
      ENNReal.ofReal (B.toReal⁻¹ - (B.toReal + M.toReal)⁻¹) := by
    rw [← lintegral_map hφm hF, map_measure_Iio_toReal hνatom, hνuniv,
      ← integral_Ico_inv_sq_sub _ _ hBpos hMnn]
    have hint : IntegrableOn (fun x => ((B.toReal + M.toReal - x) ^ 2)⁻¹) (Ico 0 M.toReal) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ico_subset_Icc_self
      refine ((continuous_const.sub continuous_id).pow 2).continuousOn.inv₀ fun x hx => ?_
      refine pow_ne_zero 2 ?_
      simp only [Pi.sub_apply, id]
      linarith [hx.2]
    rw [ofReal_integral_eq_lintegral_ofReal hint]
    refine ae_restrict_of_forall_mem measurableSet_Ico fun x hx => ?_
    exact inv_nonneg.2 (sq_nonneg _)
  have h3 : (μ (Ioi c))⁻¹ = ENNReal.ofReal (B.toReal + M.toReal)⁻¹ := by
    rw [hsplit c hcv, ENNReal.ofReal_inv_of_pos (by linarith), add_comm,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.ofReal_toReal (by finiteness)]
  rw [h1, h2, h3, ← ENNReal.ofReal_add, sub_add_cancel, ENNReal.ofReal_inv_of_pos hBpos,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · exact sub_nonneg.2 (inv_anti₀ hBpos (by linarith))
  · exact inv_nonneg.2 (by linarith)

end Survival

/-! ### The tail mean of one point and its hazard measure -/

section OnePoint

variable {E : Type*} [MeasurableSpace E] {G : Measure (ℝ≥0∞ × E)}

theorem measurable_measure_Ioi_prod (G : Measure (ℝ≥0∞ × E)) :
    Measurable fun t : ℝ≥0∞ => G (Ioi t ×ˢ univ) :=
  Antitone.measurable fun _ _ hst => measure_mono (prod_mono (Ioi_subset_Ioi hst) subset_rfl)

/-- Without atoms in time, `G([s, ∞] × E) = G((s, ∞] × E)` for finite `s`. -/
theorem measure_Ici_prod_eq_Ioi_prod (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {s : ℝ≥0∞}
    (hs : s ≠ ⊤) : G (Ici s ×ˢ univ) = G (Ioi s ×ˢ univ) := by
  rw [← Ioi_union_left, union_prod, measure_union (disjoint_singleton_right.2 (lt_irrefl s)
    |>.set_prod_left _ _) ((measurableSet_singleton s).prod MeasurableSet.univ), hatom s hs,
    add_zero]

/-- On `(c, t] × E`, `t < ∞`, the hazard measure of an atomless `G` is
`G(ds, dz) / G((s, ∞] × E)`. -/
theorem setLIntegral_markedHazard_Ioc_prod (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0)
    {c t : ℝ≥0∞} (ht : t ≠ ⊤) {f : ℝ≥0∞ × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q in Ioc c t ×ˢ univ, f q ∂(markedHazard G) =
      ∫⁻ q in Ioc c t ×ˢ univ, f q * (G (Ioi q.1 ×ˢ univ))⁻¹ ∂G := by
  have hA : MeasurableSet (Ioc c t ×ˢ (univ : Set E)) := measurableSet_Ioc.prod MeasurableSet.univ
  rw [markedHazard, restrict_withDensity hA, lintegral_withDensity_eq_lintegral_mul _
    (measurable_markedHazardDensity G) hf]
  refine setLIntegral_congr_fun hA fun q hq => ?_
  have hq1 : q.1 ≠ ⊤ := ne_top_of_le_ne_top ht hq.1.2
  simp only [Pi.mul_apply, markedHazardDensity, indicator_of_mem
    (show q ∈ Iio ⊤ ×ˢ (univ : Set E) from ⟨lt_top_iff_ne_top.2 hq1, trivial⟩),
    measure_Ici_prod_eq_Ioi_prod hatom hq1, mul_comm]

/-- `∫_{(c, v] × E} G((s, ∞] × E)⁻² G(ds, dz) + G((c, ∞] × E)⁻¹ = G((v, ∞] × E)⁻¹`. -/
theorem setLIntegral_inv_sq_measure_Ioi_prod_add [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {c v : ℝ≥0∞} (hcv : c ≤ v) (hv : v ≠ ⊤)
    (hS : G (Ioi v ×ˢ univ) ≠ 0) :
    ∫⁻ q in Ioc c v ×ˢ univ, (G (Ioi q.1 ×ˢ univ))⁻¹ ^ 2 ∂G + (G (Ioi c ×ˢ univ))⁻¹ =
      (G (Ioi v ×ˢ univ))⁻¹ := by
  set μ := G.map Prod.fst with hμ
  have hμS : ∀ s, μ (Ioi s) = G (Ioi s ×ˢ univ) := fun s => by
    rw [hμ, Measure.map_apply measurable_fst measurableSet_Ioi, ← prod_univ]
  have hμatom : ∀ t ≠ ⊤, μ {t} = 0 := fun t ht => by
    rw [hμ, Measure.map_apply measurable_fst (measurableSet_singleton t), ← prod_univ]
    exact hatom t ht
  have h := setLIntegral_inv_sq_measure_Ioi_add hμatom hcv hv (by rwa [hμS])
  simp only [hμS] at h
  rw [hμ, setLIntegral_map (f := fun s => (G (Ioi s ×ˢ univ))⁻¹ ^ 2) measurableSet_Ioc
    (((measurable_measure_Ioi_prod G).inv).pow_const 2) measurable_fst, ← prod_univ] at h
  exact h

/-- **The tail mean of one point, deterministic identity (lower integral form).** Let `G` be a
finite measure on `[0, ∞] × E` without atoms in time, `h ≥ 0` measurable,
`S(s) = G((s, ∞] × E)`, `N(s) = ∫_{(s, ∞] × E} h dG` and `m = N / S`. For `c ≤ t < ∞` with
`S(t) > 0`, `∫_{(c, t] × E} m dL_G + m(c) = ∫_{(c, t] × E} h dL_G + m(t)`. -/
theorem setLIntegral_markedHazard_tailMean_add [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ≥0∞} (hh : Measurable h)
    {c t : ℝ≥0∞} (hct : c ≤ t) (ht : t ≠ ⊤) (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    ∫⁻ q in Ioc c t ×ˢ univ, (∫⁻ u in Ioi q.1 ×ˢ univ, h u ∂G) * (G (Ioi q.1 ×ˢ univ))⁻¹
        ∂(markedHazard G) + (∫⁻ u in Ioi c ×ˢ univ, h u ∂G) * (G (Ioi c ×ˢ univ))⁻¹ =
      ∫⁻ q in Ioc c t ×ˢ univ, h q ∂(markedHazard G) +
        (∫⁻ u in Ioi t ×ˢ univ, h u ∂G) * (G (Ioi t ×ˢ univ))⁻¹ := by
  set S : ℝ≥0∞ → ℝ≥0∞ := fun s => G (Ioi s ×ˢ univ) with hSdef
  have hSm : Measurable S := measurable_measure_Ioi_prod G
  set A : Set (ℝ≥0∞ × E) := Ioc c t ×ˢ univ with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  set D : Set ((ℝ≥0∞ × E) × (ℝ≥0∞ × E)) := {x | x.1 ∈ A ∧ x.1.1 < x.2.1} with hDdef
  have hD : MeasurableSet D :=
    (measurable_fst hA).inter
      (measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))
  set Φ : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞ :=
    D.indicator (fun x => (S x.1.1)⁻¹ ^ 2 * h x.2) with hΦdef
  have hΦ : Measurable Φ :=
    (((hSm.comp (measurable_fst.comp measurable_fst)).inv.pow_const 2).mul
      (hh.comp measurable_snd)).indicator hD
  have hNm : Measurable fun s => ∫⁻ u in Ioi s ×ˢ univ, h u ∂G :=
    Antitone.measurable fun _ _ hst =>
      lintegral_mono_set (prod_mono (Ioi_subset_Ioi hst) subset_rfl)
  -- the first term as a double integral
  have h1 : ∫⁻ q in A, (∫⁻ u in Ioi q.1 ×ˢ univ, h u ∂G) * (S q.1)⁻¹ ∂(markedHazard G) =
      ∫⁻ q, ∫⁻ u, Φ (q, u) ∂G ∂G := by
    rw [setLIntegral_markedHazard_Ioc_prod
      (f := fun q => (∫⁻ u in Ioi q.1 ×ˢ univ, h u ∂G) * (S q.1)⁻¹) hatom ht
      ((hNm.comp measurable_fst).mul (hSm.comp measurable_fst).inv), ← lintegral_indicator hA]
    refine lintegral_congr fun q => ?_
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq, ← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
        mul_assoc, ← pow_two, mul_comm, ← lintegral_const_mul _
          ((hh.indicator (measurableSet_Ioi.prod MeasurableSet.univ)))]
      refine lintegral_congr fun u => ?_
      by_cases hu : q.1 < u.1
      · rw [indicator_of_mem (show u ∈ Ioi q.1 ×ˢ (univ : Set E) from ⟨hu, trivial⟩),
          hΦdef, indicator_of_mem (show (q, u) ∈ D from ⟨hq, hu⟩)]
      · rw [indicator_of_notMem (show u ∉ Ioi q.1 ×ˢ (univ : Set E) from fun h' => hu h'.1),
          hΦdef, indicator_of_notMem (show (q, u) ∉ D from fun h' => hu h'.2), mul_zero]
    · rw [indicator_of_notMem hq]
      refine (lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun u => ?_)).symm
      exact indicator_of_notMem (fun (h' : (q, u) ∈ D) => hq h'.1) _
  -- the inner integral in `q`
  set κ : ℝ≥0∞ → ℝ≥0∞ := fun r => ∫⁻ q in Ioc c (min t r) ×ˢ univ, (S q.1)⁻¹ ^ 2 ∂G with hκdef
  have hκ : Measurable κ := Monotone.measurable fun _ _ hrs =>
    lintegral_mono_set (prod_mono (Ioc_subset_Ioc_right (min_le_min_left _ hrs)) subset_rfl)
  have hS2 : Measurable fun q : ℝ≥0∞ × E => (S q.1)⁻¹ ^ 2 :=
    (hSm.comp measurable_fst).inv.pow_const 2
  have h2 : ∀ u, ∫⁻ q, Φ (q, u) ∂G = h u * κ u.1 := by
    intro u
    have hae : ∀ᵐ q ∂G, Φ (q, u) =
        h u * (Ioc c (min t u.1) ×ˢ univ).indicator (fun q => (S q.1)⁻¹ ^ 2) q := by
      have hne : ∀ᵐ q ∂G, q.1 ≠ u.1 ∨ u.1 = ⊤ := by
        by_cases hu : u.1 = ⊤
        · exact ae_of_all _ fun _ => Or.inr hu
        · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hatom u.1 hu)] with q hq
          exact Or.inl fun h' => hq ⟨h', trivial⟩
      filter_upwards [hne] with q hq
      have hiff : (q, u) ∈ D ↔ q ∈ Ioc c (min t u.1) ×ˢ (univ : Set E) := by
        simp only [hDdef, hAdef, mem_ofPred_eq, mem_prod, mem_Ioc, mem_univ, and_true,
          le_min_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h2, h3.le⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, h2⟩, lt_of_le_of_ne h3 ?_⟩
          rcases hq with hq | hq
          · exact hq
          · rw [hq]
            exact ne_top_of_le_ne_top ht h2
      by_cases hmem : (q, u) ∈ D
      · rw [hΦdef, indicator_of_mem hmem, indicator_of_mem (hiff.1 hmem), mul_comm]
      · rw [hΦdef, indicator_of_notMem hmem, indicator_of_notMem (fun h' => hmem (hiff.2 h')),
          mul_zero]
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (hS2.indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)), lintegral_indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)]
  -- assembling
  have hIoi : MeasurableSet (Ioi c ×ˢ (univ : Set E)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hIoit : MeasurableSet (Ioi t ×ˢ (univ : Set E)) := measurableSet_Ioi.prod MeasurableSet.univ
  have h3 : ∫⁻ u, h u * κ u.1 ∂G = ∫⁻ u in Ioi c ×ˢ univ, h u * κ u.1 ∂G := by
    refine (setLIntegral_eq_of_support_subset fun u hu => ?_).symm
    refine ⟨mem_Ioi.2 (lt_of_not_ge fun hle => hu ?_), trivial⟩
    have : Ioc c (min t u.1) = ∅ := Ioc_eq_empty (not_lt.2 ((min_le_right _ _).trans hle))
    simp only [hκdef, this, empty_prod, Measure.restrict_empty, lintegral_zero_measure, mul_zero]
  have h4 : ∀ u ∈ Ioi c ×ˢ (univ : Set E), κ u.1 + (S c)⁻¹ = (S (min t u.1))⁻¹ := by
    intro u hu
    refine setLIntegral_inv_sq_measure_Ioi_prod_add hatom (le_min hct hu.1.le)
      (ne_top_of_le_ne_top ht (min_le_left _ _)) fun h0 => hS ?_
    exact measure_mono_null (prod_mono (Ioi_subset_Ioi (min_le_left _ _)) subset_rfl) h0
  have hdisj : Disjoint (Ioc c t ×ˢ (univ : Set E)) (Ioi t ×ˢ univ) :=
    (Ioc_disjoint_Ioi le_rfl).set_prod_left _ _
  have hunion : Ioc c t ×ˢ (univ : Set E) ∪ Ioi t ×ˢ univ = Ioi c ×ˢ univ := by
    rw [← union_prod, Ioc_union_Ioi_eq_Ioi hct]
  rw [h1, lintegral_lintegral_swap (f := fun q u => Φ (q, u)) hΦ.aemeasurable]
  simp_rw [h2]
  rw [h3, ← lintegral_mul_const _ hh, ← lintegral_add_left (f := fun u => h u * κ u.1)
    (hh.mul (hκ.comp measurable_fst))]
  simp_rw [← mul_add]
  rw [setLIntegral_congr_fun hIoi fun u hu => by rw [h4 u hu], ← hunion,
    lintegral_union hIoit hdisj, setLIntegral_markedHazard_Ioc_prod hatom ht hh,
    ← lintegral_mul_const _ hh]
  congr 1
  · exact setLIntegral_congr_fun hA fun u hu => by rw [min_eq_right hu.1.2]
  · exact setLIntegral_congr_fun hIoit fun u hu => by rw [min_eq_left hu.1.le]

end OnePoint

/-! ### The real form -/

section Real

variable {E : Type*} [MeasurableSpace E] {G : Measure (ℝ≥0∞ × E)}

/-- The **tail mean** `m(t) = E[h(T, Z) | T > t] = ∫_{(t, ∞] × E} h dG / G((t, ∞] × E)` of a
function `h` under the law `G` of one point `(T, Z)` (`0` when `G((t, ∞] × E) = 0`). -/
noncomputable def markedTailMean (G : Measure (ℝ≥0∞ × E)) (h : ℝ≥0∞ × E → ℝ) (t : ℝ≥0∞) : ℝ :=
  (∫ q in Ioi t ×ˢ univ, h q ∂G) / (G (Ioi t ×ˢ univ)).toReal

theorem measurable_markedTailMean [SFinite G] {h : ℝ≥0∞ × E → ℝ} (hh : Measurable h) :
    Measurable (markedTailMean G h) := by
  have hN : Measurable fun t : ℝ≥0∞ => ∫ q in Ioi t ×ˢ univ, h q ∂G := by
    have hm : StronglyMeasurable (Function.uncurry fun (t : ℝ≥0∞) (q : ℝ≥0∞ × E) =>
        (Ioi t ×ˢ univ).indicator h q) := by
      refine Measurable.stronglyMeasurable ?_
      change Measurable fun x : ℝ≥0∞ × (ℝ≥0∞ × E) => (Ioi x.1 ×ˢ univ).indicator h x.2
      simp only [indicator_apply, mem_prod, mem_Ioi, mem_univ, and_true]
      exact Measurable.ite (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
        (hh.comp measurable_snd) measurable_const
    have := hm.integral_prod_right (ν := G)
    simp only [integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)] at this
    exact this.measurable
  exact hN.div (ENNReal.measurable_toReal.comp (measurable_measure_Ioi_prod G))

/-- `|m(t)| ≤ C` when `|h| ≤ C`. -/
theorem abs_markedTailMean_le [IsFiniteMeasure G] {h : ℝ≥0∞ × E → ℝ} {C : ℝ}
    (hC : ∀ q, |h q| ≤ C) (hC0 : 0 ≤ C) (t : ℝ≥0∞) : |markedTailMean G h t| ≤ C := by
  rw [markedTailMean, abs_div, ENNReal.abs_toReal]
  rcases eq_or_ne (G (Ioi t ×ˢ univ)).toReal 0 with h0 | h0
  · rw [h0, div_zero]
    exact hC0
  refine div_le_of_le_mul₀ ENNReal.toReal_nonneg hC0 ?_
  have := norm_setIntegral_le_of_norm_le_const (μ := G) (s := Ioi t ×ˢ univ) (f := h)
    (measure_lt_top _ _) fun q _ => (Real.norm_eq_abs _).trans_le (hC q)
  rwa [Real.norm_eq_abs, measureReal_def] at this

/-- The hazard measure of `(c, t] × E` is finite when `G((t, ∞] × E) > 0`, `t < ∞`. -/
theorem markedHazard_Ioc_prod_lt_top [IsFiniteMeasure G] (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0)
    {c t : ℝ≥0∞} (ht : t ≠ ⊤) (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    markedHazard G (Ioc c t ×ˢ univ) < ⊤ := by
  rw [← setLIntegral_one, setLIntegral_markedHazard_Ioc_prod hatom ht measurable_const]
  calc ∫⁻ q in Ioc c t ×ˢ univ, 1 * (G (Ioi q.1 ×ˢ univ))⁻¹ ∂G
      ≤ ∫⁻ _ in Ioc c t ×ˢ univ, (G (Ioi t ×ˢ univ))⁻¹ ∂G := by
        refine setLIntegral_mono measurable_const fun q hq => ?_
        rw [one_mul]
        exact ENNReal.inv_le_inv.2 (measure_mono (prod_mono (Ioi_subset_Ioi hq.1.2) subset_rfl))
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hS)) (measure_lt_top _ _)

/-- `|m(s)| ≤ ∫ |h| dG / G((t, ∞] × E)` for `s ≤ t`, when `G((t, ∞] × E) > 0`. -/
theorem abs_markedTailMean_le_of_le [IsFiniteMeasure G] {h : ℝ≥0∞ × E → ℝ}
    (hh : Integrable h G) {s t : ℝ≥0∞} (hst : s ≤ t) (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    |markedTailMean G h s| ≤ (∫ q, |h q| ∂G) / (G (Ioi t ×ˢ univ)).toReal := by
  have hSt : 0 < (G (Ioi t ×ˢ univ)).toReal := ENNReal.toReal_pos hS (measure_ne_top _ _)
  have hSs : (G (Ioi t ×ˢ univ)).toReal ≤ (G (Ioi s ×ˢ univ)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (prod_mono (Ioi_subset_Ioi hst) subset_rfl))
  rw [markedTailMean, abs_div, ENNReal.abs_toReal]
  have hN : |∫ q in Ioi s ×ˢ univ, h q ∂G| ≤ ∫ q, |h q| ∂G :=
    abs_integral_le_integral_abs.trans
      (setIntegral_le_integral hh.abs (ae_of_all _ fun q => abs_nonneg _))
  calc |∫ q in Ioi s ×ˢ univ, h q ∂G| / (G (Ioi s ×ˢ univ)).toReal
      ≤ (∫ q, |h q| ∂G) / (G (Ioi s ×ˢ univ)).toReal :=
        div_le_div_of_nonneg_right hN (hSt.le.trans hSs)
    _ ≤ (∫ q, |h q| ∂G) / (G (Ioi t ×ˢ univ)).toReal :=
        div_le_div_of_nonneg_left (integral_nonneg fun q => abs_nonneg _) hSt hSs

/-- An integrable function is integrable for the hazard measure on `(c, t] × E`, `t < ∞`, when
`G((t, ∞] × E) > 0`: there the hazard measure is `G` divided by at least `G((t, ∞] × E)`. -/
theorem integrableOn_markedHazard_Ioc_prod
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h)
    (hh : Integrable h G) {c t : ℝ≥0∞} (ht : t ≠ ⊤) (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    IntegrableOn h (Ioc c t ×ˢ univ) (markedHazard G) := by
  refine ⟨hhm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_markedHazard_Ioc_prod hatom ht hhm.eNorm]
  calc ∫⁻ q in Ioc c t ×ˢ univ, ‖h q‖ₑ * (G (Ioi q.1 ×ˢ univ))⁻¹ ∂G
      ≤ ∫⁻ q in Ioc c t ×ˢ univ, ‖h q‖ₑ * (G (Ioi t ×ˢ univ))⁻¹ ∂G := by
        refine setLIntegral_mono (hhm.eNorm.mul_const _) fun q hq => ?_
        gcongr
        exact hq.1.2
    _ ≤ (∫⁻ q, ‖h q‖ₑ ∂G) * (G (Ioi t ×ˢ univ))⁻¹ := by
        rw [lintegral_mul_const _ hhm.eNorm]
        gcongr
        exact Measure.restrict_le_self
    _ < ⊤ := ENNReal.mul_lt_top hh.2 (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hS))

/-- The tail mean of an integrable function is integrable for the hazard measure on
`(c, t] × E`, `t < ∞`, when `G((t, ∞] × E) > 0`. -/
theorem integrableOn_markedTailMean_markedHazard [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h)
    (hh : Integrable h G) {c t : ℝ≥0∞} (ht : t ≠ ⊤) (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    IntegrableOn (fun q : ℝ≥0∞ × E => markedTailMean G h q.1) (Ioc c t ×ˢ univ)
      (markedHazard G) :=
  Measure.integrableOn_of_bounded (markedHazard_Ioc_prod_lt_top hatom ht hS).ne
    ((measurable_markedTailMean hhm).comp measurable_fst).aestronglyMeasurable
    (M := (∫ q, |h q| ∂G) / (G (Ioi t ×ˢ univ)).toReal)
    (ae_restrict_of_forall_mem (measurableSet_Ioc.prod MeasurableSet.univ) fun _q hq =>
      (Real.norm_eq_abs _).trans_le (abs_markedTailMean_le_of_le hh hq.1.2 hS))

/-- The one-jump identity for a nonnegative integrable function, in the form
`∫_{(c, t] × E} m dL + m(c) = ∫_{(c, t] × E} h dL + m(t)`. -/
theorem setIntegral_markedTailMean_add_of_nonneg [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h)
    (hh : Integrable h G) (h0 : ∀ q, 0 ≤ h q) {c t : ℝ≥0∞} (hct : c ≤ t) (ht : t ≠ ⊤)
    (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    ∫ q in Ioc c t ×ˢ univ, markedTailMean G h q.1 ∂(markedHazard G) + markedTailMean G h c =
      ∫ q in Ioc c t ×ˢ univ, h q ∂(markedHazard G) + markedTailMean G h t := by
  set A : Set (ℝ≥0∞ × E) := Ioc c t ×ˢ univ with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hSpos : ∀ s, s ≤ t → 0 < (G (Ioi s ×ˢ univ)).toReal := fun s hs =>
    ENNReal.toReal_pos (fun h0 => hS (measure_mono_null (prod_mono (Ioi_subset_Ioi hs)
      subset_rfl) h0)) (measure_ne_top _ _)
  have hmpos : ∀ s, 0 ≤ markedTailMean G h s := fun s =>
    div_nonneg (setIntegral_nonneg (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ => h0 q)
      ENNReal.toReal_nonneg
  set h' : ℝ≥0∞ × E → ℝ≥0∞ := fun q => ENNReal.ofReal (h q) with hh'def
  have hh' : Measurable h' := ENNReal.measurable_ofReal.comp hhm
  have htail : ∀ s, s ≤ t → (∫⁻ u in Ioi s ×ˢ univ, h' u ∂G) * (G (Ioi s ×ˢ univ))⁻¹ =
      ENNReal.ofReal (markedTailMean G h s) := by
    intro s hs
    have e1 : ∫⁻ u in Ioi s ×ˢ univ, h' u ∂G = ENNReal.ofReal (∫ u in Ioi s ×ˢ univ, h u ∂G) :=
      (ofReal_integral_eq_lintegral_ofReal hh.integrableOn (ae_of_all _ h0)).symm
    have e2 : (G (Ioi s ×ˢ univ))⁻¹ = ENNReal.ofReal ((G (Ioi s ×ˢ univ)).toReal⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (hSpos s hs), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [e1, e2, ← ENNReal.ofReal_mul (setIntegral_nonneg (measurableSet_Ioi.prod
      MeasurableSet.univ) fun q _ => h0 q), markedTailMean, div_eq_mul_inv]
  have hmi : Integrable (fun q : ℝ≥0∞ × E => markedTailMean G h q.1)
      ((markedHazard G).restrict A) :=
    integrableOn_markedTailMean_markedHazard hatom hhm hh ht hS
  have hhi : Integrable h ((markedHazard G).restrict A) :=
    integrableOn_markedHazard_Ioc_prod hatom hhm hh ht hS
  have key := setLIntegral_markedHazard_tailMean_add hatom hh' hct ht hS
  rw [setLIntegral_congr_fun hA (fun q hq => htail q.1 hq.1.2), htail c hct, htail t le_rfl,
    ← ofReal_integral_eq_lintegral_ofReal hmi (ae_of_all _ fun q => hmpos q.1),
    hh'def, ← ofReal_integral_eq_lintegral_ofReal hhi (ae_of_all _ h0),
    ← ENNReal.ofReal_add (setIntegral_nonneg hA fun q _ => hmpos q.1) (hmpos c),
    ← ENNReal.ofReal_add (setIntegral_nonneg hA fun q _ => h0 q) (hmpos t),
    ENNReal.ofReal_eq_ofReal_iff (add_nonneg (setIntegral_nonneg hA fun q _ => hmpos q.1)
      (hmpos c)) (add_nonneg (setIntegral_nonneg hA fun q _ => h0 q) (hmpos t))] at key
  exact key

/-- **The tail mean of one point, integrable case** (Chou–Meyer 1975). Let `G` be a finite
measure on `[0, ∞] × E` without atoms in time, `L_G` its hazard measure, `h` measurable and
`G`-integrable, and `m(t) = E[h(T, Z) | T > t]` (`markedTailMean`). For `c ≤ t < ∞` with
`G((t, ∞] × E) > 0`, `m(t) = m(c) - ∫_{(c, t] × E} (h(s, z) - m(s)) L_G(ds, dz)`. -/
theorem markedTailMean_eq_sub_setIntegral_of_integrable [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h)
    (hh : Integrable h G) {c t : ℝ≥0∞} (hct : c ≤ t) (ht : t ≠ ⊤)
    (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    markedTailMean G h t = markedTailMean G h c -
      ∫ q in Ioc c t ×ˢ univ, (h q - markedTailMean G h q.1) ∂(markedHazard G) := by
  set hp : ℝ≥0∞ × E → ℝ := fun q => max (h q) 0 with hpdef
  set hn : ℝ≥0∞ × E → ℝ := fun q => max (-h q) 0 with hndef
  have hpm : Measurable hp := hhm.max measurable_const
  have hnm : Measurable hn := hhm.neg.max measurable_const
  have hpi : Integrable hp G := hh.pos_part
  have hni : Integrable hn G := hh.neg_part
  have hsplit : ∀ q, h q = hp q - hn q := fun q => (max_zero_sub_max_neg_zero_eq_self (h q)).symm
  have hm : ∀ s, markedTailMean G h s = markedTailMean G hp s - markedTailMean G hn s := by
    intro s
    simp only [markedTailMean]
    rw [← sub_div, ← integral_sub hpi.integrableOn hni.integrableOn]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun q => hsplit q)
  have kp := setIntegral_markedTailMean_add_of_nonneg hatom hpm hpi (fun q => le_max_right _ _)
    hct ht hS
  have kn := setIntegral_markedTailMean_add_of_nonneg hatom hnm hni (fun q => le_max_right _ _)
    hct ht hS
  have ip := integrableOn_markedHazard_Ioc_prod (c := c) hatom hpm hpi ht hS
  have i_n := integrableOn_markedHazard_Ioc_prod (c := c) hatom hnm hni ht hS
  have imp := integrableOn_markedTailMean_markedHazard (c := c) hatom hpm hpi ht hS
  have imn := integrableOn_markedTailMean_markedHazard (c := c) hatom hnm hni ht hS
  have e : ∫ q in Ioc c t ×ˢ univ, (h q - markedTailMean G h q.1) ∂(markedHazard G) =
      (∫ q in Ioc c t ×ˢ univ, hp q ∂(markedHazard G) -
        ∫ q in Ioc c t ×ˢ univ, markedTailMean G hp q.1 ∂(markedHazard G)) -
      (∫ q in Ioc c t ×ˢ univ, hn q ∂(markedHazard G) -
        ∫ q in Ioc c t ×ˢ univ, markedTailMean G hn q.1 ∂(markedHazard G)) := by
    rw [← integral_sub ip imp, ← integral_sub i_n imn,
      ← integral_sub (f := fun q => hp q - markedTailMean G hp q.1)
        (g := fun q => hn q - markedTailMean G hn q.1) (ip.sub imp) (i_n.sub imn)]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [hm q.1, hsplit q]
    ring
  rw [e, hm t, hm c]
  linarith

/-- The stratum integrand `h(s, z) - m(s)` of an integrable `h` is integrable for the hazard
measure on `(c, t] × E`, `t < ∞`, when `G((t, ∞] × E) > 0`. -/
theorem integrableOn_markedHazard_sub_markedTailMean [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h)
    (hh : Integrable h G) {c t : ℝ≥0∞} (ht : t ≠ ⊤) (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    IntegrableOn (fun q : ℝ≥0∞ × E => h q - markedTailMean G h q.1) (Ioc c t ×ˢ univ)
      (markedHazard G) :=
  (integrableOn_markedHazard_Ioc_prod hatom hhm hh ht hS).sub
    (integrableOn_markedTailMean_markedHazard hatom hhm hh ht hS)

/-- **Representation of the one-point martingale, pathwise, integrable case** (Chou–Meyer 1975).
For a measurable `G`-integrable `h` and every point
`p = (T, Z)` with `T > c` and `G([T, ∞] × E) > 0` and every finite `t ≥ c`,
`M_t = m(c) + W(p) 1{c < T ≤ t} - ∫_{(c, t ∧ T] × E} W dL_G`, `W(s, z) = h(s, z) - m(s)`. -/
theorem markedTailMean_representation_of_integrable [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h)
    (hh : Integrable h G) {c : ℝ≥0∞} {p : ℝ≥0∞ × E} (hp : G (Ici p.1 ×ˢ univ) ≠ 0)
    (hcp : c < p.1) {t : ℝ≥0∞} (hct : c ≤ t) (ht : t ≠ ⊤) :
    (if p.1 ≤ t then h p else markedTailMean G h t) = markedTailMean G h c +
      (Ioc c t ×ˢ univ).indicator (fun q => h q - markedTailMean G h q.1) p -
      ∫ q in Ioc c (min t p.1) ×ˢ univ, (h q - markedTailMean G h q.1) ∂(markedHazard G) := by
  by_cases hpt : p.1 ≤ t
  · have hp1 : p.1 ≠ ⊤ := ne_top_of_le_ne_top ht hpt
    have key := markedTailMean_eq_sub_setIntegral_of_integrable hatom hhm hh hcp.le hp1
      (by rwa [← measure_Ici_prod_eq_Ioi_prod hatom hp1])
    rw [ite_eq_left hpt, min_eq_right hpt, indicator_of_mem
      (show p ∈ Ioc c t ×ˢ (univ : Set E) from ⟨⟨hcp, hpt⟩, trivial⟩)]
    linarith
  · rw [not_le] at hpt
    rw [ite_eq_right (not_le.2 hpt), min_eq_left hpt.le,
      indicator_of_notMem (fun (h' : p ∈ Ioc c t ×ˢ (univ : Set E)) => absurd h'.1.2
      (not_le.2 hpt)), add_zero, ← markedTailMean_eq_sub_setIntegral_of_integrable hatom hhm hh
      hct ht (fun h0 => hp (measure_mono_null (prod_mono (Ici_subset_Ioi.2 hpt) subset_rfl) h0))]

/-- **The tail mean of one point** (Chou–Meyer 1975). Let `G` be a finite measure on
`[0, ∞] × E` without atoms in time, `L_G` its hazard measure, `h` bounded measurable and
`m(t) = E[h(T, Z) | T > t]` (`markedTailMean`). For `c ≤ t < ∞` with `G((t, ∞] × E) > 0`,
`m(t) = m(c) - ∫_{(c, t] × E} (h(s, z) - m(s)) L_G(ds, dz)`. -/
theorem markedTailMean_eq_sub_setIntegral [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ q, |h q| ≤ C) {c t : ℝ≥0∞} (hct : c ≤ t) (ht : t ≠ ⊤)
    (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    markedTailMean G h t = markedTailMean G h c -
      ∫ q in Ioc c t ×ˢ univ, (h q - markedTailMean G h q.1) ∂(markedHazard G) :=
  markedTailMean_eq_sub_setIntegral_of_integrable hatom hh
    ⟨hh.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
      (ae_of_all _ fun q => (Real.norm_eq_abs _).trans_le (hC q))⟩ hct ht hS

/-- **Representation of the one-point martingale, pathwise** (Chou–Meyer 1975). Let `G` be a
finite measure on `[0, ∞] × E` without atoms in time, `h` bounded measurable,
`m(t) = E[h(T, Z) | T > t]` (`markedTailMean`) and `W(s, z) = h(s, z) - m(s)`. For every point
`p = (T, Z)` with `T > c` and `G([T, ∞] × E) > 0` (this holds for `G`-almost every `p` with
`T > c`), the process `M_t = h(p)` for `t ≥ T`, `M_t = m(t)` for `t < T`, satisfies for every
finite `t ≥ c`
`M_t = m(c) + ∫_{(c, t] × E} W d(δ_p - L_G 1{s ≤ T})`, the integral against the compensated
measure of the single point `p` being `W(p) 1{c < T ≤ t} - ∫_{(c, t ∧ T] × E} W dL_G`. -/
theorem markedTailMean_representation [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ q, |h q| ≤ C) {c : ℝ≥0∞} {p : ℝ≥0∞ × E} (hp : G (Ici p.1 ×ˢ univ) ≠ 0)
    (hcp : c < p.1) {t : ℝ≥0∞} (hct : c ≤ t) (ht : t ≠ ⊤) :
    (if p.1 ≤ t then h p else markedTailMean G h t) = markedTailMean G h c +
      (Ioc c t ×ˢ univ).indicator (fun q => h q - markedTailMean G h q.1) p -
      ∫ q in Ioc c (min t p.1) ×ˢ univ, (h q - markedTailMean G h q.1) ∂(markedHazard G) :=
  markedTailMean_representation_of_integrable hatom hh
    ⟨hh.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
      (ae_of_all _ fun q => (Real.norm_eq_abs _).trans_le (hC q))⟩ hp hcp hct ht

/-- **Representation of the one-point martingale**, almost sure form of
`markedTailMean_representation`. -/
theorem ae_markedTailMean_representation [IsFiniteMeasure G]
    (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {h : ℝ≥0∞ × E → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ q, |h q| ≤ C) (c : ℝ≥0∞) :
    ∀ᵐ p ∂G, c < p.1 → ∀ t, c ≤ t → t ≠ ⊤ →
      (if p.1 ≤ t then h p else markedTailMean G h t) = markedTailMean G h c +
        (Ioc c t ×ˢ univ).indicator (fun q => h q - markedTailMean G h q.1) p -
        ∫ q in Ioc c (min t p.1) ×ˢ univ, (h q - markedTailMean G h q.1) ∂(markedHazard G) := by
  filter_upwards [ae_markedSurvival_ne_zero G] with p hp hcp t hct ht
  exact markedTailMean_representation hatom hh hC hp hcp hct ht

end Real

/-! ### The tail mean on a stratum of a marked point process -/

section Stratum

variable {E : Type*} [MeasurableSpace E] {β : Type*} [MeasurableSpace β]

theorem measurable_markedTailMean_kernel (κ : Kernel β (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {g : β × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) (t : ℝ≥0∞) :
    Measurable fun y => markedTailMean (κ y) (fun q => g (y, q)) t := by
  have hN : Measurable fun y => ∫ q in Ioi t ×ˢ univ, g (y, q) ∂(κ y) := by
    have hm : StronglyMeasurable fun x : β × (ℝ≥0∞ × E) =>
        (Ioi t ×ˢ (univ : Set E)).indicator (fun q => g (x.1, q)) x.2 := by
      refine Measurable.stronglyMeasurable ?_
      simp only [indicator_apply, mem_prod, mem_Ioi, mem_univ, and_true]
      exact Measurable.ite (measurableSet_lt measurable_const
        (measurable_fst.comp measurable_snd)) hg measurable_const
    have := hm.integral_kernel_prod_right' (κ := κ)
    simp only [integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)] at this
    exact this.measurable
  exact hN.div (ENNReal.measurable_toReal.comp
    (κ.measurable_coe (measurableSet_Ioi.prod MeasurableSet.univ)))

/-- Joint measurability of `(y, t) ↦ E[g(y, ·) | T > t]` under a kernel. -/
theorem measurable_markedTailMean_kernel_uncurry (κ : Kernel β (ℝ≥0∞ × E)) [IsSFiniteKernel κ]
    {g : β × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) :
    Measurable fun x : β × ℝ≥0∞ => markedTailMean (κ x.1) (fun q => g (x.1, q)) x.2 := by
  set κ' : Kernel (β × ℝ≥0∞) (ℝ≥0∞ × E) := κ.comap Prod.fst measurable_fst with hκ'
  have hN : Measurable fun x : β × ℝ≥0∞ => ∫ q in Ioi x.2 ×ˢ univ, g (x.1, q) ∂(κ' x) := by
    have hm : StronglyMeasurable fun x : (β × ℝ≥0∞) × (ℝ≥0∞ × E) =>
        (Ioi x.1.2 ×ˢ (univ : Set E)).indicator (fun q => g (x.1.1, q)) x.2 := by
      refine Measurable.stronglyMeasurable ?_
      simp only [indicator_apply, mem_prod, mem_Ioi, mem_univ, and_true]
      exact Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst)
        (measurable_fst.comp measurable_snd))
        (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
    have := hm.integral_kernel_prod_right' (κ := κ')
    simp only [integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)] at this
    exact this.measurable
  have hS : Measurable fun x : β × ℝ≥0∞ => κ' x (Ioi x.2 ×ˢ univ) := by
    have := Kernel.measurable_kernel_prodMk_left (κ := κ')
      (t := {x : (β × ℝ≥0∞) × (ℝ≥0∞ × E) | x.1.2 < x.2.1})
      (measurableSet_lt (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_snd))
    have heq : ∀ x : β × ℝ≥0∞, Prod.mk x ⁻¹' {x : (β × ℝ≥0∞) × (ℝ≥0∞ × E) | x.1.2 < x.2.1} =
        Ioi x.2 ×ˢ univ := fun x => by
      ext q; simp
    simpa only [heq] using this
  exact hN.div (ENNReal.measurable_toReal.comp hS)

/-- `m(t) G((t, ∞] × E) = ∫_{(t, ∞] × E} h dG`. -/
theorem markedTailMean_mul_toReal (G : Measure (ℝ≥0∞ × E)) [IsFiniteMeasure G]
    (h : ℝ≥0∞ × E → ℝ) (t : ℝ≥0∞) :
    markedTailMean G h t * (G (Ioi t ×ˢ univ)).toReal = ∫ q in Ioi t ×ˢ univ, h q ∂G := by
  rw [markedTailMean]
  rcases eq_or_ne (G (Ioi t ×ˢ univ)).toReal 0 with h0 | h0
  · rw [h0, mul_zero]
    rcases ENNReal.toReal_eq_zero_iff _ |>.1 h0 with h0 | h0
    · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
    · exact absurd h0 (measure_ne_top _ _)
  · exact div_mul_cancel₀ _ h0

end Stratum

end ProbabilityTheory.MarkedPointProcess
