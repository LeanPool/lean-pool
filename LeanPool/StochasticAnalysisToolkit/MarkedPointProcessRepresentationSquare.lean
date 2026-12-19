/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationIntegrable

/-!
# Martingale representation for marked point processes: the isometry on one stratum

Let `G` be a finite measure on `[0, ∞] × E` (the law of one point `(T, Z)`) whose time marginal
has no atoms at finite times, `S(s) = G((s, ∞] × E)`, `h` square integrable and
`m(s) = ∫_{(s, ∞] × E} h dG / S(s)` its tail mean (`markedTailMean`). From time `c` on, the
one-point martingale is `M_t = h(T, Z)` if `T ≤ t` and `M_t = m(t)` otherwise, and its
representation is `M_t = m(c) + ∫_{(c, t] × E} W d(δ_{(T, Z)} - L_G(· ∩ {s ≤ T}))` with
`W(s, z) = h(s, z) - m(s)` (`MarkedPointProcessRepresentationOneJump`). This file proves the
**isometry** for this compensated integral: for `c ≤ t < ∞` with `S(t) > 0`,
`∫_{(c, ∞] × E} (M_t - m(c))² dG = ∫_{(c, t] × E} (h(s, z) - m(s))² G(ds, dz)`.
The right-hand side is `E ∫_{(c, t ∧ T] × E} W² dL_G` written with `G` (on `{T > c}`): the
expected squared martingale increment equals the expected compensator of `W²`.

For the historical representation results, see Jacod (1975, Theorem 5.4) for marked point
processes and Chou–Meyer (1975, Propositions 2 and 4) for unmarked processes. The square-norm
identity for compensated integrals is in Boel–Varaiya–Wong (1975, Lemma 3.3, equation (3.4)).
The proof here derives the one-point identity by a second-order Stieltjes computation, `d(m² S) = (m² - 2 h m) dG`, obtained without
a chain rule: writing `m² = m φ / S` with `φ(s) = ∫_{(s, ∞] × E} h dG` and the first-order
identity `∫_{(c, a] × E} (h - m) / S dG = m(c) - m(a)` (from
`markedTailMean_eq_sub_setIntegral_of_integrable`), one Fubini exchange gives
`∫_{(c, t] × E} m² dG = 2 ∫_{(c, t] × E} h m dG + m(t) φ(t) - m(c) φ(c)`.

Conditioning on the history `Yₙ` turns this into the isometry on the `n`-th stratum of a marked
point process: for the stratum integrand `Wₙ` of a square-integrable `g(Yₙ, Tₙ₊₁, Zₙ₊₁)`,
`E[(∫_{[0, t] × E} Wₙ d(ξ - ν))²] = E ∫_{[0, t] × E} Wₙ² dν`, provided the conditional survival
`Gₙ(Yₙ; (t, ∞] × E)` is almost surely positive on `{Tₙ ≤ t}`.

## Main results

* `setIntegral_markedHazard_Ioc_prod_eq`: on `(c, t] × E`, `L_G(dq) = G(dq) / S(q.1)`.
* `setIntegral_inv_mul_sub_markedTailMean`: `∫_{(c, a] × E} (h - m) / S dG = m(c) - m(a)`.
* `setIntegral_markedTailMean_sq`: the second-order identity
  `∫_{(c, t] × E} m² dG = 2 ∫_{(c, t] × E} h m dG + m(t) φ(t) - m(c) φ(c)`.
* `setIntegral_sq_sub_markedTailMean_eq`, `setLIntegral_ofReal_sq_sub_markedTailMean_eq`:
  **the one-point isometry**.
* `lintegral_sq_mppCompensatedIntegral_mppStratumIntegrand`: **the isometry on one stratum**.

The case `S(t) = 0`, the orthogonality of the strata and the isometry
`E[(M_t - M_0)²] = E ∫_{[0, t] × E} W² dν` for the whole representation are in
`MarkedPointProcessRepresentationIsometry`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
* C. S. Chou, P.-A. Meyer, *Sur la représentation des martingales comme intégrales stochastiques
  dans les processus ponctuels*, Séminaire de Probabilités IX, Lecture Notes in Math. 465 (1975),
  226–236, doi:10.1007/BFb0102993.
* R. Boel, P. Varaiya, E. Wong, *Martingales on jump processes. I: Representation results*,
  SIAM J. Control 13 (1975), 999–1021, doi:10.1137/0313063.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### One point -/

section OnePoint

variable {E : Type*} [MeasurableSpace E] {G : Measure (ℝ≥0∞ × E)} [IsFiniteMeasure G]

theorem toReal_measure_Ioi_prod_pos {s t : ℝ≥0∞} (hst : s ≤ t) (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    0 < (G (Ioi s ×ˢ univ)).toReal :=
  ENNReal.toReal_pos (fun h0 => hS (measure_mono_null (prod_mono (Ioi_subset_Ioi hst)
    subset_rfl) h0)) (measure_ne_top _ _)

omit [IsFiniteMeasure G] in
/-- On `(c, t] × E`, `t < ∞`, `G((t, ∞] × E) > 0`, the hazard measure of an atomless `G` is
`G(ds, dz) / G((s, ∞] × E)`, for Bochner integrals. -/
theorem setIntegral_markedHazard_Ioc_prod_eq (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0)
    {c t : ℝ≥0∞} (ht : t ≠ ⊤) (hS : G (Ioi t ×ˢ univ) ≠ 0) (f : ℝ≥0∞ × E → ℝ) :
    ∫ q in Ioc c t ×ˢ univ, f q ∂(markedHazard G) =
      ∫ q in Ioc c t ×ˢ univ, ((G (Ioi q.1 ×ˢ univ)).toReal)⁻¹ * f q ∂G := by
  have hA : MeasurableSet (Ioc c t ×ˢ (univ : Set E)) := measurableSet_Ioc.prod MeasurableSet.univ
  have hmem : ∀ q ∈ Ioc c t ×ˢ (univ : Set E), q ∈ Iio ⊤ ×ˢ (univ : Set E) := fun q hq =>
    ⟨lt_top_iff_ne_top.2 (ne_top_of_le_ne_top ht hq.1.2), trivial⟩
  rw [markedHazard, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (measurable_markedHazardDensity G) ?_ f hA]
  · refine setIntegral_congr_fun hA fun q hq => ?_
    have hq1 : q.1 ≠ ⊤ := ne_top_of_le_ne_top ht hq.1.2
    simp only [smul_eq_mul, markedHazardDensity, indicator_of_mem (hmem q hq),
      measure_Ici_prod_eq_Ioi_prod hatom hq1, ENNReal.toReal_inv]
  · refine ae_restrict_of_forall_mem hA fun q hq => ?_
    have hq1 : q.1 ≠ ⊤ := ne_top_of_le_ne_top ht hq.1.2
    rw [markedHazardDensity, indicator_of_mem (hmem q hq), measure_Ici_prod_eq_Ioi_prod hatom hq1]
    exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 fun h0 => hS (measure_mono_null
      (prod_mono (Ioi_subset_Ioi hq.1.2) subset_rfl) h0))

/-- **The first-order one-point identity with `G`**:
`∫_{(c, a] × E} (h - m) / S dG = m(c) - m(a)` for `c ≤ a < ∞`, `S(a) > 0`. -/
theorem setIntegral_inv_mul_sub_markedTailMean (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0)
    {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h) (hh : Integrable h G) {c a : ℝ≥0∞} (hca : c ≤ a)
    (ha : a ≠ ⊤) (hS : G (Ioi a ×ˢ univ) ≠ 0) :
    ∫ q in Ioc c a ×ˢ univ,
        ((G (Ioi q.1 ×ˢ univ)).toReal)⁻¹ * (h q - markedTailMean G h q.1) ∂G =
      markedTailMean G h c - markedTailMean G h a := by
  rw [← setIntegral_markedHazard_Ioc_prod_eq hatom ha hS]
  have := markedTailMean_eq_sub_setIntegral_of_integrable hatom hhm hh hca ha hS
  linarith

omit [IsFiniteMeasure G] in
/-- `(Iio a ∩ (c, t]) × E` and `(c, t ∧ a] × E` differ by a `G`-null set. -/
theorem Iio_inter_Ioc_prod_ae_eq (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0) {c t : ℝ≥0∞}
    (ht : t ≠ ⊤) (a : ℝ≥0∞) :
    ((Iio a ∩ Ioc c t) ×ˢ univ : Set (ℝ≥0∞ × E)) =ᵐ[G] Ioc c (min t a) ×ˢ univ := by
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · refine measure_mono_null (fun q hq => ?_) measure_empty
    exact hq.2 ⟨⟨hq.1.1.2.1, le_min hq.1.1.2.2 hq.1.1.1.le⟩, trivial⟩
  · refine measure_mono_null (fun q hq => ?_) (hatom (min t a)
      (ne_top_of_le_ne_top ht (min_le_left _ _)))
    refine ⟨?_, trivial⟩
    have h1 := hq.1.1
    have h2 : ¬ (q.1 < a ∧ c < q.1 ∧ q.1 ≤ t) := fun h => hq.2 ⟨⟨h.1, h.2⟩, trivial⟩
    have hqa : a ≤ q.1 := not_lt.1 fun h => h2 ⟨h, h1.1, h1.2.trans (min_le_left _ _)⟩
    exact le_antisymm h1.2 ((min_le_right _ _).trans hqa)

/-- **The second-order one-point identity.** For `G` without atoms in time, `h` integrable,
`c ≤ t < ∞` with `S(t) > 0`, `m` the tail mean and `φ(s) = ∫_{(s, ∞] × E} h dG`,
`∫_{(c, t] × E} m² dG = 2 ∫_{(c, t] × E} h m dG + m(t) φ(t) - m(c) φ(c)`; with `φ = m S`, this
is `d(m² S) = (m² - 2 h m) dG`. -/
theorem setIntegral_markedTailMean_sq (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0)
    {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h) (hh : Integrable h G) {c t : ℝ≥0∞} (hct : c ≤ t)
    (ht : t ≠ ⊤) (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    ∫ q in Ioc c t ×ˢ univ, markedTailMean G h q.1 ^ 2 ∂G =
      2 * ∫ q in Ioc c t ×ˢ univ, h q * markedTailMean G h q.1 ∂G +
        markedTailMean G h t * ∫ q in Ioi t ×ˢ univ, h q ∂G -
        markedTailMean G h c * ∫ q in Ioi c ×ˢ univ, h q ∂G := by
  set m := markedTailMean G h with hmdef
  set ρ : ℝ≥0∞ × E → ℝ := fun q => ((G (Ioi q.1 ×ˢ univ)).toReal)⁻¹ with hρdef
  set φ : ℝ≥0∞ → ℝ := fun s => ∫ q in Ioi s ×ˢ univ, h q ∂G with hφdef
  set A : Set (ℝ≥0∞ × E) := Ioc c t ×ˢ univ with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hmφ : ∀ s, m s = φ s * ((G (Ioi s ×ˢ univ)).toReal)⁻¹ := fun s => div_eq_mul_inv _ _
  have hρm : Measurable ρ :=
    ((measurable_measure_Ioi_prod G).ennreal_toReal.inv).comp measurable_fst
  have hmm : Measurable fun q : ℝ≥0∞ × E => m q.1 :=
    (measurable_markedTailMean hhm).comp measurable_fst
  have hSt : 0 < (G (Ioi t ×ˢ univ)).toReal := toReal_measure_Ioi_prod_pos le_rfl hS
  set C1 : ℝ := (∫ q, |h q| ∂G) / (G (Ioi t ×ˢ univ)).toReal with hC1
  have hmb : ∀ s ≤ t, ‖m s‖ ≤ C1 := fun s hs =>
    (Real.norm_eq_abs _).trans_le (abs_markedTailMean_le_of_le hh hs hS)
  have hρb : ∀ q ∈ A, ‖ρ q‖ ≤ ((G (Ioi t ×ˢ univ)).toReal)⁻¹ := fun q hq => by
    have hpos := toReal_measure_Ioi_prod_pos hq.1.2 hS
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
    exact inv_anti₀ hSt (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (prod_mono (Ioi_subset_Ioi hq.1.2) subset_rfl)))
  have hφb : ∀ s, ‖φ s‖ ≤ ∫ q, |h q| ∂G := fun s =>
    (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hh.norm
      (ae_of_all _ fun q => norm_nonneg _))
  have hφm : Measurable φ := by
    have hm : StronglyMeasurable (Function.uncurry fun (s : ℝ≥0∞) (q : ℝ≥0∞ × E) =>
        (Ioi s ×ˢ univ).indicator h q) := by
      refine Measurable.stronglyMeasurable ?_
      change Measurable fun x : ℝ≥0∞ × (ℝ≥0∞ × E) => (Ioi x.1 ×ˢ univ).indicator h x.2
      simp only [indicator_apply, mem_prod, mem_Ioi, mem_univ, and_true]
      exact Measurable.ite (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))
        (hhm.comp measurable_snd) measurable_const
    have := hm.integral_prod_right (ν := G)
    simp only [integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)] at this
    exact this.measurable
  -- integrability on `A`
  have hhmA : IntegrableOn (fun q => h q * m q.1) A G :=
    Integrable.mul_bdd hh.integrableOn hmm.aestronglyMeasurable
      (ae_restrict_of_forall_mem hA fun q hq => hmb q.1 hq.1.2)
  have hmA : IntegrableOn (fun q : ℝ≥0∞ × E => m q.1) A G :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _) hmm.aestronglyMeasurable
      (ae_restrict_of_forall_mem hA fun q hq => hmb q.1 hq.1.2)
  set f : ℝ≥0∞ × E → ℝ := fun q => ρ q * (h q - m q.1) with hfdef
  have hfA : IntegrableOn f A G :=
    Integrable.bdd_mul (hh.integrableOn.sub hmA) hρm.aestronglyMeasurable
      (ae_restrict_of_forall_mem hA hρb)
  have hfφA : IntegrableOn (fun q => f q * φ q.1) A G :=
    Integrable.mul_bdd hfA (hφm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun q => hφb q.1)
  -- step (a): `m² = h m - f φ`
  have hstep_a : ∫ q in A, m q.1 ^ 2 ∂G =
      ∫ q in A, h q * m q.1 ∂G - ∫ q in A, f q * φ q.1 ∂G := by
    rw [← integral_sub hhmA hfφA]
    refine setIntegral_congr_fun hA fun q _ => ?_
    simp only [hfdef, hρdef, hmφ q.1]
    ring
  -- step (b): Fubini
  set F : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ :=
    {x | x.1.1 < x.2.1}.indicator (fun x => A.indicator f x.1 * h x.2) with hFdef
  have hFm : MeasurableSet {x : (ℝ≥0∞ × E) × (ℝ≥0∞ × E) | x.1.1 < x.2.1} :=
    measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
  have hFi : Integrable F (G.prod G) :=
    (((integrable_indicator_iff hA).2 hfA).mul_prod hh).indicator hFm
  have hb1 : ∫ q in A, f q * φ q.1 ∂G = ∫ q, ∫ v, F (q, v) ∂G ∂G := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq]
      simp only [hφdef]
      rw [← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      by_cases hv : q.1 < v.1 <;> simp [hFdef, hq, hv, indicator_apply, mem_prod]
    · rw [indicator_of_notMem hq]
      refine (integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)).symm
      simp [hFdef, hq, indicator_apply]
  have hb2 : ∫ q, ∫ v, F (q, v) ∂G ∂G = ∫ v, h v *
      ∫ q in Ioc c (min t v.1) ×ˢ univ, f q ∂G ∂G := by
    rw [integral_integral_swap (f := fun q v => F (q, v)) hFi]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    have e : (fun q => F (q, v)) =
        fun q => h v * (Iio v.1 ×ˢ univ).indicator (A.indicator f) q := by
      funext q
      by_cases hq : q.1 < v.1 <;> simp [hFdef, hq, indicator_apply, mem_prod, mul_comm]
    rw [e, integral_const_mul, integral_indicator (measurableSet_Iio.prod MeasurableSet.univ),
      setIntegral_indicator hA, hAdef, prod_inter_prod, inter_self,
      setIntegral_congr_set (Iio_inter_Ioc_prod_ae_eq hatom ht v.1)]
  have hb3 : ∀ v : ℝ≥0∞ × E, ∫ q in Ioc c (min t v.1) ×ˢ univ, f q ∂G =
      (Ioi c ×ˢ univ).indicator (fun v => m c - m (min t v.1)) v := by
    intro v
    by_cases hcv : c < v.1
    · rw [indicator_of_mem (show v ∈ Ioi c ×ˢ (univ : Set E) from ⟨hcv, trivial⟩)]
      exact setIntegral_inv_mul_sub_markedTailMean hatom hhm hh (le_min hct hcv.le)
        (ne_top_of_le_ne_top ht (min_le_left _ _))
        (fun h0 => hS (measure_mono_null (prod_mono (Ioi_subset_Ioi (min_le_left t v.1))
          subset_rfl) h0))
    · rw [indicator_of_notMem (fun (hv : v ∈ Ioi c ×ˢ (univ : Set E)) => hcv hv.1), Ioc_eq_empty
        (not_lt.2 ((min_le_right _ _).trans (not_lt.1 hcv))), empty_prod, Measure.restrict_empty,
        integral_zero_measure]
  -- step (c)
  have hmin : Measurable fun v : ℝ≥0∞ × E => m (min t v.1) :=
    (measurable_markedTailMean hhm).comp (measurable_const.min measurable_fst)
  have hhmin : Integrable (fun v => h v * m (min t v.1)) G :=
    Integrable.mul_bdd hh hmin.aestronglyMeasurable
      (ae_of_all _ fun v => hmb _ (min_le_left _ _))
  have hc1 : ∫ v, h v * ∫ q in Ioc c (min t v.1) ×ˢ univ, f q ∂G ∂G =
      m c * φ c - ∫ v in Ioi c ×ˢ univ, h v * m (min t v.1) ∂G := by
    simp_rw [hb3]
    have e : (fun v : ℝ≥0∞ × E => h v * (Ioi c ×ˢ univ).indicator (fun v => m c - m (min t v.1)) v)
        = (Ioi c ×ˢ univ).indicator (fun v => m c * h v - h v * m (min t v.1)) := by
      funext v
      by_cases hv : v ∈ Ioi c ×ˢ (univ : Set E)
      · simp only [indicator_of_mem hv]
        ring
      · simp only [indicator_of_notMem hv, mul_zero]
    rw [e, integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
      integral_sub (hh.integrableOn.const_mul _) hhmin.integrableOn, integral_const_mul]
  have hunion : (Ioi c ×ˢ univ : Set (ℝ≥0∞ × E)) = A ∪ Ioi t ×ˢ univ := by
    rw [hAdef, ← union_prod, Ioc_union_Ioi_eq_Ioi hct]
  have hdisj : Disjoint A (Ioi t ×ˢ (univ : Set E)) :=
    Ioc_disjoint_Ioi_same.set_prod_left _ _
  have hc2 : ∫ v in Ioi c ×ˢ univ, h v * m (min t v.1) ∂G =
      ∫ q in A, h q * m q.1 ∂G + m t * φ t := by
    rw [hunion, setIntegral_union hdisj (measurableSet_Ioi.prod MeasurableSet.univ)
      hhmin.integrableOn hhmin.integrableOn]
    congr 1
    · exact setIntegral_congr_fun hA fun q hq => by rw [min_eq_right hq.1.2]
    · rw [hφdef, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq => ?_
      rw [min_eq_left (le_of_lt hq.1), mul_comm]
  change ∫ q in A, m q.1 ^ 2 ∂G = 2 * ∫ q in A, h q * m q.1 ∂G + m t * φ t - m c * φ c
  rw [hstep_a, hb1, hb2, hc1, hc2]
  ring

/-- **The one-point isometry**. Let `G` be a finite measure on
`[0, ∞] × E` without atoms at finite times, `h` measurable with `h` and `h²` `G`-integrable,
`m` its tail mean, and `M_t = h(T, Z)` if `T ≤ t`, `M_t = m(t)` otherwise. For `c ≤ t < ∞` with
`G((t, ∞] × E) > 0`,
`∫_{(c, ∞] × E} (M_t - m(c))² dG = ∫_{(c, t] × E} (h(s, z) - m(s))² G(ds, dz)`: the second
moment of the increment of the one-point martingale on `(c, t]` (on `{T > c}`) is the integral
of the squared integrand `W = h - m` against the law of the jump on `(c, t] × E`, that is,
against the expected compensator. The proof uses the second-order tail-mean identity
`setIntegral_markedTailMean_sq`. -/
theorem setIntegral_sq_sub_markedTailMean_eq (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0)
    {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h) (hh : Integrable h G)
    (hh2 : Integrable (fun q => h q ^ 2) G) {c t : ℝ≥0∞} (hct : c ≤ t) (ht : t ≠ ⊤)
    (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    ∫ u in Ioi c ×ˢ univ,
        ((if u.1 ≤ t then h u else markedTailMean G h t) - markedTailMean G h c) ^ 2 ∂G =
      ∫ q in Ioc c t ×ˢ univ, (h q - markedTailMean G h q.1) ^ 2 ∂G := by
  set m := markedTailMean G h with hmdef
  set A : Set (ℝ≥0∞ × E) := Ioc c t ×ˢ univ with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hI : MeasurableSet (Ioi t ×ˢ (univ : Set E)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hunion : (Ioi c ×ˢ univ : Set (ℝ≥0∞ × E)) = A ∪ Ioi t ×ˢ univ := by
    rw [hAdef, ← union_prod, Ioc_union_Ioi_eq_Ioi hct]
  have hdisj : Disjoint A (Ioi t ×ˢ (univ : Set E)) :=
    Ioc_disjoint_Ioi_same.set_prod_left _ _
  have hmm : Measurable fun q : ℝ≥0∞ × E => m q.1 :=
    (measurable_markedTailMean hhm).comp measurable_fst
  have hmb : ∀ s ≤ t, ‖m s‖ ≤ (∫ q, |h q| ∂G) / (G (Ioi t ×ˢ univ)).toReal := fun s hs =>
    (Real.norm_eq_abs _).trans_le (abs_markedTailMean_le_of_le hh hs hS)
  have hhmA : IntegrableOn (fun q => h q * m q.1) A G :=
    Integrable.mul_bdd hh.integrableOn hmm.aestronglyMeasurable
      (ae_restrict_of_forall_mem hA fun q hq => hmb q.1 hq.1.2)
  have hmA : IntegrableOn (fun q : ℝ≥0∞ × E => m q.1) A G :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _) hmm.aestronglyMeasurable
      (ae_restrict_of_forall_mem hA fun q hq => hmb q.1 hq.1.2)
  have hm2A : IntegrableOn (fun q : ℝ≥0∞ × E => m q.1 ^ 2) A G := by
    have h' : IntegrableOn (fun q : ℝ≥0∞ × E => m q.1 * m q.1) A G :=
      Integrable.mul_bdd hmA hmm.aestronglyMeasurable
        (ae_restrict_of_forall_mem hA fun q hq => hmb q.1 hq.1.2)
    simpa only [sq] using h'
  have hkey := setIntegral_markedTailMean_sq hatom hhm hh hct ht hS
  -- the right-hand side
  have hR : ∫ q in A, (h q - m q.1) ^ 2 ∂G =
      ∫ q in A, h q ^ 2 ∂G - 2 * ∫ q in A, h q * m q.1 ∂G + ∫ q in A, m q.1 ^ 2 ∂G := by
    have i1 : IntegrableOn (fun q => h q ^ 2 - 2 * (h q * m q.1)) A G :=
      (hh2.integrableOn.sub (hhmA.const_mul 2)).congr_fun (fun _ _ => rfl) hA
    rw [setIntegral_congr_fun hA (g := fun q => (h q ^ 2 - 2 * (h q * m q.1)) + m q.1 ^ 2)
        (fun q _ => by ring),
      integral_add (f := fun q => h q ^ 2 - 2 * (h q * m q.1)) (g := fun q => m q.1 ^ 2)
        i1 hm2A,
      integral_sub (f := fun q => h q ^ 2) (g := fun q => 2 * (h q * m q.1)) hh2.integrableOn
        (hhmA.const_mul 2), integral_const_mul]
  -- the left-hand side
  have hknown : IntegrableOn (fun q => h q ^ 2 - 2 * m c * h q + m c ^ 2) A G :=
    (hh2.integrableOn.sub (hh.integrableOn.const_mul (2 * m c))).add
      (integrable_const (m c ^ 2)).integrableOn
  have e1 : ∫ u in A, ((if u.1 ≤ t then h u else m t) - m c) ^ 2 ∂G =
      ∫ u in A, (h u ^ 2 - 2 * m c * h u + m c ^ 2) ∂G :=
    setIntegral_congr_fun hA fun q hq => by
      rw [ite_eq_left hq.1.2]
      ring
  have e2 : ∫ u in Ioi t ×ˢ univ, ((if u.1 ≤ t then h u else m t) - m c) ^ 2 ∂G =
      G.real (Ioi t ×ˢ univ) * (m t - m c) ^ 2 := by
    rw [setIntegral_congr_fun hI (g := fun _ => (m t - m c) ^ 2)
      (fun q hq => by beta_reduce; rw [ite_eq_right (not_le.2 hq.1)]), setIntegral_const,
      smul_eq_mul]
  have e3 : ∫ u in A, (h u ^ 2 - 2 * m c * h u + m c ^ 2) ∂G =
      ∫ q in A, h q ^ 2 ∂G - 2 * m c * ∫ q in A, h q ∂G + m c ^ 2 * G.real A := by
    have i1 : IntegrableOn (fun q => h q ^ 2 - 2 * m c * h q) A G :=
      (hh2.integrableOn.sub (hh.integrableOn.const_mul (2 * m c))).congr_fun (fun _ _ => rfl) hA
    rw [integral_add (f := fun q => h q ^ 2 - 2 * m c * h q) (g := fun _ => m c ^ 2) i1
        (integrable_const (m c ^ 2)).integrableOn,
      integral_sub (f := fun q => h q ^ 2) (g := fun q => 2 * m c * h q) hh2.integrableOn
        (hh.integrableOn.const_mul _), integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_comm (G.real A)]
  have hi1 : IntegrableOn (fun u => ((if u.1 ≤ t then h u else m t) - m c) ^ 2) A G :=
    hknown.congr_fun (fun q hq => by
      beta_reduce
      rw [ite_eq_left hq.1.2]
      ring) hA
  have hi2 : IntegrableOn (fun u => ((if u.1 ≤ t then h u else m t) - m c) ^ 2)
      (Ioi t ×ˢ univ) G :=
    (integrable_const ((m t - m c) ^ 2)).integrableOn.congr_fun
      (fun q hq => by beta_reduce; rw [ite_eq_right (not_le.2 hq.1)]) hI
  have hL : ∫ u in Ioi c ×ˢ univ, ((if u.1 ≤ t then h u else m t) - m c) ^ 2 ∂G =
      ∫ q in A, h q ^ 2 ∂G - 2 * m c * ∫ q in A, h q ∂G + m c ^ 2 * G.real A +
        G.real (Ioi t ×ˢ univ) * (m t - m c) ^ 2 := by
    rw [hunion, setIntegral_union hdisj hI hi1 hi2, e1, e2, e3]
  -- relations between `φ`, `S` and `m`
  have hSt : (G (Ioi t ×ˢ univ)).toReal ≠ 0 := (toReal_measure_Ioi_prod_pos le_rfl hS).ne'
  have hSc : (G (Ioi c ×ˢ univ)).toReal ≠ 0 := (toReal_measure_Ioi_prod_pos hct hS).ne'
  have eφt : ∫ q in Ioi t ×ˢ univ, h q ∂G = m t * (G (Ioi t ×ˢ univ)).toReal := by
    rw [hmdef, markedTailMean, div_mul_cancel₀ _ hSt]
  have eφc : ∫ q in Ioi c ×ˢ univ, h q ∂G = m c * (G (Ioi c ×ˢ univ)).toReal := by
    rw [hmdef, markedTailMean, div_mul_cancel₀ _ hSc]
  have eh : ∫ q in Ioi c ×ˢ univ, h q ∂G = ∫ q in A, h q ∂G + ∫ q in Ioi t ×ˢ univ, h q ∂G := by
    rw [hunion, setIntegral_union hdisj hI hh.integrableOn hh.integrableOn]
  have eS : G.real (Ioi c ×ˢ univ) = G.real A + G.real (Ioi t ×ˢ univ) := by
    rw [hunion, measureReal_union hdisj hI]
  simp only [measureReal_def] at eS hL
  rw [eφt, eφc] at eh
  have eA : ∫ q in A, h q ∂G = m c * (G (Ioi c ×ˢ univ)).toReal -
      m t * (G (Ioi t ×ˢ univ)).toReal := by linarith
  have eSA : (G A).toReal = (G (Ioi c ×ˢ univ)).toReal - (G (Ioi t ×ˢ univ)).toReal := by
    linarith
  change ∫ u in Ioi c ×ˢ univ, ((if u.1 ≤ t then h u else m t) - m c) ^ 2 ∂G =
    ∫ q in A, (h q - m q.1) ^ 2 ∂G
  rw [hL, hR, hkey, eφt, eφc, eA, eSA]
  ring

/-- `(h - m)²` is integrable on `(c, t] × E` when `h` and `h²` are and `S(t) > 0`. -/
theorem integrableOn_sq_sub_markedTailMean {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h)
    (hh : Integrable h G) (hh2 : Integrable (fun q => h q ^ 2) G) {c t : ℝ≥0∞}
    (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    IntegrableOn (fun q => (h q - markedTailMean G h q.1) ^ 2) (Ioc c t ×ˢ univ) G := by
  have hA : MeasurableSet (Ioc c t ×ˢ (univ : Set E)) := measurableSet_Ioc.prod MeasurableSet.univ
  have hmm : Measurable fun q : ℝ≥0∞ × E => markedTailMean G h q.1 :=
    (measurable_markedTailMean hhm).comp measurable_fst
  have hb : ∀ᵐ q ∂G.restrict (Ioc c t ×ˢ univ),
      ‖markedTailMean G h q.1‖ ≤ (∫ q, |h q| ∂G) / (G (Ioi t ×ˢ univ)).toReal :=
    ae_restrict_of_forall_mem hA fun q hq =>
      (Real.norm_eq_abs _).trans_le (abs_markedTailMean_le_of_le hh hq.1.2 hS)
  have hmA : IntegrableOn (fun q : ℝ≥0∞ × E => markedTailMean G h q.1) (Ioc c t ×ˢ univ) G :=
    Measure.integrableOn_of_bounded (measure_ne_top _ _) hmm.aestronglyMeasurable hb
  have hhmA := Integrable.mul_bdd hh.integrableOn hmm.aestronglyMeasurable hb
  have hm2A := Integrable.mul_bdd hmA hmm.aestronglyMeasurable hb
  exact ((hh2.integrableOn.sub (hhmA.const_mul 2)).add hm2A).congr_fun
    (fun q _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring) hA

/-- The squared increment `(M_t - m(c))²` of the one-point martingale is integrable on
`(c, ∞] × E` when `h` and `h²` are integrable. -/
theorem integrableOn_sq_stopped_sub_markedTailMean {h : ℝ≥0∞ × E → ℝ}
    (hh : Integrable h G) (hh2 : Integrable (fun q => h q ^ 2) G) {c t : ℝ≥0∞} (hct : c ≤ t) :
    IntegrableOn (fun u => ((if u.1 ≤ t then h u else markedTailMean G h t) -
      markedTailMean G h c) ^ 2) (Ioi c ×ˢ univ) G := by
  have hA : MeasurableSet (Ioc c t ×ˢ (univ : Set E)) := measurableSet_Ioc.prod MeasurableSet.univ
  have hI : MeasurableSet (Ioi t ×ˢ (univ : Set E)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hunion : (Ioi c ×ˢ univ : Set (ℝ≥0∞ × E)) = Ioc c t ×ˢ univ ∪ Ioi t ×ˢ univ := by
    rw [← union_prod, Ioc_union_Ioi_eq_Ioi hct]
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · refine ((hh2.integrableOn.sub (hh.integrableOn.const_mul (2 * markedTailMean G h c))).add
      (integrable_const (markedTailMean G h c ^ 2)).integrableOn).congr_fun
      (fun q hq => ?_) hA
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [ite_eq_left hq.1.2]
    ring
  · exact (integrable_const ((markedTailMean G h t - markedTailMean G h c) ^ 2)).integrableOn
      |>.congr_fun (fun q hq => by beta_reduce; rw [ite_eq_right (not_le.2 hq.1)]) hI

/-- **The one-point isometry, lower integral form.** As `setIntegral_sq_sub_markedTailMean_eq`,
for the lower integrals of the (nonnegative) squares. -/
theorem setLIntegral_ofReal_sq_sub_markedTailMean_eq (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0)
    {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h) (hh : Integrable h G)
    (hh2 : Integrable (fun q => h q ^ 2) G) {c t : ℝ≥0∞} (hct : c ≤ t) (ht : t ≠ ⊤)
    (hS : G (Ioi t ×ˢ univ) ≠ 0) :
    ∫⁻ u in Ioi c ×ˢ univ, ENNReal.ofReal
        (((if u.1 ≤ t then h u else markedTailMean G h t) - markedTailMean G h c) ^ 2) ∂G =
      ∫⁻ q in Ioc c t ×ˢ univ, ENNReal.ofReal ((h q - markedTailMean G h q.1) ^ 2) ∂G := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_sq_stopped_sub_markedTailMean hh hh2 hct) (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_sq_sub_markedTailMean hhm hh hh2 hS)
      (ae_of_all _ fun _ => sq_nonneg _),
    setIntegral_sq_sub_markedTailMean_eq hatom hhm hh hh2 hct ht hS]

end OnePoint

/-! ### One stratum of a marked point process -/

section Stratum

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- **Disintegration along the history.** `E[F(Yₙ, Tₙ₊₁, Zₙ₊₁)] = E ∫ F(Yₙ, q) Gₙ(Yₙ; dq)` for
measurable `F ≥ 0`. -/
theorem lintegral_mppHist_mppNext_eq (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (n : ℕ) {F : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (mppHist T Z n ω, mppNext T Z n ω) ∂P =
      ∫⁻ ω, ∫⁻ q, F (mppHist T Z n ω, q)
        ∂(condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω)) ∂P := by
  have hY := measurable_mppHist hT hZ n
  have hX := measurable_mppNext hT hZ n
  rw [← lintegral_map hF (hY.prodMk hX),
    ← compProd_map_condDistrib hY.aemeasurable hX.aemeasurable,
    Measure.lintegral_compProd hF, lintegral_map hF.lintegral_kernel_prod_right' hY]

/-- Before `Tₙ`, the compensated integral of the `n`-th stratum integrand vanishes. -/
theorem mppCompensatedIntegral_mppStratumIntegrand_of_lt (n : ℕ)
    (g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) {ω : Ω} {t : ℝ≥0∞} (ht : t < T n ω) :
    mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω = 0 := by
  have hS : MeasurableSet (Iic t ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
  have h0 : EqOn (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2))
      (fun _ => 0) (Iic t ×ˢ univ) := fun q hq =>
    mppStratumIntegrand_eq_zero_of_not fun h => lt_irrefl _ ((h.1.trans_le hq.1).trans ht)
  rw [mppCompensatedIntegral, setIntegral_congr_fun hS h0, setIntegral_congr_fun hS h0,
    integral_zero, integral_zero, sub_zero]

/-- **Isometry on one stratum**. Let `(Tₙ, Zₙ)` be a marked point process with increasing points, `Gₙ(Yₙ)` the conditional law of the next point, without atoms at
finite times, `g` measurable with `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` square integrable, and `Wₙ` the stratum
integrand of `g`. For `t < ∞` such that, almost surely on `{Tₙ ≤ t}`, `Gₙ(Yₙ; (t, ∞] × E) > 0`,
`E[(∫_{[0, t] × E} Wₙ d(ξ - ν))²] = E ∫_{[0, t] × E} Wₙ² dν`. The proof applies the one-point
isometry conditional on `Yₙ`. -/
theorem lintegral_sq_mppCompensatedIntegral_mppStratumIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P)
    (hgi2 : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω) ^ 2) P)
    (hatom : ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0)
    {t : ℝ≥0∞} (ht : t ≠ ⊤)
    (hsurv : ∀ᵐ ω ∂P, T n ω ≤ t →
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) (Ioi t ×ˢ univ) ≠ 0) :
    ∫⁻ ω, ENNReal.ofReal
        (mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω ^ 2) ∂P =
      ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ,
        ENNReal.ofReal (mppStratumIntegrand T Z P n g ((q.1, ω), q.2) ^ 2)
          ∂(mppCompensator T Z P ω) ∂P := by
  set κ := condDistrib (mppNext T Z n) (mppHist T Z n) P with hκ
  set c : (Fin (n + 1) → ℝ≥0∞ × E) → ℝ≥0∞ := fun y => (y (Fin.last n)).1 with hcdef
  have hcm : Measurable c := measurable_fst.comp (measurable_pi_apply _)
  set mY : (Fin (n + 1) → ℝ≥0∞ × E) × ℝ≥0∞ → ℝ :=
    fun x => markedTailMean (κ x.1) (fun q => g (x.1, q)) x.2 with hmYdef
  have hmY : Measurable mY := measurable_markedTailMean_kernel_uncurry κ hg
  have hcY : ∀ ω, c (mppHist T Z n ω) = T n ω := fun ω => rfl
  -- the integrand of the left-hand side, as a function of the history and the next point
  set Λ : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞ :=
    {x | c x.1 ≤ t ∧ c x.1 < x.2.1}.indicator fun x => ENNReal.ofReal
      (((if x.2.1 ≤ t then g x else mY (x.1, t)) - mY (x.1, c x.1)) ^ 2) with hΛdef
  have hΛ : Measurable Λ := by
    refine Measurable.indicator ?_ ((measurableSet_le (hcm.comp measurable_fst)
      measurable_const).inter (measurableSet_lt (hcm.comp measurable_fst)
      (measurable_fst.comp measurable_snd)))
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const (Measurable.sub ?_
      (hmY.comp (measurable_fst.prodMk (hcm.comp measurable_fst)))) 2)
    exact Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
      hg (hmY.comp (measurable_fst.prodMk measurable_const))
  -- the integrand of the right-hand side
  set Φ : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞ :=
    {x | c x.1 < x.2.1 ∧ x.2.1 ≤ t}.indicator fun x => ENNReal.ofReal
      ((g x - mY (x.1, x.2.1)) ^ 2) with hΦdef
  have hΦ : Measurable Φ := by
    refine Measurable.indicator ?_ ((measurableSet_lt (hcm.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter (measurableSet_le
      (measurable_fst.comp measurable_snd) measurable_const))
    exact ENNReal.measurable_ofReal.comp (Measurable.pow_const (hg.sub
      (hmY.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))) 2)
  -- the left-hand side
  have hL : ∫⁻ ω, ENNReal.ofReal
      (mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω ^ 2) ∂P =
      ∫⁻ ω, Λ (mppHist T Z n ω, mppNext T Z n ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mppStratum_representation_of_integrable hT hZ hinc n hg hgi hatom]
      with ω hrep
    by_cases hnt : T n ω ≤ t
    · have hlt : T n ω < T (n + 1) ω := (hinc ω n).elim id fun h => h ▸
        lt_top_iff_ne_top.2 (ne_top_of_le_ne_top ht hnt)
      have hmem : (mppHist T Z n ω, mppNext T Z n ω) ∈
          {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) | c x.1 ≤ t ∧ c x.1 < x.2.1} :=
        ⟨hnt, hlt⟩
      rw [hΛdef, indicator_of_mem hmem]
      have key : mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω =
          (if T (n + 1) ω ≤ t then g (mppHist T Z n ω, mppNext T Z n ω)
            else mppTailMean T Z P n g ω t) - mppTailMean T Z P n g ω (T n ω) := by
        linarith [hrep t hnt ht]
      rw [key]
      rfl
    · have hmem : (mppHist T Z n ω, mppNext T Z n ω) ∉
          {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) | c x.1 ≤ t ∧ c x.1 < x.2.1} :=
        fun h => hnt h.1
      rw [hΛdef, indicator_of_notMem hmem,
        mppCompensatedIntegral_mppStratumIntegrand_of_lt n g (not_le.1 hnt)]
      simp
  -- the right-hand side
  have hHm : Measurable[(mppFiltration hT hZ).predictable.prod inferInstance]
      (((Iic t ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator
        fun x => ENNReal.ofReal (mppStratumIntegrand T Z P n g x ^ 2)) := by
    let _ : MeasurableSpace ((ℝ≥0∞ × Ω) × E) :=
      (mppFiltration hT hZ).predictable.prod inferInstance
    exact (ENNReal.measurable_ofReal.comp ((measurable_mppStratumIntegrand hT hZ hinc n
      hg).pow_const 2)).indicator (@MeasurableSet.prod _ _ (mppFiltration hT hZ).predictable _ _ _
      (measurableSet_predictable_Iic_prod_univ _ t) MeasurableSet.univ)
  have hsec : ∀ (M : Measure (ℝ≥0∞ × E)) (ω : Ω),
      ∫⁻ q, ((Iic t ×ˢ (univ : Set Ω)) ×ˢ (univ : Set E)).indicator
        (fun x => ENNReal.ofReal (mppStratumIntegrand T Z P n g x ^ 2)) ((q.1, ω), q.2) ∂M =
      ∫⁻ q in Iic t ×ˢ univ,
        ENNReal.ofReal (mppStratumIntegrand T Z P n g ((q.1, ω), q.2) ^ 2) ∂M := by
    intro M ω
    simp_rw [indicator_timeSet_apply, indicator_of_mem (mem_univ ω)]
    exact lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ) _
  have hR : ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ,
      ENNReal.ofReal (mppStratumIntegrand T Z P n g ((q.1, ω), q.2) ^ 2)
        ∂(mppCompensator T Z P ω) ∂P =
      ∫⁻ ω, Φ (mppHist T Z n ω, mppNext T Z n ω) ∂P := by
    have key := lintegral_mppCounting_eq_lintegral_mppCompensator_of_predictable (P := P) hT hZ
      (ae_of_all _ hinc) hHm
    simp only [hsec] at key
    rw [← key]
    refine lintegral_congr fun ω => ?_
    set V : ℝ≥0∞ × E → ℝ := fun q => g (mppHist T Z n ω, q) - mppTailMean T Z P n g ω q.1
      with hVdef
    have hVm : Measurable V := measurable_mppStratumIntegrand_section n hg ω
    have hsq : (fun q : ℝ≥0∞ × E =>
        ENNReal.ofReal (mppStratumIntegrand T Z P n g ((q.1, ω), q.2) ^ 2)) =
        (Ioc (T n ω) (T (n + 1) ω) ×ˢ univ).indicator (fun q => ENNReal.ofReal (V q ^ 2)) := by
      funext q
      rw [show mppStratumIntegrand T Z P n g ((q.1, ω), q.2) =
          (fun q : ℝ≥0∞ × E => mppStratumIntegrand T Z P n g ((q.1, ω), q.2)) q from rfl,
        mppStratumIntegrand_eq_indicator]
      by_cases hq : q ∈ Ioc (T n ω) (T (n + 1) ω) ×ˢ (univ : Set E)
      · rw [indicator_of_mem hq, indicator_of_mem hq]
      · rw [indicator_of_notMem hq, indicator_of_notMem hq]
        simp
    have hS : MeasurableSet (Iic t ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
    have hVsq : Measurable fun q => ENNReal.ofReal (V q ^ 2) :=
      ENNReal.measurable_ofReal.comp (hVm.pow_const 2)
    rw [hsq, ← lintegral_indicator hS, indicator_indicator, inter_comm, ← indicator_indicator,
      lintegral_mppCounting_indicator_Ioc (hinc ω) n (hVsq.indicator hS)]
    by_cases h1 : T (n + 1) ω ≤ t
    · have hfin : T (n + 1) ω < ⊤ := lt_top_iff_ne_top.2 (ne_top_of_le_ne_top ht h1)
      have hlt : T n ω < T (n + 1) ω := (hinc ω n).resolve_right hfin.ne
      rw [indicator_of_mem (show mppNext T Z n ω ∈ (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E)) from
          ⟨hfin, trivial⟩), indicator_of_mem (show mppNext T Z n ω ∈ Iic t ×ˢ (univ : Set E)
          from ⟨h1, trivial⟩), hΦdef, indicator_of_mem (show (mppHist T Z n ω, mppNext T Z n ω)
          ∈ {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) | c x.1 < x.2.1 ∧ x.2.1 ≤ t} from
          ⟨hlt, h1⟩)]
      rfl
    · rw [hΦdef, indicator_of_notMem (show (mppHist T Z n ω, mppNext T Z n ω)
          ∉ {x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) | c x.1 < x.2.1 ∧ x.2.1 ≤ t} from
          fun h => h1 h.2)]
      by_cases hfin : mppNext T Z n ω ∈ (Iio ⊤ ×ˢ univ : Set (ℝ≥0∞ × E))
      · rw [indicator_of_mem hfin, indicator_of_notMem
          (fun (h : mppNext T Z n ω ∈ Iic t ×ˢ (univ : Set E)) => h1 h.1)]
      · rw [indicator_of_notMem hfin]
  rw [hL, hR, lintegral_mppHist_mppNext_eq hT hZ n hΛ, lintegral_mppHist_mppNext_eq hT hZ n hΦ]
  -- the one-point isometry, conditionally on the history
  refine lintegral_congr_ae ?_
  have hg2 : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => g x ^ 2 :=
    hg.pow_const 2
  filter_upwards [hatom, hsurv, ae_integrable_condDistrib_mppNext hT hZ n hg hgi,
    ae_integrable_condDistrib_mppNext hT hZ n hg2 hgi2] with ω hω hS hi hi2
  set y := mppHist T Z n ω with hy
  by_cases hct : c y ≤ t
  · have hS' := hS hct
    have e1 : ∫⁻ q, Λ (y, q) ∂(κ y) = ∫⁻ u in Ioi (c y) ×ˢ univ, ENNReal.ofReal
        (((if u.1 ≤ t then g (y, u) else markedTailMean (κ y) (fun q => g (y, q)) t) -
          markedTailMean (κ y) (fun q => g (y, q)) (c y)) ^ 2) ∂(κ y) := by
      rw [← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
      refine lintegral_congr fun u => ?_
      by_cases hu : c y < u.1
      · rw [hΛdef, indicator_of_mem (show (y, u) ∈ {x : (Fin (n + 1) → ℝ≥0∞ × E) ×
          (ℝ≥0∞ × E) | c x.1 ≤ t ∧ c x.1 < x.2.1} from ⟨hct, hu⟩),
          indicator_of_mem (show u ∈ Ioi (c y) ×ˢ (univ : Set E) from ⟨hu, trivial⟩)]
      · rw [hΛdef, indicator_of_notMem (show (y, u) ∉ {x : (Fin (n + 1) → ℝ≥0∞ × E) ×
          (ℝ≥0∞ × E) | c x.1 ≤ t ∧ c x.1 < x.2.1} from fun h => hu h.2),
          indicator_of_notMem (show u ∉ Ioi (c y) ×ˢ (univ : Set E) from fun h => hu h.1)]
    have e2 : ∫⁻ q, Φ (y, q) ∂(κ y) = ∫⁻ q in Ioc (c y) t ×ˢ univ, ENNReal.ofReal
        ((g (y, q) - markedTailMean (κ y) (fun q => g (y, q)) q.1) ^ 2) ∂(κ y) := by
      rw [← lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
      refine lintegral_congr fun u => ?_
      by_cases hu : c y < u.1 ∧ u.1 ≤ t
      · rw [hΦdef, indicator_of_mem (show (y, u) ∈ {x : (Fin (n + 1) → ℝ≥0∞ × E) ×
          (ℝ≥0∞ × E) | c x.1 < x.2.1 ∧ x.2.1 ≤ t} from hu),
          indicator_of_mem (show u ∈ Ioc (c y) t ×ˢ (univ : Set E) from ⟨hu, trivial⟩)]
      · rw [hΦdef, indicator_of_notMem (show (y, u) ∉ {x : (Fin (n + 1) → ℝ≥0∞ × E) ×
          (ℝ≥0∞ × E) | c x.1 < x.2.1 ∧ x.2.1 ≤ t} from hu),
          indicator_of_notMem (show u ∉ Ioc (c y) t ×ˢ (univ : Set E) from fun h => hu h.1)]
    rw [e1, e2]
    exact setLIntegral_ofReal_sq_sub_markedTailMean_eq hω (hg.comp measurable_prodMk_left) hi hi2
      hct ht hS'
  · have e1 : ∀ q, Λ (y, q) = 0 := fun q =>
      indicator_of_notMem (by rintro ⟨h1, -⟩; exact hct h1) _
    have e2 : ∀ q, Φ (y, q) = 0 := fun q =>
      indicator_of_notMem (by rintro ⟨h1, h2⟩; exact hct (h1.le.trans h2)) _
    simp only [e1, e2]

end Stratum

end ProbabilityTheory.MarkedPointProcess
