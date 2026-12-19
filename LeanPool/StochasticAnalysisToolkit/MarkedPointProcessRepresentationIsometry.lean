/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationSquare
public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessRepresentationLocal

/-!
# Martingale representation for marked point processes: the isometry

Let `(Tₙ, Zₙ)` be a marked point process on `[0, ∞] × E` with history `Yₙ`, counting measure `ξ`,
compensator `ν` and natural filtration `(F_t)`, and assume that the conditional laws
`Gₙ(Yₙ) = Law(Tₙ₊₁, Zₙ₊₁ | Yₙ)` have no atoms at finite times. This file proves the **isometry**
of the martingale representation `E[h | F_t] = E[h | Y₀] + ∫_{[0, t] × E} W d(ξ - ν)` on
`{T₀ ≤ t}`: for `t < ∞`,
`E[(∫_{[0, t] × E} W d(ξ - ν))²] = E ∫_{[0, t] × E} W² dν`, and the same quantity is
`E[1_{T₀ ≤ t} (E[h | F_t] - E[h | Y₀])²]`.

Jacod (1975, Theorem 5.4) gives the marked point process martingale representation, and
Chou–Meyer (1975, Propositions 2 and 4) give the unmarked representations. The square-norm
identity is the compensated-integral isometry of Boel–Varaiya–Wong (1975, Lemma 3.3,
equation (3.4)), applied to the time-truncated integrand. The proof here derives it on each
stratum and then sums the orthogonal increments.

The one-point isometry of `MarkedPointProcessRepresentationSquare` is first freed of the
hypothesis `S(t) > 0` (`S(s) = G((s, ∞] × E)`): with the Cauchy–Schwarz bound
`S(s) m(s)² ≤ ∫_{(s, ∞] × E} h² dG`, the stopped one-point martingale has mean zero and second
moment at most `∫ h²`, and the identity extends to all `t` by letting `t` increase to the first
zero of `S`. Conditioning on `Yₙ` gives the isometry on each stratum without any survival
hypothesis. Different strata are orthogonal in `L²(P)` (the later increment has conditional mean
zero given the earlier history), so the isometry holds for any finite sum of strata
(`T_{N+1}`-stopped integrals). Without explosion (`Tₙ → ∞`) the strata sum up to the whole
integral: for bounded `h` by dominated convergence, and for square-integrable `h` by an `L²`
argument on orthogonal partial sums (Fatou's lemma and the conditional Jensen inequality).

## Main results

* `measure_Ioi_prod_mul_markedTailMean_sq_le`: `S(s) m(s)² ≤ ∫_{(s, ∞] × E} h² dG`.
* `setLIntegral_ofReal_sq_sub_markedTailMean_eq'`: the one-point isometry without `S(t) > 0`.
* `lintegral_sq_mppCompensatedIntegral_mppStratumIntegrand'`: the isometry on one stratum without
  the survival hypothesis.
* `integral_mul_mppCompensatedIntegral_mppStratumIntegrand_eq_zero`: orthogonality of strata.
* `lintegral_sq_sum_mppCompensatedIntegral_mppStratumIntegrand`: the isometry for a finite sum
  of strata.
* `exists_condExp_mppRepresentation_isometry`: **the isometry for bounded `h`**, with
  `|W| ≤ 2C`.
* `exists_martingale_mppRepresentation_isometry`: the same for a bounded martingale started at
  `T₀ = 0`: `E[(M_t - M_0)²] = E ∫_{[0, t] × E} W² dν`.
* `exists_condExp_mppRepresentation_isometry_of_memLp`: **the isometry for square-integrable
  `h`**.

Not treated: explosive processes (`Tₙ ↛ ∞`), time atoms of the conditional laws, and local
martingales localised by the `Tₙ`.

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

/-- **Cauchy–Schwarz for the tail mean**: `G((s, ∞] × E) m(s)² ≤ ∫_{(s, ∞] × E} h² dG`. -/
theorem measure_Ioi_prod_mul_markedTailMean_sq_le {h : ℝ≥0∞ × E → ℝ} (hh : Integrable h G)
    (hh2 : Integrable (fun q => h q ^ 2) G) (s : ℝ≥0∞) :
    (G (Ioi s ×ˢ univ)).toReal * markedTailMean G h s ^ 2 ≤
      ∫ q in Ioi s ×ˢ univ, h q ^ 2 ∂G := by
  set m := markedTailMean G h s with hm
  set A : Set (ℝ≥0∞ × E) := Ioi s ×ˢ univ with hA
  have hφ : ∫ q in A, h q ∂G = m * (G A).toReal := (markedTailMean_mul_toReal G h s).symm
  have h0 : 0 ≤ ∫ q in A, (h q - m) ^ 2 ∂G := setIntegral_nonneg_of_ae
    (ae_of_all _ fun _ => sq_nonneg _)
  have i1 : IntegrableOn (fun q => h q ^ 2 - 2 * m * h q) A G :=
    hh2.integrableOn.sub (hh.integrableOn.const_mul (2 * m))
  have e : ∫ q in A, (h q - m) ^ 2 ∂G =
      ∫ q in A, h q ^ 2 ∂G - 2 * m * ∫ q in A, h q ∂G + m ^ 2 * (G A).toReal := by
    rw [integral_congr_ae (g := fun q => (h q ^ 2 - 2 * m * h q) + m ^ 2)
        (ae_of_all _ fun q => by ring),
      integral_add i1 (integrable_const _),
      integral_sub hh2.integrableOn (hh.integrableOn.const_mul _), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm (m ^ 2)]
  rw [e, hφ] at h0
  nlinarith

/-- **The one-point martingale has mean zero**: for `c ≤ t` and `h` integrable,
`∫_{(c, ∞] × E} (M_t - m(c)) dG = 0`, where `M_t = h` on `{T ≤ t}` and `m(t)` otherwise. -/
theorem setIntegral_stopped_sub_markedTailMean_eq_zero {h : ℝ≥0∞ × E → ℝ} (hh : Integrable h G)
    {c t : ℝ≥0∞} (hct : c ≤ t) :
    ∫ u in Ioi c ×ˢ univ,
      ((if u.1 ≤ t then h u else markedTailMean G h t) - markedTailMean G h c) ∂G = 0 := by
  set m := markedTailMean G h with hmdef
  set A : Set (ℝ≥0∞ × E) := Ioc c t ×ˢ univ with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hI : MeasurableSet (Ioi t ×ˢ (univ : Set E)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hunion : (Ioi c ×ˢ univ : Set (ℝ≥0∞ × E)) = A ∪ Ioi t ×ˢ univ := by
    rw [hAdef, ← union_prod, Ioc_union_Ioi_eq_Ioi hct]
  have hdisj : Disjoint A (Ioi t ×ˢ (univ : Set E)) :=
    Ioc_disjoint_Ioi_same.set_prod_left _ _
  have hi1 : IntegrableOn (fun u => (if u.1 ≤ t then h u else m t) - m c) A G :=
    (hh.integrableOn.sub (integrable_const (m c)).integrableOn).congr_fun
      (fun q hq => by rw [ite_eq_left hq.1.2]; rfl) hA
  have hi2 : IntegrableOn (fun u => (if u.1 ≤ t then h u else m t) - m c) (Ioi t ×ˢ univ) G :=
    (integrable_const (m t - m c)).integrableOn.congr_fun
      (fun q hq => by beta_reduce; rw [ite_eq_right (not_le.2 hq.1)]) hI
  have e1 : ∫ u in A, ((if u.1 ≤ t then h u else m t) - m c) ∂G =
      ∫ u in A, h u ∂G - m c * (G A).toReal := by
    rw [setIntegral_congr_fun hA (g := fun u => h u - m c)
      (fun q hq => by beta_reduce; rw [ite_eq_left hq.1.2]),
      integral_sub hh.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
      Measure.real, mul_comm]
  have e2 : ∫ u in Ioi t ×ˢ univ, ((if u.1 ≤ t then h u else m t) - m c) ∂G =
      (G (Ioi t ×ˢ univ)).toReal * (m t - m c) := by
    rw [setIntegral_congr_fun hI (g := fun _ => m t - m c)
      (fun q hq => by beta_reduce; rw [ite_eq_right (not_le.2 hq.1)]), setIntegral_const,
      smul_eq_mul, Measure.real]
  have eh : ∫ q in Ioi c ×ˢ univ, h q ∂G = ∫ q in A, h q ∂G + ∫ q in Ioi t ×ˢ univ, h q ∂G := by
    rw [hunion, setIntegral_union hdisj hI hh.integrableOn hh.integrableOn]
  have eS : (G (Ioi c ×ˢ univ)).toReal = (G A).toReal + (G (Ioi t ×ˢ univ)).toReal := by
    rw [hunion, measure_union hdisj hI, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
  have hφt := markedTailMean_mul_toReal G h t
  have hφc := markedTailMean_mul_toReal G h c
  rw [hunion, setIntegral_union hdisj hI hi1 hi2, e1, e2]
  rw [← hmdef] at hφt hφc
  have hAh : ∫ q in A, h q ∂G = m c * (G (Ioi c ×ˢ univ)).toReal -
      m t * (G (Ioi t ×ˢ univ)).toReal := by linarith
  rw [hAh, eS]
  ring

/-- **Second moment of the one-point martingale**: for `c ≤ t`,
`∫_{(c, ∞] × E} (M_t - m(c))² dG ≤ ∫_{(c, ∞] × E} h² dG`. -/
theorem setIntegral_sq_stopped_sub_markedTailMean_le {h : ℝ≥0∞ × E → ℝ} (hh : Integrable h G)
    (hh2 : Integrable (fun q => h q ^ 2) G) {c t : ℝ≥0∞} (hct : c ≤ t) :
    ∫ u in Ioi c ×ˢ univ,
        ((if u.1 ≤ t then h u else markedTailMean G h t) - markedTailMean G h c) ^ 2 ∂G ≤
      ∫ q in Ioi c ×ˢ univ, h q ^ 2 ∂G := by
  set m := markedTailMean G h with hmdef
  set M : ℝ≥0∞ × E → ℝ := fun u => if u.1 ≤ t then h u else m t with hMdef
  set A : Set (ℝ≥0∞ × E) := Ioc c t ×ˢ univ with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hI : MeasurableSet (Ioi t ×ˢ (univ : Set E)) := measurableSet_Ioi.prod MeasurableSet.univ
  have hunion : (Ioi c ×ˢ univ : Set (ℝ≥0∞ × E)) = A ∪ Ioi t ×ˢ univ := by
    rw [hAdef, ← union_prod, Ioc_union_Ioi_eq_Ioi hct]
  have hdisj : Disjoint A (Ioi t ×ˢ (univ : Set E)) :=
    Ioc_disjoint_Ioi_same.set_prod_left _ _
  have hMA : ∀ u ∈ A, M u = h u := fun u hu => ite_eq_left hu.1.2
  have hMI : ∀ u ∈ Ioi t ×ˢ (univ : Set E), M u = m t := fun u hu => ite_eq_right (not_le.2 hu.1)
  have hMi : IntegrableOn M (Ioi c ×ˢ univ) G := by
    rw [hunion]
    exact (hh.integrableOn.congr_fun (fun u hu => (hMA u hu).symm) hA).union
      ((integrable_const (m t)).integrableOn.congr_fun (fun u hu => (hMI u hu).symm) hI)
  have hM2i : IntegrableOn (fun u => M u ^ 2) (Ioi c ×ˢ univ) G := by
    rw [hunion]
    exact (hh2.integrableOn.congr_fun (fun u hu => by rw [hMA u hu]) hA).union
      ((integrable_const (m t ^ 2)).integrableOn.congr_fun (fun u hu => by rw [hMI u hu]) hI)
  -- `∫ M = m(c) S(c)`
  have hmean := setIntegral_stopped_sub_markedTailMean_eq_zero hh hct
  rw [← hmdef] at hmean
  change ∫ u in Ioi c ×ˢ univ, (M u - m c) ∂G = 0 at hmean
  rw [integral_sub hMi (integrable_const _), setIntegral_const, smul_eq_mul, Measure.real]
    at hmean
  -- expansion of the square
  have i1 : IntegrableOn (fun u => M u ^ 2 - 2 * m c * M u) (Ioi c ×ˢ univ) G :=
    hM2i.sub (hMi.const_mul (2 * m c))
  have e : ∫ u in Ioi c ×ˢ univ, (M u - m c) ^ 2 ∂G =
      ∫ u in Ioi c ×ˢ univ, M u ^ 2 ∂G - 2 * m c * ∫ u in Ioi c ×ˢ univ, M u ∂G +
        m c ^ 2 * (G (Ioi c ×ˢ univ)).toReal := by
    rw [integral_congr_ae (g := fun u => (M u ^ 2 - 2 * m c * M u) + m c ^ 2)
        (ae_of_all _ fun q => by ring),
      integral_add (f := fun u => M u ^ 2 - 2 * m c * M u) (g := fun _ => m c ^ 2)
        i1 (integrable_const _),
      integral_sub (f := fun u => M u ^ 2) (g := fun u => 2 * m c * M u) hM2i
        (hMi.const_mul _), integral_const_mul, integral_const, smul_eq_mul,
      Measure.real, Measure.restrict_apply_univ, mul_comm (m c ^ 2)]
  -- `∫ M² ≤ ∫ h²`
  have hM2 : ∫ u in Ioi c ×ˢ univ, M u ^ 2 ∂G ≤ ∫ q in Ioi c ×ˢ univ, h q ^ 2 ∂G := by
    rw [hunion, setIntegral_union hdisj hI (hM2i.mono_set (hunion ▸ subset_union_left))
      (hM2i.mono_set (hunion ▸ subset_union_right)),
      setIntegral_union hdisj hI hh2.integrableOn hh2.integrableOn,
      setIntegral_congr_fun hA (g := fun u => h u ^ 2) (fun u hu => by rw [hMA u hu]),
      setIntegral_congr_fun hI (g := fun _ => m t ^ 2) (fun u hu => by rw [hMI u hu]),
      setIntegral_const, smul_eq_mul, Measure.real]
    have := measure_Ioi_prod_mul_markedTailMean_sq_le hh hh2 t
    rw [← hmdef] at this
    linarith
  have hSc : 0 ≤ (G (Ioi c ×ˢ univ)).toReal := ENNReal.toReal_nonneg
  change ∫ u in Ioi c ×ˢ univ, (M u - m c) ^ 2 ∂G ≤ _
  have hmc : ∫ u in Ioi c ×ˢ univ, M u ∂G = m c * (G (Ioi c ×ˢ univ)).toReal := by linarith
  rw [e, hmc]
  nlinarith [mul_nonneg (sq_nonneg (m c)) hSc]

/-- **The one-point isometry, without positive survival**. Let `G` be a finite measure on `[0, ∞] × E` without atoms at finite times, `h` measurable with `h` and
`h²` `G`-integrable, `m` its tail mean and `M_t = h(T, Z)` if `T ≤ t`, `M_t = m(t)` otherwise.
For all `c ≤ t < ∞`,
`∫_{(c, ∞] × E} (M_t - m(c))² dG = ∫_{(c, t] × E} (h(s, z) - m(s))² G(ds, dz)` (lower integrals).
When `G((t, ∞] × E) = 0`, this follows from the case of positive survival
(`setLIntegral_ofReal_sq_sub_markedTailMean_eq`) at times `u ↑ s₀ = inf {s : G((s, ∞] × E) = 0}`:
the remainder `G((u, ∞] × E) (m(u) - m(c))²` tends to `0` because
`G((u, ∞] × E) m(u)² ≤ ∫_{(u, ∞] × E} h² dG`. -/
theorem setLIntegral_ofReal_sq_sub_markedTailMean_eq' (hatom : ∀ t ≠ ⊤, G ({t} ×ˢ univ) = 0)
    {h : ℝ≥0∞ × E → ℝ} (hhm : Measurable h) (hh : Integrable h G)
    (hh2 : Integrable (fun q => h q ^ 2) G) {c t : ℝ≥0∞} (hct : c ≤ t) (ht : t ≠ ⊤) :
    ∫⁻ u in Ioi c ×ˢ univ, ENNReal.ofReal
        (((if u.1 ≤ t then h u else markedTailMean G h t) - markedTailMean G h c) ^ 2) ∂G =
      ∫⁻ q in Ioc c t ×ˢ univ, ENNReal.ofReal ((h q - markedTailMean G h q.1) ^ 2) ∂G := by
  by_cases hS : G (Ioi t ×ˢ univ) ≠ 0
  · exact setLIntegral_ofReal_sq_sub_markedTailMean_eq hatom hhm hh hh2 hct ht hS
  rw [not_ne_iff] at hS
  set m := markedTailMean G h with hmdef
  by_cases hSc : G (Ioi c ×ˢ univ) = 0
  · rw [setLIntegral_measure_zero _ _ hSc, setLIntegral_measure_zero _ _
      (measure_mono_null (prod_mono Ioc_subset_Ioi_self subset_rfl) hSc)]
  have hanti : ∀ a b : ℝ≥0∞, a ≤ b → G (Ioi a ×ˢ univ) = 0 → G (Ioi b ×ˢ univ) = 0 :=
    fun a b hab h0 => measure_mono_null (prod_mono (Ioi_subset_Ioi hab) subset_rfl) h0
  set s₀ := sInf {s : ℝ≥0∞ | G (Ioi s ×ˢ univ) = 0} with hs₀def
  have hs₀t : s₀ ≤ t := sInf_le hS
  have hs₀top : s₀ ≠ ⊤ := ne_top_of_le_ne_top ht hs₀t
  have hS₀ : G (Ioi s₀ ×ˢ univ) = 0 := by
    obtain ⟨v, -, hv_mem, hv_lim⟩ := exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.2 hs₀top)
    have hU : (Ioi s₀ ×ˢ univ : Set (ℝ≥0∞ × E)) = ⋃ j, Ioi (v j) ×ˢ univ := by
      ext q
      simp only [mem_iUnion, mem_prod, mem_Ioi, mem_univ, and_true]
      constructor
      · intro hq
        exact (hv_lim.eventually (gt_mem_nhds hq)).exists
      · rintro ⟨j, hj⟩
        exact (hv_mem j).1.trans hj
    rw [hU]
    refine measure_iUnion_null fun j => ?_
    obtain ⟨a, ha, hav⟩ := sInf_lt_iff.1 (hv_mem j).1
    exact hanti a (v j) hav.le ha
  have hcs : c < s₀ := by
    by_contra hle
    exact hSc (hanti _ _ (not_lt.1 hle) hS₀)
  have hpos : ∀ s, s < s₀ → G (Ioi s ×ˢ univ) ≠ 0 := fun s hs h0 =>
    absurd hs (not_lt.2 (sInf_le h0))
  have hnull : G (Ici s₀ ×ˢ univ) = 0 := by
    rw [measure_Ici_prod_eq_Ioi_prod hatom hs₀top]
    exact hS₀
  obtain ⟨u, hu_mono, hu_mem, hu_lim⟩ := exists_seq_strictMono_tendsto' hcs
  have hUnion : (⋃ j, Ioc c (u j) ×ˢ (univ : Set E)) = Ioo c s₀ ×ˢ univ := by
    ext q
    simp only [mem_iUnion, mem_prod, mem_Ioc, mem_Ioo, mem_univ, and_true]
    constructor
    · rintro ⟨j, h1, h2⟩
      exact ⟨h1, h2.trans_lt (hu_mem j).2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj⟩ := (hu_lim.eventually_const_lt h2).exists
      exact ⟨j, h1, hj.le⟩
  have hInter : (⋂ j, Ioi (u j) ×ˢ (univ : Set E)) = Ici s₀ ×ˢ univ := by
    ext q
    simp only [mem_iInter, mem_prod, mem_Ioi, mem_Ici, mem_univ, and_true]
    constructor
    · intro hq
      exact le_of_tendsto' hu_lim fun j => (hq j).le
    · intro hq j
      exact (hu_mem j).2.trans_le hq
  set f0 : ℝ≥0∞ × E → ℝ≥0∞ := fun q => ENNReal.ofReal ((h q - m c) ^ 2) with hf0
  set r : ℝ≥0∞ × E → ℝ≥0∞ := fun q => ENNReal.ofReal ((h q - m q.1) ^ 2) with hr
  have hIoi : ∀ a : ℝ≥0∞, MeasurableSet (Ioi a ×ˢ (univ : Set E)) := fun a =>
    measurableSet_Ioi.prod MeasurableSet.univ
  -- the identity at the times `u j`
  have hj : ∀ j, ∫⁻ q in Ioc c (u j) ×ˢ univ, f0 q ∂G +
      ENNReal.ofReal ((m (u j) - m c) ^ 2 * (G (Ioi (u j) ×ˢ univ)).toReal) =
      ∫⁻ q in Ioc c (u j) ×ˢ univ, r q ∂G := by
    intro j
    have hcu : c ≤ u j := (hu_mem j).1.le
    have hut : u j ≠ ⊤ := ne_top_of_lt (hu_mem j).2
    rw [← setLIntegral_ofReal_sq_sub_markedTailMean_eq hatom hhm hh hh2 hcu hut
      (hpos _ (hu_mem j).2), ← Ioc_union_Ioi_eq_Ioi hcu, union_prod,
      lintegral_union (hIoi _) (Ioc_disjoint_Ioi_same.set_prod_left _ _)]
    congr 1
    · exact setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ)
        fun q hq => by rw [ite_eq_left hq.1.2]
    · rw [setLIntegral_congr_fun (hIoi _) (g := fun _ => ENNReal.ofReal ((m (u j) - m c) ^ 2))
        fun q hq => by rw [ite_eq_right (not_le.2 hq.1)], setLIntegral_const,
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- the limits
  have hmono : Monotone fun j => Ioc c (u j) ×ˢ (univ : Set E) := fun i j hij =>
    prod_mono (Ioc_subset_Ioc_right (hu_mono.monotone hij)) subset_rfl
  have hT1 : Tendsto (fun j => ∫⁻ q in Ioc c (u j) ×ˢ univ, f0 q ∂G) atTop
      (𝓝 (∫⁻ q in Ioo c s₀ ×ˢ univ, f0 q ∂G)) := by
    have := tendsto_measure_iUnion_atTop (μ := G.withDensity f0) hmono
    rw [hUnion] at this
    simpa only [Function.comp_def, withDensity_apply _ (measurableSet_Ioc.prod MeasurableSet.univ),
      withDensity_apply _ (measurableSet_Ioo.prod MeasurableSet.univ)] using this
  have hT2 : Tendsto (fun j => ∫⁻ q in Ioc c (u j) ×ˢ univ, r q ∂G) atTop
      (𝓝 (∫⁻ q in Ioo c s₀ ×ˢ univ, r q ∂G)) := by
    have := tendsto_measure_iUnion_atTop (μ := G.withDensity r) hmono
    rw [hUnion] at this
    simpa only [Function.comp_def, withDensity_apply _ (measurableSet_Ioc.prod MeasurableSet.univ),
      withDensity_apply _ (measurableSet_Ioo.prod MeasurableSet.univ)] using this
  have hanti' : Antitone fun j => Ioi (u j) ×ˢ (univ : Set E) := fun i j hij =>
    prod_mono (Ioi_subset_Ioi (hu_mono.monotone hij)) subset_rfl
  have hT3 : Tendsto (fun j => ENNReal.ofReal ((m (u j) - m c) ^ 2 *
      (G (Ioi (u j) ×ˢ univ)).toReal)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hA1 : Tendsto (fun j => ∫ q in Ioi (u j) ×ˢ univ, h q ^ 2 ∂G) atTop (𝓝 0) := by
      have := tendsto_setIntegral_of_antitone (μ := G) (f := fun q => h q ^ 2)
        (fun j => hIoi (u j)) hanti' ⟨0, hh2.integrableOn⟩
      rwa [hInter, Measure.restrict_eq_zero.2 hnull, integral_zero_measure] at this
    have hA2 : Tendsto (fun j => (G (Ioi (u j) ×ˢ univ)).toReal) atTop (𝓝 0) := by
      have := tendsto_measure_iInter_atTop (μ := G) (fun j => (hIoi (u j)).nullMeasurableSet)
        hanti' ⟨0, measure_ne_top _ _⟩
      rw [hInter, hnull] at this
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
      rw [ENNReal.toReal_zero] at h3
      exact h3
    have hup := (hA1.const_mul 2).add (hA2.const_mul (2 * m c ^ 2))
    simp only [mul_zero, add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun j => ?_)
      (fun j => ?_)
    · exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    · have hcs' := measure_Ioi_prod_mul_markedTailMean_sq_le hh hh2 (u j)
      have hS0 : 0 ≤ (G (Ioi (u j) ×ˢ univ)).toReal := ENNReal.toReal_nonneg
      rw [← hmdef] at hcs'
      nlinarith [mul_nonneg hS0 (sq_nonneg (m (u j) + m c))]
  have hL := hT1.add hT3
  rw [add_zero] at hL
  have hlim := tendsto_nhds_unique (hL.congr hj) hT2
  -- back to `t`
  have hnull' : ∀ B ⊆ Ici s₀ ×ˢ (univ : Set E), G B = 0 := fun B hB =>
    measure_mono_null hB hnull
  have e1 : (Ioi c ×ˢ univ : Set (ℝ≥0∞ × E)) =ᵐ[G] Ioo c s₀ ×ˢ univ := by
    refine ae_eq_set.2 ⟨hnull' _ fun q hq => ⟨not_lt.1 fun h => hq.2 ⟨⟨hq.1.1, h⟩, trivial⟩,
      trivial⟩, measure_mono_null (fun q hq => (hq.2 ⟨hq.1.1.1, trivial⟩).elim) measure_empty⟩
  have e2 : (Ioc c t ×ˢ univ : Set (ℝ≥0∞ × E)) =ᵐ[G] Ioo c s₀ ×ˢ univ := by
    refine ae_eq_set.2 ⟨hnull' _ fun q hq => ⟨not_lt.1 fun h => hq.2 ⟨⟨hq.1.1.1, h⟩, trivial⟩,
      trivial⟩, measure_mono_null (fun q hq => (hq.2 ⟨⟨hq.1.1.1, (hq.1.1.2.trans_le hs₀t).le⟩,
      trivial⟩).elim) measure_empty⟩
  rw [setLIntegral_congr e1, setLIntegral_congr e2,
    setLIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ)
      (g := f0) fun q hq => by rw [ite_eq_left (hq.1.2.le.trans hs₀t)]]
  exact hlim

end OnePoint

/-! ### One stratum of a marked point process -/

section Stratum

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

variable (T Z P) in
/-- The increment on `[0, t]` of the one-point martingale of the `n`-th stratum, as a function of
the history `y = Yₙ` and the next point `q = (Tₙ₊₁, Zₙ₊₁)`: with `c = Tₙ` the last time of `y`,
`m` the tail mean of `g(y, ·)` under `Gₙ(y)`, it is
`1{c ≤ t, c < q₁} ((g(y, q) if q₁ ≤ t, m(t) otherwise) - m(c))`. -/
noncomputable def mppStratumIncrement (n : ℕ)
    (g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ) (t : ℝ≥0∞)
    (x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E)) : ℝ :=
  if (x.1 (Fin.last n)).1 ≤ t ∧ (x.1 (Fin.last n)).1 < x.2.1 then
    (if x.2.1 ≤ t then g x else
      markedTailMean (condDistrib (mppNext T Z n) (mppHist T Z n) P x.1) (fun q => g (x.1, q)) t) -
      markedTailMean (condDistrib (mppNext T Z n) (mppHist T Z n) P x.1) (fun q => g (x.1, q))
        (x.1 (Fin.last n)).1
  else 0

theorem measurable_mppStratumIncrement (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g) (t : ℝ≥0∞) :
    Measurable (mppStratumIncrement T Z P n g t) := by
  set κ := condDistrib (mppNext T Z n) (mppHist T Z n) P with hκ
  have hmY := measurable_markedTailMean_kernel_uncurry κ hg
  have hcm : Measurable fun y : Fin (n + 1) → ℝ≥0∞ × E => (y (Fin.last n)).1 :=
    measurable_fst.comp (measurable_pi_apply _)
  refine Measurable.ite ((measurableSet_le (hcm.comp measurable_fst) measurable_const).inter
    (measurableSet_lt (hcm.comp measurable_fst) (measurable_fst.comp measurable_snd)))
    (Measurable.sub ?_ (hmY.comp (measurable_fst.prodMk (hcm.comp measurable_fst))))
    measurable_const
  exact Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
    hg (hmY.comp (measurable_fst.prodMk measurable_const))

/-- **The stratum integral as a function of the history and the next point.** Almost surely,
`∫_{[0, t] × E} Wₙ d(ξ - ν) = mppStratumIncrement n g t (Yₙ, (Tₙ₊₁, Zₙ₊₁))`. -/
theorem ae_mppCompensatedIntegral_mppStratumIntegrand_eq (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P)
    (hatom : ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ∀ᵐ ω ∂P, mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω =
      mppStratumIncrement T Z P n g t (mppHist T Z n ω, mppNext T Z n ω) := by
  filter_upwards [ae_mppStratum_representation_of_integrable hT hZ hinc n hg hgi hatom]
    with ω hrep
  have hc : (mppHist T Z n ω (Fin.last n)).1 = T n ω := rfl
  have hq : (mppNext T Z n ω).1 = T (n + 1) ω := rfl
  rw [mppStratumIncrement]
  simp only [hc, hq]
  by_cases hnt : T n ω ≤ t
  · have hlt : T n ω < T (n + 1) ω := (hinc ω n).elim id fun h => h ▸
      lt_top_iff_ne_top.2 (ne_top_of_le_ne_top ht hnt)
    rw [ite_eq_left ⟨hnt, hlt⟩]
    have := hrep t hnt ht
    simp only [mppTailMean] at this
    linarith
  · rw [ite_eq_right fun h => hnt h.1,
      mppCompensatedIntegral_mppStratumIntegrand_of_lt n g (not_le.1 hnt)]

/-- **The stratum increment has conditional mean zero**: for almost every history `y`,
`∫ mppStratumIncrement n g t (y, q) Gₙ(y; dq) = 0`. -/
theorem ae_integral_mppStratumIncrement_eq_zero (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (n : ℕ)
    {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P) (t : ℝ≥0∞) :
    ∀ᵐ y ∂(P.map (mppHist T Z n)), ∫ q, mppStratumIncrement T Z P n g t (y, q)
      ∂(condDistrib (mppNext T Z n) (mppHist T Z n) P y) = 0 := by
  filter_upwards [((Measure.integrable_compProd_iff hg.aestronglyMeasurable).1
    (integrable_compProd_condDistrib_mppNext hT hZ n hg hgi)).1] with y hy
  set κ := condDistrib (mppNext T Z n) (mppHist T Z n) P with hκ
  by_cases hct : (y (Fin.last n)).1 ≤ t
  · have e : (fun q => mppStratumIncrement T Z P n g t (y, q)) =
        (Ioi (y (Fin.last n)).1 ×ˢ univ).indicator fun q =>
          (if q.1 ≤ t then g (y, q) else markedTailMean (κ y) (fun q => g (y, q)) t) -
            markedTailMean (κ y) (fun q => g (y, q)) (y (Fin.last n)).1 := by
      funext q
      by_cases hq : (y (Fin.last n)).1 < q.1
      · rw [indicator_of_mem (show q ∈ Ioi (y (Fin.last n)).1 ×ˢ (univ : Set E) from
          ⟨hq, trivial⟩), mppStratumIncrement, ite_eq_left ⟨hct, hq⟩]
      · rw [indicator_of_notMem
          (fun (h : q ∈ Ioi (y (Fin.last n)).1 ×ˢ (univ : Set E)) => hq h.1),
          mppStratumIncrement, ite_eq_right fun h => hq h.2]
    rw [e, integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
    exact setIntegral_stopped_sub_markedTailMean_eq_zero hy hct
  · have e : (fun q => mppStratumIncrement T Z P n g t (y, q)) = fun _ => 0 := by
      funext q
      rw [mppStratumIncrement, ite_eq_right fun h => hct h.1]
    rw [e, integral_zero]

/-- **Second moment of a stratum integral**:
`E[(∫_{[0, t] × E} Wₙ d(ξ - ν))²] ≤ E[g(Yₙ, Tₙ₊₁, Zₙ₊₁)²]`. -/
theorem lintegral_sq_mppCompensatedIntegral_mppStratumIntegrand_le (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P)
    (hgi2 : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω) ^ 2) P)
    (hatom : ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal
        (mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω ^ 2) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (g (mppHist T Z n ω, mppNext T Z n ω) ^ 2) ∂P := by
  set κ := condDistrib (mppNext T Z n) (mppHist T Z n) P with hκ
  have hI := measurable_mppStratumIncrement (T := T) (Z := Z) (P := P) n hg t
  have hΛ : Measurable fun x => ENNReal.ofReal (mppStratumIncrement T Z P n g t x ^ 2) :=
    ENNReal.measurable_ofReal.comp (hI.pow_const 2)
  have hΦ : Measurable fun x => ENNReal.ofReal (g x ^ 2) :=
    ENNReal.measurable_ofReal.comp (hg.pow_const 2)
  rw [lintegral_congr_ae (by
      filter_upwards [ae_mppCompensatedIntegral_mppStratumIntegrand_eq hT hZ hinc n hg hgi hatom
        ht] with ω hω
      rw [hω]),
    lintegral_mppHist_mppNext_eq hT hZ n hΛ,
    lintegral_mppHist_mppNext_eq hT hZ n (F := fun x => ENNReal.ofReal (g x ^ 2)) hΦ]
  refine lintegral_mono_ae ?_
  have hg2 : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => g x ^ 2 :=
    hg.pow_const 2
  filter_upwards [ae_integrable_condDistrib_mppNext hT hZ n hg hgi,
    ae_integrable_condDistrib_mppNext hT hZ n hg2 hgi2] with ω hi hi2
  set y := mppHist T Z n ω with hy
  by_cases hct : (y (Fin.last n)).1 ≤ t
  · have e : (fun q => ENNReal.ofReal (mppStratumIncrement T Z P n g t (y, q) ^ 2)) =
        (Ioi (y (Fin.last n)).1 ×ˢ univ).indicator fun q => ENNReal.ofReal
          (((if q.1 ≤ t then g (y, q) else markedTailMean (κ y) (fun q => g (y, q)) t) -
            markedTailMean (κ y) (fun q => g (y, q)) (y (Fin.last n)).1) ^ 2) := by
      funext q
      by_cases hq : (y (Fin.last n)).1 < q.1
      · rw [indicator_of_mem (show q ∈ Ioi (y (Fin.last n)).1 ×ˢ (univ : Set E) from
          ⟨hq, trivial⟩), mppStratumIncrement, ite_eq_left ⟨hct, hq⟩]
      · rw [indicator_of_notMem
          (fun (h : q ∈ Ioi (y (Fin.last n)).1 ×ˢ (univ : Set E)) => hq h.1),
          mppStratumIncrement, ite_eq_right fun h => hq h.2]
        simp
    change ∫⁻ q, ENNReal.ofReal (mppStratumIncrement T Z P n g t (y, q) ^ 2) ∂(κ y) ≤ _
    rw [e, lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_sq_stopped_sub_markedTailMean hi hi2 hct)
        (ae_of_all _ fun _ => sq_nonneg _)]
    calc ENNReal.ofReal (∫ u in Ioi (y (Fin.last n)).1 ×ˢ univ,
          ((if u.1 ≤ t then g (y, u) else markedTailMean (κ y) (fun q => g (y, q)) t) -
            markedTailMean (κ y) (fun q => g (y, q)) (y (Fin.last n)).1) ^ 2 ∂(κ y))
        ≤ ENNReal.ofReal (∫ q in Ioi (y (Fin.last n)).1 ×ˢ univ, g (y, q) ^ 2 ∂(κ y)) :=
          ENNReal.ofReal_le_ofReal (setIntegral_sq_stopped_sub_markedTailMean_le hi hi2 hct)
      _ = ∫⁻ q in Ioi (y (Fin.last n)).1 ×ˢ univ, ENNReal.ofReal (g (y, q) ^ 2) ∂(κ y) :=
          ofReal_integral_eq_lintegral_ofReal hi2.integrableOn
            (ae_of_all _ fun _ => sq_nonneg _)
      _ ≤ ∫⁻ q, ENNReal.ofReal (g (y, q) ^ 2) ∂(κ y) := setLIntegral_le_lintegral _ _
  · have e : ∀ q, ENNReal.ofReal (mppStratumIncrement T Z P n g t (y, q) ^ 2) = 0 := fun q => by
      rw [mppStratumIncrement, ite_eq_right fun h => hct h.1]
      simp
    change ∫⁻ q, ENNReal.ofReal (mppStratumIncrement T Z P n g t (y, q) ^ 2) ∂(κ y) ≤ _
    simp only [e, lintegral_zero, zero_le]

/-- **Isometry on one stratum**. Let `(Tₙ, Zₙ)` be a marked point process with increasing points, `Gₙ(Yₙ)` the conditional law of the next point, without atoms at
finite times, `g` measurable with `g(Yₙ, Tₙ₊₁, Zₙ₊₁)` square integrable, and `Wₙ` the stratum
integrand of `g`. For every `t < ∞`,
`E[(∫_{[0, t] × E} Wₙ d(ξ - ν))²] = E ∫_{[0, t] × E} Wₙ² dν`. Unlike
`lintegral_sq_mppCompensatedIntegral_mppStratumIntegrand`, no positivity of the conditional
survival function at `t` is assumed. The proof conditions on `Yₙ` and applies the one-point
isometry without positive survival. -/
theorem lintegral_sq_mppCompensatedIntegral_mppStratumIntegrand' (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P)
    (hgi2 : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω) ^ 2) P)
    (hatom : ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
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
  set Λ : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (mppStratumIncrement T Z P n g t x ^ 2) with hΛdef
  have hΛ : Measurable Λ := ENNReal.measurable_ofReal.comp
    ((measurable_mppStratumIncrement n hg t).pow_const 2)
  set Φ : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞ :=
    {x | c x.1 < x.2.1 ∧ x.2.1 ≤ t}.indicator fun x => ENNReal.ofReal
      ((g x - mY (x.1, x.2.1)) ^ 2) with hΦdef
  have hΦ : Measurable Φ := by
    refine Measurable.indicator ?_ ((measurableSet_lt (hcm.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter (measurableSet_le
      (measurable_fst.comp measurable_snd) measurable_const))
    exact ENNReal.measurable_ofReal.comp (Measurable.pow_const (hg.sub
      (hmY.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))) 2)
  have hL : ∫⁻ ω, ENNReal.ofReal
      (mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω ^ 2) ∂P =
      ∫⁻ ω, Λ (mppHist T Z n ω, mppNext T Z n ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mppCompensatedIntegral_mppStratumIntegrand_eq hT hZ hinc n hg hgi hatom
      ht] with ω hω
    rw [hω]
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
  filter_upwards [hatom, ae_integrable_condDistrib_mppNext hT hZ n hg hgi,
    ae_integrable_condDistrib_mppNext hT hZ n hg2 hgi2] with ω hω hi hi2
  set y := mppHist T Z n ω with hy
  by_cases hct : c y ≤ t
  · have e1 : ∫⁻ q, Λ (y, q) ∂(κ y) = ∫⁻ u in Ioi (c y) ×ˢ univ, ENNReal.ofReal
        (((if u.1 ≤ t then g (y, u) else markedTailMean (κ y) (fun q => g (y, q)) t) -
          markedTailMean (κ y) (fun q => g (y, q)) (c y)) ^ 2) ∂(κ y) := by
      rw [← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
      refine lintegral_congr fun u => ?_
      by_cases hu : c y < u.1
      · rw [hΛdef, indicator_of_mem (show u ∈ Ioi (c y) ×ˢ (univ : Set E) from ⟨hu, trivial⟩)]
        simp only [mppStratumIncrement]
        rw [ite_eq_left ⟨hct, hu⟩]
      · rw [hΛdef, indicator_of_notMem (show u ∉ Ioi (c y) ×ˢ (univ : Set E) from fun h => hu h.1)]
        simp only [mppStratumIncrement]
        rw [ite_eq_right fun h => hu h.2]
        simp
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
    exact setLIntegral_ofReal_sq_sub_markedTailMean_eq' hω (hg.comp measurable_prodMk_left) hi
      hi2 hct ht
  · have e1 : ∀ q, Λ (y, q) = 0 := fun q => by
      simp only [hΛdef, mppStratumIncrement]
      rw [ite_eq_right fun h => hct h.1]
      simp
    have e2 : ∀ q, Φ (y, q) = 0 := fun q =>
      indicator_of_notMem (by rintro ⟨h1, h2⟩; exact hct (h1.le.trans h2)) _
    simp only [e1, e2]

/-- **The stratum integrals are square integrable.** -/
theorem memLp_mppCompensatedIntegral_mppStratumIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (n : ℕ) {g : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω)) P)
    (hgi2 : Integrable (fun ω => g (mppHist T Z n ω, mppNext T Z n ω) ^ 2) P)
    (hatom : ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z n) (mppHist T Z n) P (mppHist T Z n ω) ({s} ×ˢ univ) = 0)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    MemLp (fun ω =>
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω) 2 P := by
  have he := ae_mppCompensatedIntegral_mppStratumIntegrand_eq hT hZ hinc n hg hgi hatom ht
  have hae : AEStronglyMeasurable (fun ω =>
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P n g) (Iic t ×ˢ univ) ω) P :=
    ((measurable_mppStratumIncrement (T := T) (Z := Z) (P := P) n hg t).comp
      ((measurable_mppHist hT hZ n).prodMk (measurable_mppNext hT hZ n))).aestronglyMeasurable.congr
      (by filter_upwards [he] with ω hω using hω.symm)
  refine (memLp_two_iff_integrable_sq hae).2 ⟨hae.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
  exact (lintegral_sq_mppCompensatedIntegral_mppStratumIntegrand_le hT hZ hinc n hg hgi hgi2
    hatom ht).trans_lt hgi2.lintegral_lt_top

/-- **Orthogonality of the strata**. For `j < k`, the stratum
integrals on `[0, t] × E` of square-integrable `gⱼ(Yⱼ, Tⱼ₊₁, Zⱼ₊₁)` and `gₖ(Yₖ, Tₖ₊₁, Zₖ₊₁)` are
orthogonal in `L²(P)`: the `j`-th one is a function of `Yₖ`, and the `k`-th one has conditional
mean zero given `Yₖ`. -/
theorem integral_mul_mppCompensatedIntegral_mppStratumIntegrand_eq_zero
    (hT : ∀ n, Measurable (T n)) (hZ : ∀ n, Measurable (Z n))
    (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    {j k : ℕ} (hjk : j < k)
    {gj : (Fin (j + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hgj : Measurable gj)
    (hgji : Integrable (fun ω => gj (mppHist T Z j ω, mppNext T Z j ω)) P)
    (hgji2 : Integrable (fun ω => gj (mppHist T Z j ω, mppNext T Z j ω) ^ 2) P)
    {gk : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hgk : Measurable gk)
    (hgki : Integrable (fun ω => gk (mppHist T Z k ω, mppNext T Z k ω)) P)
    (hgki2 : Integrable (fun ω => gk (mppHist T Z k ω, mppNext T Z k ω) ^ 2) P)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ∫ ω, mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P j gj) (Iic t ×ˢ univ) ω *
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k gk) (Iic t ×ˢ univ) ω ∂P = 0 := by
  set κ := condDistrib (mppNext T Z k) (mppHist T Z k) P with hκ
  have hY := measurable_mppHist hT hZ k
  have hX := measurable_mppNext hT hZ k
  -- the `j`-th stratum integral as a function of `Yₖ`
  set π : (Fin (k + 1) → ℝ≥0∞ × E) → (Fin (j + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) := fun y =>
    (fun i => y (Fin.castLE (by omega) i), y ⟨j + 1, by omega⟩) with hπ
  have hπm : Measurable π :=
    (Measurable.of_eval fun i => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hπY : ∀ ω, π (mppHist T Z k ω) = (mppHist T Z j ω, mppNext T Z j ω) := fun ω => rfl
  set F : (Fin (k + 1) → ℝ≥0∞ × E) → ℝ := fun y => mppStratumIncrement T Z P j gj t (π y)
    with hF
  have hFm : Measurable F := (measurable_mppStratumIncrement j hgj t).comp hπm
  set Ψ : (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ := fun x =>
    F x.1 * mppStratumIncrement T Z P k gk t x with hΨ
  have hΨm : Measurable Ψ := (hFm.comp measurable_fst).mul (measurable_mppStratumIncrement k hgk t)
  have heq : (fun ω =>
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P j gj) (Iic t ×ˢ univ) ω *
        mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k gk) (Iic t ×ˢ univ) ω) =ᵐ[P]
      fun ω => Ψ (mppHist T Z k ω, mppNext T Z k ω) := by
    filter_upwards [ae_mppCompensatedIntegral_mppStratumIntegrand_eq hT hZ hinc j hgj hgji
      (hatom j) ht, ae_mppCompensatedIntegral_mppStratumIntegrand_eq hT hZ hinc k hgk hgki
      (hatom k) ht] with ω h1 h2
    rw [h1, h2, hΨ, hF]
    dsimp only
    rw [hπY]
  have hint : Integrable (fun ω => Ψ (mppHist T Z k ω, mppNext T Z k ω)) P :=
    ((memLp_mppCompensatedIntegral_mppStratumIntegrand hT hZ hinc j hgj hgji hgji2 (hatom j)
      ht).integrable_mul (memLp_mppCompensatedIntegral_mppStratumIntegrand hT hZ hinc k hgk hgki
      hgki2 (hatom k) ht)).congr heq
  have hcomp : P.map (mppHist T Z k) ⊗ₘ κ = P.map fun ω => (mppHist T Z k ω, mppNext T Z k ω) :=
    compProd_map_condDistrib hY.aemeasurable hX.aemeasurable
  have hintc : Integrable Ψ (P.map (mppHist T Z k) ⊗ₘ κ) := by
    rw [hcomp]
    exact (integrable_map_measure hΨm.aestronglyMeasurable (hY.prodMk hX).aemeasurable).2 hint
  rw [integral_congr_ae heq, ← integral_map (hY.prodMk hX).aemeasurable
    hΨm.aestronglyMeasurable, ← hcomp, Measure.integral_compProd hintc]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_integral_mppStratumIncrement_eq_zero hT hZ k hgk hgki t] with y hy
  simp only [hΨ, integral_const_mul, Pi.zero_apply]
  rw [hκ, hy, mul_zero]

end Stratum

/-! ### The first strata together: the stopped isometry -/

section Sum

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- **The stopped isometry**. Let `gₖ` be measurable with
`gₖ(Yₖ, Tₖ₊₁, Zₖ₊₁)` square integrable for every `k`, and `Wₖ` their stratum integrands. For every
finite set `s` of strata and finite `t`,
`E[(∑_{k ∈ s} ∫_{[0, t] × E} Wₖ d(ξ - ν))²] = ∑_{k ∈ s} E ∫_{[0, t] × E} Wₖ² dν`.
For `s = {0, …, N - 1}` the left side is the second moment of the compensated integral of
`∑_{k < N} Wₖ`, the integrand stopped at `T_N`. The proof sums the one-stratum identities
using orthogonality. -/
theorem lintegral_sq_sum_mppCompensatedIntegral_mppStratumIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hgm : ∀ k, Measurable (gs k))
    (hgi : ∀ k, Integrable (fun ω => gs k (mppHist T Z k ω, mppNext T Z k ω)) P)
    (hgi2 : ∀ k, Integrable (fun ω => gs k (mppHist T Z k ω, mppNext T Z k ω) ^ 2) P)
    (s : Finset ℕ) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    ∫⁻ ω, ENNReal.ofReal ((∑ k ∈ s, mppCompensatedIntegral T Z P
        (mppStratumIntegrand T Z P k (gs k)) (Iic t ×ˢ univ) ω) ^ 2) ∂P =
      ∑ k ∈ s, ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ,
        ENNReal.ofReal (mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2) ^ 2)
          ∂(mppCompensator T Z P ω) ∂P := by
  set I : ℕ → Ω → ℝ := fun k ω =>
    mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k (gs k)) (Iic t ×ˢ univ) ω with hI
  have hL2 : ∀ k, MemLp (I k) 2 P := fun k =>
    memLp_mppCompensatedIntegral_mppStratumIntegrand hT hZ hinc k (hgm k) (hgi k) (hgi2 k)
      (hatom k) ht
  have horth : ∀ j k, j ≠ k → ∫ ω, I j ω * I k ω ∂P = 0 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact integral_mul_mppCompensatedIntegral_mppStratumIntegrand_eq_zero hT hZ hinc hatom h
        (hgm j) (hgi j) (hgi2 j) (hgm k) (hgi k) (hgi2 k) ht
    · simp_rw [mul_comm (I j _)]
      exact integral_mul_mppCompensatedIntegral_mppStratumIntegrand_eq_zero hT hZ hinc hatom h
        (hgm k) (hgi k) (hgi2 k) (hgm j) (hgi j) (hgi2 j) ht
  have hprod : ∀ j k, Integrable (fun ω => I j ω * I k ω) P := fun j k =>
    (hL2 j).integrable_mul (hL2 k)
  have hsum : ∫ ω, (∑ k ∈ s, I k ω) ^ 2 ∂P =
      ∑ k ∈ s, ∫ ω, I k ω ^ 2 ∂P := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hprod j k]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum _ fun k _ => hprod j k]
    exact Finset.sum_eq_single_of_mem j hj fun k _ hkj => horth j k (Ne.symm hkj)
  have hsq : Integrable (fun ω => (∑ k ∈ s, I k ω) ^ 2) P :=
    (memLp_finsetSum s fun k _ => hL2 k).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ => sq_nonneg _), hsum,
    ENNReal.ofReal_sum_of_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hL2 k).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_sq_mppCompensatedIntegral_mppStratumIntegrand' hT hZ hinc k (hgm k) (hgi k)
    (hgi2 k) (hatom k) ht

/-- The lower integral of a function of `(s, ω, z)` on `S` against the compensator is a
measurable function of `ω`. -/
theorem measurable_setLIntegral_mppCompensator (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) {F : (ℝ≥0∞ × Ω) × E → ℝ≥0∞} (hF : Measurable F)
    {S : Set (ℝ≥0∞ × E)} (hS : MeasurableSet S) :
    Measurable fun ω => ∫⁻ q in S, F ((q.1, ω), q.2) ∂(mppCompensator T Z P ω) := by
  have hg : Measurable fun p : Ω × (ℝ≥0∞ × E) =>
      (Prod.snd ⁻¹' S).indicator (fun p : Ω × (ℝ≥0∞ × E) => F ((p.2.1, p.1), p.2.2)) p :=
    (hF.comp ((measurable_fst.comp measurable_snd |>.prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))).indicator (measurable_snd hS)
  have e : (fun ω => ∫⁻ q in S, F ((q.1, ω), q.2) ∂(mppCompensator T Z P ω)) =
      fun ω => ∫⁻ q, (Prod.snd ⁻¹' S).indicator
        (fun p : Ω × (ℝ≥0∞ × E) => F ((p.2.1, p.1), p.2.2)) (ω, q) ∂(mppCompensator T Z P ω) :=
    funext fun ω => by
      rw [← lintegral_indicator hS]
      rfl
  rw [e]
  exact measurable_lintegral_mppCompensator hT hZ P hg

/-- The square of the glued integrand is the sum of the squares of the stratum integrands, so
`∫_{S} W² dM = ∑ₖ ∫_{S} Wₖ² dM` for every measure `M`. -/
theorem setLIntegral_ofReal_sq_mppGluedIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hgm : ∀ k, Measurable (gs k))
    (M : Measure (ℝ≥0∞ × E)) (S : Set (ℝ≥0∞ × E)) (ω : Ω) :
    ∫⁻ q in S, ENNReal.ofReal (mppGluedIntegrand T Z P gs ((q.1, ω), q.2) ^ 2) ∂M =
      ∑' k, ∫⁻ q in S, ENNReal.ofReal (mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2) ^ 2)
        ∂M := by
  have hpt : ∀ x, ENNReal.ofReal (mppGluedIntegrand T Z P gs x ^ 2) =
      ∑' k, ENNReal.ofReal (mppStratumIntegrand T Z P k (gs k) x ^ 2) := fun x => by
    obtain ⟨k, hk⟩ := exists_mppStratumIntegrand_eq_zero_of_ne (P := P) hinc gs x
    rw [mppGluedIntegrand, (hasSum_single k hk).tsum_eq, tsum_eq_single k fun j hj => by
      rw [hk j hj]; simp]
  simp_rw [hpt]
  refine lintegral_tsum fun k => ?_
  exact (ENNReal.measurable_ofReal.comp ((((measurable_mppStratumIntegrand hT hZ hinc k
    (hgm k)).mono (predictable_prod_le_ennreal _) le_rfl).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).pow_const 2)).aemeasurable

/-- **The expected compensator of `W²` is the sum over the strata**:
`E ∫_{[0, t] × E} W² dν = ∑ₖ E ∫_{[0, t] × E} Wₖ² dν` for the glued integrand `W = ∑ₖ Wₖ`. -/
theorem lintegral_setLIntegral_ofReal_sq_mppGluedIntegrand (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ} (hgm : ∀ k, Measurable (gs k))
    (t : ℝ≥0∞) :
    ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ENNReal.ofReal (mppGluedIntegrand T Z P gs ((q.1, ω), q.2) ^ 2)
        ∂(mppCompensator T Z P ω) ∂P =
      ∑' k, ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ,
        ENNReal.ofReal (mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2) ^ 2)
          ∂(mppCompensator T Z P ω) ∂P := by
  simp_rw [setLIntegral_ofReal_sq_mppGluedIntegrand hT hZ hinc hgm]
  refine lintegral_tsum fun k => ?_
  exact (measurable_setLIntegral_mppCompensator hT hZ (ENNReal.measurable_ofReal.comp
    ((((measurable_mppStratumIntegrand hT hZ hinc k (hgm k)).mono
      (predictable_prod_le_ennreal _) le_rfl)).pow_const 2))
    (measurableSet_Iic.prod MeasurableSet.univ)).aemeasurable

end Sum

/-! ### The whole process, bounded variables -/

section Bounded

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- **The partial sums of the stratum integrals are bounded**, pathwise: if on each stratum the
explicit martingale is its value at `Tₖ` plus the stratum integral, if its value at `Tₖ₊₁` is the
terminal value of the previous stratum, and if `|gₖ| ≤ C`, then
`|∑_{k < N} ∫_{[0, t] × E} Wₖ d(ξ - ν)| ≤ 2C` for all `N` and finite `t` (it is the difference of
two values of the martingale, each bounded by `C`). -/
theorem abs_sum_mppCompensatedIntegral_mppStratumIntegrand_le {ω : Ω}
    (hω : ω ∈ mppIncreasing T) {gs : ∀ k, (Fin (k + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ}
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k x, |gs k x| ≤ C)
    (hR : ∀ k s, T k ω ≤ s → s ≠ ⊤ →
      (if T (k + 1) ω ≤ s then gs k (mppHist T Z k ω, mppNext T Z k ω)
        else mppTailMean T Z P k (gs k) ω s) =
      mppTailMean T Z P k (gs k) ω (T k ω) +
        mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k (gs k)) (Iic s ×ˢ univ) ω)
    (hM : ∀ k, T (k + 1) ω ≠ ⊤ → mppTailMean T Z P (k + 1) (gs (k + 1)) ω (T (k + 1) ω) =
      gs k (mppHist T Z k ω, mppNext T Z k ω))
    {t : ℝ≥0∞} (ht : t ≠ ⊤) (N : ℕ) :
    |∑ k ∈ Finset.range N,
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k (gs k)) (Iic t ×ˢ univ) ω| ≤
      2 * C := by
  have hm : ∀ k s, |mppTailMean T Z P k (gs k) ω s| ≤ C := fun k s =>
    abs_markedTailMean_le (fun q => hC k _) hC0 s
  by_cases h0 : T 0 ω ≤ t
  · induction N with
    | zero => simp [hC0]
    | succ N ih =>
      by_cases hN : T N ω ≤ t
      · have htel := mppStratum_telescope hω ht hR hM rfl N hN
        have hX : |(if T (N + 1) ω ≤ t then gs N (mppHist T Z N ω, mppNext T Z N ω)
            else mppTailMean T Z P N (gs N) ω t)| ≤ C := by
          split_ifs
          · exact hC N _
          · exact hm N t
        rw [htel] at hX
        have h1 := abs_le.1 hX
        have h2 := abs_le.1 (hm 0 (T 0 ω))
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [Finset.sum_range_succ, mppCompensatedIntegral_mppStratumIntegrand_of_lt N (gs N)
          (not_le.1 hN), add_zero]
        exact ih
  · rw [Finset.sum_eq_zero fun k _ => mppCompensatedIntegral_mppStratumIntegrand_of_lt k (gs k)
      ((not_le.1 h0).trans_le (mppTime_le_of_mem_mppIncreasing hω (Nat.zero_le k)))]
    simp [hC0]

/-- **Martingale representation of a bounded variable, with the isometry**. Let `(Tₙ, Zₙ)` be a
marked point process whose points are
increasing and do not explode, and whose conditional laws `Gₖ(Yₖ)` of the next point have, almost
surely, no atoms at finite times. For every measurable `h` with `|h| ≤ C` there is a predictable
integrand `W` with `|W| ≤ 2C`, integrable on `[0, t] × E` for `ξ` and `ν` (almost surely, for
every finite `t`), such that for every finite `t`:
* almost surely on `{T₀ ≤ t}`, `E[h | 𝓕_t] = E[h | Y₀] + ∫_{[0, t] × E} W d(ξ - ν)`;
* **the isometry** `E[(∫_{[0, t] × E} W d(ξ - ν))²] = E ∫_{[0, t] × E} W² dν`;
* equivalently, `E[(E[h | 𝓕_t] - E[h | Y₀])²; T₀ ≤ t] = E ∫_{[0, t] × E} W² dν`.

For the representation, see Jacod (1975, Theorem 5.4). For the isometry, see Boel–Varaiya–Wong
(1975, Lemma 3.3, equation (3.4)).

The integral of `W²` against the compensator is the sum over the strata
(`lintegral_setLIntegral_ofReal_sq_mppGluedIntegrand`); the partial sums of the stratum integrals
satisfy the stopped isometry (`lintegral_sq_sum_mppCompensatedIntegral_mppStratumIntegrand`), are
bounded by `2C` and are eventually equal to the compensated integral of `W` (no explosion), so
dominated convergence concludes. -/
theorem exists_condExp_mppRepresentation_isometry (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤))
    {h : Ω → ℝ} (hh : Measurable h) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ω, |h ω| ≤ C) :
    ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W ∧
      (∀ x, |W x| ≤ 2 * C) ∧
      (∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCounting T Z ω) ∧
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCompensator T Z P ω)) ∧
      (∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P, T 0 ω ≤ t →
        (P[h | mppFiltration hT hZ t]) ω =
          (P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω +
            mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω) ∧
      (∀ t, t ≠ ⊤ →
        ∫⁻ ω, ENNReal.ofReal (mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω ^ 2) ∂P =
          ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ENNReal.ofReal (W ((q.1, ω), q.2) ^ 2)
            ∂(mppCompensator T Z P ω) ∂P) ∧
      (∀ t, t ≠ ⊤ →
        ∫⁻ ω in {ω | T 0 ω ≤ t}, ENNReal.ofReal (((P[h | mppFiltration hT hZ t]) ω -
          (P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω) ^ 2) ∂P =
          ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ENNReal.ofReal (W ((q.1, ω), q.2) ^ 2)
            ∂(mppCompensator T Z P ω) ∂P) := by
  choose gs hgm hgC hgeq using fun k => exists_condExp_mppHist_succ_eq (T := T) (Z := Z) (P := P)
    hC k
  have hgC' : ∀ k x, |gs k x| ≤ C := fun k x => (hgC k x).trans_eq (max_eq_left hC0)
  have hcons := ae_mppPrevIntegrand_eq_of_condExp hT hZ hgm hgC hgeq
  have hhi : Integrable h P := ⟨hh.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC x))⟩
  have hYX : ∀ k, Measurable fun ω => (mppHist T Z k ω, mppNext T Z k ω) := fun k =>
    (measurable_mppHist hT hZ k).prodMk (measurable_mppNext hT hZ k)
  have hgi : ∀ k, Integrable (fun ω => gs k (mppHist T Z k ω, mppNext T Z k ω)) P := fun k =>
    ⟨((hgm k).comp (hYX k)).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := C)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hgC' k _))⟩
  have hgi2 : ∀ k, Integrable (fun ω => gs k (mppHist T Z k ω, mppNext T Z k ω) ^ 2) P :=
    fun k => ⟨(((hgm k).comp (hYX k)).pow_const 2).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := C ^ 2) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgC' k _) 2)⟩
  have hexists : ∀ ω, Tendsto (fun n => T n ω) atTop (𝓝 ⊤) → ∀ t, t ≠ ⊤ →
      ∃ n, t < T (n + 1) ω := fun ω hω t ht => by
    obtain ⟨N, hN⟩ := (hω.eventually_const_lt (lt_top_iff_ne_top.2 ht)).exists_forall_of_atTop
    exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩
  have hint := ae_all_iff.2 fun k =>
    ae_integrableOn_mppStratumIntegrand hT hZ hinc k (hgm k) (hgC k) (hatom k)
  have hW := abs_mppGluedIntegrand_le (Z := Z) (P := P) hinc hgC'
  have hWi : ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
      IntegrableOn (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCompensator T Z P ω) := by
    filter_upwards [hexpl, hint] with ω hω hI t ht
    obtain ⟨n, hn⟩ := hexists ω hω t ht
    have hS : MeasurableSet (Iic t ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
    have hEq : EqOn
        (fun q => ∑ k ∈ Finset.range (n + 1), mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2))
        (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2)) (Iic t ×ˢ univ) :=
      fun q hq => (mppGluedIntegrand_eq_sum hinc gs (lt_of_le_of_lt hq.1 hn)).symm
    exact ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (hI k t ht).1) hEq hS,
      IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (hI k t ht).2) hEq hS⟩
  -- the representation
  have hrep : ∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P, T 0 ω ≤ t →
      (P[h | mppFiltration hT hZ t]) ω =
        (P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω +
          mppCompensatedIntegral T Z P (mppGluedIntegrand T Z P gs) (Iic t ×ˢ univ) ω := by
    intro t ht
    have hσ0 : ∀ n, MeasurableSpace.comap (mppHist T Z 0) inferInstance ≤
        MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance := fun n =>
      comap_mppHist_le_comap_mppHist (Nat.zero_le _)
    filter_upwards [hexpl, hint,
      ae_all_iff.2 fun n => condExp_mppRepresentation hT hZ hinc hatom n (hgm n) (hgC n) ht,
      ae_all_iff.2 fun n => ae_condExp_eq_condExp_condExp_mppHist_of_lt hT hZ hinc hhi t n,
      ae_all_iff.2 fun n => condExp_congr_ae (m := mppFiltration hT hZ t) (hgeq n),
      ae_all_iff.2 fun n => ae_mppCondExpProcess_mppTime_zero_eq_condExp hT hZ hinc n (hgm n)
        (hgC n),
      ae_all_iff.2 fun n => condExp_congr_ae
        (m := MeasurableSpace.comap (mppHist T Z 0) inferInstance) (hgeq n),
      ae_all_iff.2 fun n => condExp_condExp_of_le (μ := P) (f := h) (hσ0 n)
        (comap_mppHist_le hT hZ (n + 1)),
      ae_all_iff.2 fun n => ae_mppRepIntegral_eq_sum hT hZ hinc hgm hcons n]
      with ω hω hI hrep hB hF hM0 hσ hσσ hsum h0
    obtain ⟨n, hn⟩ := hexists ω hω t ht
    have hT0 : T 0 ω ≠ ⊤ := ne_top_of_le_ne_top ht h0
    rw [hB n hn, ← hF n, hrep n h0, hM0 n hT0, hσ n, hσσ n, hsum n t,
      mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs hn fun k _ => hI k t ht]
  -- the isometry
  have hiso : ∀ t, t ≠ ⊤ →
      ∫⁻ ω, ENNReal.ofReal
          (mppCompensatedIntegral T Z P (mppGluedIntegrand T Z P gs) (Iic t ×ˢ univ) ω ^ 2) ∂P =
        ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ,
          ENNReal.ofReal (mppGluedIntegrand T Z P gs ((q.1, ω), q.2) ^ 2)
            ∂(mppCompensator T Z P ω) ∂P := by
    intro t ht
    set I : ℕ → Ω → ℝ := fun k ω =>
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k (gs k)) (Iic t ×ˢ univ) ω
      with hIdef
    have hL2 : ∀ k, MemLp (I k) 2 P := fun k =>
      memLp_mppCompensatedIntegral_mppStratumIntegrand hT hZ hinc k (hgm k) (hgi k) (hgi2 k)
        (hatom k) ht
    have hbound : ∀ N, ∀ᵐ ω ∂P, |∑ k ∈ Finset.range N, I k ω| ≤ 2 * C := fun N => by
      filter_upwards [ae_all_iff.2 fun k => ae_mppStratum_representation_of_integrable hT hZ hinc
        k (hgm k) (hgi k) (hatom k),
        ae_all_iff.2 fun k => ae_mppTailMean_mppTime_eq_mppMean hT hZ hinc (k + 1) (gs (k + 1)),
        ae_all_iff.2 hcons] with ω hR hM hc
      exact abs_sum_mppCompensatedIntegral_mppStratumIntegrand_le (hinc ω) hC0 hgC'
        (fun k s hk hs => hR k s hk hs)
        (fun k hk => by rw [hM k hk, ← hc k, mppPrevIntegrand, ← mppHist_succ]) ht N
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun N => ENNReal.ofReal ((∑ k ∈ Finset.range N, I k ω) ^ 2))
        atTop (𝓝 (ENNReal.ofReal (mppCompensatedIntegral T Z P (mppGluedIntegrand T Z P gs)
          (Iic t ×ˢ univ) ω ^ 2))) := by
      filter_upwards [hexpl, hint] with ω hω hI
      obtain ⟨n, hn⟩ := hexists ω hω t ht
      refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN => ?_
      rw [mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs hn fun k _ => hI k t ht,
        Finset.sum_subset (Finset.range_mono hN) fun k hk hk' => ?_]
      rw [Finset.mem_range, not_lt] at hk'
      exact mppCompensatedIntegral_mppStratumIntegrand_of_lt k (gs k)
        (hn.trans_le (mppTime_le_of_mem_mppIncreasing (hinc ω) hk'))
    have hDCT := tendsto_lintegral_of_dominated_convergence'
      (fun _ => ENNReal.ofReal ((2 * C) ^ 2))
      (fun N => ((memLp_finsetSum (Finset.range N) fun k _ =>
        hL2 k).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal)
      (fun N => by
        filter_upwards [hbound N] with ω hω
        exact ENNReal.ofReal_le_ofReal (sq_le_sq.2 (by
          rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * C)])))
      (by
        rw [lintegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      hlim
    have hsum := ENNReal.tendsto_nat_tsum fun k => ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ,
      ENNReal.ofReal (mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2) ^ 2)
        ∂(mppCompensator T Z P ω) ∂P
    rw [lintegral_setLIntegral_ofReal_sq_mppGluedIntegrand hT hZ hinc hgm t]
    exact tendsto_nhds_unique (hDCT.congr fun N =>
      lintegral_sq_sum_mppCompensatedIntegral_mppStratumIntegrand hT hZ hinc hatom hgm hgi hgi2
        (Finset.range N) ht) hsum
  refine ⟨mppGluedIntegrand T Z P gs, measurable_mppGluedIntegrand hT hZ hinc hgm, hW, hWi,
    hrep, hiso, fun t ht => ?_⟩
  rw [← lintegral_indicator (measurableSet_le (hT 0) measurable_const), ← hiso t ht]
  refine lintegral_congr_ae ?_
  filter_upwards [hrep t ht, hexpl, hint] with ω hr hω hI
  by_cases h0 : T 0 ω ≤ t
  · rw [indicator_of_mem (show ω ∈ {ω | T 0 ω ≤ t} from h0), hr h0, add_sub_cancel_left]
  · rw [indicator_of_notMem (show ω ∉ {ω | T 0 ω ≤ t} from h0)]
    obtain ⟨n, hn⟩ := hexists ω hω t ht
    rw [mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs hn fun k _ => hI k t ht,
      Finset.sum_eq_zero fun k _ => mppCompensatedIntegral_mppStratumIntegrand_of_lt k (gs k)
        ((not_le.1 h0).trans_le (mppTime_le_of_mem_mppIncreasing (hinc ω) (Nat.zero_le k)))]
    simp

/-- **Bounded martingales: representation and isometry**. Under the hypotheses of
`exists_condExp_mppRepresentation_isometry`, if
moreover `T₀ = 0` almost surely, every martingale `M` of the natural filtration indexed by
`[0, ∞]` with `|M_∞| ≤ C` is `M_t = M_0 + ∫_{[0, t] × E} W d(ξ - ν)` for a predictable `W` with
`|W| ≤ 2C`, and `E[(M_t - M_0)²] = E ∫_{[0, t] × E} W² dν` for every finite `t`.

The proof applies `exists_condExp_mppRepresentation_isometry` to `M_∞`. For the representation,
see Jacod (1975, Theorem 5.4). For the isometry, see Boel–Varaiya–Wong
(1975, Lemma 3.3, equation (3.4)). -/
theorem exists_martingale_mppRepresentation_isometry (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤)) (hT0 : ∀ᵐ ω ∂P, T 0 ω = 0)
    {M : ℝ≥0∞ → Ω → ℝ} (hM : Martingale M (mppFiltration hT hZ) P) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ω, |M ⊤ ω| ≤ C) :
    ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W ∧
      (∀ x, |W x| ≤ 2 * C) ∧
      (∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P,
        M t ω = M 0 ω + mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω) ∧
      (∀ t, t ≠ ⊤ → ∫⁻ ω, ENNReal.ofReal ((M t ω - M 0 ω) ^ 2) ∂P =
        ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ENNReal.ofReal (W ((q.1, ω), q.2) ^ 2)
          ∂(mppCompensator T Z P ω) ∂P) := by
  have hMm : Measurable (M ⊤) :=
    ((hM.1 ⊤).mono ((mppFiltration hT hZ).le ⊤)).measurable
  obtain ⟨W, hWm, hW, -, hrep, hiso, -⟩ :=
    exists_condExp_mppRepresentation_isometry hT hZ hinc hatom hexpl hMm hC0 hC
  have hrepM : ∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P,
      M t ω = M 0 ω + mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω := by
    intro t ht
    filter_upwards [hT0, hM.2 t ⊤ le_top, hM.2 0 ⊤ zero_le, hrep t ht,
      hrep 0 ENNReal.zero_ne_top] with ω h0 h1 h2 h3 h4
    rw [← h1, ← h2, h3 (h0 ▸ zero_le), h4 h0.le, mppCompensatedIntegral_Iic_zero (hinc ω),
      add_zero]
  refine ⟨W, hWm, hW, hrepM, fun t ht => ?_⟩
  rw [← hiso t ht]
  refine lintegral_congr_ae ?_
  filter_upwards [hrepM t ht] with ω hω
  rw [hω, add_sub_cancel_left]

end Bounded

/-! ### Orthogonal sums in `L²` -/

section Orthogonal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Conditional Jensen in `L²`**: `E[E[h | 𝓖]²] ≤ E[h²]`. -/
theorem lintegral_ofReal_sq_condExp_le {m : MeasurableSpace Ω} {h : Ω → ℝ} (hh : MemLp h 2 P) :
    ∫⁻ ω, ENNReal.ofReal ((P[h | m]) ω ^ 2) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (h ω ^ 2) ∂P := by
  have key := eLpNorm_condExp_le_eLpNorm (μ := P) (m := m) h (p := 2) one_le_two
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      integrable_condExp.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hh.aestronglyMeasurable] at key
  have e : ∀ x : ℝ, ‖x‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal (x ^ 2) := fun x => by
    rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  simp only [e] at key
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 key

/-- **An orthogonal series converging almost surely converges in `L²`**, in the following form.
Let `Sₙ` be real random variables with `S₀ = 0` and `E[(S_M - S_N)²] = ∑_{N ≤ k < M} Rₖ` for
`N ≤ M`, where `∑ₖ Rₖ < ∞`, and let `Sₙ → S` almost surely. Then `E[S²] = ∑ₖ Rₖ`. (By Fatou,
`E[(S - S_N)²] ≤ ∑_{k ≥ N} Rₖ`; then `E[S_N²] ≤ (1 + ε) E[S²] + (1 + ε⁻¹) E[(S - S_N)²]`.) -/
theorem lintegral_ofReal_sq_eq_tsum_of_tendsto {S : ℕ → Ω → ℝ} {S' : Ω → ℝ} {R : ℕ → ℝ≥0∞}
    (hSm : ∀ n, AEMeasurable (S n) P) (hS0 : ∀ ω, S 0 ω = 0)
    (hS : ∀ N M, N ≤ M →
      ∫⁻ ω, ENNReal.ofReal ((S M ω - S N ω) ^ 2) ∂P = ∑ k ∈ Finset.Ico N M, R k)
    (hR : ∑' k, R k ≠ ⊤) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (S' ω))) :
    ∫⁻ ω, ENNReal.ofReal (S' ω ^ 2) ∂P = ∑' k, R k := by
  have hS'm : AEMeasurable S' P := aemeasurable_of_tendsto_metrizable_ae' hSm hlim
  have hSN : ∀ N, ∫⁻ ω, ENNReal.ofReal (S N ω ^ 2) ∂P = ∑ k ∈ Finset.range N, R k := fun N => by
    have := hS 0 N (Nat.zero_le N)
    simp only [hS0, sub_zero] at this
    rw [Finset.range_eq_Ico]
    exact this
  have hsum := ENNReal.tendsto_nat_tsum R
  have hfat : ∀ (F : ℕ → Ω → ℝ≥0∞) (f : Ω → ℝ≥0∞), (∀ n, AEMeasurable (F n) P) →
      (∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω))) →
      ∫⁻ ω, f ω ∂P ≤ liminf (fun n => ∫⁻ ω, F n ω ∂P) atTop := fun F f hF hFf => by
    calc ∫⁻ ω, f ω ∂P = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂P :=
          lintegral_congr_ae (by filter_upwards [hFf] with ω hω using hω.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂P) atTop := lintegral_liminf_le' hF
  -- Fatou: `E[S²] ≤ ∑ Rₖ`
  have hle : ∫⁻ ω, ENNReal.ofReal (S' ω ^ 2) ∂P ≤ ∑' k, R k := by
    refine (hfat (fun n ω => ENNReal.ofReal (S n ω ^ 2)) _
      (fun n => ((hSm n).pow_const 2).ennreal_ofReal) ?_).trans_eq ?_
    · filter_upwards [hlim] with ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)
    · simp only [hSN]
      exact hsum.liminf_eq
  -- the tails: `E[(S - S_N)²] ≤ ∑_{k ≥ N} Rₖ`
  have htail : ∀ N, ∫⁻ ω, ENNReal.ofReal ((S' ω - S N ω) ^ 2) ∂P ≤ ∑' k, R (k + N) := by
    intro N
    refine (hfat (fun M ω => ENNReal.ofReal ((S M ω - S N ω) ^ 2)) _
      (fun M => (((hSm M).sub (hSm N)).pow_const 2).ennreal_ofReal) ?_).trans ?_
    · filter_upwards [hlim] with ω hω
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((hω.sub_const _).pow 2)
    · refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop N] with M hM
      rw [hS N M hM, Finset.sum_Ico_eq_sum_range]
      simp_rw [add_comm N]
      exact sum_le_tsum (f := fun k => R (k + N)) _
  have htail0 := ENNReal.tendsto_sum_nat_add R hR
  -- `∑ Rₖ ≤ (1 + ε) E[S²]`
  have hε : ∀ ε : ℝ, 0 < ε → ∑' k, R k ≤ ENNReal.ofReal (1 + ε) *
      ∫⁻ ω, ENNReal.ofReal (S' ω ^ 2) ∂P := by
    intro ε hε0
    have hb : ∀ N, ∑ k ∈ Finset.range N, R k ≤ ENNReal.ofReal (1 + ε) *
        ∫⁻ ω, ENNReal.ofReal (S' ω ^ 2) ∂P + ENNReal.ofReal (1 + ε⁻¹) * ∑' k, R (k + N) := by
      intro N
      rw [← hSN N]
      calc ∫⁻ ω, ENNReal.ofReal (S N ω ^ 2) ∂P
          ≤ ∫⁻ ω, (ENNReal.ofReal (1 + ε) * ENNReal.ofReal (S' ω ^ 2) +
              ENNReal.ofReal (1 + ε⁻¹) * ENNReal.ofReal ((S' ω - S N ω) ^ 2)) ∂P := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε0.ne'
            set b := S' ω
            set d := S' ω - S N ω with hd
            have ha : S N ω = b - d := by rw [hd]; ring
            have h1 : ε * (ε * b ^ 2 + ε⁻¹ * d ^ 2 + 2 * b * d) = (ε * b + d) ^ 2 := by
              have : ε * (ε * b ^ 2 + ε⁻¹ * d ^ 2 + 2 * b * d) =
                  ε ^ 2 * b ^ 2 + (ε * ε⁻¹) * d ^ 2 + 2 * ε * b * d := by ring
              rw [this, hinv]
              ring
            have key : 0 ≤ ε * b ^ 2 + ε⁻¹ * d ^ 2 + 2 * b * d := by
              by_contra hneg
              have := mul_neg_of_pos_of_neg hε0 (not_le.1 hneg)
              rw [h1] at this
              exact absurd this (not_lt.2 (sq_nonneg _))
            rw [ha]
            nlinarith [key]
        _ = ENNReal.ofReal (1 + ε) * ∫⁻ ω, ENNReal.ofReal (S' ω ^ 2) ∂P +
              ENNReal.ofReal (1 + ε⁻¹) * ∫⁻ ω, ENNReal.ofReal ((S' ω - S N ω) ^ 2) ∂P := by
            rw [lintegral_add_left' ((hS'm.pow_const 2).ennreal_ofReal.const_mul _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by gcongr; exact htail N
    have hlim2 := (tendsto_const_nhds (x := ENNReal.ofReal (1 + ε) *
      ∫⁻ ω, ENNReal.ofReal (S' ω ^ 2) ∂P)).add
      (ENNReal.Tendsto.const_mul htail0 (Or.inr (ENNReal.ofReal_ne_top (r := 1 + ε⁻¹))))
    rw [mul_zero, add_zero] at hlim2
    exact le_of_tendsto_of_tendsto' hsum hlim2 hb
  -- `ε → 0`
  have hge : ∑' k, R k ≤ ∫⁻ ω, ENNReal.ofReal (S' ω ^ 2) ∂P := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat)
      rwa [add_zero, ENNReal.ofReal_one] at this
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
      (b := ∫⁻ ω, ENNReal.ofReal (S' ω ^ 2) ∂P)
    rw [one_mul] at h2
    exact ge_of_tendsto' h2 fun n => hε _ (by positivity)
  exact le_antisymm hle hge

end Orthogonal

/-! ### The whole process, square-integrable variables -/

section SquareIntegrable

variable {E Ω : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {mΩ : MeasurableSpace Ω} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {P : Measure Ω}
  [IsFiniteMeasure P]

/-- **Martingale representation of a square-integrable variable, with the isometry**. Let
`(Tₙ, Zₙ)` be a marked point process whose points are
increasing and do not explode, and whose conditional laws `Gₖ(Yₖ)` of the next point have, almost
surely, no atoms at finite times. For every `h ∈ L²(P)` there is a predictable integrand `W`,
integrable on `[0, t] × E` for `ξ` and `ν` (almost surely, for every finite `t`), such that for
every finite `t`:
* almost surely on `{T₀ ≤ t}`, `E[h | 𝓕_t] = E[h | Y₀] + ∫_{[0, t] × E} W d(ξ - ν)`;
* **the isometry** `E[(∫_{[0, t] × E} W d(ξ - ν))²] = E ∫_{[0, t] × E} W² dν`;
* equivalently, `E[(E[h | 𝓕_t] - E[h | Y₀])²; T₀ ≤ t] = E ∫_{[0, t] × E} W² dν`.

For the representation, see Jacod (1975, Theorem 5.4). For the isometry, see Boel–Varaiya–Wong
(1975, Lemma 3.3, equation (3.4)).

The partial sums `S_N` of the stratum integrals are orthogonal increments
(`lintegral_sq_sum_mppCompensatedIntegral_mppStratumIntegrand`), bounded in `L²` because `S_N` is
`E[h | 𝓕_t] - E[h | Y₀]` on `{t < T_N}` and `E[h | Y_N] - E[h | Y₀]` on `{T_N ≤ t}`, and converge
almost surely to the compensated integral of `W`; hence they converge in `L²`
(`lintegral_ofReal_sq_eq_tsum_of_tendsto`). -/
theorem exists_condExp_mppRepresentation_isometry_of_memLp (hT : ∀ n, Measurable (T n))
    (hZ : ∀ n, Measurable (Z n)) (hinc : ∀ ω n, T n ω < T (n + 1) ω ∨ T (n + 1) ω = ⊤)
    (hatom : ∀ k, ∀ᵐ ω ∂P, ∀ s ≠ ⊤,
      condDistrib (mppNext T Z k) (mppHist T Z k) P (mppHist T Z k ω) ({s} ×ˢ univ) = 0)
    (hexpl : ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop (𝓝 ⊤))
    {h : Ω → ℝ} (hh : MemLp h 2 P) :
    ∃ W : (ℝ≥0∞ × Ω) × E → ℝ,
      Measurable[(mppFiltration hT hZ).predictable.prod inferInstance] W ∧
      (∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCounting T Z ω) ∧
        IntegrableOn (fun q : ℝ≥0∞ × E => W ((q.1, ω), q.2)) (Iic t ×ˢ univ)
          (mppCompensator T Z P ω)) ∧
      (∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P, T 0 ω ≤ t →
        (P[h | mppFiltration hT hZ t]) ω =
          (P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω +
            mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω) ∧
      (∀ t, t ≠ ⊤ →
        ∫⁻ ω, ENNReal.ofReal (mppCompensatedIntegral T Z P W (Iic t ×ˢ univ) ω ^ 2) ∂P =
          ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ENNReal.ofReal (W ((q.1, ω), q.2) ^ 2)
            ∂(mppCompensator T Z P ω) ∂P) ∧
      (∀ t, t ≠ ⊤ →
        ∫⁻ ω in {ω | T 0 ω ≤ t}, ENNReal.ofReal (((P[h | mppFiltration hT hZ t]) ω -
          (P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω) ^ 2) ∂P =
          ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ, ENNReal.ofReal (W ((q.1, ω), q.2) ^ 2)
            ∂(mppCompensator T Z P ω) ∂P) := by
  have hhi : Integrable h P := hh.integrable one_le_two
  choose gs hgm hgeq using fun k =>
    exists_measurable_condExp_mppHist_succ_eq (T := T) (Z := Z) (P := P) h k
  have hgi : ∀ k, Integrable (fun ω => gs k (mppHist T Z k ω, mppNext T Z k ω)) P := fun k =>
    integrable_condExp.congr (hgeq k).symm
  have hgi2 : ∀ k, Integrable (fun ω => gs k (mppHist T Z k ω, mppNext T Z k ω) ^ 2) P :=
    fun k => ((hh.condExp (m := MeasurableSpace.comap (mppHist T Z (k + 1)) inferInstance)
      one_le_two).integrable_sq).congr (by filter_upwards [hgeq k] with ω hω; rw [hω])
  have hcons := ae_mppPrevIntegrand_eq_of_condExp_of_integrable hT hZ hgm hgeq
  have hexists : ∀ ω, Tendsto (fun n => T n ω) atTop (𝓝 ⊤) → ∀ t, t ≠ ⊤ →
      ∃ n, t < T (n + 1) ω := fun ω hω t ht => by
    obtain ⟨N, hN⟩ := (hω.eventually_const_lt (lt_top_iff_ne_top.2 ht)).exists_forall_of_atTop
    exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩
  have hint := ae_all_iff.2 fun k =>
    ae_integrableOn_mppStratumIntegrand_of_integrable hT hZ hinc k (hgm k) (hgi k) (hatom k)
  have hWi : ∀ᵐ ω ∂P, ∀ t, t ≠ ⊤ →
      IntegrableOn (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCounting T Z ω) ∧
      IntegrableOn (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2))
        (Iic t ×ˢ univ) (mppCompensator T Z P ω) := by
    filter_upwards [hexpl, hint] with ω hω hI t ht
    obtain ⟨n, hn⟩ := hexists ω hω t ht
    have hS : MeasurableSet (Iic t ×ˢ (univ : Set E)) := measurableSet_Iic.prod MeasurableSet.univ
    have hEq : EqOn
        (fun q => ∑ k ∈ Finset.range (n + 1), mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2))
        (fun q : ℝ≥0∞ × E => mppGluedIntegrand T Z P gs ((q.1, ω), q.2)) (Iic t ×ˢ univ) :=
      fun q hq => (mppGluedIntegrand_eq_sum hinc gs (lt_of_le_of_lt hq.1 hn)).symm
    exact ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (hI k t ht).1) hEq hS,
      IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (hI k t ht).2) hEq hS⟩
  -- the pathwise facts on the strata
  have hRk := ae_all_iff.2 fun k => ae_mppStratum_representation_of_integrable hT hZ hinc k
    (hgm k) (hgi k) (hatom k)
  have hMk := ae_all_iff.2 fun n => ae_mppTailMean_mppTime_eq_mppMean (P := P) hT hZ hinc
    (n + 1) (gs (n + 1))
  have hck := ae_all_iff.2 hcons
  have h0k := ae_mppTailMean_mppTime_zero_eq_condExp hT hZ hinc (hgm 0) (hgeq 0)
  -- the representation
  have hrep : ∀ t, t ≠ ⊤ → ∀ᵐ ω ∂P, T 0 ω ≤ t →
      (P[h | mppFiltration hT hZ t]) ω =
        (P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance]) ω +
          mppCompensatedIntegral T Z P (mppGluedIntegrand T Z P gs) (Iic t ×ˢ univ) ω := by
    intro t ht
    filter_upwards [hexpl, hint,
      ae_all_iff.2 fun n => ae_condExp_eq_condExp_condExp_mppHist_of_lt hT hZ hinc hhi t n,
      ae_all_iff.2 fun n => condExp_congr_ae (m := mppFiltration hT hZ t) (hgeq n),
      ae_all_iff.2 fun n => ae_condExp_eq_mppTailMean_of_integrable hT hZ hinc n (hgm n)
        (hgi n) t, hRk, hMk, hck, h0k]
      with ω hω hI hB hF hS hR hM hC h0 hT0le
    have hT0 : T 0 ω ≠ ⊤ := ne_top_of_le_ne_top ht hT0le
    classical
    have hex : ∃ n, t < T (n + 1) ω := hexists ω hω t ht
    have hn : t < T (Nat.find hex + 1) ω := Nat.find_spec hex
    have hnle : T (Nat.find hex) ω ≤ t := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0' | hpos
      · rw [h0']
        exact hT0le
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have := Nat.find_min hex (show k < Nat.find hex by omega)
        rw [hk]
        exact not_lt.1 this
    have hstr : ω ∈ mppStratum T (Nat.find hex) t := ⟨hinc ω, Or.inr hnle, hn⟩
    have htel := mppStratum_telescope (hinc ω) ht (fun k s hk hs => hR k s hk hs)
      (fun k hk => by rw [hM k hk, ← hC k, mppPrevIntegrand, ← mppHist_succ]) (h0 hT0)
      (Nat.find hex) hnle
    rw [ite_eq_right (not_le.2 hn)] at htel
    rw [hB _ hn, ← hF _, hS _ hstr, htel, mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs
      hn fun k _ => hI k t ht]
  -- the isometry
  have hiso : ∀ t, t ≠ ⊤ →
      ∫⁻ ω, ENNReal.ofReal
          (mppCompensatedIntegral T Z P (mppGluedIntegrand T Z P gs) (Iic t ×ˢ univ) ω ^ 2) ∂P =
        ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ,
          ENNReal.ofReal (mppGluedIntegrand T Z P gs ((q.1, ω), q.2) ^ 2)
            ∂(mppCompensator T Z P ω) ∂P := by
    intro t ht
    set I : ℕ → Ω → ℝ := fun k ω =>
      mppCompensatedIntegral T Z P (mppStratumIntegrand T Z P k (gs k)) (Iic t ×ˢ univ) ω
      with hIdef
    set R : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, ∫⁻ q in Iic t ×ˢ univ,
      ENNReal.ofReal (mppStratumIntegrand T Z P k (gs k) ((q.1, ω), q.2) ^ 2)
        ∂(mppCompensator T Z P ω) ∂P with hRdef
    have hL2 : ∀ k, MemLp (I k) 2 P := fun k =>
      memLp_mppCompensatedIntegral_mppStratumIntegrand hT hZ hinc k (hgm k) (hgi k) (hgi2 k)
        (hatom k) ht
    have hstop : ∀ s : Finset ℕ, ∫⁻ ω, ENNReal.ofReal ((∑ k ∈ s, I k ω) ^ 2) ∂P =
        ∑ k ∈ s, R k := fun s =>
      lintegral_sq_sum_mppCompensatedIntegral_mppStratumIntegrand hT hZ hinc hatom hgm hgi hgi2
        s ht
    -- the `L²` bound on the partial sums
    set a : Ω → ℝ := P[h | mppFiltration hT hZ t] with ha
    set c : Ω → ℝ := P[h | MeasurableSpace.comap (mppHist T Z 0) inferInstance] with hc
    have hbd : ∀ n, ∀ᵐ ω ∂P, (∑ k ∈ Finset.range (n + 1), I k ω) ^ 2 ≤ 2 * a ω ^ 2 +
        2 * (P[h | MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance]) ω ^ 2 +
          2 * c ω ^ 2 := by
      intro n
      filter_upwards [hrep t ht, hint, hRk, hMk, hck, h0k, hgeq n] with ω hr hI hR hM hC h0 hg
      by_cases hT0 : T 0 ω ≤ t
      · by_cases hn : t < T (n + 1) ω
        · rw [← mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs hn fun k _ => hI k t ht]
          have e : mppCompensatedIntegral T Z P (mppGluedIntegrand T Z P gs) (Iic t ×ˢ univ) ω =
              a ω - c ω := by
            have h1 := hr hT0
            rw [← ha] at h1
            linarith
          rw [e]
          nlinarith [sq_nonneg (a ω + c ω),
            sq_nonneg ((P[h | MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance]) ω)]
        · have hk : T n ω ≤ t := (mppTime_le_of_mem_mppIncreasing (hinc ω) (Nat.le_succ n)).trans
            (not_lt.1 hn)
          have htel := mppStratum_telescope (hinc ω) ht (fun k s hk hs => hR k s hk hs)
            (fun k hk => by rw [hM k hk, ← hC k, mppPrevIntegrand, ← mppHist_succ])
            (h0 (ne_top_of_le_ne_top ht hT0)) n hk
          rw [ite_eq_left (not_lt.1 hn), hg] at htel
          have e : ∑ k ∈ Finset.range (n + 1), I k ω =
              (P[h | MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance]) ω - c ω := by
            rw [htel]; ring
          rw [e]
          nlinarith [sq_nonneg (a ω), sq_nonneg ((P[h | MeasurableSpace.comap
            (mppHist T Z (n + 1)) inferInstance]) ω + c ω)]
      · rw [Finset.sum_eq_zero fun k _ => mppCompensatedIntegral_mppStratumIntegrand_of_lt k (gs k)
          ((not_le.1 hT0).trans_le (mppTime_le_of_mem_mppIncreasing (hinc ω) (Nat.zero_le k)))]
        rw [zero_pow two_ne_zero]
        positivity
    have hK := (hh.integrable_sq).lintegral_lt_top
    have hJ : ∀ m : MeasurableSpace Ω,
        ∫⁻ ω, ENNReal.ofReal ((P[h | m]) ω ^ 2) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (h ω ^ 2) ∂P :=
      fun m => lintegral_ofReal_sq_condExp_le hh
    have hae : ∀ m : MeasurableSpace Ω,
        AEMeasurable (fun ω => 2 * ENNReal.ofReal ((P[h | m]) ω ^ 2)) P := fun m =>
      (((integrable_condExp (m := m) (f := h) (μ := P)).aestronglyMeasurable.aemeasurable.pow_const
        2).ennreal_ofReal).const_mul _
    have hRfin : ∑' k, R k ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := 6 * ∫⁻ ω, ENNReal.ofReal (h ω ^ 2) ∂P)
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK.ne) ?_
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      rcases N with _ | n
      · simp
      rw [← hstop]
      calc ∫⁻ ω, ENNReal.ofReal ((∑ k ∈ Finset.range (n + 1), I k ω) ^ 2) ∂P
          ≤ ∫⁻ ω, (2 * ENNReal.ofReal (a ω ^ 2) + 2 * ENNReal.ofReal
              ((P[h | MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance]) ω ^ 2) +
                2 * ENNReal.ofReal (c ω ^ 2)) ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [hbd n] with ω hω
            refine (ENNReal.ofReal_le_ofReal hω).trans ?_
            refine (ENNReal.ofReal_add_le).trans (add_le_add (ENNReal.ofReal_add_le.trans ?_) ?_)
            · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
                ENNReal.ofReal_ofNat]
            · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        _ = 2 * ∫⁻ ω, ENNReal.ofReal (a ω ^ 2) ∂P + 2 * ∫⁻ ω, ENNReal.ofReal
              ((P[h | MeasurableSpace.comap (mppHist T Z (n + 1)) inferInstance]) ω ^ 2) ∂P +
                2 * ∫⁻ ω, ENNReal.ofReal (c ω ^ 2) ∂P := by
            rw [lintegral_add_left' (f := fun ω => 2 * ENNReal.ofReal (a ω ^ 2) + 2 *
                ENNReal.ofReal ((P[h | MeasurableSpace.comap (mppHist T Z (n + 1))
                  inferInstance]) ω ^ 2)) ((hae _).add (hae _)),
              lintegral_add_left' (f := fun ω => 2 * ENNReal.ofReal (a ω ^ 2)) (hae _),
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        _ ≤ 2 * ∫⁻ ω, ENNReal.ofReal (h ω ^ 2) ∂P + 2 * ∫⁻ ω, ENNReal.ofReal (h ω ^ 2) ∂P +
              2 * ∫⁻ ω, ENNReal.ofReal (h ω ^ 2) ∂P := by
            gcongr 2 * ?_ + 2 * ?_ + 2 * ?_
            · exact hJ _
            · exact hJ _
            · exact hJ _
        _ = 6 * ∫⁻ ω, ENNReal.ofReal (h ω ^ 2) ∂P := by ring
    rw [lintegral_setLIntegral_ofReal_sq_mppGluedIntegrand hT hZ hinc hgm t]
    refine lintegral_ofReal_sq_eq_tsum_of_tendsto (S := fun N ω => ∑ k ∈ Finset.range N, I k ω)
      (fun N => (memLp_finsetSum (Finset.range N) fun k _ =>
        hL2 k).aestronglyMeasurable.aemeasurable) (fun ω => by simp) (fun N M hNM => ?_)
      hRfin ?_
    · simp_rw [← Finset.sum_Ico_eq_sub _ hNM]
      exact hstop _
    · filter_upwards [hexpl, hint] with ω hω hI
      obtain ⟨n, hn⟩ := hexists ω hω t ht
      refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN => ?_
      rw [mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs hn fun k _ => hI k t ht,
        Finset.sum_subset (Finset.range_mono hN) fun k hk hk' => ?_]
      rw [Finset.mem_range, not_lt] at hk'
      exact mppCompensatedIntegral_mppStratumIntegrand_of_lt k (gs k)
        (hn.trans_le (mppTime_le_of_mem_mppIncreasing (hinc ω) hk'))
  refine ⟨mppGluedIntegrand T Z P gs, measurable_mppGluedIntegrand hT hZ hinc hgm, hWi,
    hrep, hiso, fun t ht => ?_⟩
  rw [← lintegral_indicator (measurableSet_le (hT 0) measurable_const), ← hiso t ht]
  refine lintegral_congr_ae ?_
  filter_upwards [hrep t ht, hexpl, hint] with ω hr hω hI
  by_cases h0 : T 0 ω ≤ t
  · rw [indicator_of_mem (show ω ∈ {ω | T 0 ω ≤ t} from h0), hr h0, add_sub_cancel_left]
  · rw [indicator_of_notMem (show ω ∉ {ω | T 0 ω ≤ t} from h0)]
    obtain ⟨n, hn⟩ := hexists ω hω t ht
    rw [mppCompensatedIntegral_mppGluedIntegrand_eq_sum hinc gs hn fun k _ => hI k t ht,
      Finset.sum_eq_zero fun k _ => mppCompensatedIntegral_mppStratumIntegrand_of_lt k (gs k)
        ((not_le.1 h0).trans_le (mppTime_le_of_mem_mppIncreasing (hinc ω) (Nat.zero_le k)))]
    simp

end SquareIntegrable

end ProbabilityTheory.MarkedPointProcess
