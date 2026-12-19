/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanov
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Girsanov's theorem for a Poisson process with finite mark intensity

Let `ν` be a finite measure on a mark space `E`. The Poisson process with mark intensity `ν` is
here the marked point process (`mppLaw`) whose next point after a point at time `s` has the law
with hazard measure `1{s < t} dt ν(dz)` (`poissonNextKernel`): the waiting time is exponential
with parameter `ν(E)` (`poissonNextKernel_Ici_prod`); the description of the mark as independent
with law `ν / ν(E)` is not stated here. Time lives in `[0, ∞]`, with Lebesgue measure `ennvolume`
on `[0, ∞)`.

For a deterministic measurable factor `φ` with `ε ≤ φ ≤ C`, `0 < ε`, `C < ∞`, Jacod's
one-point densities (`MarkedPointProcessGirsanov`) telescope along the history, and the
likelihood ratio on `σ(Yₙ)`, `Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}`, is

`Lₙ = ∏_{k = 1}^{n} φ(Tₖ, Zₖ) · exp(-∫_{(T₀, Tₙ] × E} (φ(s, z) - 1) ds ν(dz))`.

The last part proves the pathwise Doléans-Dade identity for the likelihood product along
a finite sequence of strictly increasing positive jump times. In the marked case the identity
corresponds to `dL = L₋ (φ - 1) d(ξ - Λ)` with `Λ = dt ⊗ ν`. The proof evaluates the jump
coefficients by the product up to each jump and writes the drift as a Lebesgue integral.

## Main results

* `ennvolume_Ioo`: Lebesgue measure on `[0, ∞]` gives `(s, t)` the mass `t - s`.
* `hazardKernel`, `hazardKernel_apply`: the law with hazard measure `κ x` (`hazardLaw`) depends
  measurably on `x`.
* `markedHazard_poissonNextKernel`: the hazard measure of the Poisson kernel is
  `1{s < t} dt ν(dz)`, with no atoms in time; `poissonNextKernel_Ici_prod`: exponential waiting
  time.
* `markedHazard_girsanovKernel_poissonMPPKernel`: the Girsanov kernel of the Poisson kernels has
  hazard measure `φ(t, z) 1{Tₙ < t} dt ν(dz)`.
* `mppGirsanovDensity_poissonMPPKernel`: on histories with nondecreasing finite times, Jacod's
  likelihood ratio is `poissonGirsanovDensity ν φ n`, the product above.
* `ae_mppLaw_poissonMPPKernel`: for `ν(E) > 0` and a finite first time, the times of the Poisson
  process are almost surely finite and strictly increasing.
* `map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel`: **Girsanov's theorem for the Poisson
  process**: the law of `Yₙ` under the process with compensator `φ(t, z) dt ν(dz)` has density
  `poissonGirsanovDensity ν φ n` with respect to its law under the Poisson process.
* `mppKernelCompensator_girsanovKernel_poissonMPPKernel`: the compensator of that process is
  `∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} φ(t, z) dt ν(dz)`.
* `eq_mppLaw_girsanovKernel_poissonMPPKernel_iff`: the initial law and the tilted next-point
  hazards determine the law when subsequent points at infinity use the fixed mark.
* `exp_neg_intervalIntegral_eq`: `e^{-∫_u^v a} = 1 - ∫_u^v e^{-∫_u^s a} a(s) ds` for an
  integrable `a`.
* `doleansDadeExp_eq`, `doleansDadeExp_marked_eq`: the pathwise Doléans-Dade equation for
  `L(T) = ∏_{tₖ ≤ T} jₖ · e^{-∫_0^T a}`, and its marked form with `jₖ = φ(tₖ, zₖ)` and
  `a(s) = ∫_E (φ(s, z) - 1) ν(dz)`.

The density `poissonGirsanovDensity` is the likelihood ratio of the tilted marked process with
respect to the marked Poisson process of intensity `dt ⊗ ν` (Jacod 1975, §5), taken on `σ(Yₙ)`
rather than on a fixed time interval.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010 (§5).
* C. Doléans-Dade, *Quelques applications de la formule de changement de variables pour les
  semimartingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 16 (1970), 181–194,
  doi:10.1007/BF00534595.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

/-! ### Lebesgue measure on `[0, ∞]` -/

section TimeMeasure

/-- Lebesgue measure on `[0, ∞]`, with no mass at `∞`: the image of Lebesgue measure on
`[0, ∞)` under `ENNReal.ofReal`. -/
noncomputable def ennvolume : Measure ℝ≥0∞ :=
  (volume.restrict (Ici (0 : ℝ))).map ENNReal.ofReal

instance : SFinite ennvolume := by
  unfold ennvolume
  infer_instance

theorem ennvolume_apply {s : Set ℝ≥0∞} (hs : MeasurableSet s) :
    ennvolume s = volume (ENNReal.ofReal ⁻¹' s ∩ Ici 0) := by
  rw [ennvolume, Measure.map_apply ENNReal.measurable_ofReal hs,
    Measure.restrict_apply (ENNReal.measurable_ofReal hs)]

theorem ennvolume_Iic (t : ℝ≥0∞) : ennvolume (Iic t) = t := by
  rw [ennvolume_apply measurableSet_Iic]
  rcases eq_or_ne t ⊤ with rfl | ht
  · simp
  have : ENNReal.ofReal ⁻¹' Iic t ∩ Ici 0 = Icc 0 t.toReal := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h, hr⟩
      exact ⟨hr, (ENNReal.ofReal_le_iff_le_toReal ht).1 h⟩
    · rintro ⟨hr, h⟩
      exact ⟨(ENNReal.ofReal_le_iff_le_toReal ht).2 h, hr⟩
  rw [this, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal ht]

theorem ennvolume_singleton (t : ℝ≥0∞) : ennvolume {t} = 0 := by
  rw [ennvolume_apply (measurableSet_singleton t)]
  refine Set.Subsingleton.measure_zero (fun a ha b hb => ?_) _
  have h := ha.1.trans hb.1.symm
  exact (ENNReal.ofReal_eq_ofReal_iff ha.2 hb.2).1 h

theorem ennvolume_Iio (t : ℝ≥0∞) : ennvolume (Iio t) = t := by
  have h := ennvolume_Iic t
  rwa [← Iio_union_right, measure_union (disjoint_left.2 fun _ h h' =>
    (ne_of_lt h) h') (measurableSet_singleton t), ennvolume_singleton, add_zero] at h

/-- `ennvolume (s, t) = t - s`, also when `s` or `t` is infinite. -/
theorem ennvolume_Ioo (s t : ℝ≥0∞) : ennvolume (Ioo s t) = t - s := by
  rcases le_or_gt t s with hts | hst
  · rw [Ioo_eq_empty (not_lt.2 hts), measure_empty, tsub_eq_zero_of_le hts]
  have hs : s ≠ ⊤ := (hst.trans_le le_top).ne
  have hunion : Iio t = Iic s ∪ Ioo s t := by
    ext u
    simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
    constructor
    · intro hu
      rcases le_or_gt u s with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hu⟩
    · rintro (h | h)
      · exact h.trans_lt hst
      · exact h.2
  have h := ennvolume_Iio t
  rw [hunion, measure_union (disjoint_left.2 fun u (h : u ∈ Iic s) (h' : u ∈ Ioo s t) =>
    not_lt.2 h h'.1) measurableSet_Ioo,
    ennvolume_Iic] at h
  have h' := ENNReal.add_sub_cancel_left hs (b := ennvolume (Ioo s t))
  rw [h] at h'
  exact h'.symm

instance : NullSingletonClass ennvolume := ⟨ennvolume_singleton⟩

end TimeMeasure

/-! ### The law with a given hazard measure, as a kernel -/

section HazardKernel

variable {E : Type*} [MeasurableSpace E] {H : Type*} [MeasurableSpace H]

/-- For an s-finite kernel `κ`, `(x, t) ↦ κ(x)([0, t) × E)` is measurable. -/
theorem measurable_kernel_Iio_prod (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ] :
    Measurable fun x : H × ℝ≥0∞ => κ x.1 (Iio x.2 ×ˢ univ) := by
  have hm := Kernel.measurable_kernel_prodMk_left
    (κ := κ.comap (Prod.fst : H × ℝ≥0∞ → H) measurable_fst)
    (t := {w : (H × ℝ≥0∞) × (ℝ≥0∞ × E) | w.2.1 < w.1.2})
    (measurableSet_lt (by fun_prop) (by fun_prop))
  convert hm using 1
  funext x
  simp only [Kernel.comap_apply]
  congr 1
  ext q
  simp [mem_prod]

/-- The kernel `x ↦ hazardLaw (κ x) z₀`: the law whose hazard measure is `κ x`. -/
noncomputable def hazardKernel (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ] (z₀ : E) :
    Kernel H (ℝ≥0∞ × E) :=
  Kernel.withDensity κ (fun x q => (ENNReal.expNeg (κ x (Iio q.1 ×ˢ univ)) : ℝ≥0∞)) +
    Kernel.withDensity (Kernel.const H (Measure.dirac ((⊤ : ℝ≥0∞), z₀)))
      (fun x _ => (ENNReal.expNeg (κ x (Iio ⊤ ×ˢ univ)) : ℝ≥0∞))

theorem hazardKernel_apply (κ : Kernel H (ℝ≥0∞ × E)) [IsSFiniteKernel κ] (z₀ : E) (x : H) :
    hazardKernel κ z₀ x = hazardLaw (κ x) z₀ := by
  have he := measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg
  have h := measurable_kernel_Iio_prod κ
  have h1 : Measurable (Function.uncurry fun x (q : ℝ≥0∞ × E) =>
      (ENNReal.expNeg (κ x (Iio q.1 ×ˢ univ)) : ℝ≥0∞)) :=
    he.comp (h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have h2 : Measurable (Function.uncurry fun x (_ : ℝ≥0∞ × E) =>
      (ENNReal.expNeg (κ x (Iio ⊤ ×ˢ univ)) : ℝ≥0∞)) :=
    he.comp (h.comp (measurable_fst.prodMk measurable_const))
  rw [hazardKernel, _root_.add_apply, Kernel.withDensity_apply _ h1,
    Kernel.withDensity_apply _ h2, Kernel.const_apply, withDensity_const, hazardLaw]
  rfl

end HazardKernel

/-! ### The kernels of a Poisson process -/

section Poisson

variable {E : Type*} [MeasurableSpace E] (ν : Measure E)

/-- The hazard measure `1{s < t} dt ν(dz)` of the next point of a Poisson process with mark
intensity `ν`, after a point at time `s`. -/
noncomputable def poissonHazard (s : ℝ≥0∞) : Measure (ℝ≥0∞ × E) :=
  (ennvolume.prod ν).restrict (Ioi s ×ˢ univ)

/-- `s ↦ poissonHazard ν s` as a kernel. -/
noncomputable def poissonHazardKernel [SFinite ν] : Kernel ℝ≥0∞ (ℝ≥0∞ × E) :=
  Kernel.withDensity (Kernel.const ℝ≥0∞ (ennvolume.prod ν))
    fun s q => (Ioi s ×ˢ univ : Set (ℝ≥0∞ × E)).indicator 1 q

instance [SFinite ν] : IsSFiniteKernel (poissonHazardKernel ν) :=
  Kernel.IsSFiniteKernel.withDensity _ fun s q => by
    by_cases h : q ∈ (Ioi s ×ˢ univ : Set (ℝ≥0∞ × E)) <;>
      simp only [indicator_of_mem, indicator_of_notMem, h, not_false_eq_true, Pi.one_apply] <;>
      simp

theorem poissonHazardKernel_apply [SFinite ν] (s : ℝ≥0∞) :
    poissonHazardKernel ν s = poissonHazard ν s := by
  have hm : Measurable (Function.uncurry fun (s : ℝ≥0∞) (q : ℝ≥0∞ × E) =>
      (Ioi s ×ˢ univ : Set (ℝ≥0∞ × E)).indicator (1 : ℝ≥0∞ × E → ℝ≥0∞) q) := by
    have : (Function.uncurry fun (s : ℝ≥0∞) (q : ℝ≥0∞ × E) =>
        (Ioi s ×ˢ univ : Set (ℝ≥0∞ × E)).indicator (1 : ℝ≥0∞ × E → ℝ≥0∞) q) =
        {p : ℝ≥0∞ × (ℝ≥0∞ × E) | p.1 < p.2.1}.indicator (1 : ℝ≥0∞ × (ℝ≥0∞ × E) → ℝ≥0∞) := by
      funext p
      simp only [Function.uncurry, indicator_apply, mem_prod, mem_Ioi, mem_univ, and_true,
        mem_ofPred_eq, Pi.one_apply]
    rw [this]
    exact measurable_const.indicator (measurableSet_lt measurable_fst (by fun_prop))
  rw [poissonHazardKernel, Kernel.withDensity_apply _ hm, Kernel.const_apply,
    withDensity_indicator_one (measurableSet_Ioi.prod MeasurableSet.univ), poissonHazard]

/-- **The law of the next point of a Poisson process** with finite mark intensity `ν`, after a
point at time `s`: the law with hazard measure `1{s < t} dt ν(dz)`, with mark `z₀` at `t = ∞`.
For `s < ∞` and `ν(E) > 0`, the waiting time is exponential with parameter `ν(E)`
(`poissonNextKernel_Ici_prod`). -/
noncomputable def poissonNextKernel [SFinite ν] (z₀ : E) : Kernel ℝ≥0∞ (ℝ≥0∞ × E) :=
  hazardKernel (poissonHazardKernel ν) z₀

variable {ν}

theorem poissonNextKernel_apply [SFinite ν] (z₀ : E) (s : ℝ≥0∞) :
    poissonNextKernel ν z₀ s = hazardLaw (poissonHazard ν s) z₀ := by
  rw [poissonNextKernel, hazardKernel_apply, poissonHazardKernel_apply]

instance [SFinite ν] (s : ℝ≥0∞) : SFinite (poissonHazard ν s) := by
  unfold poissonHazard
  infer_instance

theorem poissonHazard_prod [SFinite ν] (s : ℝ≥0∞) {A : Set ℝ≥0∞} (hA : MeasurableSet A)
    {B : Set E} (hB : MeasurableSet B) :
    poissonHazard ν s (A ×ˢ B) = ennvolume (A ∩ Ioi s) * ν B := by
  rw [poissonHazard, Measure.restrict_apply (hA.prod hB), prod_inter_prod, inter_univ,
    Measure.prod_prod]

theorem poissonHazard_singleton_prod [SFinite ν] (s t : ℝ≥0∞) :
    poissonHazard ν s ({t} ×ˢ univ) = 0 := by
  rw [poissonHazard_prod s (measurableSet_singleton t) MeasurableSet.univ,
    measure_mono_null inter_subset_left (ennvolume_singleton t), zero_mul]

theorem poissonHazard_Iio_prod [SFinite ν] (s t : ℝ≥0∞) :
    poissonHazard ν s (Iio t ×ˢ univ) = (t - s) * ν univ := by
  rw [poissonHazard_prod s measurableSet_Iio MeasurableSet.univ, Iio_inter_Ioi, ennvolume_Ioo]

theorem poissonHazard_Iio_prod_lt_top [IsFiniteMeasure ν] (s : ℝ≥0∞) {t : ℝ≥0∞} (ht : t < ⊤) :
    poissonHazard ν s (Iio t ×ˢ univ) < ⊤ := by
  rw [poissonHazard_Iio_prod]
  exact ENNReal.mul_lt_top (tsub_le_self.trans_lt ht) (measure_lt_top ν univ)

instance [IsFiniteMeasure ν] (z₀ : E) : IsMarkovKernel (poissonNextKernel ν z₀) := by
  refine ⟨fun s => ?_⟩
  rw [poissonNextKernel_apply]
  exact isProbabilityMeasure_hazardLaw (poissonHazard_singleton_prod s)
    (fun t ht _ => ⟨t + 1, ENNReal.lt_add_right ht.ne one_ne_zero,
      poissonHazard_Iio_prod_lt_top s (ENNReal.add_lt_top.2 ⟨ht, ENNReal.one_lt_top⟩)⟩) z₀

/-- **The hazard measure of the Poisson kernel** is `1{s < t} dt ν(dz)`. -/
theorem markedHazard_poissonNextKernel [IsFiniteMeasure ν] (z₀ : E) (s : ℝ≥0∞) :
    markedHazard (poissonNextKernel ν z₀ s) = poissonHazard ν s := by
  rw [poissonNextKernel_apply]
  exact markedHazard_hazardLaw_of_lt_top (poissonHazard_singleton_prod s)
    (fun t ht => poissonHazard_Iio_prod_lt_top s ht) z₀

/-- **The waiting time is exponential**: after a point at time `s`, the next point comes at or
after time `t` with probability `e^{-(t - s) ν(E)}`. -/
theorem poissonNextKernel_Ici_prod [IsFiniteMeasure ν] (z₀ : E) (s t : ℝ≥0∞) :
    poissonNextKernel ν z₀ s (Ici t ×ˢ univ) = ENNReal.expNeg ((t - s) * ν univ) := by
  rw [poissonNextKernel_apply, hazardLaw_Ici_prod (poissonHazard_singleton_prod s)
    (fun t ht _ => ⟨t + 1, ENNReal.lt_add_right ht.ne one_ne_zero,
      poissonHazard_Iio_prod_lt_top s (ENNReal.add_lt_top.2 ⟨ht, ENNReal.one_lt_top⟩)⟩),
    hazardSurvival, poissonHazard_Iio_prod]

/-- After a point at a finite time, the next point is almost surely at a finite time when
`ν(E) > 0`. -/
theorem poissonNextKernel_singleton_top_prod [IsFiniteMeasure ν] (hν : ν univ ≠ 0) (z₀ : E)
    {s : ℝ≥0∞} (hs : s < ⊤) : poissonNextKernel ν z₀ s ({⊤} ×ˢ univ) = 0 := by
  rw [← Ici_top, poissonNextKernel_Ici_prod, ENNReal.top_sub hs.ne, ENNReal.top_mul hν]
  simp

/-- The next point comes strictly after `s`, or at `t = ∞`. -/
theorem ae_poissonNextKernel_lt_or_eq_top [IsFiniteMeasure ν] (z₀ : E) (s : ℝ≥0∞) :
    ∀ᵐ q ∂(poissonNextKernel ν z₀ s), s < q.1 ∨ q.1 = ⊤ := by
  rw [poissonNextKernel_apply, hazardLaw, ae_add_measure_iff]
  constructor
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    rw [poissonHazard]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    exact Or.inl hq.1
  · refine Measure.ae_smul_measure ?_ _
    exact (ae_dirac_iff (p := fun q : ℝ≥0∞ × E => s < q.1 ∨ q.1 = ⊤)
      ((measurableSet_lt measurable_const measurable_fst).union
        (measurableSet_eq_fun measurable_fst measurable_const))).2 (Or.inr rfl)

/-- Under the Poisson kernel the mark is `z₀` at `t = ∞`. -/
theorem ae_poissonNextKernel_mark [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E)
    (s : ℝ≥0∞) : ∀ᵐ q ∂(poissonNextKernel ν z₀ s), q.1 = ⊤ → q.2 = z₀ := by
  rw [poissonNextKernel_apply]
  exact ae_hazardLaw_mark (poissonHazard_singleton_prod s ⊤) z₀

end Poisson

/-! ### Girsanov's theorem for the Poisson process -/

section PoissonGirsanov

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-- The kernels of a Poisson process with mark intensity `ν`: the next point after the history
`Yₙ` has law `poissonNextKernel ν z₀ Tₙ`. -/
noncomputable def poissonMPPKernel (ν : Measure E) [SFinite ν] (z₀ : E) (n : ℕ) :
    Kernel (Fin (n + 1) → ℝ≥0∞ × E) (ℝ≥0∞ × E) :=
  (poissonNextKernel ν z₀).comap (fun x => (x (Fin.last n)).1) (measurable_pi_apply _).fst

theorem poissonMPPKernel_apply [SFinite ν] (z₀ : E) (n : ℕ) (x : Fin (n + 1) → ℝ≥0∞ × E) :
    poissonMPPKernel ν z₀ n x = poissonNextKernel ν z₀ (x (Fin.last n)).1 :=
  rfl

instance [IsFiniteMeasure ν] (z₀ : E) (n : ℕ) : IsMarkovKernel (poissonMPPKernel ν z₀ n) := by
  unfold poissonMPPKernel
  infer_instance

variable {φ : ℝ≥0∞ × E → ℝ≥0∞} {ε C : ℝ≥0∞}

/-- For a factor `ε ≤ φ ≤ C` with `0 < ε`, `C < ∞`, the Poisson kernel and `φ` satisfy the
hypotheses of Girsanov's theorem. -/
theorem girsanovAdmissible_poissonNextKernel [IsFiniteMeasure ν] [MeasurableSingletonClass E]
    (z₀ : E) (hε : ε ≠ 0) (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C)
    (s : ℝ≥0∞) : GirsanovAdmissible (poissonNextKernel ν z₀ s) φ z₀ := by
  refine GirsanovAdmissible.of_le ?_ hC hφC (fun h0 => ?_) (ae_poissonNextKernel_mark z₀ s)
  · rw [markedHazard_poissonNextKernel]
    exact poissonHazard_singleton_prod s
  rw [← Ici_top, poissonNextKernel_Ici_prod, ENNReal.coe_eq_zero, ENNReal.expNeg_eq_zero_iff] at h0
  have hm : MeasurableSet (Iio (⊤ : ℝ≥0∞) ×ˢ (univ : Set E)) :=
    measurableSet_Iio.prod MeasurableSet.univ
  rw [markedHazard_poissonNextKernel, withDensity_apply _ hm, eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ε * poissonHazard ν s (Iio ⊤ ×ˢ univ) := by
        rw [poissonHazard_Iio_prod, h0, ENNReal.mul_top hε]
    _ = ∫⁻ _ in Iio ⊤ ×ˢ univ, ε ∂poissonHazard ν s := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ q in Iio ⊤ ×ˢ univ, φ q ∂poissonHazard ν s := lintegral_mono fun q => hφε q

/-- For a bounded factor `φ`, `φ(t, z) 1{s < t} dt ν(dz)` is finite on bounded time intervals. -/
theorem withDensity_poissonHazard_Iio_prod_lt_top [IsFiniteMeasure ν] (hC : C ≠ ⊤)
    (hφC : ∀ q, φ q ≤ C) (s : ℝ≥0∞) {t : ℝ≥0∞} (ht : t < ⊤) :
    (poissonHazard ν s).withDensity φ (Iio t ×ˢ univ) < ⊤ := by
  rw [withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ)]
  calc ∫⁻ q in Iio t ×ˢ univ, φ q ∂poissonHazard ν s
      ≤ ∫⁻ _ in Iio t ×ˢ univ, C ∂poissonHazard ν s := lintegral_mono fun q => hφC q
    _ = C * poissonHazard ν s (Iio t ×ˢ univ) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hC) (poissonHazard_Iio_prod_lt_top s ht)

/-- **The hazard measure of the Girsanov–Poisson kernel** is `φ(t, z) 1{Tₙ < t} dt ν(dz)`. -/
theorem markedHazard_girsanovKernel_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) (n : ℕ) (x : Fin (n + 1) → ℝ≥0∞ × E) :
    markedHazard (girsanovKernel (poissonMPPKernel ν z₀ n) (fun p => φ p.2) x) =
      (poissonHazard ν (x (Fin.last n)).1).withDensity φ := by
  have h := markedHazard_girsanovKernel_apply (poissonMPPKernel ν z₀ n) (hφ.comp measurable_snd)
    (z₀ := z₀) (x := x) (girsanovAdmissible_poissonNextKernel z₀ hε hC hφε hφC _) (fun t ht => by
      rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
      exact withDensity_poissonHazard_Iio_prod_lt_top hC hφC _ ht)
  rwa [poissonMPPKernel_apply, markedHazard_poissonNextKernel] at h

/-- `t ↦ φ(t, z) - 1` is integrable on `(a, b] × E` for `b < ∞` and `φ` bounded. -/
theorem integrableOn_toReal_sub_one [IsFiniteMeasure ν] (hφ : Measurable φ) (hC : C ≠ ⊤)
    (hφC : ∀ q, φ q ≤ C) (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b < ⊤) :
    IntegrableOn (fun p => (φ p).toReal - 1) (Ioc a b ×ˢ univ) (ennvolume.prod ν) := by
  refine IntegrableOn.of_bound ?_ (hφ.ennreal_toReal.sub measurable_const).aestronglyMeasurable
    (C.toReal + 1) (ae_of_all _ fun p => ?_)
  · rw [Measure.prod_prod]
    refine ENNReal.mul_lt_top ((measure_mono Ioc_subset_Iic_self).trans_lt ?_) (measure_lt_top _ _)
    rwa [ennvolume_Iic]
  · have h1 : (φ p).toReal ≤ C.toReal := ENNReal.toReal_mono hC (hφC p)
    have h2 : 0 ≤ (φ p).toReal := ENNReal.toReal_nonneg
    have h3 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    constructor <;> linarith

/-- The exponent of Jacod's formula for the Poisson kernel: integrating over `[0, t) × E`
against `1{s < u} du ν(dz)` is integrating over `(s, t] × E` against `du ν(dz)`. -/
theorem setIntegral_poissonHazard_Iio_prod [SFinite ν] (f : ℝ≥0∞ × E → ℝ) (s t : ℝ≥0∞) :
    ∫ p in Iio t ×ˢ univ, f p ∂poissonHazard ν s =
      ∫ p in Ioc s t ×ˢ univ, f p ∂(ennvolume.prod ν) := by
  rw [poissonHazard, Measure.restrict_restrict (measurableSet_Iio.prod MeasurableSet.univ),
    prod_inter_prod, univ_inter, Iio_inter_Ioi]
  refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · exact measure_mono_null (fun p hp => (hp.2 ⟨Ioo_subset_Ioc_self hp.1.1, hp.1.2⟩).elim)
      measure_empty
  · refine measure_mono_null (t := {t} ×ˢ univ) (fun p hp => ⟨?_, mem_univ _⟩) ?_
    · by_contra h
      exact hp.2 ⟨⟨hp.1.1.1, lt_of_le_of_ne hp.1.1.2 h⟩, mem_univ _⟩
    · rw [Measure.prod_prod, ennvolume_singleton, zero_mul]

/-- Additivity of the exponent over adjacent time intervals. -/
theorem setIntegral_Ioc_prod_add [IsFiniteMeasure ν] (hφ : Measurable φ) (hC : C ≠ ⊤)
    (hφC : ∀ q, φ q ≤ C) {a s t : ℝ≥0∞} (has : a ≤ s) (hst : s ≤ t) (ht : t < ⊤) :
    ∫ p in Ioc a s ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) +
        ∫ p in Ioc s t ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) =
      ∫ p in Ioc a t ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν) := by
  rw [← Ioc_union_Ioc_eq_Ioc has hst, union_prod, setIntegral_union
    (disjoint_prod.2 (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl)))
    (measurableSet_Ioc.prod MeasurableSet.univ)
    (integrableOn_toReal_sub_one hφ hC hφC a (hst.trans_lt ht))
    (integrableOn_toReal_sub_one hφ hC hφC s ht)]

variable (ν φ) in
/-- **The likelihood ratio on `σ(Yₙ)`** for a Poisson process with mark intensity `ν` and
a deterministic factor `φ`:
`∏_{k = 1}^{n} φ(Tₖ, Zₖ) · exp(-∫_{(T₀, Tₙ] × E} (φ(s, z) - 1) ds ν(dz))`. -/
noncomputable def poissonGirsanovDensity (n : ℕ) (w : Fin (n + 1) → ℝ≥0∞ × E) : ℝ≥0∞ :=
  (∏ k : Fin n, φ (w k.succ)) * ENNReal.ofReal (Real.exp
    (-∫ p in Ioc (w 0).1 (w (Fin.last n)).1 ×ˢ univ, ((φ p).toReal - 1) ∂(ennvolume.prod ν)))

/-- **Telescoping of Jacod's formula for the Poisson process.** On a history
`Yₙ = (Tᵢ, Zᵢ)_{i ≤ n}` with nondecreasing finite times, the likelihood ratio
`mppGirsanovDensity` of the Poisson process with factor `φ` is
`∏_{k = 1}^{n} φ(Tₖ, Zₖ) · exp(-∫_{(T₀, Tₙ] × E} (φ - 1) ds ν(dz))`. -/
theorem mppGirsanovDensity_poissonMPPKernel [IsFiniteMeasure ν] (z₀ : E) (hφ : Measurable φ)
    (hC : C ≠ ⊤) (hφC : ∀ q, φ q ≤ C) (n : ℕ) (w : Fin (n + 1) → ℝ≥0∞ × E)
    (hw : Monotone fun i => (w i).1) (hlt : (w (Fin.last n)).1 < ⊤) :
    mppGirsanovDensity (poissonMPPKernel ν z₀) (fun _ p => φ p.2) n w =
      poissonGirsanovDensity ν φ n w := by
  induction n with
  | zero => simp [mppGirsanovDensity, poissonGirsanovDensity]
  | succ n ih =>
    set x := Fin.init w with hxdef
    have hx : Monotone fun i => (x i).1 := fun i j hij => hw (Fin.castSucc_le_castSucc_iff.2 hij)
    have hxw : (x (Fin.last n)).1 ≤ (w (Fin.last (n + 1))).1 := hw (Fin.le_last _)
    have hx0 : (x 0).1 ≤ (x (Fin.last n)).1 := hx (Fin.zero_le _)
    have hxlt : (x (Fin.last n)).1 < ⊤ := hxw.trans_lt hlt
    have hLfin : markedHazard (poissonMPPKernel ν z₀ n x)
        (Iio (w (Fin.last (n + 1))).1 ×ˢ univ) ≠ ⊤ := by
      rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
      exact (poissonHazard_Iio_prod_lt_top _ hlt).ne
    have hyfin : ∫⁻ p in Iio (w (Fin.last (n + 1))).1 ×ˢ univ, φ p
        ∂markedHazard (poissonMPPKernel ν z₀ n x) ≠ ⊤ := by
      rw [← withDensity_apply _ (measurableSet_Iio.prod MeasurableSet.univ),
        poissonMPPKernel_apply, markedHazard_poissonNextKernel]
      exact (withDensity_poissonHazard_Iio_prod_lt_top hC hφC _ hlt).ne
    change mppGirsanovDensity (poissonMPPKernel ν z₀) (fun _ p => φ p.2) n x *
      markedGirsanovDensity (poissonMPPKernel ν z₀ n x) φ (w (Fin.last (n + 1))) = _
    rw [ih x hx hxlt, markedGirsanovDensity_eq_mul_exp hφ hlt hLfin hyfin, poissonMPPKernel_apply,
      markedHazard_poissonNextKernel, setIntegral_poissonHazard_Iio_prod,
      poissonGirsanovDensity, poissonGirsanovDensity, show w 0 = x 0 from rfl,
      ← setIntegral_Ioc_prod_add hφ hC hφC hx0 hxw hlt, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le, Fin.prod_univ_castSucc, Fin.succ_last]
    have hk : ∀ k : Fin n, x k.succ = w k.castSucc.succ := fun k => rfl
    simp only [hk]
    ring

/-- **The Poisson process has finite, strictly increasing times.** Under the law of the
marked point process with the Poisson kernels, `ν(E) > 0`, and a first point at a finite time,
the times `Tₙ` are almost surely finite and strictly increasing. -/
theorem ae_mppLaw_poissonMPPKernel [IsFiniteMeasure ν] (hν : ν univ ≠ 0) (z₀ : E)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) :
    ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀),
      StrictMono (fun n => seqTime n ω) ∧ ∀ n, seqTime n ω < ⊤ := by
  have hstep : ∀ n, ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀),
      seqTime n ω < ⊤ → seqTime n ω < seqTime (n + 1) ω ∧ seqTime (n + 1) ω < ⊤ := by
    intro n
    have h1 : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
        (x.1 (Fin.last n)).1 := ((measurable_pi_apply (Fin.last n)).comp measurable_fst).fst
    have h2 : Measurable fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) => x.2.1 :=
      measurable_fst.comp measurable_snd
    refine ae_mppLaw_of_forall (p := fun x : (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) =>
      (x.1 (Fin.last n)).1 < ⊤ → (x.1 (Fin.last n)).1 < x.2.1 ∧ x.2.1 < ⊤)
      ((measurableSet_lt h1 measurable_const).imp
        ((measurableSet_lt h1 h2).inter (measurableSet_lt h2 measurable_const))) fun y => ?_
    by_cases hs : (y (Fin.last n)).1 < ⊤
    · have htop : ∀ᵐ q ∂(poissonNextKernel ν z₀ (y (Fin.last n)).1), q.1 ≠ ⊤ := by
        rw [ae_iff]
        refine measure_mono_null (t := ({⊤} : Set ℝ≥0∞) ×ˢ (univ : Set E))
          (fun q hq => ⟨?_, mem_univ _⟩)
          (poissonNextKernel_singleton_top_prod hν z₀ hs)
        simpa using hq
      rw [poissonMPPKernel_apply]
      filter_upwards [ae_poissonNextKernel_lt_or_eq_top z₀ (y (Fin.last n)).1, htop] with q h1 h2 _
      exact ⟨h1.resolve_right h2, lt_top_iff_ne_top.2 h2⟩
    · exact ae_of_all _ fun q h => absurd h hs
  have h0 : ∀ᵐ ω ∂(mppLaw (poissonMPPKernel ν z₀) μ₀), seqTime 0 ω < ⊤ := by
    refine ae_of_ae_map (f := fun ω : ℕ → ℝ≥0∞ × E => ω 0) (p := fun q : ℝ≥0∞ × E => q.1 < ⊤)
      (measurable_pi_apply 0).aemeasurable ?_
    rw [map_apply_zero_mppLaw]
    exact hμ₀
  filter_upwards [h0, ae_all_iff.2 hstep] with ω h0 hstep
  have hfin : ∀ n, seqTime n ω < ⊤ := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact (hstep n ih).2
  exact ⟨strictMono_nat_of_lt_succ fun n => (hstep n (hfin n)).1, hfin⟩

/-- **Girsanov's theorem for the Poisson process** (Jacod 1975, §5): on `σ(Yₙ)`, the law of
the process with hazard measures `φ(t, z) 1{Tₙ < t} dt ν(dz)` has density
`∏_{k = 1}^{n} φ(Tₖ, Zₖ) · exp(-∫_{(T₀, Tₙ] × E} (φ - 1) ds ν(dz))` with respect to the law of the
Poisson process with mark intensity `ν`. Here `ν` is finite with `ν(E) > 0`, `ε ≤ φ ≤ C` with
`0 < ε` and `C < ∞`, and the first point is at a finite time. -/
theorem map_mppHist_mppLaw_girsanovKernel_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (hν : ν univ ≠ 0) (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0)
    (hC : C ≠ ⊤) (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] (hμ₀ : ∀ᵐ q ∂μ₀, q.1 < ⊤) (n : ℕ) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
      (y := fun p => φ p.2) (hφ.comp measurable_snd)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC hφε hφC (x (Fin.last n)).1
    (mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀).map
        (mppHist seqTime seqMark n) =
      ((mppLaw (poissonMPPKernel ν z₀) μ₀).map (mppHist seqTime seqMark n)).withDensity
        (poissonGirsanovDensity ν φ n) := by
  have _ := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
    (y := fun p => φ p.2) (hφ.comp measurable_snd)
    fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC hφε hφC (x (Fin.last n)).1
  rw [map_mppHist_mppLaw_girsanovKernel (y := fun _ p => φ p.2)
    (fun _ => hφ.comp measurable_snd) n]
  refine withDensity_congr_ae ?_
  have hY := measurable_mppHist (measurable_seqTime (E := E)) measurable_seqMark n
  have hset : MeasurableSet {w : Fin (n + 1) → ℝ≥0∞ × E |
      Monotone (fun i => (w i).1) ∧ (w (Fin.last n)).1 < ⊤} := by
    have : {w : Fin (n + 1) → ℝ≥0∞ × E | Monotone (fun i => (w i).1) ∧ (w (Fin.last n)).1 < ⊤} =
        (⋂ i : Fin n, {w | (w i.castSucc).1 ≤ (w i.succ).1}) ∩ {w | (w (Fin.last n)).1 < ⊤} := by
      ext w
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Fin.monotone_iff_le_succ]
    rw [this]
    exact (MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) measurable_const)
  have hae := (ae_map_iff hY.aemeasurable hset).2 (by
    filter_upwards [ae_mppLaw_poissonMPPKernel hν z₀ hμ₀] with ω h
    exact ⟨fun i j hij => h.1.monotone hij, h.2 n⟩)
  filter_upwards [hae] with w hw
  exact mppGirsanovDensity_poissonMPPKernel z₀ hφ hC hφC n w hw.1 hw.2

/-- **The compensator of the Girsanov–Poisson process** is `φ(t, z) dt ν(dz)` on the intervals
`(Tₙ, Tₙ₊₁]`: written with the kernels, it is `∑ₙ 1{Tₙ < t ≤ Tₙ₊₁} φ(t, z) dt ν(dz)`. -/
theorem mppKernelCompensator_girsanovKernel_poissonMPPKernel [IsFiniteMeasure ν]
    [MeasurableSingletonClass E] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) (ω : ℕ → ℝ≥0∞ × E) :
    mppKernelCompensator seqTime seqMark
        (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) ω =
      Measure.sum fun n => ((ennvolume.prod ν).withDensity φ).restrict
        (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ univ) := by
  rw [mppKernelCompensator_girsanovKernel (y := fun _ p => φ p.2)
    (fun _ => hφ.comp measurable_snd)
    (fun n x => girsanovAdmissible_poissonNextKernel z₀ hε hC hφε hφC (x (Fin.last n)).1)
    (fun n x t ht => by
      rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
      exact withDensity_poissonHazard_Iio_prod_lt_top hC hφC _ ht) ω]
  congr 1
  funext n
  have hm : MeasurableSet (Ioc (seqTime n ω) (seqTime (n + 1) ω) ×ˢ (univ : Set E)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel, poissonHazard,
    ← restrict_withDensity (measurableSet_Ioi.prod MeasurableSet.univ),
    Measure.restrict_restrict hm, prod_inter_prod, univ_inter]
  congr 2
  exact inter_eq_left.2 Ioc_subset_Ioi_self

/-- **Uniqueness**: with the convention that the mark is `z₀` at `t = ∞`, the Girsanov–Poisson
law is the only law with initial law `μ₀` whose conditional laws of the next point have the
hazard measures `φ(t, z) 1{Tₙ < t} dt ν(dz)`, that is, whose compensator is `φ(t, z) dt ν(dz)`. -/
theorem eq_mppLaw_girsanovKernel_poissonMPPKernel_iff [StandardBorelSpace E] [Nonempty E]
    [IsFiniteMeasure ν] (z₀ : E) (hφ : Measurable φ) (hε : ε ≠ 0) (hC : C ≠ ⊤)
    (hφε : ∀ q, ε ≤ φ q) (hφC : ∀ q, φ q ≤ C) {μ₀ : Measure (ℝ≥0∞ × E)}
    [IsProbabilityMeasure μ₀] {Q : Measure (ℕ → ℝ≥0∞ × E)} [IsProbabilityMeasure Q]
    (hQz : ∀ n, ∀ᵐ ω ∂Q, seqTime (n + 1) ω = ⊤ → seqMark (n + 1) ω = z₀) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n)
      (y := fun p => φ p.2) (hφ.comp measurable_snd)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC hφε hφC (x (Fin.last n)).1
    Q = mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) fun p => φ p.2) μ₀ ↔
      Q.map (fun ω => ω 0) = μ₀ ∧ ∀ n, ∀ᵐ x ∂(Q.map (mppHist seqTime seqMark n)),
        markedHazard (condDistrib (mppNext seqTime seqMark n) (mppHist seqTime seqMark n) Q x) =
          (poissonHazard ν (x (Fin.last n)).1).withDensity φ := by
  rw [eq_mppLaw_girsanovKernel_iff (y := fun _ p => φ p.2) (fun _ => hφ.comp measurable_snd)
    (fun n x => girsanovAdmissible_poissonNextKernel z₀ hε hC hφε hφC (x (Fin.last n)).1)
    (fun n x t ht => by
      rw [poissonMPPKernel_apply, markedHazard_poissonNextKernel]
      exact withDensity_poissonHazard_Iio_prod_lt_top hC hφC _ ht) hQz]
  simp only [poissonMPPKernel_apply, markedHazard_poissonNextKernel]

end PoissonGirsanov

/-! ### The exponential of an integral -/

section DoleansDade

/-- **Volterra equation of `e^{-A}`** for `A(s) = ∫_u^s a`, `a` integrable on `[u, v]` (not
necessarily continuous or of constant sign):
`e^{-A(v)} = 1 - ∫_u^v e^{-A(s)} a(s) ds`. -/
theorem exp_neg_intervalIntegral_eq {a : ℝ → ℝ} {u v : ℝ} (ha : IntervalIntegrable a volume u v) :
    Real.exp (-∫ r in u..v, a r) =
      1 - ∫ s in u..v, Real.exp (-∫ r in u..s, a r) * a s := by
  set F : ℝ → ℝ := fun x => ∫ r in u..x, a r with hFdef
  have hF : AbsolutelyContinuousOnInterval F u v :=
    ha.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hK : IsCompact ((fun x => -F x) '' uIcc u v) :=
    isCompact_uIcc.image_of_continuousOn hF.continuousOn.neg
  obtain ⟨K, hLip⟩ := ((Real.contDiff_exp (n := 1)).locallyLipschitz.locallyLipschitzOn
    (s := (fun x => -F x) '' uIcc u v)).exists_lipschitzOnWith_of_compact hK
  have hG : AbsolutelyContinuousOnInterval (Real.exp ∘ fun x => -F x) u v :=
    hLip.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hF.neg
  have hFTC := hG.integral_deriv_eq_sub
  have hderiv : ∀ᵐ x, x ∈ uIoc u v →
      deriv (Real.exp ∘ fun x => -F x) x = -(Real.exp (-F x) * a x) := by
    filter_upwards [ha.ae_hasDerivAt_integral] with x hx hxI
    have h : HasDerivAt (Real.exp ∘ fun x => -F x) (Real.exp (-F x) * -a x) x :=
      (hx (uIoc_subset_uIcc hxI) u left_mem_uIcc).neg.exp
    rw [h.deriv]
    ring
  rw [intervalIntegral.integral_congr_ae hderiv, intervalIntegral.integral_neg] at hFTC
  simp only [Function.comp_apply, hFdef, intervalIntegral.integral_same, neg_zero,
    Real.exp_zero] at hFTC
  linarith

/-- `∫_u^v e^{-∫_c^s a} a(s) ds = e^{-∫_c^u a} - e^{-∫_c^v a}` for `a` locally integrable. -/
theorem integral_exp_neg_intervalIntegral_mul {a : ℝ → ℝ}
    (ha : ∀ u v, IntervalIntegrable a volume u v) (c u v : ℝ) :
    ∫ s in u..v, Real.exp (-∫ r in c..s, a r) * a s =
      Real.exp (-∫ r in c..u, a r) - Real.exp (-∫ r in c..v, a r) := by
  have hsplit : ∀ s, Real.exp (-∫ r in c..s, a r) =
      Real.exp (-∫ r in c..u, a r) * Real.exp (-∫ r in u..s, a r) := fun s => by
    rw [← Real.exp_add, ← neg_add, intervalIntegral.integral_add_adjacent_intervals (ha c u)
      (ha u s)]
  rw [intervalIntegral.integral_congr (g := fun s => Real.exp (-∫ r in c..u, a r) *
      (Real.exp (-∫ r in u..s, a r) * a s)) fun s _ => by rw [hsplit s, mul_assoc],
    intervalIntegral.integral_const_mul, hsplit v]
  linear_combination Real.exp (-∫ r in c..u, a r) * exp_neg_intervalIntegral_eq (ha u v)

/-- The product `∏_{k < m, tₖ ≤ s} jₖ` of the jump factors up to time `s`. -/
noncomputable def jumpProd (t j : ℕ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∏ k ∈ (Finset.range m).filter (fun k => t k ≤ s), j k

/-- **The Doléans-Dade exponential of a pathwise marked point measure**:
`L(s) = ∏_{k < m, tₖ ≤ s} jₖ · exp(-∫_0^s a)`, for jumps at times `t₀ < ⋯ < t_{m-1}` with factors
`jₖ` and a compensating drift `a`. -/
noncomputable def doleansDadeExp (t j : ℕ → ℝ) (a : ℝ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  jumpProd t j m s * Real.exp (-∫ r in 0..s, a r)

theorem measurable_jumpProd (t j : ℕ → ℝ) (m : ℕ) : Measurable (jumpProd t j m) := by
  have : jumpProd t j m = fun s => ∏ k ∈ Finset.range m, if t k ≤ s then j k else 1 := by
    funext s
    rw [jumpProd, Finset.prod_filter]
  rw [this]
  exact Finset.measurable_prod _ fun k _ =>
    Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem abs_jumpProd_le (t j : ℕ → ℝ) (m : ℕ) (s : ℝ) :
    |jumpProd t j m s| ≤ ∑ S ∈ (Finset.range m).powerset, |∏ k ∈ S, j k| :=
  Finset.single_le_sum (f := fun S => |∏ k ∈ S, j k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_powerset.2 (Finset.filter_subset _ _))

theorem intervalIntegrable_doleansDadeExp_mul {a : ℝ → ℝ}
    (ha : ∀ u v, IntervalIntegrable a volume u v) (t j : ℕ → ℝ) (m : ℕ) (u v : ℝ) :
    IntervalIntegrable (fun s => doleansDadeExp t j a m s * a s) volume u v := by
  have h1 : IntervalIntegrable (fun s => jumpProd t j m s * a s) volume u v := by
    have hauv := ha u v
    rw [intervalIntegrable_iff] at hauv ⊢
    exact hauv.bdd_mul (measurable_jumpProd t j m).aestronglyMeasurable
      (ae_of_all _ fun s => (Real.norm_eq_abs _).trans_le (abs_jumpProd_le t j m s))
  have h2 : Continuous fun s => Real.exp (-∫ r in 0..s, a r) :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive ha 0).neg
  refine (h1.mul_continuousOn h2.continuousOn).congr fun s _ => ?_
  simp only [doleansDadeExp]
  ring

/-- **The Doléans-Dade equation, pathwise.** Let `a` be locally integrable, let
`0 < t₀ < t₁ < ⋯` be jump times with jump factors `jₖ`, and let
`L(s) = ∏_{k < m, tₖ ≤ s} jₖ · exp(-∫_0^s a)` (`doleansDadeExp`). Then for `T ≥ 0`
`L(T) = 1 + ∑_{k < m, tₖ ≤ T} L(tₖ-) (jₖ - 1) - ∫_0^T L(s) a(s) ds`, where
`L(tₖ-) := ∏_{i < k} jᵢ · exp(-∫_0^{tₖ} a)` gives the explicit coefficient at each jump.
The jump sum uses weights `jₖ - 1` on the counting measure `ξ = ∑ₖ δ_{tₖ}`, and the drift
integral uses `a(s) ds`. -/
theorem doleansDadeExp_eq {a : ℝ → ℝ} (ha : ∀ u v, IntervalIntegrable a volume u v)
    {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0) (j : ℕ → ℝ) (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    doleansDadeExp t j a m T = 1 +
      ∑ k ∈ (Finset.range m).filter (fun k => t k ≤ T),
        (∏ i ∈ Finset.range k, j i) * Real.exp (-∫ r in 0..t k, a r) * (j k - 1) -
      ∫ s in 0..T, doleansDadeExp t j a m s * a s := by
  induction m generalizing T with
  | zero =>
    simp only [doleansDadeExp, jumpProd, Finset.range_zero, Finset.filter_empty,
      Finset.prod_empty, one_mul, Finset.sum_empty, add_zero]
    exact exp_neg_intervalIntegral_eq (ha 0 T)
  | succ m ih =>
    have hlt : ∀ k < m, t k < t m := fun k hk => ht hk
    have hτ0 : 0 ≤ t m := (ht0.trans_le (ht.monotone (Nat.zero_le m))).le
    by_cases hTτ : T < t m
    · have hfil : ∀ s ≤ T, (Finset.range (m + 1)).filter (fun k => t k ≤ s) =
          (Finset.range m).filter (fun k => t k ≤ s) := fun s hs => by
        have h' : ¬ t m ≤ s := not_le.2 (hs.trans_lt hTτ)
        simp only [Finset.range_add_one, Finset.filter_insert, h', ↓reduceIte]
      have hL : ∀ s ≤ T, doleansDadeExp t j a (m + 1) s = doleansDadeExp t j a m s :=
        fun s hs => by simp only [doleansDadeExp, jumpProd, hfil s hs]
      rw [hL T le_rfl, ih hT, hfil T le_rfl]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hT] at hs
      simp only [hL s hs.2]
    · rw [not_lt] at hTτ
      set P := ∏ i ∈ Finset.range m, j i with hPdef
      have hfilτ : ∀ s, t m ≤ s → (Finset.range m).filter (fun k => t k ≤ s) =
          Finset.range m := fun s hs =>
        Finset.filter_true_of_mem fun k hk => (hlt k (Finset.mem_range.1 hk)).le.trans hs
      have hfil1 : ∀ s, t m ≤ s → (Finset.range (m + 1)).filter (fun k => t k ≤ s) =
          insert m (Finset.range m) := fun s hs => by
        simp only [Finset.range_add_one, Finset.filter_insert, hs, ↓reduceIte, hfilτ s hs]
      have hJ : ∀ s, t m ≤ s → jumpProd t j (m + 1) s = P * j m := fun s hs => by
        rw [jumpProd, hfil1 s hs, Finset.prod_insert Finset.notMem_range_self, mul_comm]
      have hih := ih hτ0
      have hLmτ : doleansDadeExp t j a m (t m) = P * Real.exp (-∫ r in 0..t m, a r) := by
        rw [doleansDadeExp, jumpProd, hfilτ (t m) le_rfl]
      have h1 : ∫ s in 0..t m, doleansDadeExp t j a (m + 1) s * a s =
          ∫ s in 0..t m, doleansDadeExp t j a m s * a s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(Set.countable_singleton (t m)).ae_notMem volume] with s hs hsI
        rw [uIoc_of_le hτ0] at hsI
        have hst : s < t m := lt_of_le_of_ne hsI.2 hs
        have : (Finset.range (m + 1)).filter (fun k => t k ≤ s) =
            (Finset.range m).filter (fun k => t k ≤ s) := by
          have h' : ¬ t m ≤ s := not_le.2 hst
          simp only [Finset.range_add_one, Finset.filter_insert, h', ↓reduceIte]
        simp only [doleansDadeExp, jumpProd, this]
      have h2 : ∫ s in t m..T, doleansDadeExp t j a (m + 1) s * a s =
          P * j m * (Real.exp (-∫ r in 0..t m, a r) - Real.exp (-∫ r in 0..T, a r)) := by
        rw [intervalIntegral.integral_congr (g := fun s =>
          P * j m * (Real.exp (-∫ r in 0..s, a r) * a s)) fun s hs => ?_,
          intervalIntegral.integral_const_mul, integral_exp_neg_intervalIntegral_mul ha]
        rw [uIcc_of_le hTτ] at hs
        simp only [doleansDadeExp, hJ s hs.1]
        ring
      rw [doleansDadeExp, hJ T hTτ, hfil1 T hTτ, ← hfilτ (t m) le_rfl,
        Finset.sum_insert (by simp), ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_doleansDadeExp_mul ha t j (m + 1) 0 (t m))
          (intervalIntegrable_doleansDadeExp_mul ha t j (m + 1) (t m) T), h1, h2, ← hPdef]
      rw [hLmτ] at hih
      linear_combination hih

/-- **The Doléans-Dade equation for marked jumps.** Let `ν` be a finite measure on the marks, `φ`
a bounded measurable factor, and `(tₖ, zₖ)` marked points with `0 < t₀ < t₁ < ⋯`. Then
`L(T) = ∏_{k < m, tₖ ≤ T} φ(tₖ, zₖ) · exp(-∫_0^T ∫_E (φ(s, z) - 1) ν(dz) ds)` satisfies
`L(T) = 1 + ∑_{k < m, tₖ ≤ T} L(tₖ-) (φ(tₖ, zₖ) - 1) - ∫_0^T L(s) ∫_E (φ(s, z) - 1) ν(dz) ds`,
with `L(tₖ-) := ∏_{i < k} φ(tᵢ, zᵢ) · exp(-∫_0^{tₖ} ∫_E (φ - 1) dν ds)`. The right-hand side is
`1 + ∫_{(0, T] × E} L(s-) (φ(s, z) - 1) (ξ - ds ⊗ ν)(ds, dz)` written out, for the counting
measure `ξ = ∑_{k < m} δ_{(tₖ, zₖ)}`. -/
theorem doleansDadeExp_marked_eq {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] {φ : ℝ × E → ℝ} (hφ : Measurable φ) {C : ℝ} (hφC : ∀ q, |φ q| ≤ C)
    {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0) (z : ℕ → E) (m : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    doleansDadeExp t (fun k => φ (t k, z k)) (fun s => ∫ x, (φ (s, x) - 1) ∂ν) m T = 1 +
      ∑ k ∈ (Finset.range m).filter (fun k => t k ≤ T),
        (∏ i ∈ Finset.range k, φ (t i, z i)) *
          Real.exp (-∫ r in 0..t k, ∫ x, (φ (r, x) - 1) ∂ν) * (φ (t k, z k) - 1) -
      ∫ s in 0..T, doleansDadeExp t (fun k => φ (t k, z k)) (fun s => ∫ x, (φ (s, x) - 1) ∂ν) m s *
        ∫ x, (φ (s, x) - 1) ∂ν := by
  refine doleansDadeExp_eq (fun u v => ?_) ht ht0 _ m hT
  have hm : StronglyMeasurable fun s => ∫ x, (φ (s, x) - 1) ∂ν :=
    (hφ.sub measurable_const).stronglyMeasurable.integral_prod_right'
  refine (intervalIntegrable_const (c := (C + 1) * ν.real univ)).mono_fun
    hm.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφC (s, z 0))
  refine (norm_integral_le_of_norm_le_const (C := C + 1) (ae_of_all _ fun x => ?_)).trans ?_
  · exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (by
      rw [abs_one]; linarith [hφC (s, x)]))
  · change _ ≤ ‖(C + 1) * ν.real univ‖
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]

end DoleansDade

end ProbabilityTheory.MarkedPointProcess
