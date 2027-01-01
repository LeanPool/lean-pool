/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteHorizon
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.PotentialOccupation
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.OrderedPotentialOccupation
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.PotentialOccupationExponential
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.PairOccupationPotential
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P7OccupationExponential.OccupationExponentialBound

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Process.Adapted

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponentialAux
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Exponential occupation on a finite Brownian horizon

Occupation functionals and estimates for [BI-4.2].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

/-! ### Occupation functionals -/



example (T : ℝ≥0) :
    occupationTimeMeasure T =
      (volume : Measure ℝ).comap (fun u : Iic T => (u.val : ℝ)) := rfl



example {E : Type*} {T : ℝ≥0} (V : E → ℝ≥0) (X : Iic T → E) :
    potentialOccupation V X =
      ∫⁻ u, (V (X u) : ℝ≥0∞) ∂occupationTimeMeasure T := rfl



example {E : Type*} {T : ℝ≥0} (V : E → ℝ≥0) (X : Iic T → E) (n : ℕ) :
    orderedPotentialOccupation V X n =
      ∫⁻ u in {u : Fin n → Iic T | StrictMono u},
        ∏ i, (V (X (u i)) : ℝ≥0∞)
          ∂Measure.pi (fun _ : Fin n => occupationTimeMeasure T) := rfl



example {E : Type*} {T : ℝ≥0} (α : ℝ≥0) (V : E → ℝ≥0) (X : Iic T → E) :
    potentialOccupationExponential α V X =
      EReal.exp (((α : ℝ≥0∞) *
        (∫⁻ u, (V (X u) : ℝ≥0∞) ∂occupationTimeMeasure T)).toEReal) := rfl



example (V : ℝ → ℝ≥0) (edges : Finset (ι × ι)) (x : ι → ℝ) :
    pairOccupationPotential V edges x =
      ∑ e ∈ edges, V (x e.2 - x e.1) := rfl



example (T α : ℝ≥0) :
    occupationExponentialBound T α =
      (2 : ℝ) ^ ⌈(T : ℝ) * (1 + 4 * (α : ℝ) ^ 2) / Real.pi⌉₊ := rfl

/-! ### Measure and real-integral interfaces -/

/-- The finite time measure is precisely Lebesgue measure on `[0,T]`.
This identifies the time convention in the occupation integrals of [BI-4.2]. -/
theorem map_occupationTimeMeasure_provider (T : ℝ≥0) :
    (occupationTimeMeasure T).map (fun u : Iic T => (u.val : ℝ)) =
      (volume : Measure ℝ).restrict (Icc 0 (T : ℝ)) :=
  OccupationExponential.map_occupationTimeMeasure T

/-- Jointly measurable paths and potentials give measurable occupation
and exponential occupation functionals. This supplies measurable bridge
test functions for [BI-4.3], as well as the expectations in [BI-4.2]. -/
theorem measurable_potentialOccupation_provider
    {E : Type*} [MeasurableSpace E] {T : ℝ≥0}
    (V : E → ℝ≥0) (hV : Measurable V)
    (X : Iic T → Ω → E)
    (hX : Measurable (fun p : Iic T × Ω => X p.1 p.2)) (α : ℝ≥0) :
    Measurable (fun ω => potentialOccupation V (fun u => X u ω)) ∧
      Measurable (fun ω =>
        potentialOccupationExponential α V (fun u => X u ω)) := by
  have hm : Measurable (fun p : Iic T × Ω => (V (X p.1 p.2) : ℝ≥0∞)) :=
    (hV.comp hX).coe_nnreal_ennreal
  have ho : Measurable (fun ω => potentialOccupation V (fun u => X u ω)) :=
    Measurable.lintegral_prod_left hm
  exact ⟨ho, EReal.measurable_exp.comp
    (measurable_coe_ennreal_ereal.comp (measurable_const.mul ho))⟩


/-- For a measurable path, finite occupation is equivalent to ordinary
time integrability; the real integral and exponential then agree with
their nonnegative versions. This is the guarded interface for the real
formulas in [BI-4.2], [BI-4.3], [BI-4.6] and [BI-4.8]. -/
theorem potentialOccupation_real_formula_provider
    {E : Type*} [MeasurableSpace E] {T : ℝ≥0}
    (V : E → ℝ≥0) (hV : Measurable V)
    (X : Iic T → E) (hX : Measurable X) :
    (potentialOccupation V X ≠ ⊤ ↔
      Integrable (fun u => (V (X u) : ℝ)) (occupationTimeMeasure T)) ∧
    (potentialOccupation V X ≠ ⊤ →
      Integrable (fun u => (V (X u) : ℝ)) (occupationTimeMeasure T) ∧
      potentialOccupation V X =
        ENNReal.ofReal (∫ u, (V (X u) : ℝ) ∂occupationTimeMeasure T) ∧
      ∀ α : ℝ≥0,
        potentialOccupationExponential α V X =
          ENNReal.ofReal (Real.exp
            ((α : ℝ) * ∫ u, (V (X u) : ℝ) ∂occupationTimeMeasure T))) := by
  have hm : Measurable (fun u => (V (X u) : ℝ)) := (hV.comp hX).coe_nnreal_real
  have hi : potentialOccupation V X ≠ ⊤ ↔
      Integrable (fun u => (V (X u) : ℝ)) (occupationTimeMeasure T) := by
    rw [Integrable, and_iff_right hm.aestronglyMeasurable,
      hasFiniteIntegral_iff_ofNNReal, ← lt_top_iff_ne_top]
    rfl
  refine ⟨hi, fun h => ⟨hi.mp h, ?_, ?_⟩⟩
  · exact lintegral_coe_eq_integral _ (hi.mp h)
  · intro α
    have heq := lintegral_coe_eq_integral (fun u => V (X u)) (hi.mp h)
    have hn : 0 ≤ ∫ u, (V (X u) : ℝ) ∂occupationTimeMeasure T :=
      integral_nonneg fun u => (V (X u)).val_nonneg
    unfold potentialOccupationExponential
    rw [show potentialOccupation V X = _ from heq,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p := (α : ℝ)) α.val_nonneg,
      show ENNReal.toEReal (ENNReal.ofReal ((α : ℝ) *
        ∫ u, (V (X u) : ℝ) ∂occupationTimeMeasure T)) =
          (((α : ℝ) * ∫ u, (V (X u) : ℝ) ∂occupationTimeMeasure T : ℝ) : EReal) from
        (EReal.coe_ennreal_ofReal.trans (congrArg Real.toEReal (max_eq_left
            (mul_nonneg α.val_nonneg hn)))),
          EReal.exp_coe]



/-- Every measurable path has the ordered-time power expansion of
[BI-4.2], including order zero and zero time horizon. -/
theorem potentialOccupation_pow_eq_ordered
    {E : Type*} [MeasurableSpace E] {T : ℝ≥0}
    (V : E → ℝ≥0) (hV : Measurable V) (X : Iic T → E) (hX : Measurable X) (n : ℕ) :
    potentialOccupation V X ^ n = (n.factorial : ℝ≥0∞) *
      orderedPotentialOccupation V X n := by
  exact OccupationExponentialAux.pow_lintegral_eq_factorial_ordered
    (occupationTimeMeasure T) (fun u => (V (X u) : ℝ≥0∞))
    (hV.comp hX).coe_nnreal_ennreal n

variable {T : ℝ≥0} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
variable {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}

/-- The mass-one heat-density estimate gives expected occupation at most
`sqrt(T/π)`, uniformly over the starting point and potential. This is the
first estimate of [BI-4.2], used also by [BI-4.3], [BI-4.6] and [BI-4.8]. -/
theorem brownian_potentialOccupation_first_moment_provider
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ) :
    (∫⁻ ω, potentialOccupation V (fun u => d + B u ω 0) ∂P) ≤
        ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) ∧
      (∀ᵐ ω ∂P,
        Integrable (fun u => (V (d + B u ω 0) : ℝ))
          (occupationTimeMeasure T) ∧
        potentialOccupation V (fun u => d + B u ω 0) ≠ ⊤) := by
  let := hB.probability
  -- Choose one jointly measurable version, equal to the entire path almost surely.
  have hm (u : Iic T) : Measurable (fun ω => d + B u ω 0) :=
    measurable_const.add ((by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 1) => z 0).comp
      ((hB.adapted u).mono (ℱ.le _) le_rfl))
  obtain ⟨Y, hYm, hYc, hYa⟩ := OccupationExponentialAux.exists_measurable_continuous_version
    (fun u ω => d + B u ω 0) hm (hB.continuous.mono fun ω hω =>
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 1) => d + z 0).comp hω)
  have hOae : (fun ω => potentialOccupation V (fun u => d + B u ω 0)) =ᵐ[P]
      fun ω => potentialOccupation V (fun u => Y u ω) := by
    filter_upwards [hYa] with ω hω
    congr 1
    exact funext fun u => (hω u).symm
  have hOm := (PathLaws.measurable_potentialOccupation_provider V hV Y hYm 0).1
  -- At each positive time, the scalar Gaussian law gives the uniform density bound.
  have ht0 : ∀ᵐ u ∂occupationTimeMeasure T, u ≠ (⟨0, T.val_nonneg⟩ : Iic T) :=
    ae_iff.mpr (by simp)
  have ht : ∀ᵐ u ∂occupationTimeMeasure T,
      (∫⁻ ω, (V (Y u ω) : ℝ≥0∞) ∂P) ≤
        ENNReal.ofReal ((Real.sqrt (4 * Real.pi * (u.val : ℝ)))⁻¹) := by
    filter_upwards [ht0] with u hu
    have hu0 : u.val ≠ 0 := fun h => hu (Subtype.ext h)
    have hl := OccupationExponentialAux.scalar_increment_hasLaw hB
      (⟨0, T.val_nonneg⟩ : Iic T) u (show (⟨0, T.val_nonneg⟩ : Iic T) ≤ u from u.val.val_nonneg)
    have heq : (fun ω => B u ω 0) =ᵐ[P]
        (fun ω => B u ω 0 - B ⟨0, T.val_nonneg⟩ ω 0) := by
      filter_upwards [hB.zero] with ω hω
      rw [hω, PiLp.zero_apply, sub_zero]
    have hl' : HasLaw (fun ω => B u ω 0) (gaussianReal 0 (2 * u.val)) P := by
      have hv : 2 * (u.val - (⟨0, T.val_nonneg⟩ : Iic T).val) = 2 * u.val :=
        congrArg (fun v : ℝ≥0 => 2 * v) (tsub_zero u.val)
      exact hv ▸ hl.congr heq
    calc
      _ = ∫⁻ ω, (V (d + B u ω 0) : ℝ≥0∞) ∂P :=
        lintegral_congr_ae (hYa.mono fun ω hω => congrArg (fun x => (V x : ℝ≥0∞)) (hω u))
      _ = ∫⁻ y, (V (d + y) : ℝ≥0∞) ∂gaussianReal 0 (2 * u.val) :=
        hl'.lintegral_comp ((hV.comp (measurable_const.add
          measurable_id)).coe_nnreal_ennreal.aemeasurable)
      _ ≤ _ := by
        convert OccupationExponentialAux.gaussian_potential_le V hV hmass
          (2 * u.val) (mul_ne_zero (by norm_num) hu0) d using 1
        congr 3
        push_cast
        ring
  -- Tonelli turns the expected occupation into the integral of the density bound.
  have hb : (∫⁻ ω, potentialOccupation V (fun u => d + B u ω 0) ∂P) ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) := by
    rw [lintegral_congr_ae hOae]
    calc
      _ = ∫⁻ u, ∫⁻ ω, (V (Y u ω) : ℝ≥0∞) ∂P ∂occupationTimeMeasure T :=
        (lintegral_lintegral_swap (μ := occupationTimeMeasure T) (ν := P)
          (f := fun u ω => (V (Y u ω) : ℝ≥0∞))
          (hV.coe_nnreal_ennreal.comp hYm).aemeasurable).symm
      _ ≤ ∫⁻ u, ENNReal.ofReal ((Real.sqrt (4 * Real.pi * (u.val : ℝ)))⁻¹)
          ∂occupationTimeMeasure T := lintegral_mono_ae ht
      _ = _ := by
        have hf : Measurable (fun u : ℝ => ENNReal.ofReal ((Real.sqrt (4 * Real.pi * u))⁻¹)) := by
          fun_prop
        rw [← lintegral_map hf (by fun_prop : Measurable fun u : Iic T => (u.val : ℝ)),
          OccupationExponential.map_occupationTimeMeasure]
        exact OccupationExponentialAux.lintegral_heat_normalizer T
  -- A finite nonnegative expectation gives almost-sure finiteness and real integrability.
  have hfin : ∀ᵐ ω ∂P, potentialOccupation V (fun u => d + B u ω 0) ≠ ⊤ := by
    have hfinY := ae_lt_top hOm (lt_of_le_of_lt
      (show (∫⁻ ω, potentialOccupation V (fun u => Y u ω) ∂P) ≤ _ from
        (lintegral_congr_ae hOae).symm ▸ hb) ENNReal.ofReal_lt_top).ne
    filter_upwards [hfinY, hOae] with ω hω heq
    exact heq ▸ hω.ne
  refine ⟨hb, ?_⟩
  filter_upwards [hfin, hB.continuous] with ω hω hc
  have hpath : Measurable (fun u => d + B u ω 0) :=
    ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 1) => d + z 0).comp hc).measurable
  exact ⟨(PathLaws.potentialOccupation_real_formula_provider V hV _ hpath).1.mp hω, hω⟩



/-- The conditional first occupation estimate is uniform after every
deterministic time and under every nonnegative past weight. This is the
shorter-horizon input to the ordered-time induction in [BI-4.2]. -/
theorem brownian_weighted_futureOccupation_le
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ)
    (s : Iic T) (g : Ω → ℝ≥0∞) (hg : Measurable[ℱ s.val] g) :
    (∫⁻ ω, g ω * (∫⁻ u in Ioi s, (V (d + B u ω 0) : ℝ≥0∞)
      ∂occupationTimeMeasure T) ∂P) ≤
        ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) * ∫⁻ ω, g ω ∂P := by
  let := hB.probability
  have hgm : Measurable g := hg.mono (ℱ.le _) le_rfl
  have hm (u : Iic T) : Measurable (fun ω => d + B u ω 0) :=
    measurable_const.add ((by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 1) => z 0).comp
      ((hB.adapted u).mono (ℱ.le _) le_rfl))
  obtain ⟨Y, hYm, _, hYa⟩ := OccupationExponentialAux.exists_measurable_continuous_version
    (fun u ω => d + B u ω 0) hm (hB.continuous.mono fun ω hω =>
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 1) => d + z 0).comp hω)
  have hnorm : (∫⁻ u in Ioi s, ENNReal.ofReal
      ((Real.sqrt (4 * Real.pi * ((u.val : ℝ) - (s.val : ℝ))))⁻¹)
        ∂occupationTimeMeasure T) ≤ ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) := by
    have he : MeasurePreserving (fun u : Iic T => (u.val : ℝ)) (occupationTimeMeasure T)
        ((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))) :=
      ⟨by fun_prop, OccupationExponential.map_occupationTimeMeasure T⟩
    have hf : Measurable (fun u : ℝ => ENNReal.ofReal
        ((Real.sqrt (4 * Real.pi * (u - (s.val : ℝ))))⁻¹)) := by fun_prop
    have h := he.setLIntegral_comp_preimage (s := Ioi (s.val : ℝ)) measurableSet_Ioi hf
    change (∫⁻ u in Ioi s, ENNReal.ofReal
      ((Real.sqrt (4 * Real.pi * ((u.val : ℝ) - (s.val : ℝ))))⁻¹) ∂occupationTimeMeasure T) = _ at h
    rw [h, Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm]
    exact OccupationExponentialAux.lintegral_heat_normalizer_shift T s.val s.val.val_nonneg
  -- Tonelli and weighted Gaussian conditioning control the remaining time integral.
  calc
    _ = ∫⁻ ω, g ω * (∫⁻ u in Ioi s, (V (Y u ω) : ℝ≥0∞)
        ∂occupationTimeMeasure T) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hYa] with ω hω
      congr 1
      apply lintegral_congr
      exact fun u => congrArg (fun x => (V x : ℝ≥0∞)) (hω u).symm
    _ = ∫⁻ u in Ioi s, ∫⁻ ω, g ω * (V (Y u ω) : ℝ≥0∞) ∂P
        ∂occupationTimeMeasure T := by
      calc
        _ = ∫⁻ ω, ∫⁻ u in Ioi s, g ω * (V (Y u ω) : ℝ≥0∞) ∂occupationTimeMeasure T ∂P := by
          apply lintegral_congr_ae
          exact Filter.Eventually.of_forall fun ω =>
            (lintegral_const_mul (g ω)
              (hV.coe_nnreal_ennreal.comp (hYm.of_uncurry_right (y := ω)))).symm
        _ = _ := lintegral_lintegral_swap (f := fun ω u => g ω * (V (Y u ω) : ℝ≥0∞))
          (hgm.comp measurable_fst |>.mul
            (hV.coe_nnreal_ennreal.comp (hYm.comp measurable_swap))).aemeasurable
    _ ≤ ∫⁻ u in Ioi s, ENNReal.ofReal
        ((Real.sqrt (4 * Real.pi * ((u.val : ℝ) - (s.val : ℝ))))⁻¹) *
          (∫⁻ ω, g ω ∂P) ∂occupationTimeMeasure T := by
      apply lintegral_mono_ae
      apply ae_restrict_of_forall_mem measurableSet_Ioi
      intro u hu
      have h := OccupationExponentialAux.brownian_weighted_heat_le hB V hV hmass s u hu d g hg
      have heq := lintegral_congr_ae (hYa.mono fun ω hω =>
        congrArg (fun x => g ω * (V x : ℝ≥0∞)) (hω u))
      exact heq.trans_le h
    _ = (∫⁻ u in Ioi s, ENNReal.ofReal
        ((Real.sqrt (4 * Real.pi * ((u.val : ℝ) - (s.val : ℝ))))⁻¹) ∂occupationTimeMeasure T) *
          ∫⁻ ω, g ω ∂P := lintegral_mul_const _ (by fun_prop)
    _ ≤ _ := mul_le_mul hnorm le_rfl (by positivity) (by positivity)

end PathLaws

end
