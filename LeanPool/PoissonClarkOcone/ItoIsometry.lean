/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/PointProcess/ClarkOcone/ItoIsometry.lean
-/

public import LeanPool.PoissonClarkOcone.Predictable

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Predictable Kabanov–Itô `L²`-Isometry and Conditional Malliavin Derivative

Establishes the predictable Kabanov–Itô `L²`-isometry for compensated Poisson stochastic integrals
`poissonKabanovInt` on general `σ`-finite Poisson random measures and proves the conditional
Malliavin derivative identity `Π_Λ[addOneDiff G p | productLeftHistory Y p.1] =ᵐ[Π_Λ] U (p, ·)`
for bounded predictable divergences on `(0, S] × Y`.

## Main declarations

* `TauCeti.Probability.IsPoissonRandomMeasure.memLp_poissonKabanovInt_two`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_sq_poissonKabanovInt_of_predictable`:
  predictable Kabanov–Itô `L²`-isometry on general `σ`-finite Poisson random measures.
* `TauCeti.Probability.exists_measurable_ae_eq_poissonKabanovInt_of_predictable`:
  Giry-measurable modification of a bounded predictable divergence on `(0, S] × Y`.
* `TauCeti.Probability.integrable_prod_addOneDiff_of_ae_eq_poissonKabanovInt`:
  local `L¹` integrability of `(p, μ) ↦ addOneDiff G p μ` on `(0, S] × A` (`μ_y A < ∞`).
* `TauCeti.Probability.condExp_addOneDiff_ae_eq_of_predictable`:
  conditional Malliavin derivative identity `Π_Λ[addOneDiff G p | ℋ_{p₁-}] =ᵐ[Π_Λ] U (p, ·)`
  for `Λ`-a.e. `p ∈ Ioc 0 S ×ˢ univ`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace TauCeti.Probability

/-! ### Predictable Kabanov–Itô `L²`-Isometry -/

section PredictableItoIsometry

private lemma measurable_poissonKabanovInt_of_bounded_finite {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) {B : Set X} (hB : MeasurableSet B) (hΛB : Λ B < ∞)
    {u : X × Measure X → ℝ} (hu : Measurable u) {C : ℝ} (hC0 : 0 ≤ C)
    (hu_bdd : ∀ x μ, |u (x, μ)| ≤ B.indicator (fun _ ↦ C) x) :
    ∃ G : Measure X → ℝ, Measurable G ∧
      ∀ μ : Measure X, μ B < ∞ → G μ = poissonKabanovInt Λ u μ := by
  have hu_B_eq (x : X) (μ : Measure X) : u (x, μ) = B.indicator (fun z ↦ u (z, μ)) x := by
    by_cases hx : x ∈ B
    · simp [hx]
    · have h0 := hu_bdd x μ
      rw [indicator_of_notMem hx] at h0
      simp [hx, abs_nonpos_iff.mp h0]
  let uPos : X × Measure X → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (max (u q) 0)
  let uNeg : X × Measure X → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (max (-u q) 0)
  let uAddPos : X × Measure X → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (max (u (q.1, q.2 + Measure.dirac q.1)) 0)
  let uAddNeg : X × Measure X → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (max (-u (q.1, q.2 + Measure.dirac q.1)) 0)
  have huPos_m : Measurable uPos := (hu.max measurable_const).ennreal_ofReal
  have huNeg_m : Measurable uNeg := (hu.neg.max measurable_const).ennreal_ofReal
  have hu_add_m : Measurable fun q : X × Measure X ↦ u (q.1, q.2 + Measure.dirac q.1) :=
    hu.comp (measurable_fst.prodMk
      (measurable_snd.add (Measure.measurable_dirac.comp measurable_fst)))
  have huAddPos_m : Measurable uAddPos := (hu_add_m.max measurable_const).ennreal_ofReal
  have huAddNeg_m : Measurable uAddNeg := (hu_add_m.neg.max measurable_const).ennreal_ofReal
  let IμPos : Measure X → ℝ := fun μ ↦
    ({p : Unit × Measure X | p.2 B < ∞}.indicator
      (fun p ↦ ∫⁻ x in B, uPos (x, p.2) ∂p.2) ((), μ)).toReal
  let IμNeg : Measure X → ℝ := fun μ ↦
    ({p : Unit × Measure X | p.2 B < ∞}.indicator
      (fun p ↦ ∫⁻ x in B, uNeg (x, p.2) ∂p.2) ((), μ)).toReal
  have hIμPos_m : Measurable IμPos :=
    ((Measure.measurable_indicator_lt_top_setLIntegral_param (α := Unit) hB
      (huPos_m.comp measurable_snd)).comp
        ((measurable_const (a := ())).prodMk measurable_id)).ennreal_toReal
  have hIμNeg_m : Measurable IμNeg :=
    ((Measure.measurable_indicator_lt_top_setLIntegral_param (α := Unit) hB
      (huNeg_m.comp measurable_snd)).comp
        ((measurable_const (a := ())).prodMk measurable_id)).ennreal_toReal
  let IΛPos : Measure X → ℝ := fun μ ↦ (∫⁻ x in B, uAddPos (x, μ) ∂Λ).toReal
  let IΛNeg : Measure X → ℝ := fun μ ↦ (∫⁻ x in B, uAddNeg (x, μ) ∂Λ).toReal
  have hIΛPos_m : Measurable IΛPos := by
    have : SigmaFinite (Λ.restrict B) := (isFiniteMeasure_restrict.mpr hΛB.ne).toSigmaFinite
    exact ((huAddPos_m.comp measurable_swap).lintegral_prod_right').ennreal_toReal
  have hIΛNeg_m : Measurable IΛNeg := by
    have : SigmaFinite (Λ.restrict B) := (isFiniteMeasure_restrict.mpr hΛB.ne).toSigmaFinite
    exact ((huAddNeg_m.comp measurable_swap).lintegral_prod_right').ennreal_toReal
  let G : Measure X → ℝ := fun μ ↦ (IμPos μ - IμNeg μ) - (IΛPos μ - IΛNeg μ)
  refine ⟨G, (hIμPos_m.sub hIμNeg_m).sub (hIΛPos_m.sub hIΛNeg_m), fun μ hμB ↦ ?_⟩
  have hu_bdd_all (x : X) (ν : Measure X) : |u (x, ν)| ≤ C := by
    have h := hu_bdd x ν
    by_cases hx : x ∈ B
    · simpa [hx] using h
    · simp only [indicator_of_notMem hx] at h; exact h.trans hC0
  have hint_set_of (ν : Measure X) (hνB : ν B < ∞) (f : X → ℝ) (hf : Measurable f)
      (hfb : ∀ x, |f x| ≤ C) (hf0 : ∀ x ∉ B, f x = 0) :
      ∫ x, f x ∂ν =
        (∫⁻ x in B, ENNReal.ofReal (max (f x) 0) ∂ν).toReal -
          (∫⁻ x in B, ENNReal.ofReal (max (-f x) 0) ∂ν).toReal := by
    have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr hνB.ne
    have hpos_int : Integrable (fun x ↦ max (f x) 0) (ν.restrict B) :=
      Integrable.of_bound (hf.max measurable_const).aestronglyMeasurable C
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le ((le_abs_self _).trans (hfb x)) hC0)
    have hneg_int : Integrable (fun x ↦ max (-f x) 0) (ν.restrict B) :=
      Integrable.of_bound (hf.neg.max measurable_const).aestronglyMeasurable C
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le ((neg_le_abs _).trans (hfb x)) hC0)
    have hpos_eq : (∫⁻ x in B, ENNReal.ofReal (max (f x) 0) ∂ν).toReal =
        ∫ x in B, max (f x) 0 ∂ν :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
        (hf.max measurable_const).aestronglyMeasurable).symm
    have hneg_eq : (∫⁻ x in B, ENNReal.ofReal (max (-f x) 0) ∂ν).toReal =
        ∫ x in B, max (-f x) 0 ∂ν :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
        (hf.neg.max measurable_const).aestronglyMeasurable).symm
    have hB_eq : ∫ x, f x ∂ν = ∫ x in B, f x ∂ν := by
      rw [← integral_indicator hB]
      congr 1; ext x; by_cases hx : x ∈ B <;> simp [hx, hf0]
    rw [hB_eq, hpos_eq, hneg_eq, ← integral_sub hpos_int hneg_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ (max_zero_sub_max_neg_zero_eq_self (f x)).symm)
  have h1 := hint_set_of μ hμB (fun x ↦ u (x, μ))
    (hu.comp (measurable_id.prodMk measurable_const)) (fun x ↦ hu_bdd_all x μ)
    fun x hx ↦ by rw [hu_B_eq x μ, indicator_of_notMem hx]
  have h2 := hint_set_of Λ hΛB (fun x ↦ u (x, μ + Measure.dirac x))
    (hu_add_m.comp (measurable_id.prodMk measurable_const))
    (fun x ↦ hu_bdd_all x (μ + Measure.dirac x))
    fun x hx ↦ by rw [hu_B_eq x _, indicator_of_notMem hx]
  have hIμP : IμPos μ = (∫⁻ x in B, uPos (x, μ) ∂μ).toReal := by
    dsimp only [IμPos]; rw [indicator_of_mem (by simpa using hμB)]
  have hIμN : IμNeg μ = (∫⁻ x in B, uNeg (x, μ) ∂μ).toReal := by
    dsimp only [IμNeg]; rw [indicator_of_mem (by simpa using hμB)]
  rw [poissonKabanovInt_apply, h1, h2]
  dsimp only [G]
  rw [hIμP, hIμN]

private lemma memLp_measureReal_poisson {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (hp : IsPoissonRandomMeasure P N Λ) {B : Set X} (hB : MeasurableSet B) (hΛB : Λ B < ∞) :
    MemLp (fun ω ↦ (N ω).real B) 2 P := by
  let := hp.isProbabilityMeasure
  let Z : Ω → ℕ := fun ω ↦ ⌊(N ω B).toNNReal⌋₊
  have hZ_m : Measurable Z :=
    Nat.measurable_floor.comp ((Measure.measurable_coe hB).comp hp.measurable).ennreal_toNNReal
  have hZ_law : HasLaw Z (poissonMeasure (Λ B).toNNReal) P := hp.hasLaw_natFloor hB hΛB
  have hZ_cast : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure (Λ B).toNNReal) := by
    have hm := memLp_id_map_cast_poissonMeasure (Λ B).toNNReal 2
    have hmap : (poissonMeasure (Λ B).toNNReal).map (Nat.cast : ℕ → ℝ) = Po(ℝ, (Λ B).toNNReal) :=
      rfl
    have hmp : MeasurePreserving (Nat.cast : ℕ → ℝ) (poissonMeasure (Λ B).toNNReal)
        Po(ℝ, (Λ B).toNNReal) := ⟨Measurable.of_discrete, hmap⟩
    exact (hm.comp_measurePreserving hmp : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 _)
  have hZ_mem : MemLp (fun ω ↦ (Z ω : ℝ)) 2 P :=
    hZ_cast.comp_measurePreserving ⟨hZ_m, hZ_law.map_eq⟩
  have hae_eq : (fun ω ↦ (Z ω : ℝ)) =ᵐ[P] fun ω ↦ (N ω).real B :=
    (hp.ae_exists_eq_natCast hB hΛB).mono fun ω ⟨k, hk⟩ ↦ by
      dsimp only [Z, Measure.real]; simp [hk]
  exact hZ_mem.ae_eq hae_eq

private lemma integrable_of_bounded_support {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {B : Set X} (hB : MeasurableSet B) (hνB : ν B < ∞)
    {f : X → ℝ} (hf : Measurable f) {K : ℝ} (hK0 : 0 ≤ K)
    (hfB : ∀ x, |f x| ≤ B.indicator (fun _ ↦ K) x) :
    Integrable f ν := by
  have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr hνB.ne
  have heq : f = B.indicator f := by
    ext x; by_cases hx : x ∈ B
    · simp [hx]
    · have h0 := hfB x; rw [indicator_of_notMem hx] at h0
      simp [hx, abs_nonpos_iff.mp h0]
  rw [heq, integrable_indicator_iff hB]
  refine Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; have h := hfB x
  by_cases hx : x ∈ B
  · simpa [hx] using h
  · simp only [indicator_of_notMem hx] at h; exact h.trans hK0

private lemma abs_le_const_of_abs_le_indicator {α : Type*} {B : Set α} {C : ℝ} (hC0 : 0 ≤ C)
    {x : α} {v : ℝ} (hv : |v| ≤ B.indicator (fun _ ↦ C) x) : |v| ≤ C := by
  by_cases hx : x ∈ B
  · simpa [hx] using hv
  · simp only [indicator_of_notMem hx] at hv; exact hv.trans hC0

private lemma integrable_indicator_const_mul_prod {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {μ : Measure α} {P : Measure Ω} {B : Set α} (hB : MeasurableSet B)
    (hμB : μ B < ∞) (C : ℝ) {g : Ω → ℝ} (hg : Integrable g P) :
    Integrable (fun q : α × Ω ↦ B.indicator (fun _ ↦ C) q.1 * g q.2) (μ.prod P) := by
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hμB.ne
  exact ((integrableOn_const (C := C) (hs := hμB.ne)).integrable_indicator hB).mul_prod hg

/-- A predictable integrand bounded by `C` and supported in `B` has compensated divergence at most
`C * (μ B + Λ B)` at every configuration `μ` with `μ B < ∞`. -/
private lemma abs_poissonKabanovInt_le_of_bounded_predictable {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hU : IsPredictableConfigIntegrand U) {B : Set (ℝ × Y)} (hB : MeasurableSet B)
    (hΛB : Λ B < ∞) {C : ℝ} (hC0 : 0 ≤ C)
    (hUB : ∀ p μ, |U (p, μ)| ≤ B.indicator (fun _ ↦ C) p)
    {μ : Measure (ℝ × Y)} (hμB : μ B < ∞) :
    |poissonKabanovInt Λ U μ| ≤ C * (μ.real B + Λ.real B) := by
  rw [poissonKabanovInt_of_predictable hU]
  have hle_of (ν : Measure (ℝ × Y)) (hνB : ν B < ∞) :
      |∫ p, U (p, μ) ∂ν| ≤ C * ν.real B := by
    refine abs_integral_le_integral_abs.trans ?_
    have heq1 : (fun p ↦ |U (p, μ)|) = B.indicator (fun p ↦ |U (p, μ)|) := by
      ext p; by_cases hpB : p ∈ B
      · simp [hpB]
      · have h0 := hUB p μ; rw [indicator_of_notMem hpB] at h0
        simp [hpB, abs_nonpos_iff.mp h0]
    rw [heq1, integral_indicator hB]
    have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr hνB.ne
    calc ∫ p in B, |U (p, μ)| ∂ν
        ≤ ∫ _ in B, C ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_const C)
          (ae_of_all _ fun p ↦ abs_le_const_of_abs_le_indicator hC0 (hUB p _))
      _ = C * ν.real B := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc |(∫ p, U (p, μ) ∂μ) - ∫ p, U (p, μ) ∂Λ|
      ≤ |∫ p, U (p, μ) ∂μ| + |∫ p, U (p, μ) ∂Λ| := abs_sub _ _
    _ ≤ C * μ.real B + C * Λ.real B := add_le_add (hle_of μ hμB) (hle_of Λ hΛB)
    _ = C * (μ.real B + Λ.real B) := by ring

/-- For a predictable integrand `U`, the factor `U (p, ν)` can be moved inside the compensated
divergence of the add-one difference of `U` at `p`. -/
private lemma mul_poissonKabanovInt_addOne_sub_eq {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hU : IsPredictableConfigIntegrand U) (p : ℝ × Y) (ν : Measure (ℝ × Y)) :
    U (p, ν) * poissonKabanovInt Λ (fun r ↦ U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2)) ν =
      poissonKabanovInt Λ
        (fun r ↦ U (p, r.2) * (U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2))) ν := by
  rw [poissonKabanovInt_apply, poissonKabanovInt_apply, mul_sub, ← integral_const_mul,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only
  by_cases hrp : r.1 ≤ p.1
  · have h1 : U (r, ν + Measure.dirac r + Measure.dirac p) = U (r, ν + Measure.dirac r) :=
      eq_of_measurable_productLeftHistory_add_dirac hrp p.2 (hU.measurable_apply r) _
    rw [h1, sub_self, mul_zero, mul_zero]
  · have hpr : p.1 ≤ r.1 := le_of_not_ge hrp
    have hp_inv : U (p, ν + Measure.dirac r) = U (p, ν) :=
      eq_of_measurable_productLeftHistory_add_dirac hpr r.2 (hU.measurable_apply p) _
    rw [hp_inv]

/-- The cross term in the `L²`-isometry vanishes: for a bounded predictable integrand `U` with
support of finite intensity, `U (p, N)` is orthogonal to the compensated divergence of the add-one
difference of `U` at `p`. -/
private lemma integral_mul_poissonKabanovInt_addOne_sub_eq_zero {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure (ℝ × Y)} {Λ : Measure (ℝ × Y)}
    [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    {B : Set (ℝ × Y)} (hB : MeasurableSet B) (hΛB : Λ B < ∞) {C : ℝ} (hC0 : 0 ≤ C)
    (hUB : ∀ p μ, |U (p, μ)| ≤ B.indicator (fun _ ↦ C) p) (p : ℝ × Y) :
    ∫ ω, U (p, N ω) *
      poissonKabanovInt Λ (fun r ↦ U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2)) (N ω) ∂P =
        0 := by
  let := hp.isProbabilityMeasure
  have hU_m := hU.measurable
  let V : (ℝ × Y) × Measure (ℝ × Y) → ℝ :=
    fun r ↦ U (p, r.2) * (U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2))
  have hV_m : Measurable V :=
    (hU_m.comp (measurable_const.prodMk measurable_snd)).mul
      ((hU_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hU_m)
  have hV_int :
      Integrable (fun q : (ℝ × Y) × Ω ↦ V (q.1, N q.2 + Measure.dirac q.1)) (Λ.prod P) := by
    have hm_Vadd : Measurable fun q : (ℝ × Y) × Ω ↦ V (q.1, N q.2 + Measure.dirac q.1) :=
      hV_m.comp (measurable_fst.prodMk
        ((hp.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)))
    refine (integrable_indicator_const_mul_prod hB hΛB (2 * C ^ 2)
      (integrable_const (1 : ℝ))).mono' hm_Vadd.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, mul_one]; dsimp only [V]
    by_cases hqB : q.1 ∈ B
    · simp only [indicator_of_mem hqB]
      have h1 : |U (p, N q.2 + Measure.dirac q.1)| ≤ C :=
        abs_le_const_of_abs_le_indicator hC0 (hUB p _)
      have h2 : |U (q.1, N q.2 + Measure.dirac q.1 + Measure.dirac p) -
          U (q.1, N q.2 + Measure.dirac q.1)| ≤ 2 * C := by
        have ha := abs_le_const_of_abs_le_indicator hC0
          (hUB q.1 (N q.2 + Measure.dirac q.1 + Measure.dirac p))
        have hb := abs_le_const_of_abs_le_indicator hC0 (hUB q.1 (N q.2 + Measure.dirac q.1))
        linarith [abs_sub (U (q.1, N q.2 + Measure.dirac q.1 + Measure.dirac p))
          (U (q.1, N q.2 + Measure.dirac q.1))]
      rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) hC0).trans_eq (by ring)
    · have h0 := hUB q.1 (N q.2 + Measure.dirac q.1 + Measure.dirac p)
      have h0' := hUB q.1 (N q.2 + Measure.dirac q.1)
      rw [indicator_of_notMem hqB] at h0 h0'
      simp [hqB, abs_nonpos_iff.mp h0, abs_nonpos_iff.mp h0']
  simp_rw [mul_poissonKabanovInt_addOne_sub_eq hU p]
  exact hp.integral_poissonKabanovInt_eq_zero hV_m hV_int

private lemma poissonKabanovInt_sq_of_bounded_predictable {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure (ℝ × Y)} {Λ : Measure (ℝ × Y)}
    [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    {B : Set (ℝ × Y)} (hB : MeasurableSet B) (hΛB : Λ B < ∞) {C : ℝ} (hC0 : 0 ≤ C)
    (hUB : ∀ p μ, |U (p, μ)| ≤ B.indicator (fun _ ↦ C) p) :
    MemLp (fun ω ↦ poissonKabanovInt Λ U (N ω)) 2 P ∧
      ∫ ω, (poissonKabanovInt Λ U (N ω)) ^ 2 ∂P =
        ∫ q : (ℝ × Y) × Ω, U (q.1, N q.2) ^ 2 ∂(Λ.prod P) := by
  let := hp.isProbabilityMeasure
  have hU_m := hU.measurable
  have hUB_add (p : ℝ × Y) (μ : Measure (ℝ × Y)) : U (p, μ + Measure.dirac p) = U (p, μ) :=
    eq_of_measurable_productLeftHistory_add_dirac le_rfl p.2 (hU.measurable_apply p) μ
  have hNB_fin : ∀ᵐ ω ∂P, N ω B < ∞ := hp.ae_lt_top hB hΛB
  have hN_count_L2 := memLp_measureReal_poisson hp hB hΛB
  obtain ⟨G, hG_m, hG_eq⟩ := measurable_poissonKabanovInt_of_bounded_finite Λ hB hΛB hU_m hC0 hUB
  have hG_ae : (fun ω ↦ G (N ω)) =ᵐ[P] fun ω ↦ poissonKabanovInt Λ U (N ω) :=
    hNB_fin.mono fun ω hω ↦ hG_eq (N ω) hω
  have hG_bound : ∀ᵐ ω ∂P, |G (N ω)| ≤ C * ((N ω).real B + Λ.real B) := by
    filter_upwards [hNB_fin] with ω hω
    rw [hG_eq (N ω) hω]
    exact abs_poissonKabanovInt_le_of_bounded_predictable hU hB hΛB hC0 hUB hω
  have hRHS_mem : MemLp (fun ω ↦ C * ((N ω).real B + Λ.real B)) 2 P :=
    (hN_count_L2.add (memLp_const _)).const_mul C
  have hG_mem : MemLp (fun ω ↦ G (N ω)) 2 P :=
    hRHS_mem.mono' (hG_m.comp hp.measurable).aestronglyMeasurable
      (hG_bound.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have hδ_mem : MemLp (fun ω ↦ poissonKabanovInt Λ U (N ω)) 2 P := hG_mem.ae_eq hG_ae
  have hU_int_prod : Integrable (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2 + Measure.dirac q.1))
      (Λ.prod P) := by
    have hm_add : Measurable fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2 + Measure.dirac q.1) :=
      hU_m.comp (measurable_fst.prodMk
        ((hp.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)))
    refine (integrable_indicator_const_mul_prod hB hΛB C (integrable_const (1 : ℝ))).mono'
      hm_add.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, mul_one]; exact hUB q.1 (N q.2 + Measure.dirac q.1)
  have hNB_fin_prod : ∀ᵐ q : (ℝ × Y) × Ω ∂(Λ.prod P), N q.2 B < ∞ :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hNB_fin
  have hGU_int_add : Integrable (fun q : (ℝ × Y) × Ω ↦
      G (N q.2 + Measure.dirac q.1) * U (q.1, N q.2 + Measure.dirac q.1)) (Λ.prod P) := by
    have hm_Gadd : Measurable fun q : (ℝ × Y) × Ω ↦ G (N q.2 + Measure.dirac q.1) :=
      hG_m.comp ((hp.measurable.comp measurable_snd).add
        (Measure.measurable_dirac.comp measurable_fst))
    have hm_Uadd : Measurable fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2 + Measure.dirac q.1) :=
      hU_m.comp (measurable_fst.prodMk
        ((hp.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)))
    have hae_le : ∀ᵐ q : (ℝ × Y) × Ω ∂(Λ.prod P),
        ‖G (N q.2 + Measure.dirac q.1) * U (q.1, N q.2 + Measure.dirac q.1)‖ ≤
          B.indicator (fun _ ↦ C) q.1 * (C * ((N q.2).real B + 1 + Λ.real B)) := by
      filter_upwards [hNB_fin_prod] with q hqB
      have haddB : (N q.2 + Measure.dirac q.1) B < ∞ := by
        rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨hqB, measure_lt_top _ _⟩
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |G (N q.2 + Measure.dirac q.1)| ≤ C * ((N q.2).real B + 1 + Λ.real B) := by
        rw [hG_eq _ haddB]
        refine (abs_poissonKabanovInt_le_of_bounded_predictable hU hB hΛB hC0 hUB haddB).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hC0
        rw [measureReal_add_apply hqB.ne (measure_ne_top (Measure.dirac q.1) B)]
        have hd1 : (Measure.dirac q.1).real B ≤ 1 := by
          rw [measureReal_def, Measure.dirac_apply' _ hB]
          by_cases hx : q.1 ∈ B <;> simp [hx]
        linarith
      have h2 := hUB q.1 (N q.2 + Measure.dirac q.1)
      calc |G (N q.2 + Measure.dirac q.1)| * |U (q.1, N q.2 + Measure.dirac q.1)|
          ≤ (C * ((N q.2).real B + 1 + Λ.real B)) * B.indicator (fun _ ↦ C) q.1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = B.indicator (fun _ ↦ C) q.1 * (C * ((N q.2).real B + 1 + Λ.real B)) := by ring
    have hright : Integrable (fun ω ↦ C * ((N ω).real B + 1 + Λ.real B)) P :=
      (((hN_count_L2.integrable one_le_two).add (integrable_const 1)).add
        (integrable_const _)).const_mul C
    exact (integrable_indicator_const_mul_prod hB hΛB C hright).mono'
      (hm_Gadd.mul hm_Uadd).aestronglyMeasurable hae_le
  have hGU_int : Integrable (fun q : (ℝ × Y) × Ω ↦
      G (N q.2) * U (q.1, N q.2 + Measure.dirac q.1)) (Λ.prod P) := by
    have hm_G : Measurable fun q : (ℝ × Y) × Ω ↦ G (N q.2) :=
      hG_m.comp (hp.measurable.comp measurable_snd)
    have hm_Uadd : Measurable fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2 + Measure.dirac q.1) :=
      hU_m.comp (measurable_fst.prodMk
        ((hp.measurable.comp measurable_snd).add (Measure.measurable_dirac.comp measurable_fst)))
    have hright : Integrable (fun ω ↦ |G (N ω)|) P := (hG_mem.integrable one_le_two).norm
    exact (integrable_indicator_const_mul_prod hB hΛB C hright).mono'
      (hm_G.mul hm_Uadd).aestronglyMeasurable (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul (hUB q.1 _) le_rfl (abs_nonneg _) (indicator_nonneg (fun _ _ ↦ hC0) _))
  obtain ⟨_, hIBP⟩ := hp.integral_mul_poissonKabanovInt hG_m hU_m hU_int_prod hGU_int_add hGU_int
  have hLHS_eq : ∫ ω, (poissonKabanovInt Λ U (N ω)) ^ 2 ∂P =
      ∫ ω, G (N ω) * poissonKabanovInt Λ U (N ω) ∂P :=
    integral_congr_ae (hG_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [← hω, sq])
  have hcomm_prod : ∀ᵐ q : (ℝ × Y) × Ω ∂(Λ.prod P),
      addOneDiff G q.1 (N q.2) * U (q.1, N q.2 + Measure.dirac q.1) =
        U (q.1, N q.2) ^ 2 + U (q.1, N q.2) *
          poissonKabanovInt Λ
            (fun r ↦ U (r.1, r.2 + Measure.dirac q.1) - U (r.1, r.2)) (N q.2) := by
    filter_upwards [hNB_fin_prod] with q hqB
    have hq_addB : (N q.2 + Measure.dirac q.1) B < ∞ := by
      rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨hqB, measure_lt_top _ _⟩
    rw [addOneDiff_apply, hG_eq (N q.2 + Measure.dirac q.1) hq_addB, hG_eq (N q.2) hqB]
    have hμ1 := integrable_of_bounded_support hB hqB
      (hU_m.comp (measurable_id.prodMk measurable_const)) hC0 fun r ↦ hUB r (N q.2)
    have hμ2 := integrable_of_bounded_support hB hqB
      (hU_m.comp (measurable_id.prodMk measurable_const)) hC0
      fun r ↦ hUB r (N q.2 + Measure.dirac q.1)
    have hΛ1 := integrable_of_bounded_support hB hΛB
      ((hU_m.comp (measurable_fst.prodMk (measurable_snd.add
        (Measure.measurable_dirac.comp measurable_fst)))).comp
          (measurable_id.prodMk measurable_const))
      hC0 fun r ↦ hUB r (N q.2 + Measure.dirac r)
    have hΛ2 := integrable_of_bounded_support hB hΛB
      ((hU_m.comp (measurable_fst.prodMk ((measurable_snd.add measurable_const).add
        (Measure.measurable_dirac.comp measurable_fst)))).comp
          (measurable_id.prodMk measurable_const))
      hC0 fun r ↦ hUB r (N q.2 + Measure.dirac q.1 + Measure.dirac r)
    have hcomm := addOneDiff_poissonKabanovInt hU_m (x := q.1) (μ := N q.2) hμ1 hμ2 hΛ1 hΛ2
    rw [addOneDiff_apply] at hcomm
    rw [hcomm, hUB_add q.1 (N q.2)]
    ring
  have hU_sq_int : Integrable (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2) ^ 2) (Λ.prod P) := by
    have hm_sq : Measurable fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2) ^ 2 :=
      (hU_m.comp (measurable_fst.prodMk (hp.measurable.comp measurable_snd))).pow_const 2
    refine (integrable_indicator_const_mul_prod hB hΛB (C ^ 2)
      (integrable_const (1 : ℝ))).mono' hm_sq.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one]
    by_cases hqB : q.1 ∈ B
    · simp only [indicator_of_mem hqB]
      have h1 := abs_le_const_of_abs_le_indicator hC0 (hUB q.1 (N q.2))
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · have h0 := hUB q.1 (N q.2); rw [indicator_of_notMem hqB] at h0
      simp [hqB, abs_nonpos_iff.mp h0]
  have hDF_int_prod : Integrable (fun q : (ℝ × Y) × Ω ↦
      addOneDiff G q.1 (N q.2) * U (q.1, N q.2 + Measure.dirac q.1)) (Λ.prod P) :=
    (hGU_int_add.sub hGU_int).congr (ae_of_all _ fun q ↦ by
      simp only [Pi.sub_apply, addOneDiff_apply]; ring)
  have hcross_int : Integrable (fun q : (ℝ × Y) × Ω ↦
      U (q.1, N q.2) *
        poissonKabanovInt Λ (fun r ↦ U (r.1, r.2 + Measure.dirac q.1) - U (r.1, r.2)) (N q.2))
      (Λ.prod P) :=
    (hDF_int_prod.sub hU_sq_int).congr (hcomm_prod.mono fun q hq ↦ by
      simp only [Pi.sub_apply]; rw [hq]; ring)
  have hcross_zero :
      ∫ q : (ℝ × Y) × Ω, U (q.1, N q.2) *
        poissonKabanovInt Λ (fun r ↦ U (r.1, r.2 + Measure.dirac q.1) - U (r.1, r.2)) (N q.2)
          ∂(Λ.prod P) = 0 := by
    rw [integral_prod _ hcross_int]
    exact integral_eq_zero_of_ae (ae_of_all _ fun p ↦
      integral_mul_poissonKabanovInt_addOne_sub_eq_zero hp hU hB hΛB hC0 hUB p)
  refine ⟨hδ_mem, ?_⟩
  rw [hLHS_eq, hIBP, ← integral_prod _ hDF_int_prod, integral_congr_ae hcomm_prod,
    integral_add hU_sq_int hcross_int, hcross_zero, add_zero]

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  have hsq : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
  rw [← ENNReal.rpow_two, hsq,
    ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (abs_nonneg _), ← sq,
    sq_abs]

/-- The compensated divergence is almost surely subtractive on integrable predictable
integrands. -/
private lemma poissonKabanovInt_sub_ae_eq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} {N : Ω → Measure (ℝ × Y)} {Λ : Measure (ℝ × Y)} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) {U V : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hU : IsPredictableConfigIntegrand U) (hV : IsPredictableConfigIntegrand V)
    (hU_L1 : Integrable (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) (Λ.prod P))
    (hV_L1 : Integrable (fun q : (ℝ × Y) × Ω ↦ V (q.1, N q.2)) (Λ.prod P)) :
    (fun ω ↦ poissonKabanovInt Λ U (N ω) - poissonKabanovInt Λ V (N ω)) =ᵐ[P]
      fun ω ↦ poissonKabanovInt Λ (fun q ↦ U q - V q) (N ω) := by
  let := hp.isProbabilityMeasure
  have hU_mecke := hp.integral_mecke hU.measurable (hU_L1.congr (ae_of_all _ fun q ↦
    (eq_of_measurable_productLeftHistory_add_dirac le_rfl q.1.2 (hU.measurable_apply q.1)
      (N q.2)).symm))
  have hV_mecke := hp.integral_mecke hV.measurable (hV_L1.congr (ae_of_all _ fun q ↦
    (eq_of_measurable_productLeftHistory_add_dirac le_rfl q.1.2 (hV.measurable_apply q.1)
      (N q.2)).symm))
  filter_upwards [hU_mecke.1, hV_mecke.1, hU_L1.prod_left_ae, hV_L1.prod_left_ae]
    with ω h1 h2 h1Λ h2Λ
  rw [poissonKabanovInt_of_predictable hU, poissonKabanovInt_of_predictable hV,
    poissonKabanovInt_of_predictable (hU.sub hV)]
  have hsub1 : (∫ p, U (p, N ω) ∂N ω) - ∫ p, V (p, N ω) ∂N ω =
      ∫ p, (U (p, N ω) - V (p, N ω)) ∂N ω := (integral_sub h1 h2).symm
  have hsub2 : (∫ p, U (p, N ω) ∂Λ) - ∫ p, V (p, N ω) ∂Λ =
      ∫ p, (U (p, N ω) - V (p, N ω)) ∂Λ := (integral_sub h1Λ h2Λ).symm
  linarith

/-- `L¹` bound for the compensated divergence of an integrable predictable integrand: its norm is
at most twice the `L¹(Λ.prod P)` norm of the integrand. -/
private lemma eLpNorm_one_poissonKabanovInt_le {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure (ℝ × Y)} {Λ : Measure (ℝ × Y)}
    [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    {V : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hV : IsPredictableConfigIntegrand V)
    (hV_L1 : Integrable (fun q : (ℝ × Y) × Ω ↦ V (q.1, N q.2)) (Λ.prod P)) :
    eLpNorm (fun ω ↦ poissonKabanovInt Λ V (N ω)) 1 P ≤
      ENNReal.ofReal (2 * ∫ q : (ℝ × Y) × Ω, |V (q.1, N q.2)| ∂(Λ.prod P)) := by
  let := hp.isProbabilityMeasure
  have hV_inv (p : ℝ × Y) (μ : Measure (ℝ × Y)) : V (p, μ + Measure.dirac p) = V (p, μ) :=
    eq_of_measurable_productLeftHistory_add_dirac le_rfl p.2 (hV.measurable_apply p) μ
  have hV_abs : Integrable (fun q : (ℝ × Y) × Ω ↦ |V (q.1, N q.2)|) (Λ.prod P) := hV_L1.norm
  have hV_shift : Integrable (fun q : (ℝ × Y) × Ω ↦ |V (q.1, N q.2 + Measure.dirac q.1)|)
      (Λ.prod P) := hV_abs.congr (ae_of_all _ fun q ↦ by dsimp only; rw [hV_inv])
  have hmecke := hp.integral_mecke (u := fun r ↦ |V r|)
    (continuous_abs.measurable.comp hV.measurable) hV_shift
  have hδ_int : Integrable (fun ω ↦ poissonKabanovInt Λ V (N ω)) P :=
    hp.integrable_poissonKabanovInt hV.measurable
      (hV_L1.congr (ae_of_all _ fun q ↦ (hV_inv q.1 (N q.2)).symm))
  have hpt (ω : Ω) : |poissonKabanovInt Λ V (N ω)| ≤
      (∫ p, |V (p, N ω)| ∂N ω) + ∫ p, |V (p, N ω)| ∂Λ := by
    rw [poissonKabanovInt_of_predictable hV]
    exact (abs_sub _ _).trans (add_le_add abs_integral_le_integral_abs
      abs_integral_le_integral_abs)
  have hle_int := integral_mono_of_nonneg (ae_of_all P fun _ ↦ abs_nonneg _)
    (hmecke.2.1.add hV_abs.integral_prod_right) (ae_of_all _ hpt)
  have hrhs_val : ∫ ω, ((∫ p, |V (p, N ω)| ∂N ω) + ∫ p, |V (p, N ω)| ∂Λ) ∂P =
      2 * ∫ q : (ℝ × Y) × Ω, |V (q.1, N q.2)| ∂(Λ.prod P) := by
    rw [integral_add hmecke.2.1 hV_abs.integral_prod_right, hmecke.2.2,
      ← integral_prod_symm _ hV_abs, ← integral_prod _ hV_shift, two_mul]
    simp only [hV_inv]
  rw [eLpNorm_one_eq_lintegral_eNorm hδ_int.aestronglyMeasurable]
  calc ∫⁻ ω, ‖poissonKabanovInt Λ V (N ω)‖ₑ ∂P
      = ENNReal.ofReal (∫ ω, |poissonKabanovInt Λ V (N ω)| ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hδ_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal_abs _
    _ ≤ ENNReal.ofReal (2 * ∫ q : (ℝ × Y) × Ω, |V (q.1, N q.2)| ∂(Λ.prod P)) :=
        ENNReal.ofReal_le_ofReal (hle_int.trans_eq hrhs_val)

open Classical in
/-- The `n`-th truncation of an integrand `U`: its values are clamped to `[-n, n]`, and it is set
to zero outside the `n`-th spanning set of `Λ`. -/
private def truncatedIntegrand {Y : Type*} [MeasurableSpace Y] (Λ : Measure (ℝ × Y))
    [SigmaFinite Λ] (U : (ℝ × Y) × Measure (ℝ × Y) → ℝ) (n : ℕ)
    (q : (ℝ × Y) × Measure (ℝ × Y)) : ℝ :=
  if q.1 ∈ spanningSets Λ n then max (-(n : ℝ)) (min (n : ℝ) (U q)) else 0

/-- Truncations of a predictable integrand are predictable. -/
private lemma isPredictableConfigIntegrand_truncatedIntegrand {Y : Type*} [MeasurableSpace Y]
    (Λ : Measure (ℝ × Y)) [SigmaFinite Λ] {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hU : IsPredictableConfigIntegrand U) (n : ℕ) :
    IsPredictableConfigIntegrand (truncatedIntegrand Λ U n) := by
  classical
  refine .mk ?_ fun p ↦ ?_
  · exact ((measurable_const.max (measurable_const.min hU.measurable)).ite
      ((measurableSet_spanningSets Λ n).preimage measurable_fst) measurable_const)
  · unfold truncatedIntegrand; by_cases hpB : p ∈ spanningSets Λ n
    · simp only [hpB, ↓reduceIte]
      exact measurable_const.max (measurable_const.min (hU.measurable_apply p))
    · simp only [hpB, ↓reduceIte]; exact measurable_const

/-- The `n`-th truncation is bounded by `n` and supported in the `n`-th spanning set. -/
private lemma abs_truncatedIntegrand_le_indicator {Y : Type*} [MeasurableSpace Y]
    (Λ : Measure (ℝ × Y)) [SigmaFinite Λ] (U : (ℝ × Y) × Measure (ℝ × Y) → ℝ) (n : ℕ)
    (p : ℝ × Y) (μ : Measure (ℝ × Y)) :
    |truncatedIntegrand Λ U n (p, μ)| ≤ (spanningSets Λ n).indicator (fun _ ↦ (n : ℝ)) p := by
  unfold truncatedIntegrand; by_cases hpB : p ∈ spanningSets Λ n
  · simp only [hpB, ↓reduceIte, indicator_of_mem]
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
      TauCeti.abs_max_min_le (n : ℝ) (U (p, μ))
  · simp [hpB]

/-- The difference of two truncations is bounded by `n + m` and supported in the larger of the two
spanning sets. -/
private lemma abs_truncatedIntegrand_sub_le_indicator {Y : Type*} [MeasurableSpace Y]
    (Λ : Measure (ℝ × Y)) [SigmaFinite Λ] (U : (ℝ × Y) × Measure (ℝ × Y) → ℝ) (n m : ℕ)
    (p : ℝ × Y) (μ : Measure (ℝ × Y)) :
    |truncatedIntegrand Λ U n (p, μ) - truncatedIntegrand Λ U m (p, μ)| ≤
      (spanningSets Λ (max n m)).indicator (fun _ ↦ (n : ℝ) + m) p := by
  have hle (k : ℕ) (hk : k ≤ max n m) : |truncatedIntegrand Λ U k (p, μ)| ≤
      (spanningSets Λ (max n m)).indicator (fun _ ↦ (k : ℝ)) p :=
    (abs_truncatedIntegrand_le_indicator Λ U k p μ).trans
      (indicator_le_indicator_of_subset (monotone_spanningSets Λ hk) (fun _ ↦ Nat.cast_nonneg k) p)
  refine (abs_sub _ _).trans ((add_le_add (hle n (le_max_left n m))
    (hle m (le_max_right n m))).trans_eq ?_)
  by_cases hpB : p ∈ spanningSets Λ (max n m) <;> simp [hpB]

/-- Truncation does not increase the absolute value. -/
private lemma abs_truncatedIntegrand_le_abs {Y : Type*} [MeasurableSpace Y]
    (Λ : Measure (ℝ × Y)) [SigmaFinite Λ] (U : (ℝ × Y) × Measure (ℝ × Y) → ℝ) (n : ℕ)
    (q : (ℝ × Y) × Measure (ℝ × Y)) : |truncatedIntegrand Λ U n q| ≤ |U q| := by
  unfold truncatedIntegrand; by_cases hpB : q.1 ∈ spanningSets Λ n
  · simp only [hpB, ↓reduceIte]
    exact TauCeti.abs_max_min_le_abs (Nat.cast_nonneg (α := ℝ) n) (U q)
  · simp [hpB]

/-- The truncation error is at most twice the absolute value of the integrand. -/
private lemma abs_truncatedIntegrand_sub_self_le {Y : Type*} [MeasurableSpace Y]
    (Λ : Measure (ℝ × Y)) [SigmaFinite Λ] (U : (ℝ × Y) × Measure (ℝ × Y) → ℝ) (n : ℕ)
    (q : (ℝ × Y) × Measure (ℝ × Y)) : |truncatedIntegrand Λ U n q - U q| ≤ 2 * |U q| := by
  linarith [abs_sub (truncatedIntegrand Λ U n q) (U q), abs_truncatedIntegrand_le_abs Λ U n q]

/-- Truncations converge pointwise to the integrand. -/
private lemma tendsto_truncatedIntegrand {Y : Type*} [MeasurableSpace Y]
    (Λ : Measure (ℝ × Y)) [SigmaFinite Λ] (U : (ℝ × Y) × Measure (ℝ × Y) → ℝ)
    (q : (ℝ × Y) × Measure (ℝ × Y)) :
    Tendsto (fun n ↦ truncatedIntegrand Λ U n q) atTop (𝓝 (U q)) := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt |U q|
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_mem_spanningSets Λ q.1)
  refine tendsto_atTop_of_eventually_const (i₀ := max K₀ N₀) fun n hn ↦ ?_
  have hBn : q.1 ∈ spanningSets Λ n := hN₀ n ((le_max_right _ _).trans hn)
  have hle : |U q| ≤ n := hK₀.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  unfold truncatedIntegrand
  rw [ite_eq_left hBn, min_eq_right ((le_abs_self _).trans hle),
    max_eq_right (by linarith [neg_abs_le (U q)])]

/-- Truncations of a square-integrable integrand converge to it in `L²(Λ.prod P)`. -/
private lemma tendsto_eLpNorm_truncatedIntegrand_sub {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure (ℝ × Y)} {Λ : Measure (ℝ × Y)}
    [SigmaFinite Λ] {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hL2 : MemLp (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) 2 (Λ.prod P))
    (hUn_m : ∀ n, MemLp (fun q : (ℝ × Y) × Ω ↦ truncatedIntegrand Λ U n (q.1, N q.2)) 2
      (Λ.prod P)) :
    Tendsto (fun n ↦ eLpNorm (fun q : (ℝ × Y) × Ω ↦
      truncatedIntegrand Λ U n (q.1, N q.2) - U (q.1, N q.2)) 2 (Λ.prod P)) atTop (𝓝 0) :=
  TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) (g := fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2))
    (bound := fun q ↦ |U (q.1, N q.2)|) ENNReal.ofNat_ne_top
    (Eventually.of_forall fun n ↦ (hUn_m n).aestronglyMeasurable)
    (hL2.norm) (Eventually.of_forall fun n ↦ ae_of_all _ fun q ↦ by
      simp only [Real.eNorm_eq_ofReal_abs, ENNReal.coe_ofNat, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_abs]
      exact abs_truncatedIntegrand_sub_self_le Λ U n _)
    (ae_of_all _ fun q ↦ tendsto_truncatedIntegrand Λ U _)

/-- Truncations of an integrable integrand converge to it in `L¹(Λ.prod P)`. -/
private lemma tendsto_integral_abs_truncatedIntegrand_sub {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure (ℝ × Y)} {Λ : Measure (ℝ × Y)}
    [SigmaFinite Λ] {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ}
    (hL1 : Integrable (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) (Λ.prod P))
    (hUn_L1 : ∀ n, Integrable (fun q : (ℝ × Y) × Ω ↦ truncatedIntegrand Λ U n (q.1, N q.2))
      (Λ.prod P)) :
    Tendsto (fun n ↦ ∫ q : (ℝ × Y) × Ω,
      |truncatedIntegrand Λ U n (q.1, N q.2) - U (q.1, N q.2)| ∂(Λ.prod P)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n ↦ ∫ q : (ℝ × Y) × Ω,
      ‖truncatedIntegrand Λ U n (q.1, N q.2) - U (q.1, N q.2)‖ ∂(Λ.prod P)) atTop
        (𝓝 (∫ _ : (ℝ × Y) × Ω, (0 : ℝ) ∂(Λ.prod P))) :=
    tendsto_integral_of_dominated_convergence (fun q ↦ 2 * |U (q.1, N q.2)|)
      (fun n ↦ ((hUn_L1 n).aestronglyMeasurable.sub hL1.aestronglyMeasurable).norm)
      (hL1.norm.const_mul 2)
      (fun n ↦ ae_of_all _ fun q ↦ by
        simp only [Real.norm_eq_abs, abs_abs]
        exact abs_truncatedIntegrand_sub_self_le Λ U n _)
      (ae_of_all _ fun q ↦ by
        simpa only [sub_self, norm_zero] using ((tendsto_truncatedIntegrand Λ U (q.1, N q.2)).sub
          (tendsto_const_nhds (x := U (q.1, N q.2)))).norm)
  simpa only [Real.norm_eq_abs, integral_zero] using h0

/-- If `F` has the same mutual `L²` distances as a sequence `f` converging to `g` in `L²`, then `F`
converges in `L²`. -/
private lemma exists_memLp_two_tendsto_of_eLpNorm_sub_eq {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {ν : Measure α} {P : Measure Ω} {f : ℕ → α → ℝ} {g : α → ℝ}
    {F : ℕ → Ω → ℝ} (hF : ∀ n, MemLp (F n) 2 P)
    (hiso : ∀ n m, eLpNorm (F n - F m) 2 P = eLpNorm (f n - f m) 2 ν)
    (hlim : Tendsto (fun n ↦ eLpNorm (f n - g) 2 ν) atTop (𝓝 0)) :
    ∃ Z : Ω → ℝ, MemLp Z 2 P ∧ Tendsto (fun n ↦ eLpNorm (F n - Z) 2 P) atTop (𝓝 0) := by
  let mod : ℕ → ℝ≥0∞ := fun N₀ ↦ 2 * ⨆ (k : {k : ℕ // N₀ ≤ k}), eLpNorm (f k.val - g) 2 ν
  have hmod_tendsto : Tendsto mod atTop (𝓝 0) := by
    refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp hlim) (ε / 2)
      (ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top)
    refine ⟨N₀, fun N₁ hN₁ ↦ ?_⟩
    have hsup : (⨆ (k : {k : ℕ // N₁ ≤ k}), eLpNorm (f k.val - g) 2 ν) ≤ ε / 2 :=
      iSup_le fun ⟨k, hk⟩ ↦ hN₀ k (hN₁.trans hk)
    calc mod N₁ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left hsup bot_le
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hcauchy : ∀ N₀ n m, N₀ ≤ n → N₀ ≤ m → eLpNorm (F n - F m) 2 P ≤ mod N₀ := by
    intro N₀ n m hn hm
    have hle (k : ℕ) (hk : N₀ ≤ k) : eLpNorm (f k - g) 2 ν ≤
        ⨆ (k : {k : ℕ // N₀ ≤ k}), eLpNorm (f k.val - g) 2 ν :=
      le_iSup (fun (k : {k : ℕ // N₀ ≤ k}) ↦ eLpNorm (f k.val - g) 2 ν) ⟨k, hk⟩
    rw [hiso n m, ← sub_sub_sub_cancel_right (f n) (f m) g]
    exact (eLpNorm_sub_le one_le_two).trans
      ((add_le_add (hle n hn) (hle m hm)).trans_eq (two_mul _).symm)
  obtain ⟨Z, hZm, -, hZ_L2⟩ := TauCeti.exists_tendsto_eLpNorm_of_tendsto_eLpNorm_bound
    (f := F) (Frequently.of_forall fun n ↦ (hF n).aestronglyMeasurable) hmod_tendsto hcauchy
  refine ⟨Z, ?_, hZ_L2⟩
  obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp hZ_L2) 1 zero_lt_one
  have hmem0 : MemLp (Z - F N₀) 2 P := by
    have h0 : eLpNorm (Z - F N₀) 2 P < ∞ := by
      rw [← neg_sub (F N₀) Z, eLpNorm_neg]
      exact (hN₀ N₀ le_rfl).trans_lt ENNReal.one_lt_top
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr h0
  exact sub_add_cancel Z (F N₀) ▸ hmem0.add (hF N₀)

/-- Convergence in `L²` implies convergence of the `L²` norms. -/
private lemma tendsto_eLpNorm_two_of_tendsto_eLpNorm_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hlim : Tendsto (fun n ↦ eLpNorm (F n - Z) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (F n) 2 P) atTop (𝓝 (eLpNorm Z 2 P)) := by
  refine ENNReal.tendsto_nhds_of_Icc fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp hlim) ε hε
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have htri := eLpNorm_add_le (f := Z - F n) (g := F n) (μ := P) one_le_two
    rw [sub_add_cancel, ← neg_sub (F n) Z, eLpNorm_neg, add_comm] at htri
    exact tsub_le_iff_right.mpr (htri.trans (add_le_add le_rfl (hN₀ n hn)))
  · have htri := eLpNorm_add_le (f := F n - Z) (g := Z) (μ := P) one_le_two
    rw [sub_add_cancel, add_comm] at htri
    exact htri.trans (add_le_add le_rfl (hN₀ n hn))

/-- Limits in `L¹` are almost everywhere unique. -/
private lemma ae_eq_of_tendsto_eLpNorm_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : ℕ → Ω → ℝ} {W Z : Ω → ℝ}
    (hW : Tendsto (fun n ↦ eLpNorm (F n - W) 1 P) atTop (𝓝 0))
    (hZ : Tendsto (fun n ↦ eLpNorm (F n - Z) 1 P) atTop (𝓝 0)) : W =ᵐ[P] Z := by
  have hle (n : ℕ) : eLpNorm (W - Z) 1 P ≤
      eLpNorm (F n - W) 1 P + eLpNorm (F n - Z) 1 P := by
    rw [← sub_sub_sub_cancel_left Z W (F n), add_comm]
    exact eLpNorm_sub_le le_rfl
  have hconst : Tendsto (fun _ : ℕ ↦ eLpNorm (W - Z) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hW.add hZ) (fun _ ↦ zero_le) hle
  have hae0 : (W - Z) =ᵐ[P] 0 :=
    (eLpNorm_eq_zero_iff one_ne_zero).mp (tendsto_nhds_unique tendsto_const_nhds hconst)
  exact hae0.mono fun ω hω ↦ sub_eq_zero.mp hω

/-- `L²` distances between the divergences of two truncations equal the `L²(Λ.prod P)` distances
between the truncations. -/
private lemma eLpNorm_poissonKabanovInt_truncatedIntegrand_sub {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure (ℝ × Y)} {Λ : Measure (ℝ × Y)}
    [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    (hUn_L1 : ∀ n, Integrable (fun q : (ℝ × Y) × Ω ↦ truncatedIntegrand Λ U n (q.1, N q.2))
      (Λ.prod P))
    (hUn_m : ∀ n, MemLp (fun q : (ℝ × Y) × Ω ↦ truncatedIntegrand Λ U n (q.1, N q.2)) 2
      (Λ.prod P)) (n m : ℕ) :
    eLpNorm (fun ω ↦ poissonKabanovInt Λ (truncatedIntegrand Λ U n) (N ω) -
        poissonKabanovInt Λ (truncatedIntegrand Λ U m) (N ω)) 2 P =
      eLpNorm (fun q : (ℝ × Y) × Ω ↦ truncatedIntegrand Λ U n (q.1, N q.2) -
        truncatedIntegrand Λ U m (q.1, N q.2)) 2 (Λ.prod P) := by
  have hpred := isPredictableConfigIntegrand_truncatedIntegrand Λ hU
  have hsub_sq := poissonKabanovInt_sq_of_bounded_predictable hp ((hpred n).sub (hpred m))
    (measurableSet_spanningSets Λ (max n m)) (measure_spanningSets_lt_top Λ (max n m))
    (by positivity) (abs_truncatedIntegrand_sub_le_indicator Λ U n m)
  have hae := poissonKabanovInt_sub_ae_eq hp (hpred n) (hpred m) (hUn_L1 n) (hUn_L1 m)
  have hmem_U : MemLp (fun q : (ℝ × Y) × Ω ↦ truncatedIntegrand Λ U n (q.1, N q.2) -
      truncatedIntegrand Λ U m (q.1, N q.2)) 2 (Λ.prod P) := (hUn_m n).sub (hUn_m m)
  rw [eLpNorm_congr_ae hae]
  have hsq_eq := (eLpNorm_two_eq_ofReal_sqrt_integral_sq hsub_sq.1).trans
    ((congrArg ENNReal.ofReal hsub_sq.2).trans
      (eLpNorm_two_eq_ofReal_sqrt_integral_sq hmem_U).symm)
  have hhalf := congrArg (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) hsq_eq
  simpa only [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hhalf

private lemma memLp_and_integral_sq_poissonKabanovInt_of_predictable {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure (ℝ × Y)}
    {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    (hL1 : Integrable (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) (Λ.prod P))
    (hL2 : MemLp (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) 2 (Λ.prod P)) :
    MemLp (fun ω ↦ poissonKabanovInt Λ U (N ω)) 2 P ∧
      ∫ ω, (poissonKabanovInt Λ U (N ω)) ^ 2 ∂P =
        ∫ q : (ℝ × Y) × Ω, U (q.1, N q.2) ^ 2 ∂(Λ.prod P) := by
  let := hp.isProbabilityMeasure
  let U_n : ℕ → (ℝ × Y) × Measure (ℝ × Y) → ℝ := truncatedIntegrand Λ U
  have hUn_pred (n : ℕ) : IsPredictableConfigIntegrand (U_n n) :=
    isPredictableConfigIntegrand_truncatedIntegrand Λ hU n
  have hUn_bound (n : ℕ) (q : (ℝ × Y) × Ω) : |U_n n (q.1, N q.2)| ≤ |U (q.1, N q.2)| :=
    abs_truncatedIntegrand_le_abs Λ U n _
  have hδn_sq (n : ℕ) := poissonKabanovInt_sq_of_bounded_predictable hp (hUn_pred n)
    (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n) (Nat.cast_nonneg n)
    (abs_truncatedIntegrand_le_indicator Λ U n)
  have hUn_aesm (n : ℕ) : AEStronglyMeasurable (fun q : (ℝ × Y) × Ω ↦ U_n n (q.1, N q.2))
      (Λ.prod P) := ((hUn_pred n).measurable.comp (measurable_fst.prodMk
    (hp.measurable.comp measurable_snd))).aestronglyMeasurable
  have hUn_m (n : ℕ) : MemLp (fun q : (ℝ × Y) × Ω ↦ U_n n (q.1, N q.2)) 2 (Λ.prod P) :=
    hL2.mono (hUn_aesm n)
      (ae_of_all _ fun q ↦ by simpa only [Real.norm_eq_abs] using hUn_bound n q)
  have hUn_int (n : ℕ) : Integrable (fun q : (ℝ × Y) × Ω ↦ U_n n (q.1, N q.2)) (Λ.prod P) :=
    hL1.mono (hUn_aesm n)
      (ae_of_all _ fun q ↦ by simpa only [Real.norm_eq_abs] using hUn_bound n q)
  obtain ⟨Z, hZ_mem, hZ_L2⟩ := exists_memLp_two_tendsto_of_eLpNorm_sub_eq
    (F := fun n ω ↦ poissonKabanovInt Λ (U_n n) (N ω)) (fun n ↦ (hδn_sq n).1)
    (eLpNorm_poissonKabanovInt_truncatedIntegrand_sub hp hU hUn_int hUn_m)
    (tendsto_eLpNorm_truncatedIntegrand_sub hL2 hUn_m)
  have hZ_L1 : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ poissonKabanovInt Λ (U_n n) (N ω)) - Z) 1 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (p := 1) (q := 2) one_le_two one_pos
    simpa only [measure_univ, ENNReal.one_rpow, mul_one] using hZ_L2
  have hδ_L1 : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ poissonKabanovInt Λ (U_n n) (N ω)) -
      fun ω ↦ poissonKabanovInt Λ U (N ω)) 1 P) atTop (𝓝 0) := by
    have hdiff_le (n : ℕ) : eLpNorm ((fun ω ↦ poissonKabanovInt Λ (U_n n) (N ω)) -
        fun ω ↦ poissonKabanovInt Λ U (N ω)) 1 P ≤
        ENNReal.ofReal (2 * ∫ q : (ℝ × Y) × Ω, |U_n n (q.1, N q.2) - U (q.1, N q.2)|
          ∂(Λ.prod P)) :=
      (eLpNorm_congr_ae (poissonKabanovInt_sub_ae_eq hp (hUn_pred n) hU (hUn_int n) hL1)).trans_le
        (eLpNorm_one_poissonKabanovInt_le hp ((hUn_pred n).sub hU) ((hUn_int n).sub hL1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) hdiff_le
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_integral_abs_truncatedIntegrand_sub hL1 hUn_int).const_mul 2)
  have hae_Z_δ : (fun ω ↦ poissonKabanovInt Λ U (N ω)) =ᵐ[P] Z :=
    ae_eq_of_tendsto_eLpNorm_one_sub hδ_L1 hZ_L1
  refine ⟨hZ_mem.ae_eq hae_Z_δ.symm, ?_⟩
  have hnorm_lim := tendsto_eLpNorm_two_of_tendsto_eLpNorm_sub hZ_L2
  have hsq_lim_Z : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, poissonKabanovInt Λ (U_n n) (N ω) ^ 2 ∂P))
      atTop (𝓝 (ENNReal.ofReal (∫ ω, Z ω ^ 2 ∂P))) := by
    simp_rw [← eLpNorm_two_eq_ofReal_sqrt_integral_sq (hδn_sq _).1,
      ← eLpNorm_two_eq_ofReal_sqrt_integral_sq hZ_mem]
    exact ((ENNReal.continuous_pow 2).tendsto _).comp hnorm_lim
  have hsq_lim_U : Tendsto (fun n ↦ ENNReal.ofReal (∫ q : (ℝ × Y) × Ω,
      U_n n (q.1, N q.2) ^ 2 ∂(Λ.prod P))) atTop
      (𝓝 (ENNReal.ofReal (∫ q : (ℝ × Y) × Ω, U (q.1, N q.2) ^ 2 ∂(Λ.prod P)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    refine tendsto_integral_of_dominated_convergence (fun q ↦ U (q.1, N q.2) ^ 2)
      (fun n ↦ (hUn_m n).aestronglyMeasurable.pow 2) hL2.integrable_sq
      (fun n ↦ ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (U_n n (q.1, N q.2)),
          ← sq_abs (U (q.1, N q.2))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hUn_bound n q) 2)
      (ae_of_all _ fun q ↦ (tendsto_truncatedIntegrand Λ U (q.1, N q.2)).pow 2)
  have hsq_lim_Z' : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, poissonKabanovInt Λ (U_n n) (N ω) ^ 2 ∂P))
      atTop (𝓝 (ENNReal.ofReal (∫ q : (ℝ × Y) × Ω, U (q.1, N q.2) ^ 2 ∂(Λ.prod P)))) :=
    hsq_lim_U.congr fun n ↦ congrArg ENNReal.ofReal (hδn_sq n).2.symm
  have heq_enn := tendsto_nhds_unique hsq_lim_Z hsq_lim_Z'
  have heq_real : ∫ ω, Z ω ^ 2 ∂P = ∫ q : (ℝ × Y) × Ω, U (q.1, N q.2) ^ 2 ∂(Λ.prod P) :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp heq_enn
  rw [← heq_real]
  exact integral_congr_ae (hae_Z_δ.mono fun ω hω ↦ congrArg (· ^ 2) hω)

/-- **Predictable Kabanov–Itô `L²`-isometry (membership in `L²`).** For any Poisson random measure
`N` with `σ`-finite intensity `Λ` on `ℝ × Y` and any jointly measurable predictable integrand `U`
such that `(p, ω) ↦ U (p, N ω)` belongs to `L¹(Λ.prod P) ∩ L²(Λ.prod P)`, the compensated
Kabanov–Skorokhod divergence `ω ↦ poissonKabanovInt Λ U (N ω)` belongs to `L²(P)`. -/
theorem IsPoissonRandomMeasure.memLp_poissonKabanovInt_two {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure (ℝ × Y)} {Λ : Measure (ℝ × Y)}
    [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    (hL1 : Integrable (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) (Λ.prod P))
    (hL2 : MemLp (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) 2 (Λ.prod P)) :
    MemLp (fun ω ↦ poissonKabanovInt Λ U (N ω)) 2 P :=
  (memLp_and_integral_sq_poissonKabanovInt_of_predictable hp hU hL1 hL2).1

/-- **Predictable Kabanov–Itô `L²`-isometry (second-moment identity).** Under the hypotheses of
`memLp_poissonKabanovInt_two`,
`∫ ω, poissonKabanovInt Λ U (N ω) ^ 2 ∂P = ∫ q, U (q.1, N q.2) ^ 2 ∂(Λ.prod P)`. -/
theorem IsPoissonRandomMeasure.integral_sq_poissonKabanovInt_of_predictable {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {N : Ω → Measure (ℝ × Y)}
    {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ)
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    (hL1 : Integrable (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) (Λ.prod P))
    (hL2 : MemLp (fun q : (ℝ × Y) × Ω ↦ U (q.1, N q.2)) 2 (Λ.prod P)) :
    ∫ ω, (poissonKabanovInt Λ U (N ω)) ^ 2 ∂P =
      ∫ q : (ℝ × Y) × Ω, U (q.1, N q.2) ^ 2 ∂(Λ.prod P) :=
  (memLp_and_integral_sq_poissonKabanovInt_of_predictable hp hU hL1 hL2).2

/-! ### Conditional Malliavin Derivative of a Predictable Divergence -/

private lemma memLp_two_of_bounded_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf1 : Integrable f μ) {C : ℝ}
    (hfb : ∀ x, |f x| ≤ C) : MemLp f 2 μ := by
  have hle : ∀ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ≤ ENNReal.ofReal C * ‖f x‖ₑ := fun x ↦ by
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, sq, Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hfb x)) zero_le
  have hlt : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) < ∞ :=
    ((lintegral_mono hle).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf1.2)
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf1.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma integrable_addOneDiff_restrict_and_bound {X : Type*} [MeasurableSpace X]
    {Λ : Measure X} [SigmaFinite Λ] {B : Set X} (hB : MeasurableSet B) (hΛB : Λ B < ∞)
    {H : Measure X → ℝ} (hHm : Measurable H) (hH2 : MemLp H 2 Λ.poissonLaw) :
    Integrable (fun q : X × Measure X ↦ addOneDiff H q.1 q.2)
      ((Λ.restrict B).prod Λ.poissonLaw) ∧
    ∫ q : X × Measure X, |addOneDiff H q.1 q.2| ∂((Λ.restrict B).prod Λ.poissonLaw) ≤
      (∫ μ, H μ ^ 2 ∂Λ.poissonLaw).sqrt *
        ((∫ μ, (μ.real B) ^ 2 ∂Λ.poissonLaw).sqrt + Λ.real B) := by
  have hp : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hNB_L2 : MemLp (fun μ : Measure X ↦ μ.real B) 2 Λ.poissonLaw :=
    memLp_measureReal_poisson hp hB hΛB
  have hH_L1 : Integrable H Λ.poissonLaw := hH2.integrable one_le_two
  have hH_abs_L2 : MemLp (fun μ ↦ |H μ|) 2 Λ.poissonLaw := hH2.norm
  have hprod_int : Integrable (fun μ : Measure X ↦ |H μ| * μ.real B) Λ.poissonLaw :=
    hH_abs_L2.integrable_mul hNB_L2
  have hmecke_enorm :
      ∫⁻ q : X × Measure X, ENNReal.ofReal |H (q.2 + Measure.dirac q.1)|
        ∂((Λ.restrict B).prod Λ.poissonLaw) =
      ∫⁻ μ, ENNReal.ofReal |H μ| * μ B ∂Λ.poissonLaw := by
    have hm_g : Measurable fun q : X × Measure X ↦
        B.indicator (fun _ ↦ ENNReal.ofReal |H q.2|) q.1 :=
      ((continuous_abs.measurable.comp hHm).ennreal_ofReal.comp measurable_snd).indicator
        (hB.preimage measurable_fst)
    have hmecke := hp.lintegral_mecke hm_g
    have hlhs : ∫⁻ μ, ∫⁻ x, B.indicator (fun _ ↦ ENNReal.ofReal |H μ|) x ∂μ ∂Λ.poissonLaw =
        ∫⁻ μ, ENNReal.ofReal |H μ| * μ B ∂Λ.poissonLaw := by
      refine lintegral_congr fun μ ↦ ?_
      rw [lintegral_indicator hB, setLIntegral_const]
    have hrhs : ∫⁻ x, ∫⁻ μ, B.indicator (fun _ ↦ ENNReal.ofReal |H (μ + Measure.dirac x)|) x
        ∂Λ.poissonLaw ∂Λ =
        ∫⁻ q : X × Measure X, ENNReal.ofReal |H (q.2 + Measure.dirac q.1)|
          ∂((Λ.restrict B).prod Λ.poissonLaw) := by
      have : SigmaFinite (Λ.restrict B) := (isFiniteMeasure_restrict.mpr hΛB.ne).toSigmaFinite
      have hprod_m : AEMeasurable
          (fun q : X × Measure X ↦ ENNReal.ofReal |H (q.2 + Measure.dirac q.1)|)
          ((Λ.restrict B).prod Λ.poissonLaw) :=
        ((continuous_abs.measurable.comp
          (hHm.comp Measure.measurable_add_dirac)).ennreal_ofReal).aemeasurable
      rw [lintegral_prod _ hprod_m, ← lintegral_indicator hB]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ B <;> simp [hx]
    have hmecke' : ∫⁻ μ, ∫⁻ x, B.indicator (fun _ ↦ ENNReal.ofReal |H μ|) x ∂μ ∂Λ.poissonLaw =
        ∫⁻ x, ∫⁻ μ, B.indicator (fun _ ↦ ENNReal.ofReal |H (μ + Measure.dirac x)|) x
          ∂Λ.poissonLaw ∂Λ := by
      simpa only [id_eq] using hmecke
    rw [← hrhs, ← hmecke', hlhs]
  have hmecke_fin :
      ∫⁻ q : X × Measure X, ENNReal.ofReal |H (q.2 + Measure.dirac q.1)|
        ∂((Λ.restrict B).prod Λ.poissonLaw) =
      ENNReal.ofReal (∫ μ, |H μ| * μ.real B ∂Λ.poissonLaw) := by
    rw [hmecke_enorm, ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
    refine lintegral_congr_ae ((hp.ae_lt_top hB hΛB).mono fun μ hμB ↦ ?_)
    have hμB' : μ B ≠ ∞ := by simpa only [id_eq] using hμB.ne
    dsimp only
    rw [ENNReal.ofReal_mul (abs_nonneg _), Measure.real, ENNReal.ofReal_toReal hμB']
  have hshift_int : Integrable (fun q : X × Measure X ↦ H (q.2 + Measure.dirac q.1))
      ((Λ.restrict B).prod Λ.poissonLaw) := by
    refine ⟨(hHm.comp Measure.measurable_add_dirac).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (∫⁻ q : X × Measure X, ‖H (q.2 + Measure.dirac q.1)‖ₑ
        ∂((Λ.restrict B).prod Λ.poissonLaw)) =
        ENNReal.ofReal (∫ μ, |H μ| * μ.real B ∂Λ.poissonLaw) := by
      simpa only [Real.eNorm_eq_ofReal_abs] using hmecke_fin
    rw [heq]; exact ENNReal.ofReal_lt_top
  have hbase_int : Integrable (fun q : X × Measure X ↦ H q.2)
      ((Λ.restrict B).prod Λ.poissonLaw) := by
    have : IsFiniteMeasure (Λ.restrict B) := isFiniteMeasure_restrict.mpr hΛB.ne
    exact (integrable_const (1 : ℝ)).mul_prod hH_L1 |>.congr (ae_of_all _ fun q ↦ one_mul _)
  have hD_int : Integrable (fun q : X × Measure X ↦ addOneDiff H q.1 q.2)
      ((Λ.restrict B).prod Λ.poissonLaw) :=
    (hshift_int.sub hbase_int).congr (ae_of_all _ fun q ↦ (addOneDiff_apply H q.1 q.2).symm)
  refine ⟨hD_int, ?_⟩
  have htri : ∫ q : X × Measure X, |addOneDiff H q.1 q.2| ∂((Λ.restrict B).prod Λ.poissonLaw) ≤
      (∫ q : X × Measure X, |H (q.2 + Measure.dirac q.1)| ∂((Λ.restrict B).prod Λ.poissonLaw)) +
      ∫ q : X × Measure X, |H q.2| ∂((Λ.restrict B).prod Λ.poissonLaw) := by
    have hs_abs : Integrable (fun q : X × Measure X ↦ |H (q.2 + Measure.dirac q.1)|)
        ((Λ.restrict B).prod Λ.poissonLaw) := hshift_int.norm
    have hb_abs : Integrable (fun q : X × Measure X ↦ |H q.2|)
        ((Λ.restrict B).prod Λ.poissonLaw) := hbase_int.norm
    have hD_abs : Integrable (fun q : X × Measure X ↦ |addOneDiff H q.1 q.2|)
        ((Λ.restrict B).prod Λ.poissonLaw) := hD_int.norm
    rw [← integral_add hs_abs hb_abs]
    refine integral_mono hD_abs (hs_abs.add hb_abs) fun q ↦ ?_
    simp only [addOneDiff_apply]
    exact abs_sub _ _
  have hterm1 : ∫ q : X × Measure X, |H (q.2 + Measure.dirac q.1)|
      ∂((Λ.restrict B).prod Λ.poissonLaw) = ∫ μ, |H μ| * μ.real B ∂Λ.poissonLaw := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      hshift_int.norm.aestronglyMeasurable, hmecke_fin,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) measureReal_nonneg)]
  have hterm2 : ∫ q : X × Measure X, |H q.2| ∂((Λ.restrict B).prod Λ.poissonLaw) =
      Λ.real B * ∫ μ, |H μ| ∂Λ.poissonLaw := by
    have : IsFiniteMeasure (Λ.restrict B) := isFiniteMeasure_restrict.mpr hΛB.ne
    have hb_abs : Integrable (fun q : X × Measure X ↦ |H q.2|)
        ((Λ.restrict B).prod Λ.poissonLaw) := hbase_int.norm
    rw [integral_prod _ hb_abs]
    simp only [setIntegral_const, smul_eq_mul, Measure.real]
  have hcs1 : ∫ μ, |H μ| * μ.real B ∂Λ.poissonLaw ≤
      (∫ μ, H μ ^ 2 ∂Λ.poissonLaw).sqrt * (∫ μ, (μ.real B) ^ 2 ∂Λ.poissonLaw).sqrt := by
    have hH_abs_L2' : MemLp (fun μ ↦ |H μ|) (ENNReal.ofReal 2) Λ.poissonLaw := by
      simpa only [ENNReal.ofReal_ofNat] using hH_abs_L2
    have hNB_L2' : MemLp (fun μ : Measure X ↦ μ.real B) (ENNReal.ofReal 2) Λ.poissonLaw := by
      simpa only [ENNReal.ofReal_ofNat] using hNB_L2
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Λ.poissonLaw) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ ↦ measureReal_nonneg) hH_abs_L2' hNB_L2'
    simpa only [← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs] using hcs
  have hcs2 : ∫ μ, |H μ| ∂Λ.poissonLaw ≤ (∫ μ, H μ ^ 2 ∂Λ.poissonLaw).sqrt := by
    have hH_abs_L2' : MemLp (fun μ ↦ |H μ|) (ENNReal.ofReal 2) Λ.poissonLaw := by
      simpa only [ENNReal.ofReal_ofNat] using hH_abs_L2
    have h1_L2' : MemLp (fun _ : Measure X ↦ (1 : ℝ)) (ENNReal.ofReal 2) Λ.poissonLaw :=
      memLp_const (1 : ℝ)
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Λ.poissonLaw) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ ↦ zero_le_one) hH_abs_L2' h1_L2'
    simpa only [mul_one, one_rpow, integral_const, probReal_univ, one_smul, ← Real.sqrt_eq_rpow,
      Real.rpow_two, sq_abs, one_pow, Real.sqrt_one] using hcs
  calc ∫ q : X × Measure X, |addOneDiff H q.1 q.2| ∂((Λ.restrict B).prod Λ.poissonLaw)
      ≤ (∫ μ, |H μ| * μ.real B ∂Λ.poissonLaw) + Λ.real B * ∫ μ, |H μ| ∂Λ.poissonLaw := by
        rw [← hterm1, ← hterm2]; exact htri
    _ ≤ (∫ μ, H μ ^ 2 ∂Λ.poissonLaw).sqrt * (∫ μ, (μ.real B) ^ 2 ∂Λ.poissonLaw).sqrt +
        Λ.real B * (∫ μ, H μ ^ 2 ∂Λ.poissonLaw).sqrt :=
        add_le_add hcs1 (mul_le_mul_of_nonneg_left hcs2 ENNReal.toReal_nonneg)
    _ = (∫ μ, H μ ^ 2 ∂Λ.poissonLaw).sqrt *
        ((∫ μ, (μ.real B) ^ 2 ∂Λ.poissonLaw).sqrt + Λ.real B) := by ring

private lemma condExp_addOneDiff_bounded_finite {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] {B : Set (ℝ × Y)} (hB : MeasurableSet B)
    (hΛB : Λ B < ∞) {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    {C : ℝ} (hC0 : 0 ≤ C) (hUB : ∀ p μ, |U (p, μ)| ≤ B.indicator (fun _ ↦ C) p)
    {G : Measure (ℝ × Y) → ℝ}
    (hG_eq : ∀ μ : Measure (ℝ × Y), μ B < ∞ → G μ = poissonKabanovInt Λ U μ)
    (p : ℝ × Y) :
    Λ.poissonLaw[addOneDiff G p | productLeftHistory Y p.1] =ᵐ[Λ.poissonLaw]
      fun μ ↦ U (p, μ) := by
  have hp : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hμB_fin : ∀ᵐ μ ∂Λ.poissonLaw, μ B < ∞ := hp.ae_lt_top hB hΛB
  have hU_m := hU.measurable
  have hD_eq : ∀ᵐ μ ∂Λ.poissonLaw,
      addOneDiff G p μ = U (p, μ) +
        poissonKabanovInt Λ (fun r ↦ U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2)) μ := by
    filter_upwards [hμB_fin] with μ hμB
    have hμaddB : (μ + Measure.dirac p) B < ∞ := by
      rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨hμB, measure_lt_top _ _⟩
    rw [addOneDiff_apply, hG_eq _ hμaddB, hG_eq _ hμB]
    have hμ1 := integrable_of_bounded_support hB hμB
      (hU_m.comp (measurable_id.prodMk measurable_const)) hC0 fun r ↦ hUB r μ
    have hμ2 := integrable_of_bounded_support hB hμB
      (hU_m.comp (measurable_id.prodMk measurable_const)) hC0 fun r ↦ hUB r (μ + Measure.dirac p)
    have hΛ1 := integrable_of_bounded_support hB hΛB
      ((hU_m.comp (measurable_fst.prodMk (measurable_snd.add
        (Measure.measurable_dirac.comp measurable_fst)))).comp
          (measurable_id.prodMk measurable_const))
      hC0 fun r ↦ hUB r (μ + Measure.dirac r)
    have hΛ2 := integrable_of_bounded_support hB hΛB
      ((hU_m.comp (measurable_fst.prodMk ((measurable_snd.add measurable_const).add
        (Measure.measurable_dirac.comp measurable_fst)))).comp
          (measurable_id.prodMk measurable_const))
      hC0 fun r ↦ hUB r (μ + Measure.dirac p + Measure.dirac r)
    have hcomm := addOneDiff_poissonKabanovInt hU_m (x := p) (μ := μ) hμ1 hμ2 hΛ1 hΛ2
    rw [addOneDiff_apply] at hcomm
    rw [hcomm, eq_of_measurable_productLeftHistory_add_dirac le_rfl p.2 (hU.measurable_apply p) μ]
  have hD_int : Integrable (addOneDiff G p) Λ.poissonLaw := by
    have hU_p_int : Integrable (fun μ ↦ U (p, μ)) Λ.poissonLaw :=
      Integrable.of_bound
        ((hU.measurable_apply p).mono (productLeftHistory_le p.1) le_rfl).aestronglyMeasurable C
        (ae_of_all _ fun μ ↦ by
          rw [Real.norm_eq_abs]; exact abs_le_const_of_abs_le_indicator hC0 (hUB p μ))
    have hDU_m : Measurable fun r : (ℝ × Y) × Measure (ℝ × Y) ↦
        U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2) :=
      (hU_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hU_m
    have hDU_int_prod : Integrable (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
        U (q.1, q.2 + Measure.dirac q.1 + Measure.dirac p) - U (q.1, q.2 + Measure.dirac q.1))
        (Λ.prod Λ.poissonLaw) := by
      have hm : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
          U (q.1, q.2 + Measure.dirac q.1 + Measure.dirac p) - U (q.1, q.2 + Measure.dirac q.1) :=
        hDU_m.comp (measurable_fst.prodMk Measure.measurable_add_dirac)
      refine (integrable_indicator_const_mul_prod hB hΛB (2 * C)
        (integrable_const (1 : ℝ))).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, mul_one]
      by_cases hqB : q.1 ∈ B
      · simp only [indicator_of_mem hqB]
        have h1 := abs_le_const_of_abs_le_indicator hC0
          (hUB q.1 (q.2 + Measure.dirac q.1 + Measure.dirac p))
        have h2 := abs_le_const_of_abs_le_indicator hC0 (hUB q.1 (q.2 + Measure.dirac q.1))
        calc |U (q.1, q.2 + Measure.dirac q.1 + Measure.dirac p) -
              U (q.1, q.2 + Measure.dirac q.1)|
            ≤ |U (q.1, q.2 + Measure.dirac q.1 + Measure.dirac p) - 0| +
              |0 - U (q.1, q.2 + Measure.dirac q.1)| := abs_sub_le _ 0 _
          _ ≤ 2 * C := by rw [sub_zero, zero_sub, abs_neg]; linarith
      · have h0 := hUB q.1 (q.2 + Measure.dirac q.1 + Measure.dirac p)
        have h0' := hUB q.1 (q.2 + Measure.dirac q.1)
        rw [indicator_of_notMem hqB] at h0 h0'
        simp [hqB, abs_nonpos_iff.mp h0, abs_nonpos_iff.mp h0']
    exact (hU_p_int.add (hp.integrable_poissonKabanovInt hDU_m hDU_int_prod)).congr
      (hD_eq.mono fun μ hμ ↦ hμ.symm)
  have hUp_int : Integrable (fun μ ↦ U (p, μ)) Λ.poissonLaw :=
    Integrable.of_bound
      ((hU.measurable_apply p).mono (productLeftHistory_le p.1) le_rfl).aestronglyMeasurable C
      (ae_of_all _ fun μ ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_const_of_abs_le_indicator hC0 (hUB p μ))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (productLeftHistory_le p.1) hD_int
    (fun s _ _ ↦ hUp_int.integrableOn) (fun s hs _ ↦ ?_)
    (hU.measurable_apply p).stronglyMeasurable.aestronglyMeasurable).symm
  let W : (ℝ × Y) × Measure (ℝ × Y) → ℝ :=
    fun r ↦ s.indicator (fun _ ↦ (1 : ℝ)) r.2 * (U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2))
  have hs_giry : MeasurableSet s := productLeftHistory_le p.1 s hs
  have hW_m : Measurable W :=
    ((measurable_const.indicator hs_giry).comp measurable_snd).mul
      ((hU_m.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hU_m)
  have hW_int : Integrable (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
      W (q.1, q.2 + Measure.dirac q.1)) (Λ.prod Λ.poissonLaw) := by
    have hm : Measurable fun q : (ℝ × Y) × Measure (ℝ × Y) ↦ W (q.1, q.2 + Measure.dirac q.1) :=
      hW_m.comp (measurable_fst.prodMk Measure.measurable_add_dirac)
    refine (integrable_indicator_const_mul_prod hB hΛB (2 * C) (integrable_const (1 : ℝ))).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, mul_one]; dsimp only [W]
    have hind : |s.indicator (fun _ ↦ (1 : ℝ)) (q.2 + Measure.dirac q.1)| ≤ 1 := by
      by_cases hmem : q.2 + Measure.dirac q.1 ∈ s <;> simp [hmem]
    by_cases hqB : q.1 ∈ B
    · simp only [indicator_of_mem hqB]
      have h1 := abs_le_const_of_abs_le_indicator hC0
        (hUB q.1 (q.2 + Measure.dirac q.1 + Measure.dirac p))
      have h2 := abs_le_const_of_abs_le_indicator hC0 (hUB q.1 (q.2 + Measure.dirac q.1))
      have hdiff : |U (q.1, q.2 + Measure.dirac q.1 + Measure.dirac p) -
          U (q.1, q.2 + Measure.dirac q.1)| ≤ 2 * C := by
        calc |U (q.1, q.2 + Measure.dirac q.1 + Measure.dirac p) -
              U (q.1, q.2 + Measure.dirac q.1)|
            ≤ |U (q.1, q.2 + Measure.dirac q.1 + Measure.dirac p) - 0| +
              |0 - U (q.1, q.2 + Measure.dirac q.1)| := abs_sub_le _ 0 _
          _ ≤ 2 * C := by rw [sub_zero, zero_sub, abs_neg]; linarith
      rw [abs_mul]; exact (mul_le_mul hind hdiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have h0 := hUB q.1 (q.2 + Measure.dirac q.1 + Measure.dirac p)
      have h0' := hUB q.1 (q.2 + Measure.dirac q.1)
      rw [indicator_of_notMem hqB] at h0 h0'
      simp [hqB, abs_nonpos_iff.mp h0, abs_nonpos_iff.mp h0']
  have hW_delta_eq (ν : Measure (ℝ × Y)) :
      s.indicator (fun _ ↦ (1 : ℝ)) ν *
        poissonKabanovInt Λ (fun r ↦ U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2)) ν =
        poissonKabanovInt Λ W ν := by
    rw [poissonKabanovInt_apply, poissonKabanovInt_apply, mul_sub, ← integral_const_mul,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    dsimp only [W]
    by_cases hrp : r.1 ≤ p.1
    · have h1 : U (r, ν + Measure.dirac r + Measure.dirac p) = U (r, ν + Measure.dirac r) :=
        eq_of_measurable_productLeftHistory_add_dirac hrp p.2 (hU.measurable_apply r) _
      rw [h1, sub_self, mul_zero, mul_zero]
    · have hpr : p.1 ≤ r.1 := le_of_not_ge hrp
      have hind_m : Measurable[productLeftHistory Y p.1]
          (s.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hs
      have hp_inv := eq_of_measurable_productLeftHistory_add_dirac hpr r.2 hind_m ν
      rw [hp_inv]
  have hcross0 : ∫ μ in s,
      poissonKabanovInt Λ (fun r ↦ U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2)) μ
        ∂Λ.poissonLaw = 0 := by
    rw [← integral_indicator hs_giry]
    have hrew : (fun μ ↦ s.indicator
        (fun ν ↦ poissonKabanovInt Λ (fun r ↦ U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2)) ν) μ) =
        fun μ ↦ poissonKabanovInt Λ W μ := by
      ext μ; rw [← hW_delta_eq μ]
      by_cases hμ : μ ∈ s <;> simp [hμ]
    rw [hrew]
    exact hp.integral_poissonKabanovInt_eq_zero hW_m hW_int
  have hDU_int : Integrable (fun μ ↦
      poissonKabanovInt Λ (fun r ↦ U (r.1, r.2 + Measure.dirac p) - U (r.1, r.2)) μ)
      Λ.poissonLaw :=
    (hD_int.sub hUp_int).congr (hD_eq.mono fun μ hμ ↦ by simp only [Pi.sub_apply]; linarith)
  rw [setIntegral_congr_ae hs_giry (hD_eq.mono fun μ hμ _ ↦ hμ),
    integral_add hUp_int.integrableOn hDU_int.integrableOn, hcross0, add_zero]

/-- **Giry-measurable modification of a bounded predictable divergence.**
For any `σ`-finite intensity `Λ` on `ℝ × Y` and any jointly measurable predictable integrand `U`
that is bounded (`|U| ≤ C`) and integrable under `Λ.prod Λ.poissonLaw`, the compensated divergence
`poissonKabanovInt Λ U` admits a Giry-measurable modification `G` with
`G =ᵐ[Λ.poissonLaw] poissonKabanovInt Λ U`. -/
theorem exists_measurable_ae_eq_poissonKabanovInt_of_predictable {Y : Type*} [MeasurableSpace Y]
    {Λ : Measure (ℝ × Y)} [SigmaFinite Λ] {C : ℝ}
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    (hU_bdd : ∀ p μ, |U (p, μ)| ≤ C)
    (hU_L1 : Integrable U (Λ.prod Λ.poissonLaw)) :
    ∃ G : Measure (ℝ × Y) → ℝ, Measurable G ∧
      G =ᵐ[Λ.poissonLaw] poissonKabanovInt Λ U := by
  have hp : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hU_L2 : MemLp U 2 (Λ.prod Λ.poissonLaw) :=
    memLp_two_of_bounded_integrable hU_L1 fun q ↦ hU_bdd q.1 q.2
  have hδ_L2 : MemLp (poissonKabanovInt Λ U) 2 Λ.poissonLaw :=
    hp.memLp_poissonKabanovInt_two hU hU_L1 hU_L2
  exact ⟨hδ_L2.aestronglyMeasurable.mk (poissonKabanovInt Λ U),
    hδ_L2.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    hδ_L2.aestronglyMeasurable.ae_eq_mk.symm⟩

/-- **Local `L¹` integrability of the add-one difference of a bounded predictable divergence.**
For any measurable modification `G =ᵐ[Π_Λ] poissonKabanovInt Λ U` of a bounded integrable
predictable divergence under `Λ = μ_t.prod μ_y` with `μ_t (Ioc 0 S) < ∞`, and any measurable
`A ⊆ Y` with `μ_y A < ∞`, the map `(p, μ) ↦ addOneDiff G p μ` belongs to
`L¹((Λ.restrict (Ioc 0 S ×ˢ A)).prod Π_Λ)`. -/
theorem integrable_prod_addOneDiff_of_ae_eq_poissonKabanovInt {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    {S : ℝ} (hμ_t_fin : μ_t (Ioc 0 S) < ∞) {C : ℝ}
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    (hU_bdd : ∀ p μ, |U (p, μ)| ≤ C)
    (hU_L1 : Integrable U ((μ_t.prod μ_y).prod (μ_t.prod μ_y).poissonLaw))
    {G : Measure (ℝ × Y) → ℝ} (hGm : Measurable G)
    (hG_ae : G =ᵐ[(μ_t.prod μ_y).poissonLaw] poissonKabanovInt (μ_t.prod μ_y) U)
    {A : Set Y} (hA : MeasurableSet A) (hμ_yA : μ_y A < ∞) :
    Integrable (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦ addOneDiff G q.1 q.2)
      (((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ A)).prod (μ_t.prod μ_y).poissonLaw) := by
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  have hp : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hU_L2 : MemLp U 2 (Λ.prod Λ.poissonLaw) :=
    memLp_two_of_bounded_integrable hU_L1 fun q ↦ hU_bdd q.1 q.2
  have hG_L2 : MemLp G 2 Λ.poissonLaw :=
    (hp.memLp_poissonKabanovInt_two hU hU_L1 hU_L2).ae_eq hG_ae.symm
  have hΛB : Λ (Ioc 0 S ×ˢ A) < ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hμ_t_fin hμ_yA
  exact (integrable_addOneDiff_restrict_and_bound (measurableSet_Ioc.prod hA) hΛB hGm hG_L2).1

/-- A nonnegative function that is almost everywhere below every term (from index `m` on) of a
nonnegative sequence whose integrals tend to zero vanishes almost everywhere. -/
private lemma ae_eq_zero_of_le_of_integral_le_tendsto_zero {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {err : X → ℝ} {g : ℕ → X → ℝ} {c : ℕ → ℝ} {m : ℕ}
    (herr0 : ∀ p, 0 ≤ err p) (hg0 : ∀ n p, 0 ≤ g n p) (hg_int : ∀ n, Integrable (g n) ν)
    (hle : ∀ n, m ≤ n → ∀ᵐ p ∂ν, err p ≤ g n p) (hbound : ∀ n, ∫ p, g n p ∂ν ≤ c n)
    (hc : Tendsto c atTop (𝓝 0)) : ∀ᵐ p ∂ν, err p = 0 := by
  have hex_sub (k : ℕ) : ∃ n : ℕ, m ≤ n ∧ ∫ p, g n p ∂ν ≤ (1 / 2 : ℝ) ^ k := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) ((1 / 2 : ℝ) ^ k) hpos
    refine ⟨max m N, le_max_left m N, (hbound (max m N)).trans ?_⟩
    have hd := hN (max m N) (le_max_right m N)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  choose φ hφ_ge hφ_int using hex_sub
  have hsum_lt_top : ∫⁻ p, ∑' k : ℕ, ENNReal.ofReal (g (φ k) p) ∂ν < ∞ := by
    rw [lintegral_tsum fun k ↦ (hg_int (φ k)).aemeasurable.ennreal_ofReal]
    have hle_k (k : ℕ) : ∫⁻ p, ENNReal.ofReal (g (φ k) p) ∂ν ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int (φ k)) (ae_of_all _ (hg0 (φ k)))]
      exact ENNReal.ofReal_le_ofReal (hφ_int k)
    have hgeo : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) < ∞ := by
      have hsum_real : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    exact (tsum_le_tsum hle_k).trans_lt hgeo
  have htsum_ae_lt : ∀ᵐ p ∂ν, (∑' k : ℕ, ENNReal.ofReal (g (φ k) p)) < ∞ :=
    ae_lt_top' (AEMeasurable.tsum fun k ↦ (hg_int (φ k)).aemeasurable.ennreal_ofReal)
      hsum_lt_top.ne
  have hg_tendsto_ae : ∀ᵐ p ∂ν, Tendsto (fun k ↦ g (φ k) p) atTop (𝓝 0) := by
    filter_upwards [htsum_ae_lt] with p hp_lt
    have hsumm : Summable (fun k ↦ g (φ k) p) := by
      refine summable_of_sum_le (fun k ↦ hg0 (φ k) p)
        (c := (∑' k : ℕ, ENNReal.ofReal (g (φ k) p)).toReal) fun s ↦ ?_
      have hs_le : ENNReal.ofReal (∑ k ∈ s, g (φ k) p) ≤
          ∑' k : ℕ, ENNReal.ofReal (g (φ k) p) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hg0 (φ k) p)]
        exact sum_le_tsum s
      exact ENNReal.ofReal_le_iff_le_toReal hp_lt.ne |>.mp hs_le
    exact hsumm.tendsto_atTop_zero
  have hall_le : ∀ᵐ p ∂ν, ∀ k : ℕ, err p ≤ g (φ k) p :=
    ae_all_iff.mpr fun k ↦ hle (φ k) (hφ_ge k)
  filter_upwards [hall_le, hg_tendsto_ae] with p hp_le hp_lim
  exact le_antisymm (ge_of_tendsto hp_lim (Eventually.of_forall hp_le)) (herr0 p)

/-- **Conditional Malliavin derivative of a bounded predictable divergence.**
Let `Λ = μ_t.prod μ_y` with `μ_t (Ioc 0 S) < ∞`, let `U` be jointly measurable, predictable,
bounded by `C ≥ 0`, supported on `(0, S] × Y`, and integrable under `Λ.prod Λ.poissonLaw`, and
let `G` be a Giry-measurable modification of `poissonKabanovInt Λ U`. Then for `Λ`-a.e.
`p ∈ Ioc 0 S ×ˢ univ`,
`Λ.poissonLaw[addOneDiff G p | productLeftHistory Y p.1] =ᵐ[Λ.poissonLaw] fun μ ↦ U (p, μ)`. -/
theorem condExp_addOneDiff_ae_eq_of_predictable {Y : Type*} [MeasurableSpace Y]
    {μ_t : Measure ℝ} {μ_y : Measure Y} [SigmaFinite μ_t] [SigmaFinite μ_y]
    {S : ℝ} (hμ_t_fin : μ_t (Ioc 0 S) < ∞) {C : ℝ} (hC0 : 0 ≤ C)
    {U : (ℝ × Y) × Measure (ℝ × Y) → ℝ} (hU : IsPredictableConfigIntegrand U)
    (hU_bdd : ∀ p μ, |U (p, μ)| ≤ C)
    (hU_supp : ∀ p μ, p.1 ∉ Ioc 0 S → U (p, μ) = 0)
    (hU_L1 : Integrable U ((μ_t.prod μ_y).prod (μ_t.prod μ_y).poissonLaw))
    {G : Measure (ℝ × Y) → ℝ} (hGm : Measurable G)
    (hG_ae : G =ᵐ[(μ_t.prod μ_y).poissonLaw] poissonKabanovInt (μ_t.prod μ_y) U) :
    ∀ᵐ p ∂((μ_t.prod μ_y).restrict (Ioc 0 S ×ˢ (univ : Set Y))),
      (μ_t.prod μ_y).poissonLaw[addOneDiff G p | productLeftHistory Y p.1]
        =ᵐ[(μ_t.prod μ_y).poissonLaw] fun μ ↦ U (p, μ) := by
  classical
  let Λ : Measure (ℝ × Y) := μ_t.prod μ_y
  let P₀ : Measure (Measure (ℝ × Y)) := Λ.poissonLaw
  have hp : IsPoissonRandomMeasure P₀ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hU_L2 : MemLp U 2 (Λ.prod P₀) :=
    memLp_two_of_bounded_integrable hU_L1 fun q ↦ hU_bdd q.1 q.2
  have hG_L2 : MemLp G 2 P₀ := (hp.memLp_poissonKabanovInt_two hU hU_L1 hU_L2).ae_eq hG_ae.symm
  let A : ℕ → Set Y := spanningSets μ_y
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_spanningSets μ_y n
  have hA_fin (n : ℕ) : μ_y (A n) < ∞ := measure_spanningSets_lt_top μ_y n
  let B : ℕ → Set (ℝ × Y) := fun n ↦ Ioc 0 S ×ˢ A n
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_Ioc.prod (hA n)
  have hB_fin (n : ℕ) : Λ (B n) < ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hμ_t_fin (hA_fin n)
  let U_n (n : ℕ) (q : (ℝ × Y) × Measure (ℝ × Y)) : ℝ := if q.1 ∈ B n then U q else 0
  have hUn_pred (n : ℕ) : IsPredictableConfigIntegrand (U_n n) := by
    refine .mk (hU.measurable.ite ((hB n).preimage measurable_fst) measurable_const) fun p ↦ ?_
    dsimp only [U_n]; by_cases hpB : p ∈ B n
    · simp only [hpB, ↓reduceIte]; exact hU.measurable_apply p
    · simp only [hpB, ↓reduceIte]; exact measurable_const
  have hUn_bdd (n : ℕ) (p : ℝ × Y) (μ : Measure (ℝ × Y)) :
      |U_n n (p, μ)| ≤ (B n).indicator (fun _ ↦ C) p := by
    dsimp only [U_n]; by_cases hpB : p ∈ B n
    · simp only [hpB, ↓reduceIte, indicator_of_mem]; exact hU_bdd p μ
    · simp [hpB]
  have hGn_ex (n : ℕ) := measurable_poissonKabanovInt_of_bounded_finite Λ (hB n) (hB_fin n)
    (hUn_pred n).measurable hC0 (hUn_bdd n)
  choose Gn hGn_m hGn_eq using hGn_ex
  have hGn_ae (n : ℕ) : Gn n =ᵐ[P₀] poissonKabanovInt Λ (U_n n) :=
    (hp.ae_lt_top (hB n) (hB_fin n)).mono fun μ hμ ↦ hGn_eq n μ hμ
  have hUn_L1 (n : ℕ) : Integrable (U_n n) (Λ.prod P₀) := by
    refine hU_L1.mono (hUn_pred n).measurable.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    dsimp only [U_n]; by_cases hq : q.1 ∈ B n <;> simp [hq]
  have hUn_L2 (n : ℕ) : MemLp (U_n n) 2 (Λ.prod P₀) :=
    memLp_two_of_bounded_integrable (hUn_L1 n) fun q ↦
      abs_le_const_of_abs_le_indicator hC0 (hUn_bdd n q.1 q.2)
  have hdiff_pred (n : ℕ) : IsPredictableConfigIntegrand (fun q ↦ U q - U_n n q) :=
    hU.sub (hUn_pred n)
  have hdiff_ae (n : ℕ) : (fun μ ↦ G μ - Gn n μ) =ᵐ[P₀]
      poissonKabanovInt Λ (fun q ↦ U q - U_n n q) :=
    (hG_ae.sub (hGn_ae n)).trans
      (poissonKabanovInt_sub_ae_eq hp hU (hUn_pred n) hU_L1 (hUn_L1 n))
  have hdiff_L2_eq (n : ℕ) : ∫ μ, (G μ - Gn n μ) ^ 2 ∂P₀ =
      ∫ q : (ℝ × Y) × Measure (ℝ × Y), (U q - U_n n q) ^ 2 ∂(Λ.prod P₀) := by
    rw [integral_congr_ae ((hdiff_ae n).mono fun μ hμ ↦ congrArg (· ^ 2) hμ)]
    exact hp.integral_sq_poissonKabanovInt_of_predictable (hdiff_pred n)
      (hU_L1.sub (hUn_L1 n)) (hU_L2.sub (hUn_L2 n))
  have hdiff_L2_tendsto : Tendsto (fun n ↦ ∫ q : (ℝ × Y) × Measure (ℝ × Y),
      (U q - U_n n q) ^ 2 ∂(Λ.prod P₀)) atTop (𝓝 0) := by
    rw [← integral_zero (α := (ℝ × Y) × Measure (ℝ × Y)) (G := ℝ) (μ := Λ.prod P₀)]
    refine tendsto_integral_of_dominated_convergence (fun q ↦ U q ^ 2)
      (fun n ↦ ((hU_L2.sub (hUn_L2 n)).aestronglyMeasurable.pow 2)) hU_L2.integrable_sq
      (fun n ↦ ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [U_n]; by_cases hq : q.1 ∈ B n
        · simp [hq, sq_nonneg]
        · simp [hq])
      (ae_of_all _ fun q ↦ by
        by_cases ht : q.1.1 ∈ Ioc 0 S
        · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_mem_spanningSets μ_y q.1.2)
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
          have hmem : q.1 ∈ B n := ⟨ht, hN₀ n hn⟩
          dsimp only [U_n]; simp [hmem]
        · have h0 : U q = 0 := hU_supp q.1 q.2 ht
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
          dsimp only [U_n]; by_cases hq : q.1 ∈ B n <;> simp [hq, h0])
  have hcov : (Ioc 0 S ×ˢ (univ : Set Y)) = ⋃ m : ℕ, B m := by
    ext p
    simp only [mem_prod, mem_univ, and_true, mem_iUnion, B, A]
    refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp (iUnion_spanningSets μ_y ▸ mem_univ p.2)
    exact ⟨m, hp, hm⟩
  have hBm_ae (m : ℕ) : ∀ᵐ p ∂(Λ.restrict (B m)),
      P₀[addOneDiff G p | productLeftHistory Y p.1] =ᵐ[P₀] fun μ ↦ U (p, μ) := by
    let err : (ℝ × Y) → ℝ := fun p ↦
      ∫ μ, |P₀[addOneDiff G p | productLeftHistory Y p.1] μ - U (p, μ)| ∂P₀
    let g : ℕ → (ℝ × Y) → ℝ := fun n p ↦
      ∫ μ, |addOneDiff (fun ν ↦ G ν - Gn n ν) p μ| ∂P₀
    have hDG_int := integrable_addOneDiff_restrict_and_bound (hB m) (hB_fin m) hGm hG_L2
    have hbound_n (n : ℕ) :
        Integrable (fun q : (ℝ × Y) × Measure (ℝ × Y) ↦
          addOneDiff (fun ν ↦ G ν - Gn n ν) q.1 q.2) ((Λ.restrict (B m)).prod P₀) ∧
        ∫ p in B m, g n p ∂Λ ≤
          (∫ q, (U q - U_n n q) ^ 2 ∂(Λ.prod P₀)).sqrt *
            ((∫ μ, (μ.real (B m)) ^ 2 ∂P₀).sqrt + Λ.real (B m)) := by
      have hHm : Measurable fun μ ↦ G μ - Gn n μ := hGm.sub (hGn_m n)
      have hH_L2 : MemLp (fun μ ↦ G μ - Gn n μ) 2 P₀ :=
        hG_L2.sub ((hp.memLp_poissonKabanovInt_two (hUn_pred n) (hUn_L1 n) (hUn_L2 n)).ae_eq
          (hGn_ae n).symm)
      have hb := integrable_addOneDiff_restrict_and_bound (hB m) (hB_fin m) hHm hH_L2
      refine ⟨hb.1, ?_⟩
      have heq : ∫ p in B m, g n p ∂Λ =
          ∫ q : (ℝ × Y) × Measure (ℝ × Y), |addOneDiff (fun ν ↦ G ν - Gn n ν) q.1 q.2|
            ∂((Λ.restrict (B m)).prod P₀) := (integral_prod _ hb.1.norm).symm
      rw [heq, ← hdiff_L2_eq n]
      exact hb.2
    have hpt_le (n : ℕ) (hmn : m ≤ n) :
        ∀ᵐ p ∂(Λ.restrict (B m)), err p ≤ g n p := by
      have hDGn_int := integrable_addOneDiff_restrict_and_bound (hB m) (hB_fin m) (hGn_m n)
        ((hp.memLp_poissonKabanovInt_two (hUn_pred n) (hUn_L1 n) (hUn_L2 n)).ae_eq
          (hGn_ae n).symm)
      filter_upwards [ae_restrict_mem (hB m), hDG_int.1.prod_right_ae,
        hDGn_int.1.prod_right_ae] with p hpBm hDGp hDGnp
      have hpBn : p ∈ B n := ⟨hpBm.1, monotone_spanningSets μ_y hmn hpBm.2⟩
      have hce_n := condExp_addOneDiff_bounded_finite (hB n) (hB_fin n) (hUn_pred n) hC0
        (hUn_bdd n) (hGn_eq n) p
      have hUn_eq : (fun μ ↦ U_n n (p, μ)) = fun μ ↦ U (p, μ) := by
        ext μ; simp [U_n, hpBn]
      rw [hUn_eq] at hce_n
      have hce_sub : P₀[addOneDiff (fun ν ↦ G ν - Gn n ν) p | productLeftHistory Y p.1] =ᵐ[P₀]
          fun μ ↦ P₀[addOneDiff G p | productLeftHistory Y p.1] μ - U (p, μ) := by
        have hadd_sub : addOneDiff (fun ν ↦ G ν - Gn n ν) p =
            addOneDiff G p - addOneDiff (Gn n) p := by
          ext μ; exact addOneDiff_sub G (Gn n) p μ
        rw [hadd_sub]
        filter_upwards [condExp_sub hDGp hDGnp (productLeftHistory Y p.1), hce_n] with μ h1 h2
        simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2]
      calc err p
          = ∫ μ, |P₀[addOneDiff (fun ν ↦ G ν - Gn n ν) p | productLeftHistory Y p.1] μ| ∂P₀ :=
            integral_congr_ae (hce_sub.mono fun μ hμ ↦ congrArg abs hμ.symm)
        _ ≤ g n p := integral_abs_condExp_le _
    have hlim0 : Tendsto (fun n ↦ (∫ q, (U q - U_n n q) ^ 2 ∂(Λ.prod P₀)).sqrt *
        ((∫ μ, (μ.real (B m)) ^ 2 ∂P₀).sqrt + Λ.real (B m))) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun n ↦ (∫ q, (U q - U_n n q) ^ 2 ∂(Λ.prod P₀)).sqrt)
          atTop (𝓝 0) := by
        have hc : Tendsto ((fun x : ℝ ↦ x.sqrt) ∘ fun n ↦
            ∫ q : (ℝ × Y) × Measure (ℝ × Y), (U q - U_n n q) ^ 2 ∂(Λ.prod P₀))
            atTop (𝓝 (0 : ℝ).sqrt) :=
          (Real.continuous_sqrt.tendsto 0).comp hdiff_L2_tendsto
        simpa only [Function.comp_def, Real.sqrt_zero] using hc
      simpa only [zero_mul] using
        hsqrt.mul_const ((∫ μ, (μ.real (B m)) ^ 2 ∂P₀).sqrt + Λ.real (B m))
    have herr_ae0 : ∀ᵐ p ∂(Λ.restrict (B m)), err p = 0 :=
      ae_eq_zero_of_le_of_integral_le_tendsto_zero
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (fun n ↦ (hbound_n n).1.norm.integral_prod_left) hpt_le (fun n ↦ (hbound_n n).2) hlim0
    filter_upwards [herr_ae0, hDG_int.1.prod_right_ae] with p hp_err hDGp
    have hUp_int : Integrable (fun μ ↦ U (p, μ)) P₀ :=
      Integrable.of_bound
        ((hU.measurable_apply p).mono (productLeftHistory_le p.1) le_rfl).aestronglyMeasurable C
        (ae_of_all _ fun μ ↦ by rw [Real.norm_eq_abs]; exact hU_bdd p μ)
    have hsub_int : Integrable
        (fun μ ↦ |P₀[addOneDiff G p | productLeftHistory Y p.1] μ - U (p, μ)|) P₀ :=
      (integrable_condExp.sub hUp_int).norm
    have hae_abs0 : (fun μ ↦ |P₀[addOneDiff G p | productLeftHistory Y p.1] μ - U (p, μ)|) =ᵐ[P₀]
        0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hsub_int).mp
      hp_err
    exact hae_abs0.mono fun μ hμ ↦ sub_eq_zero.mp (abs_eq_zero.mp hμ)
  rw [hcov, ae_restrict_iUnion_iff]
  exact hBm_ae

end PredictableItoIsometry

end TauCeti.Probability
