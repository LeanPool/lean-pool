/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Cone
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# Necessary conditions for joint powers

A logarithm here is a continuous lift on the whole frequency axis, normalized at zero.
An admissible power must be the characteristic function of a Borel probability on ℝ.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Pointwise

namespace Dugue

/-- A Fourier transform of a Borel probability measure on the real line. -/
def IsCharacteristic (f : ℝ → ℂ) : Prop :=
  ∃ μ : ProbabilityMeasure ℝ, charFun (μ : Measure ℝ) = f

theorem characteristic_one : IsCharacteristic (fun _ ↦ 1) := by
  refine ⟨⟨Measure.dirac 0, inferInstance⟩, ?_⟩
  change charFun (Measure.dirac (0 : ℝ)) = _
  funext u
  simp

theorem IsCharacteristic.mul {f g : ℝ → ℂ} (hf : IsCharacteristic f)
    (hg : IsCharacteristic g) : IsCharacteristic (fun u ↦ f u * g u) := by
  obtain ⟨μ, rfl⟩ := hf
  obtain ⟨ν, rfl⟩ := hg
  exact ⟨⟨(μ : Measure ℝ) ∗ (ν : Measure ℝ), inferInstance⟩, funext charFun_conv⟩

theorem IsCharacteristic.norm_le_one {f : ℝ → ℂ} (hf : IsCharacteristic f) (u : ℝ) :
    ‖f u‖ ≤ 1 := by
  obtain ⟨μ, rfl⟩ := hf
  exact norm_charFun_le_one u

/-- A continuous exponential lift with fixed value at zero is unique. -/
theorem normalized_log_unique {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h₀ : f 0 = g 0) (he : ∀ u, Complex.exp (f u) = Complex.exp (g u)) : f = g := by
  let A := {u | f u = g u}
  have ha : A.Nonempty := ⟨0, h₀⟩
  have hc : IsClosed A := isClosed_eq hf hg
  have hop : IsOpen A := by
    have heq : A = {u | |(f u - g u).im| < Real.pi} := by
      ext u
      change f u = g u ↔ |(f u - g u).im| < Real.pi
      constructor
      · intro hu
        simpa [hu] using Real.pi_pos
      · intro hu
        apply sub_eq_zero.mp
        have h := abs_lt.mp hu
        rw [← Complex.log_exp h.1 h.2.le, Complex.exp_sub, he,
            div_self (Complex.exp_ne_zero _), Complex.log_one]
    rw [heq]
    exact isOpen_lt (Complex.continuous_im.comp (hf.sub hg)).abs continuous_const
  have hu : A = univ := (isClopen_iff.mp ⟨hc, hop⟩).resolve_left ha.ne_empty
  exact funext fun u ↦ show u ∈ A from hu.symm ▸ mem_univ u

/-- Nonvanishing characteristic functions with specified continuous normalized logarithms. -/
structure LogFamily (d : ℕ) where
  /-- Probability laws in the logarithmic family. -/
  law : Fin d → ProbabilityMeasure ℝ
  /-- Continuous logarithms of the characteristic functions. -/
  logCF : Fin d → ℝ → ℂ
  continuous_logCF : ∀ i, Continuous (logCF i)
  logCF_zero : ∀ i, logCF i 0 = 0
  exp_logCF : ∀ i u, Complex.exp (logCF i u) = charFun (law i : Measure ℝ) u

namespace LogFamily

variable {d : ℕ} (F : LogFamily d)

theorem nonvanishing (i : Fin d) (u : ℝ) : charFun (F.law i : Measure ℝ) u ≠ 0 := by
  rw [← F.exp_logCF]
  exact Complex.exp_ne_zero _

/-- Positivity of the characteristic functions themselves at all real frequencies. -/
def Positive : Prop := ∀ i u, ∃ x : ℝ, 0 < x ∧ charFun (F.law i : Measure ℝ) u = x

/-- The logarithmic power at an exponent vector. -/
def logPower (t : Fin d → ℝ) (u : ℝ) : ℂ := ∑ i, (t i : ℂ) * F.logCF i u

/-- The characteristic-function power. -/
def power (t : Fin d → ℝ) (u : ℝ) : ℂ := Complex.exp (F.logPower t u)

/-- The signed characteristic-power domain. -/
def signedDomain : Set (Fin d → ℝ) := {t | IsCharacteristic (F.power t)}

/-- The nonnegative orthant power domain. -/
def orthantDomain : Set (Fin d → ℝ) := F.signedDomain ∩ Ici 0

@[simp] theorem power_at_zero (t : Fin d → ℝ) : F.power t 0 = 1 := by
  simp [power, logPower, F.logCF_zero]

theorem continuous_logPower : Continuous (fun z : (Fin d → ℝ) × ℝ ↦ F.logPower z.1 z.2) := by
  unfold logPower
  exact continuous_finsetSum _ fun i _ ↦
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).mul
      ((F.continuous_logCF i).comp continuous_snd)

theorem continuous_power : Continuous (fun z : (Fin d → ℝ) × ℝ ↦ F.power z.1 z.2) :=
  Complex.continuous_exp.comp F.continuous_logPower

theorem logPower_add (s t : Fin d → ℝ) (u : ℝ) :
    F.logPower (s + t) u = F.logPower s u + F.logPower t u := by
  simp [logPower, add_mul, Finset.sum_add_distrib]

theorem logPower_smul (r : ℝ) (t : Fin d → ℝ) (u : ℝ) :
    F.logPower (r • t) u = r * F.logPower t u := by
  simp [logPower, Finset.mul_sum, mul_assoc]

theorem power_add (s t : Fin d → ℝ) (u : ℝ) :
    F.power (s + t) u = F.power s u * F.power t u := by
  rw [power, F.logPower_add, Complex.exp_add]
  rfl

theorem signedDomain_add {s t} (hs : s ∈ F.signedDomain) (ht : t ∈ F.signedDomain) :
    s + t ∈ F.signedDomain := by
  change IsCharacteristic (F.power (s + t))
  rw [show F.power (s + t) = fun u ↦ F.power s u * F.power t u from
    funext (F.power_add s t)]
  exact IsCharacteristic.mul hs ht

theorem signedDomain_zero : 0 ∈ F.signedDomain := by
  change IsCharacteristic (F.power 0)
  simpa [show F.power 0 = fun _ ↦ 1 from by funext u; simp [power, logPower]]
    using characteristic_one

theorem signedDomain_basis (i : Fin d) : Pi.single i 1 ∈ F.signedDomain := by
  refine ⟨F.law i, ?_⟩
  funext u
  rw [← F.exp_logCF, power]
  congr 1
  simp [logPower, Pi.single_apply, apply_ite Complex.ofReal, ite_mul]

theorem orthantDomain_zero : 0 ∈ F.orthantDomain := ⟨F.signedDomain_zero, mem_Ici.mpr le_rfl⟩

theorem orthantDomain_basis (i : Fin d) : Pi.single i 1 ∈ F.orthantDomain := by
  refine ⟨F.signedDomain_basis i, ?_⟩
  intro j
  simp [Pi.single_apply]
  split <;> simp

theorem orthantDomain_add {s t} (hs : s ∈ F.orthantDomain) (ht : t ∈ F.orthantDomain) :
    s + t ∈ F.orthantDomain :=
  ⟨F.signedDomain_add hs.1 ht.1,
    mem_Ici.mpr (add_nonneg (mem_Ici.mp hs.2) (mem_Ici.mp ht.2))⟩

theorem logPower_re_nonpos {t} (ht : t ∈ F.signedDomain) (u : ℝ) :
    (F.logPower t u).re ≤ 0 := by
  have h := IsCharacteristic.norm_le_one ht u
  rwa [power, Complex.norm_exp, Real.exp_le_one_iff] at h

/-- The log modulus is a continuous linear functional, so its sign passes to the
closed conical hull without any reality hypothesis. -/
theorem logPower_re_nonpos_on_cone {t} (ht : t ∈ closedCone F.signedDomain) (u : ℝ) :
    (F.logPower t u).re ≤ 0 := by
  have hcont : Continuous (fun s ↦ (F.logPower s u).re) :=
    Complex.continuous_re.comp (F.continuous_logPower.comp (continuous_id.prodMk continuous_const))
  refine closure_minimal ?_ (isClosed_le hcont continuous_const) ht
  intro s hs
  change s ∈ Submodule.span ℝ≥0 F.signedDomain at hs
  change (F.logPower s u).re ≤ 0
  induction hs using Submodule.span_induction with
  | mem s hs => exact F.logPower_re_nonpos hs u
  | zero => simp [logPower]
  | add a b _ _ ha hb =>
    rw [F.logPower_add, Complex.add_re]
    exact add_nonpos ha hb
  | smul a b _ hb =>
    rw [NNReal.smul_def, F.logPower_smul, Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg hb

theorem logPower_re_zero_on_lineality {q} (hq : q ∈ lineality F.signedDomain) (u : ℝ) :
    (F.logPower q u).re = 0 := by
  refine le_antisymm (F.logPower_re_nonpos_on_cone hq.1 u) ?_
  have h := F.logPower_re_nonpos_on_cone hq.2 u
  simpa [logPower] using h

theorem norm_power_on_lineality {q} (hq : q ∈ lineality F.signedDomain) (u : ℝ) :
    ‖F.power q u‖ = 1 := by
  rw [power, Complex.norm_exp, F.logPower_re_zero_on_lineality hq, Real.exp_zero]

/-- The normalized logarithm of a positive characteristic function is real. -/
theorem logCF_im_zero (hF : F.Positive) (i : Fin d) (u : ℝ) : (F.logCF i u).im = 0 := by
  have h : F.logCF i = fun v ↦ ((F.logCF i v).re : ℂ) := by
    apply normalized_log_unique (F.continuous_logCF i)
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (F.continuous_logCF i)))
    · simp [F.logCF_zero]
    intro v
    obtain ⟨x, hx, he⟩ := hF i v
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_exp, ← Complex.norm_exp, F.exp_logCF, he, Complex.norm_real,
      Real.norm_of_nonneg hx.le]
  exact congrArg Complex.im (congrFun h u)

theorem power_on_lineality (hF : F.Positive) {q} (hq : q ∈ lineality F.signedDomain) :
    F.power q = fun _ ↦ 1 := by
  funext u
  have h : F.logPower q u = 0 := by
    apply Complex.ext
    · exact F.logPower_re_zero_on_lineality hq u
    · simp [logPower, F.logCF_im_zero hF]
  rw [power, h, Complex.exp_zero]

theorem lineality_subset_signedDomain (hF : F.Positive) :
    lineality F.signedDomain ⊆ F.signedDomain := by
  intro q hq
  change IsCharacteristic (F.power q)
  rw [F.power_on_lineality hF hq]
  exact characteristic_one

theorem signedDomain_add_lineality (hF : F.Positive) :
    F.signedDomain + lineality F.signedDomain = F.signedDomain := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, hs, q, hq, rfl⟩
    exact F.signedDomain_add hs (F.lineality_subset_signedDomain hF hq)
  intro s hs
  have h₀ : (0 : Fin d → ℝ) ∈ closedCone F.signedDomain :=
    subset_closure (Submodule.zero_mem _)
  exact ⟨s, hs, 0, ⟨h₀, by simpa using h₀⟩, add_zero _⟩

end LogFamily

/-! ## Compactness for Fourier transforms on the real line

An ultrafilter limit on compactly supported test functions gives a measure of
mass at most one. Small-frequency control rules out loss of mass at infinity.
-/

open CompactlySupported

section Limits

variable {α : Type*} (U : Ultrafilter α) (μ : α → ProbabilityMeasure ℝ)

private theorem integral_limit_functional :
    ∃ Λ : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ, ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun a ↦ ∫ x, f x ∂(μ a : Measure ℝ)) U (𝓝 (Λ f)) := by
  have hex (f : C_c(ℝ, ℝ)) :
      ∃ y, Tendsto (fun a ↦ ∫ x, f x ∂(μ a : Measure ℝ)) U (𝓝 y) := by
    obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous (map_continuous f)
    let g := fun a ↦ ∫ x, f x ∂(μ a : Measure ℝ)
    have hm : Metric.closedBall (0 : ℝ) C ∈ U.map g := by
      apply Ultrafilter.mem_map.mpr
      apply Filter.Eventually.of_forall
      intro a
      change dist (∫ x, f x ∂(μ a : Measure ℝ)) 0 ≤ C
      rw [dist_zero_right]
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ hC)).trans_eq (by simp)
    obtain ⟨y, _, hy⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
    exact ⟨y, hy⟩
  choose L hL using hex
  let A : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := by
      intro f g
      refine tendsto_nhds_unique (hL (f + g)) ?_
      apply ((hL f).add (hL g)).congr'
      filter_upwards with a
      exact (integral_add ((map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport)
        ((map_continuous g).integrable_of_hasCompactSupport g.hasCompactSupport)).symm
    map_smul' := by
      intro r f
      refine tendsto_nhds_unique (hL (r • f)) ?_
      apply ((hL f).const_smul r).congr'
      filter_upwards with a
      exact (integral_smul r f).symm }
  have hp : ∀ f, 0 ≤ f → 0 ≤ A f := by
    intro f hf
    exact ge_of_tendsto (hL f) (Eventually.of_forall fun _ ↦ integral_nonneg hf)
  exact ⟨PositiveLinearMap.mk₀ A hp, hL⟩

private theorem exists_vague_limit :
    ∃ ν : Measure ℝ, ν univ ≤ 1 ∧ ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun a ↦ ∫ x, f x ∂(μ a : Measure ℝ)) U (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨Λ, hΛ⟩ := integral_limit_functional U μ
  refine ⟨RealRMK.rieszMeasure Λ, ?_, fun f ↦ ?_⟩
  · have : (RealRMK.rieszMeasure Λ).Regular := by unfold RealRMK.rieszMeasure; infer_instance
    rw [isOpen_univ.measure_eq_iSup_isCompact]
    refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun hK ↦ ?_
    obtain ⟨f, he, _, hc, hb⟩ :=
      exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
    let g : C_c(ℝ, ℝ) := ⟨f, hc⟩
    have h : Λ g ≤ 1 := by
      refine le_of_tendsto (hΛ g) (Eventually.of_forall fun a ↦ ?_)
      refine (integral_mono (f.continuous.integrable_of_hasCompactSupport hc)
        (integrable_const (1 : ℝ)) (fun x ↦ (hb x).2)).trans_eq ?_
      simp
    exact (RealRMK.rieszMeasure_le_of_eq_one Λ (f := g) (fun x ↦ (hb x).1) hK
      (fun _ hx ↦ he hx)).trans ((ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one)
  · rw [RealRMK.integral_rieszMeasure]
    exact hΛ f

/-- A cutoff which equals one on the ball loses at most the mass outside it. -/
private theorem cutoff_loss (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (R : ℝ)
    (b : C_c(ℝ, ℝ)) (hb : ∀ x, 0 ≤ b x) (he : ∀ x, |x| ≤ R → b x = 1) :
    1 - (∫ x, b x ∂ρ) ≤ ρ.real {x | R < |x|} := by
  have hm : MeasurableSet {x : ℝ | R < |x|} :=
    (isOpen_lt continuous_const continuous_id.abs).measurableSet
  have hi := (map_continuous b).integrable_of_hasCompactSupport (μ := ρ) b.hasCompactSupport
  have h : ∫ x, 1 - b x ∂ρ ≤ ∫ x, {x : ℝ | R < |x|}.indicator (fun _ ↦ (1 : ℝ)) x ∂ρ := by
    refine integral_mono ((integrable_const _).sub hi) ((integrable_const _).indicator hm) ?_
    intro x
    by_cases hx : R < |x|
    · simp [hx, hb x]
    · simp [hx, he x (not_lt.mp hx)]
  simpa [integral_sub (integrable_const _) hi, integral_indicator_const _ hm] using h

private theorem identify_integral_limit {ν : Measure ℝ} (hν : ν univ ≤ 1)
    (hv : ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun a ↦ ∫ x, f x ∂(μ a : Measure ℝ)) U (𝓝 (∫ x, f x ∂ν)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ a in (U : Filter α),
      (μ a : Measure ℝ).real {x | R < |x|} ≤ ε)
    (f : ℝ → ℝ) (hc : Continuous f) (hf : ∀ x, ‖f x‖ ≤ 1) {y : ℝ}
    (hy : Tendsto (fun a ↦ ∫ x, f x ∂(μ a : Measure ℝ)) U (𝓝 y)) :
    ∫ x, f x ∂ν = y := by
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨R, hR⟩ := ht (ε / 2) (half_pos hε)
  obtain ⟨g, he, _, hs, hb⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_Icc (a := -R) (b := R))
      isClosed_empty (disjoint_empty _)
  let b : C_c(ℝ, ℝ) := ⟨g, hs⟩
  let k : C_c(ℝ, ℝ) := ⟨⟨fun x ↦ b x * f x, g.continuous.mul hc⟩,
    hs.mul_right (f' := f)⟩
  have hcut (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      dist (∫ x, f x ∂ρ) (∫ x, k x ∂ρ) ≤ ρ.real univ - ∫ x, b x ∂ρ := by
    have hi : Integrable f ρ := (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
      (ae_of_all _ hf)
    have hk := (map_continuous k).integrable_of_hasCompactSupport (μ := ρ) k.hasCompactSupport
    have hi' := (map_continuous b).integrable_of_hasCompactSupport (μ := ρ) b.hasCompactSupport
    rw [dist_eq_norm, ← integral_sub hi hk]
    calc
      _ ≤ ∫ x, 1 - b x ∂ρ := by
        refine norm_integral_le_of_norm_le ((integrable_const _).sub hi') (ae_of_all _ fun x ↦ ?_)
        change ‖f x - b x * f x‖ ≤ 1 - b x
        have h : 0 ≤ 1 - b x := sub_nonneg.mpr (hb x).2
        rw [← one_sub_mul, norm_mul, Real.norm_of_nonneg h]
        exact mul_le_of_le_one_right h (hf x)
      _ = _ := by rw [integral_sub (integrable_const _) hi']; simp
  have hloss : ∀ᶠ a in (U : Filter α), 1 - (∫ x, b x ∂(μ a : Measure ℝ)) ≤ ε / 2 := by
    filter_upwards [hR] with a ha
    exact (cutoff_loss _ R b (fun x ↦ (hb x).1) (fun _ hx ↦ he (abs_le.mp hx))).trans ha
  have h₁ : dist (∫ x, f x ∂ν) (∫ x, k x ∂ν) ≤ ε / 2 := by
    have hm : ν.real univ ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top hν).trans_eq
      ENNReal.toReal_one
    exact (hcut ν).trans ((sub_le_sub hm (le_refl _)).trans
      (le_of_tendsto ((hv b).const_sub 1) hloss))
  have h₂ : dist y (∫ x, k x ∂ν) ≤ ε / 2 := by
    refine le_of_tendsto (hy.dist (hv k)) ?_
    filter_upwards [hloss] with a ha
    exact (hcut (μ a : Measure ℝ)).trans (by simpa using ha)
  exact (dist_triangle_right _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves ε))

end Limits

private theorem eventually_tight (μ : ℕ → ProbabilityMeasure ℝ) {g : ℝ → ℂ}
    (hg : Continuous g) (h₀ : g 0 = 1)
    (hl : ∀ u, Tendsto (fun n ↦ charFun (μ n : Measure ℝ) u) atTop (𝓝 (g u)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ᶠ n in atTop, (μ n : Measure ℝ).real {x | R < |x|} ≤ ε := by
  have hsmall : {u : ℝ | ‖1 - g u‖ < ε / 4} ∈ 𝓝 0 := by
    refine (isOpen_lt ((continuous_const.sub hg).norm) continuous_const).mem_nhds ?_
    simp [h₀, hε]
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hsmall
  let R := 2 * δ⁻¹
  have hr : 0 < R := by unfold R; positivity
  have hr' : 2 * R⁻¹ = δ := by unfold R; field_simp
  have hi : 2⁻¹ * R * ‖∫ u in (-2 * R⁻¹)..(2 * R⁻¹), 1 - g u‖ < ε := by
    rw [neg_mul, hr']
    have hi : ‖∫ u in -δ..δ, 1 - g u‖ ≤ ε / 4 * |δ - -δ| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [uIoc_of_le (neg_le_self hδ.le)] at hu
      have hu' : u ∈ Metric.closedBall (0 : ℝ) δ := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact ⟨hu.1.le, hu.2⟩
      exact le_of_lt (hsub hu')
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2⁻¹ * R)).trans_lt ?_
    rw [abs_of_pos (by linarith : 0 < δ - -δ)]
    unfold R
    field_simp
    linarith
  have hd : Tendsto
      (fun n ↦ ∫ u in (-2 * R⁻¹)..(2 * R⁻¹), 1 - charFun (μ n : Measure ℝ) u) atTop
      (𝓝 (∫ u in (-2 * R⁻¹)..(2 * R⁻¹), 1 - g u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun n u ↦ 1 - charFun (μ n : Measure ℝ) u) (f := fun u ↦ 1 - g u)
      (fun _ ↦ (2 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun _ ↦
        (stronglyMeasurable_const.sub stronglyMeasurable_charFun).aestronglyMeasurable
    · exact Eventually.of_forall fun _ ↦ ae_of_all _ fun _ _ ↦ norm_one_sub_charFun_le_two
    · exact ae_of_all _ fun u _ ↦ (hl u).const_sub 1
  refine ⟨R, ?_⟩
  filter_upwards [(hd.norm.const_mul (2⁻¹ * R)).eventually (gt_mem_nhds hi)] with n hn
  exact (measureReal_abs_gt_le_integral_charFun hr).trans (le_of_lt hn)

/-- The existence direction of Lévy's continuity theorem for the real line. -/
theorem characteristic_limit {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ n, IsCharacteristic (f n)) (hg : Continuous g)
    (hl : ∀ u, Tendsto (fun n ↦ f n u) atTop (𝓝 (g u))) : IsCharacteristic g := by
  unfold IsCharacteristic at hf
  choose μ hμ using hf
  have hlim (u : ℝ) : Tendsto (fun n ↦ charFun (μ n : Measure ℝ) u) atTop (𝓝 (g u)) := by
    simp_rw [hμ]
    exact hl u
  have h₀ : g 0 = 1 := by
    refine tendsto_nhds_unique (hlim 0) ?_
    simp
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν, hν, hv⟩ := exists_vague_limit U μ
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  have ht (ε : ℝ) (hε : 0 < ε) :
      ∃ R : ℝ, ∀ᶠ n in (U : Filter ℕ), (μ n : Measure ℝ).real {x | R < |x|} ≤ ε := by
    obtain ⟨R, hR⟩ := eventually_tight μ hg h₀ hlim ε hε
    exact ⟨R, hR.filter_mono hU⟩
  have he : charFun ν = g := by
    funext u
    let c := BoundedContinuousFunction.innerProbChar u
    have hc (x : ℝ) : ‖c x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
        (∫ x, (c x).re ∂ρ) = (charFun ρ u).re ∧
        (∫ x, (c x).im ∂ρ) = (charFun ρ u).im := by
      rw [charFun_eq_integral_innerProbChar]
      exact ⟨integral_re (c.integrable ρ), integral_im (c.integrable ρ)⟩
    apply Complex.ext
    · rw [← (h ν).1]
      apply identify_integral_limit U μ hν hv ht _ (Complex.continuous_re.comp c.continuous)
        (fun x ↦ (Complex.abs_re_le_norm (c x)).trans_eq (hc x))
      exact ((Complex.continuous_re.continuousAt.tendsto.comp
        ((hlim u).mono_left hU))).congr' (Eventually.of_forall fun n ↦ (h (μ n)).1.symm)
    · rw [← (h ν).2]
      apply identify_integral_limit U μ hν hv ht _ (Complex.continuous_im.comp c.continuous)
        (fun x ↦ (Complex.abs_im_le_norm (c x)).trans_eq (hc x))
      exact ((Complex.continuous_im.continuousAt.tendsto.comp
        ((hlim u).mono_left hU))).congr' (Eventually.of_forall fun n ↦ (h (μ n)).2.symm)
  have hmass : ν.real univ = 1 := by
    apply Complex.ofReal_inj.mp
    rw [← charFun_zero, he, h₀, Complex.ofReal_one]
  have hp : IsProbabilityMeasure ν := by
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν univ), ← Measure.real, hmass, ENNReal.ofReal_one]
  exact ⟨⟨ν, hp⟩, he⟩

namespace LogFamily

variable {d : ℕ} (F : LogFamily d)

theorem signedDomain_closed : IsClosed F.signedDomain := by
  apply IsSeqClosed.isClosed
  intro t s ht hs
  refine characteristic_limit (f := fun n ↦ F.power (t n)) (g := F.power s) ht ?_ ?_
  · unfold power logPower
    exact Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (F.continuous_logCF i))
  · intro u
    have h : Continuous (fun v ↦ F.power v u) := by
      unfold power logPower
      exact Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦
        (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)
    exact (h.tendsto _).comp hs

theorem orthantDomain_closed : IsClosed F.orthantDomain :=
  F.signedDomain_closed.inter isClosed_Ici

end LogFamily

/-! ## Existence of the normalized lift

On each compact interval, subdivide the path from zero to the frequency finely
enough that all successive ratios lie in the domain of the principal logarithm.
Uniqueness makes the resulting local lifts agree on overlaps.
-/

theorem IsCharacteristic.continuous {f : ℝ → ℂ} (hf : IsCharacteristic f) : Continuous f := by
  obtain ⟨μ, rfl⟩ := hf
  simp_rw [show charFun (μ : Measure ℝ) =
    fun u ↦ ∫ x, BoundedContinuousFunction.innerProbChar u x ∂(μ : Measure ℝ)
    from funext fun _ ↦ charFun_eq_integral_innerProbChar]
  refine continuous_of_dominated (bound := fun _ ↦ 1)
    (fun u ↦ (BoundedContinuousFunction.innerProbChar u).continuous.aestronglyMeasurable)
    (fun u ↦ ae_of_all _ fun x ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    (integrable_const _) (ae_of_all _ fun x ↦ ?_)
  simp only [BoundedContinuousFunction.innerProbChar_apply]
  fun_prop

private theorem local_log {f : ℝ → ℂ} (hf : Continuous f) (h₀ : f 0 = 1)
    (hn : ∀ x, f x ≠ 0) (R : ℝ) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc (-R) R) ∧ L 0 = 0 ∧ ∀ x, Complex.exp (L x) = f x := by
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let p (s : ℝ) (z : ℝ × ℝ) := f ((z.1 + s) * z.2) / f (z.1 * z.2)
  have hc : Continuous (fun z : ℝ × ℝ × ℝ ↦ p z.1 z.2) :=
    (hf.comp ((continuous_snd.fst.add continuous_fst).mul continuous_snd.snd)).div
      (hf.comp (continuous_snd.fst.mul continuous_snd.snd)) (fun _ ↦ hn _)
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ K, p s z ∈ Complex.slitPlane := by
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    have h : p 0 z = 1 := by simp [p, div_self (hn _)]
    exact (hc.tendsto (0, z)).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp [h]))
  obtain ⟨n, hnpos, hstep⟩ :=
    ((eventually_gt_atTop 0).and (tendsto_inv_atTop_nhds_zero_nat.eventually hnear)).exists
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let F (k : ℕ) (x : ℝ) := f ((k : ℝ) * (n : ℝ)⁻¹ * x)
  have hF (k) : Continuous (F k) := hf.comp (continuous_const.mul continuous_id)
  have hne (k x) : F k x ≠ 0 := hn _
  refine ⟨fun x ↦ ∑ k ∈ Finset.range n, Complex.log (F (k + 1) x / F k x), ?_, ?_, ?_⟩
  · refine continuousOn_finsetSum _ fun k hk ↦
      ((hF (k + 1)).div (hF k) (hne k)).continuousOn.clog ?_
    intro x hx
    have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
    have hmem : (k : ℝ) * (n : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (mul_le_mul_of_nonneg_right hk' (by positivity)).trans_eq
        (mul_inv_cancel₀ hn'.ne')⟩
    simpa [F, p, add_mul] using hstep ((k : ℝ) * (n : ℝ)⁻¹, x) ⟨hmem, hx⟩
  · simp [F, h₀]
  · intro x
    have hprod (m : ℕ) :
        Complex.exp (∑ k ∈ Finset.range m, Complex.log (F (k + 1) x / F k x)) = F m x := by
      induction m with
      | zero => simp [F, h₀]
      | succ m ih =>
        rw [Finset.sum_range_succ, Complex.exp_add, ih,
          Complex.exp_log (div_ne_zero (hne _ _) (hne _ _)), mul_div_cancel₀ _ (hne _ _)]
    simpa [F, mul_inv_cancel₀ hn'.ne'] using hprod n

/-- Every nowhere-zero continuous function ℝ → ℂ equal to one at zero admits
a continuous logarithm equal to zero there. -/
theorem normalized_log_exists {f : ℝ → ℂ} (hf : Continuous f) (h₀ : f 0 = 1)
    (hn : ∀ x, f x ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ L 0 = 0 ∧ ∀ x, Complex.exp (L x) = f x := by
  choose L hL hzero hexp using local_log hf h₀ hn
  let g (x : ℝ) := L |x| x
  have heq (R x : ℝ) (h : |x| ≤ R) : g x = L R x := by
    let I := Icc (-|x|) |x|
    have hsub : I ⊆ Icc (-R) R := Icc_subset_Icc (neg_le_neg h) h
    have hle := neg_le_self (abs_nonneg x)
    let c : ℝ → ℝ := fun u ↦ projIcc _ _ hle u
    have hc : Continuous c := continuous_subtypeVal.comp continuous_projIcc
    have hcx (u : ℝ) (hu : |u| ≤ |x|) : c u = u := by
      simp [c, projIcc_of_mem hle (abs_le.mp hu)]
    have he : L |x| ∘ c = L R ∘ c := by
      refine normalized_log_unique
        ((hL |x|).comp_continuous hc fun u ↦ (projIcc _ _ hle u).property)
        ((hL R).comp_continuous hc fun u ↦ hsub (projIcc _ _ hle u).property) ?_ ?_
      · simp [hcx 0 (by simp), hzero]
      · intro u
        simp [hexp]
    simpa [g, hcx x le_rfl] using congrFun he x
  refine ⟨g, continuous_iff_continuousAt.mpr ?_, hzero _, fun _ ↦ hexp _ _⟩
  intro x
  obtain ⟨R, hR⟩ := exists_gt |x|
  have hi := Icc_mem_nhds (abs_lt.mp hR).1 (abs_lt.mp hR).2
  exact ((hL R).congr (fun u hu ↦ heq R u (abs_le.mpr hu))).continuousAt hi

/-- The law data alone determine a log family when their transforms never vanish. -/
theorem exists_logFamily {d : ℕ} (μ : Fin d → ProbabilityMeasure ℝ)
    (hn : ∀ i u, charFun (μ i : Measure ℝ) u ≠ 0) : ∃ F : LogFamily d, F.law = μ := by
  have hc (i) : IsCharacteristic (charFun (μ i : Measure ℝ)) := ⟨μ i, rfl⟩
  choose L hL hzero he using fun i ↦ normalized_log_exists (hc i).continuous (by simp) (hn i)
  exact ⟨⟨μ, L, hL, hzero, he⟩, rfl⟩

end Dugue
